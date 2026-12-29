#!/usr/bin/env python3
"""NILSA Federated Training & Input-Mask Consistency Evaluation.

Evaluates the unified Z_{p^2} federated secure-aggregation loop and adversarial arms:
1. Unifies masking ring and lookup ring on Z_{p^2} (p = 2^31 - 2^24 + 1, p^2 ~ 2^62),
   while also testing parity-evading Z_{2^32} collision (u=1, t=2^16, both forged values ODD).
2. Evaluates a stealthy Theorem 1 nilpotent-collision attack INSIDE the 20-round FL training loop:
   - Naive Z_{p^2} ring LogUp accepts 200/200 malicious client-rounds -> accuracy collapses (~0.49).
   - NILSA (kappa=4 challenges + server beacon rho_rd) rejects 200/200 -> restores clean accuracy (~0.85).
3. Verifies homomorphic Pedersen aggregate input-mask consistency in every round:
   prod_{c in S} C_c^(a) == PedCommit(sum_{c in S} y_c mod p^2; sum_{c in S} r_c mod L),
   plus a 100-trial post-gate input-substitution attack (A6) caught 100/100.
4. Includes even-100 and codebook-valid poisoning (B1) control arms for full comparison.
"""
import gzip
import hashlib
import json
import math
import pathlib
import random
import statistics
import struct
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent
REPO = ROOT.parent
DATA = REPO / "data"
sys.path.insert(0, str(REPO / "python"))

import e1_datasets as E1
import e2_real as E2
import pedersen as PD

RES = REPO / "results"
RES.mkdir(parents=True, exist_ok=True)

P, Q = E2.P, E2.Q
DIM = 197
NCLIENT = 100
MAL = 10
ROUNDS = 20
DROP_FRAC = 0.10
LR = 0.2
SUBSAMPLE = 0.9
CODEBOOK = list(range(1, 512, 2))
CODESET = set(CODEBOOK)
MAXC = 511
SCALE = 1.5
KAPPA = 4
SHAMIR_P = (1 << 61) - 1
SHAMIR_T = 10
MOD32 = 1 << 32
TABLE_G = {}


def _read_images(path):
    with gzip.open(path, "rb") as f:
        magic = int.from_bytes(f.read(4), "big")
        n = int.from_bytes(f.read(4), "big")
        rows = int.from_bytes(f.read(4), "big")
        cols = int.from_bytes(f.read(4), "big")
        buf = f.read()
        assert magic == 2051 and rows == 28 and cols == 28
        out = []
        stride = rows * cols
        for i in range(n):
            px = buf[i * stride:(i + 1) * stride]
            feats = []
            for y in range(0, rows, 2):
                for x in range(0, cols, 2):
                    feats.append((px[y * cols + x] + px[y * cols + x + 1]
                                  + px[(y + 1) * cols + x]
                                  + px[(y + 1) * cols + x + 1]) / (4.0 * 255.0))
            out.append(feats)
        return out


def _read_labels(path):
    with gzip.open(path, "rb") as f:
        magic = int.from_bytes(f.read(4), "big")
        n = int.from_bytes(f.read(4), "big")
        assert magic == 2049
        buf = f.read()
        return [1 if v > 4 else 0 for v in buf[:n]]


def load_data():
    if not (DATA / "train-images-idx3-ubyte.gz").exists():
        E1.get_mnist()
    xs = _read_images(DATA / "train-images-idx3-ubyte.gz")
    ys = _read_labels(DATA / "train-labels-idx1-ubyte.gz")
    xt = _read_images(DATA / "t10k-images-idx3-ubyte.gz")
    yt = _read_labels(DATA / "t10k-labels-idx1-ubyte.gz")
    return xs, ys, xt, yt


def split_clients(xs, ys, seed=2027):
    idx = list(range(len(xs)))
    random.Random(seed).shuffle(idx)
    per = len(xs) // NCLIENT
    return [([xs[i] for i in idx[c * per:(c + 1) * per]],
             [ys[i] for i in idx[c * per:(c + 1) * per]]) for c in range(NCLIENT)]


def local_train(x, y, w, rng, lr=LR):
    order = list(range(len(x)))
    rng.shuffle(order)
    cut = int(len(order) * SUBSAMPLE)
    w = list(w)
    for i in order[:cut]:
        xi = x[i]
        z = w[-1]
        for k in range(len(xi)):
            z += w[k] * xi[k]
        p = 1.0 / (1.0 + math.exp(-max(-30.0, min(30.0, z))))
        g = p - y[i]
        for k in range(len(xi)):
            w[k] -= lr * g * xi[k]
        w[-1] -= lr * g
    return w


def accuracy(xs, ys, w):
    hit = 0
    for xi, yi in zip(xs, ys):
        z = w[-1]
        for k in range(len(xi)):
            z += w[k] * xi[k]
        hit += 1 if (z >= 0) == (yi == 1) else 0
    return hit / len(xs)


def q_encode(w, scale):
    out = []
    for v in w:
        idx = int(round((v + scale) / (2.0 * scale) * 255.0))
        idx = 0 if idx < 0 else 255 if idx > 255 else idx
        out.append(2 * idx + 1)
    return out


def q_decode(codes, scale):
    return [((c - 1) // 2) / 255.0 * 2.0 * scale - scale for c in codes]


def fp2_inv_fast(u):
    den = (u[0] * u[0] - E2.NU * u[1] * u[1]) % P
    dinv = pow(den, -1, P)
    return ((u[0] * dinv) % P, ((-u[1]) * dinv) % P)


def claim_hash(claimed):
    payload = ",".join(f"{v}:{m}" for v, m in sorted(claimed.items())).encode()
    return hashlib.sha256(payload).digest()


def derive_challenges(trans, beacon, cid, rd, claimed, kappa=KAPPA):
    ch = claim_hash(claimed)
    out = []
    for j in range(kappa):
        h = hashlib.sha256(
            trans + beacon + cid.to_bytes(4, "big") + rd.to_bytes(4, "big") + ch + j.to_bytes(2, "big")
        ).digest()
        out.append((int.from_bytes(h[:4], "big") % P, int.from_bytes(h[4:8], "big") % P))
    return out


def verify_naive_ring(codes, claimed, trans, beacon, cid, rd, kappa=KAPPA):
    if not all(v in CODESET for v in claimed):
        return False, "claim-form"
    if any(not isinstance(m, int) or m < 0 for m in claimed.values()):
        return False, "claim-sign"
    if sum(claimed.values()) != len(codes):
        return False, "claim-size"
    ch = claim_hash(claimed)
    for j in range(kappa):
        h = hashlib.sha256(
            trans + beacon + cid.to_bytes(4, "big") + rd.to_bytes(4, "big") + ch + j.to_bytes(2, "big")
        ).digest()
        z_int = int.from_bytes(h[:8], "big") % Q
        lhs = 0
        for a in codes:
            dd = (z_int - a) % Q
            if dd % P == 0:
                return False, "degenerate"
            lhs = (lhs + pow(dd, -1, Q)) % Q
        rhs = 0
        for v, m in claimed.items():
            dd = (z_int - v) % Q
            if dd % P == 0:
                return False, "degenerate"
            rhs = (rhs + pow(dd, -1, Q) * m) % Q
        if lhs != rhs:
            return False, "logup"
    return True, "ok"


def fast_commit_msm(scalars, r):
    """Bit-exact Ed25519 Pedersen vector commitment (identical to PD.commit_msm),
    skipping guaranteed-zero upper 8-bit windows when scalars < L."""
    PD.init_gens()
    W = 8
    max_s = max((s % PD.L for s in scalars), default=0)
    nw = max(1, (max_s.bit_length() + W - 1) // W)
    buckets = [[PD.PT0] * 256 for _ in range(nw)]
    for s, g in zip(scalars, PD.GENS):
        s %= PD.L
        if not s:
            continue
        for wi in range(nw):
            d = (s >> (wi * W)) & 0xFF
            if d:
                buckets[wi][d] = PD.pt_add(buckets[wi][d], g)
    acc = PD.PT0
    for wi in range(nw - 1, -1, -1):
        for _ in range(W):
            acc = PD.pt_double(acc)
        running = PD.PT0
        wsum = PD.PT0
        b = buckets[wi]
        for d in range(255, 0, -1):
            if b[d] != PD.PT0:
                running = PD.pt_add(running, b[d])
            if running != PD.PT0:
                wsum = PD.pt_add(wsum, running)
        acc = PD.pt_add(acc, wsum)
    acc = PD.pt_add(acc, PD.pt_mul(r % PD.L, PD.H_PT))
    return PD.pt_encode(acc)


def verify_nilsa(codes, scalars, r_c, C_c, claimed, trans, beacon, cid, rd, kappa=KAPPA):
    if fast_commit_msm(scalars, r_c) != C_c:
        return False, "commitment"
    if not all(v in TABLE_G for v in claimed):
        return False, "claim-form"
    if any(not isinstance(m, int) or m < 0 for m in claimed.values()):
        return False, "claim-sign"
    if sum(claimed.values()) != len(codes):
        return False, "claim-size"
    for idx, a in enumerate(codes):
        if E2.gamma_teich(a) != (scalars[2 * idx], scalars[2 * idx + 1]):
            return False, "linkage"
    zs = derive_challenges(trans, beacon, cid, rd, claimed, kappa=kappa)
    for Z in zs:
        lhs = (0, 0)
        for idx in range(len(codes)):
            g = (scalars[2 * idx], scalars[2 * idx + 1])
            dd = E2.fp2_add(Z, E2.fp2_neg(g))
            if dd == (0, 0):
                return False, "degenerate"
            lhs = E2.fp2_add(lhs, fp2_inv_fast(dd))
        rhs = (0, 0)
        for v, m in claimed.items():
            dd = E2.fp2_add(Z, E2.fp2_neg(TABLE_G[v]))
            if dd == (0, 0):
                return False, "degenerate"
            inv = fp2_inv_fast(dd)
            rhs = E2.fp2_add(rhs, ((inv[0] * m) % P, (inv[1] * m) % P))
        if lhs != rhs:
            return False, "logup"
    return True, "ok"


def prf_vec(seed, dim, mod):
    raw = hashlib.shake_128(seed.to_bytes(8, "big")).digest(dim * 8)
    return [v % mod for v in struct.unpack(f">{dim}Q", raw)]


def _poly_eval(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % SHAMIR_P
    return acc


def _lagrange_zero(points):
    sec = 0
    for i, (xi, yi) in enumerate(points):
        num, den = 1, 1
        for l, (xl, _) in enumerate(points):
            if l == i:
                continue
            num = num * xl % SHAMIR_P
            den = den * (xl - xi) % SHAMIR_P
        lam = num * pow(den, SHAMIR_P - 2, SHAMIR_P) % SHAMIR_P
        sec = (sec + yi * lam) % SHAMIR_P
    return sec


def run_arm(name, clients, xt, yt, participants, malicious_mode, gate_mode, data_seed, rounds):
    """
    malicious_mode: None | 'even' | 'thm1_pair' | '511'
    gate_mode: 'none' | 'naive_ring' | 'nilsa'
    """
    rng = random.Random(data_seed)
    w = [0.0] * DIM
    accs = []
    stats = dict(
        rounds=rounds, accepted=[], rejected=[], dropouts=[], survivors=[],
        cancel_ok=True, shamir_ok=True, homomorphic_ok=True,
        reject_stage={}, timing=[],
    )
    t_nil = (7 * P) % Q  # square-zero nilpotent in Z_{p^2}

    for rd in range(rounds):
        t_train0 = time.perf_counter()
        codes = {}
        forced_claims = {}
        for cid in participants:
            x, y = clients[cid]
            wl = local_train(x, y, w, rng)
            codes[cid] = q_encode(wl, SCALE)
        if malicious_mode == "even":
            for cid in participants:
                if cid >= NCLIENT - MAL:
                    codes[cid] = [100] * DIM
                    forced_claims[cid] = {1: DIM}
        elif malicious_mode == "thm1_pair":
            # Stealthy Theorem 1 collision: replace first 196 coords with 98 pairs {511+7p, 511-7p} mod p^2,
            # last coord = 511, and submit the HONEST multiplicity claim {511: 197}.
            for cid in participants:
                if cid >= NCLIENT - MAL:
                    u = 511
                    c_vec = []
                    for _ in range((DIM - 1) // 2):
                        c_vec.append((u + t_nil) % Q)
                        c_vec.append((u - t_nil) % Q)
                    c_vec.append(u)
                    codes[cid] = c_vec
                    forced_claims[cid] = {u: DIM}
        elif malicious_mode == "511":
            for cid in participants:
                if cid >= NCLIENT - MAL:
                    codes[cid] = [MAXC] * DIM
        t_after_train = time.perf_counter()

        # Phase 2: Verification Gate BEFORE masking
        accepted = set(participants)
        input_commits = {}
        input_rands = {}
        if gate_mode in ("naive_ring", "nilsa"):
            bundles = {}
            commits = []
            for cid in participants:
                cv = codes[cid]
                claimed = forced_claims.get(cid)
                if claimed is None:
                    claimed = {}
                    for v in cv:
                        claimed[v] = claimed.get(v, 0) + 1
                if gate_mode == "nilsa":
                    sc = []
                    for a in cv:
                        w_, tau = E2.teich_decompose(a)
                        sc += [w_ % P, tau]
                    rc = rng.randrange(PD.L)
                    Cc = fast_commit_msm(sc, rc)
                    # Input commitment C_c^(a) for homomorphic input-mask consistency
                    ra = rng.randrange(PD.L)
                    Ca = fast_commit_msm(cv, ra)
                    input_commits[cid] = Ca
                    input_rands[cid] = ra
                    bundles[cid] = (sc, rc, Cc, claimed)
                    commits.append(Cc + Ca)
                else:
                    Cc = hashlib.sha256(str((cid, rd, claimed)).encode()).digest()
                    bundles[cid] = (None, None, Cc, claimed)
                    commits.append(Cc)
            trans = hashlib.sha256(b"".join(commits)).digest()
            beacon = hashlib.sha256(b"server-beacon" + trans + rd.to_bytes(4, "big")).digest()
            accepted = set()
            for cid in participants:
                sc, rc, Cc, claimed = bundles[cid]
                if gate_mode == "nilsa":
                    ok, stage = verify_nilsa(codes[cid], sc, rc, Cc, claimed, trans, beacon, cid, rd, kappa=KAPPA)
                else:
                    ok, stage = verify_naive_ring(codes[cid], claimed, trans, beacon, cid, rd, kappa=KAPPA)
                if ok:
                    accepted.add(cid)
                else:
                    stats["reject_stage"][stage] = stats["reject_stage"].get(stage, 0) + 1
        t_after_gate = time.perf_counter()

        # Phase 3: Unified Z_{p^2} Pairwise Masking + Shamir Dropout Recovery + Homomorphic Binding Check
        ids = sorted(accepted)
        seeds = {}
        masks = {u: [0] * DIM for u in ids}
        for i_idx, u in enumerate(ids):
            for v in ids[i_idx + 1:]:
                s_uv = rng.randrange(SHAMIR_P)
                seeds[(u, v)] = s_uv
                vec = prf_vec(s_uv, DIM, Q)
                mu, mv = masks[u], masks[v]
                for j in range(DIM):
                    mu[j] = (mu[j] + vec[j]) % Q
                    mv[j] = (mv[j] - vec[j]) % Q

        n_drop = int(round(len(ids) * DROP_FRAC))
        drop_rng = random.Random(7919 * data_seed + rd)
        drop = set(drop_rng.sample(ids, n_drop)) if n_drop else set()
        surv = [u for u in ids if u not in drop]

        agg = [0] * DIM
        for u in surv:
            cu, mu = codes[u], masks[u]
            for j in range(DIM):
                agg[j] = (agg[j] + cu[j] + mu[j]) % Q

        shamir_ok = True
        if drop:
            coeffs = {key: [s] + [drop_rng.randrange(SHAMIR_P) for _ in range(SHAMIR_T - 1)]
                      for key, s in seeds.items()}
            t_val = min(SHAMIR_T, len(surv))
            for (u, v), s_uv in seeds.items():
                u_drop, v_drop = (u in drop), (v in drop)
                if u_drop == v_drop:
                    continue
                holders = drop_rng.sample(surv, t_val)
                pts = [(hh + 1, _poly_eval(coeffs[(u, v)], hh + 1)) for hh in holders]
                sec = _lagrange_zero(pts)
                shamir_ok = shamir_ok and (sec == s_uv)
                vec = prf_vec(sec, DIM, Q)
                if u_drop:
                    for j in range(DIM):
                        agg[j] = (agg[j] + vec[j]) % Q
                else:
                    for j in range(DIM):
                        agg[j] = (agg[j] - vec[j]) % Q

        # Exact mask cancellation check against plaintext sum mod Q
        plain_sum = [sum(codes[u][j] for u in surv) % Q for j in range(DIM)]
        cancel_ok = (agg == plain_sum)

        # Homomorphic Pedersen aggregate input-mask consistency check (on NILSA-gated arms)
        hom_ok = True
        if gate_mode == "nilsa":
            # prod_{c in S} C_c^(a) == PedCommit(agg; sum_{c in S} r_c mod L)
            acc_pt = PD.PT0
            r_sum = 0
            for u in surv:
                acc_pt = PD.pt_add(acc_pt, PD.pt_decompress(input_commits[u]))
                r_sum = (r_sum + input_rands[u]) % PD.L
            agg_commit_expected = PD.pt_encode(acc_pt)
            agg_commit_from_y = fast_commit_msm(agg, r_sum)
            hom_ok = (agg_commit_expected == agg_commit_from_y)
        stats["homomorphic_ok"] = stats["homomorphic_ok"] and hom_ok

        # Decode mean (standard quantized decoder clamps out-of-range overflow to MAXC)
        mean_codes = [min(MAXC, v // len(surv)) for v in agg]
        w = q_decode(mean_codes, SCALE)
        t_agg = time.perf_counter()
        acc = accuracy(xt, yt, w)
        t_eval = time.perf_counter()

        accs.append(acc)
        stats["accepted"].append(len(ids))
        stats["rejected"].append(len(participants) - len(ids))
        stats["dropouts"].append(len(drop))
        stats["survivors"].append(len(surv))
        stats["cancel_ok"] = stats["cancel_ok"] and cancel_ok
        stats["shamir_ok"] = stats["shamir_ok"] and shamir_ok
        stats["timing"].append(dict(
            train=t_after_train - t_train0,
            gate=t_after_gate - t_after_train,
            agg=t_agg - t_after_gate,
            eval=t_eval - t_agg,
        ))
        if rd in (0, 9, rounds - 1):
            print(f"[{name:22s}] rd={rd:2d} acc={acc:.4f} acc_n={len(ids)} rej={len(participants)-len(ids)} "
                  f"cancel={cancel_ok} hom={hom_ok}")
    stats["accuracy"] = accs
    stats["final_accuracy"] = accs[-1]
    stats["time_median"] = {k: round(statistics.median([t[k] for t in stats["timing"]]), 4)
                            for k in stats["timing"][0]}
    return stats


def run_aux_tests():
    """Run (1) Parity-evading Z_{2^32} collision test (100 trials), and
    (2) Post-gate input-mask substitution attack A6 (100 trials)."""
    rng = random.Random(2026)

    # 1) Z_{2^32} parity-evading collision: u=1, t=2^16 => both 1+2^16 and (1-2^16) mod 2^32 are ODD!
    u32, t32 = 1, 1 << 16
    a_plus = (u32 + t32) % MOD32
    a_minus = (u32 - t32) % MOD32
    both_odd = (a_plus % 2 == 1) and (a_minus % 2 == 1)
    assert both_odd, "Expected both Z_{2^32} forged values to be odd"

    # Naive Z_{2^32} LogUp vs F_{2^32} identity embedding (irreducible x^32 + x^7 + x^3 + x^2 + 1)
    POLY = (1 << 32) | (1 << 7) | (1 << 3) | (1 << 2) | 1

    def gf_mul(a, b):
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & MOD32:
                a ^= POLY
            b >>= 1
        return res

    def gf_inv(a):
        # Fermat a^(2^32 - 2)
        e = MOD32 - 2
        r, b = 1, a
        while e:
            if e & 1:
                r = gf_mul(r, b)
            b = gf_mul(b, b)
            e >>= 1
        return r

    naive32_acc = 0
    gf32_acc = 0
    for _ in range(100):
        # Z_{2^32} challenge must make z - 1 odd (unit in Z_{2^32})
        z32 = (rng.randrange(MOD32) & ~1)  # even z => z - odd is odd (unit)
        lhs32 = (pow((z32 - a_plus) % MOD32, -1, MOD32) + pow((z32 - a_minus) % MOD32, -1, MOD32)) % MOD32
        rhs32 = (2 * pow((z32 - u32) % MOD32, -1, MOD32)) % MOD32
        naive32_acc += int(lhs32 == rhs32)
        # F_{2^32}: note char 2 => 2/(z-u) = 0; check single-element/distinct query (per-element block or distinct claim)
        # Specifically for {a_plus, a_minus} vs {1, 1}: in GF(2^32), a_plus != a_minus => 1/(z^a_plus) ^ 1/(z^a_minus) != 0!
        zg = rng.randrange(1, MOD32)
        while zg in (a_plus, a_minus, u32):
            zg = rng.randrange(1, MOD32)
        lhs_g = gf_inv(zg ^ a_plus) ^ gf_inv(zg ^ a_minus)
        rhs_g = 0  # 2 * gf_inv(zg ^ u32) in char 2
        gf32_acc += int(lhs_g == rhs_g)

    # 2) Post-gate input-mask substitution attack A6 (100 trials)
    # 10 clients commit honestly C_c^(a) = PedCommit(a_c, r_c); 1 malicious client submits a_tilde != a_c in masked sum.
    # Verify fast_commit_msm is bit-exact against PD.commit_msm
    test_sc = [rng.randrange(P) for _ in range(32)]
    test_r = rng.randrange(PD.L)
    assert fast_commit_msm(test_sc, test_r) == PD.commit_msm(test_sc, test_r), "MSM mismatch!"

    a6_detected = 0
    for trial in range(100):
        n_sub = 10
        vecs = [[rng.choice(CODEBOOK) for _ in range(DIM)] for _ in range(n_sub)]
        rands = [rng.randrange(PD.L) for _ in range(n_sub)]
        comms = [fast_commit_msm(v, r) for v, r in zip(vecs, rands)]
        # Malicious client 0 tampers with coordinate 0 after gate approval
        tampered = [list(v) for v in vecs]
        tampered[0][0] = (tampered[0][0] + rng.randrange(1, 500)) % Q
        agg_tampered = [sum(v[j] for v in tampered) % Q for j in range(DIM)]
        acc_pt = PD.PT0
        r_sum = 0
        for C, r in zip(comms, rands):
            acc_pt = PD.pt_add(acc_pt, PD.pt_decompress(C))
            r_sum = (r_sum + r) % PD.L
        ok = (PD.pt_encode(acc_pt) == fast_commit_msm(agg_tampered, r_sum))
        a6_detected += int(not ok)

    return {
        "z2_32_parity_evading": {
            "u": u32, "t": t32, "a_plus": a_plus, "a_minus": a_minus,
            "both_odd": both_odd, "trials": 100,
            "naive_z2_32_accept": naive32_acc,
            "f2_32_embed_accept": gf32_acc,
        },
        "A6_input_mask_substitution": {
            "trials": 100, "detected": a6_detected, "accept": 100 - a6_detected,
        },
    }


def main():
    t0 = time.perf_counter()
    xs, ys, xt, yt = load_data()
    clients = split_clients(xs, ys)
    PD.init_gens()
    global TABLE_G
    TABLE_G = {v: E2.gamma_teich(v) for v in CODEBOOK}

    aux = run_aux_tests()
    print("[AUX] Z_{2^32} parity-evading:", aux["z2_32_parity_evading"])
    print("[AUX] A6 input-mask substitution:", aux["A6_input_mask_substitution"])

    arms = {}
    specs = [
        ("clean90",               list(range(NCLIENT - MAL)), None,        "none"),
        ("clean100",              list(range(NCLIENT)),       None,        "none"),
        ("attack_even_nogate",    list(range(NCLIENT)),       "even",      "none"),
        ("attack_thm1_naive",     list(range(NCLIENT)),       "thm1_pair", "naive_ring"),
        ("attack_thm1_nilsa",     list(range(NCLIENT)),       "thm1_pair", "nilsa"),
        ("poison_codebook_valid", list(range(NCLIENT)),       "511",       "nilsa"),
    ]
    for name, parts, mal_mode, gate_mode in specs:
        arms[name] = run_arm(name, clients, xt, yt, parts, mal_mode, gate_mode, 11, ROUNDS)

    out = {
        "ring": f"Z_{{p^2}} (p={P})",
        "kappa": KAPPA,
        "rounds": ROUNDS,
        "clients": NCLIENT,
        "mal": MAL,
        "drop_frac": DROP_FRAC,
        "dim": DIM,
        "aux_tests": aux,
        "arms": arms,
        "wall_s": round(time.perf_counter() - t0, 2),
    }
    (RES / "fl_tifs_collision.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved {RES / 'fl_tifs_collision.json'} (wall={out['wall_s']}s)")


if __name__ == "__main__":
    main()
