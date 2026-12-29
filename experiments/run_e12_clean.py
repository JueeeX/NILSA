#!/usr/bin/env python3
"""TIFS Clean Composed-Round Timing (3 exclusive runs on the finalized codebase only).

Eliminates legacy-revision spread by measuring 3 consecutive exclusive runs (5 rounds each,
100 real MNIST clients, d=197, kappa=1 and kappa=4, with server beacon + homomorphic input
commitment check) exclusively on the final codebase.
"""
import hashlib
import json
import pathlib
import random
import statistics
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent
REPO = ROOT.parent
sys.path.insert(0, str(REPO / "python"))

import e1_datasets as E1
import e2_real as E2
import pedersen as PD

RES = REPO / "results"
RES.mkdir(parents=True, exist_ok=True)

P, Q = E2.P, E2.Q
CODEBOOK = list(range(1, 512, 2))
CODESET = set(CODEBOOK)
TABLE_G = {}


def local_train(xs, ys, lr=0.1):
    dim = len(xs[0]) + 1
    w = [0.0] * dim
    for x, y in zip(xs, ys):
        xx = x + [1.0]
        z = sum(wi * xi for wi, xi in zip(w, xx))
        p_ = 1.0 / (1.0 + pow(2.718281828, -min(max(z, -30.0), 30.0)))
        g = p_ - y
        for k in range(dim):
            w[k] -= lr * g * xx[k]
    return w


def quantize(v):
    return max(0, min(255, int(abs(v) / E1.SCALE * 256))) * 2 + 1


def fp2_inv_fast(u):
    den = (u[0] * u[0] - E2.NU * u[1] * u[1]) % P
    dinv = pow(den, -1, P)
    return ((u[0] * dinv) % P, ((-u[1]) * dinv) % P)


def claim_hash(claimed):
    payload = ",".join(f"{v}:{m}" for v, m in sorted(claimed.items())).encode()
    return hashlib.sha256(payload).digest()


def verify_client(codes, scalars, r_c, C_c, claimed, trans, beacon, cid, rd, kappa):
    if PD.commit_msm(scalars, r_c) != C_c:
        return False
    if not all(v in TABLE_G for v in claimed):
        return False
    if any(not isinstance(m, int) or m < 0 for m in claimed.values()):
        return False
    if sum(claimed.values()) != len(codes):
        return False
    for idx, a in enumerate(codes):
        if E2.gamma_teich(a) != (scalars[2 * idx], scalars[2 * idx + 1]):
            return False
    ch = claim_hash(claimed)
    for j in range(kappa):
        h = hashlib.sha256(
            trans + beacon + cid.to_bytes(4, "big") + rd.to_bytes(4, "big") + ch + j.to_bytes(2, "big")
        ).digest()
        Z = (int.from_bytes(h[:4], "big") % P, int.from_bytes(h[4:8], "big") % P)
        lhs = (0, 0)
        for idx in range(len(codes)):
            g = (scalars[2 * idx], scalars[2 * idx + 1])
            lhs = E2.fp2_add(lhs, fp2_inv_fast(E2.fp2_add(Z, E2.fp2_neg(g))))
        rhs = (0, 0)
        for v, m in claimed.items():
            inv = fp2_inv_fast(E2.fp2_add(Z, E2.fp2_neg(TABLE_G[v])))
            rhs = E2.fp2_add(rhs, ((inv[0] * m) % P, (inv[1] * m) % P))
        if lhs != rhs:
            return False
    return True


def run_once(imgs, binary_y, parts, per, kappa, rounds=5, seed=2026):
    rng = random.Random(seed)
    t_tr, t_dec, t_com, t_ver, t_e2e = [], [], [], [], []
    for rd in range(rounds):
        t0 = time.perf_counter()
        updates = []
        for cid in range(E1.M_CLIENTS):
            sub = rng.sample(parts[cid], int(per * 0.9))
            w = local_train([imgs[i] for i in sub], [binary_y[i] for i in sub])
            updates.append([quantize(v) for v in w])
        dt_tr = time.perf_counter() - t0

        t0 = time.perf_counter()
        pairs = [[E2.teich_decompose(a) for a in updates[c]] for c in range(E1.M_CLIENTS)]
        dt_dec = time.perf_counter() - t0

        t0 = time.perf_counter()
        scals, rcs, Cs = [], [], []
        for c in range(E1.M_CLIENTS):
            sc = [x for w_, tau in pairs[c] for x in (w_ % P, tau)]
            rc = rng.randrange(PD.L)
            scals.append(sc)
            rcs.append(rc)
            Cs.append(PD.commit_msm(sc, rc))
        dt_com = time.perf_counter() - t0

        trans = hashlib.sha256(b"".join(Cs)).digest()
        beacon = hashlib.sha256(b"beacon" + trans + rd.to_bytes(4, "big")).digest()

        t0 = time.perf_counter()
        for c in range(E1.M_CLIENTS):
            codes = updates[c]
            claimed = {}
            for v in codes:
                claimed[v] = claimed.get(v, 0) + 1
            assert verify_client(codes, scals[c], rcs[c], Cs[c], claimed, trans, beacon, c, rd, kappa)
        dt_ver = time.perf_counter() - t0

        t_tr.append(dt_tr)
        t_dec.append(dt_dec)
        t_com.append(dt_com)
        t_ver.append(dt_ver)
        t_e2e.append(dt_tr + dt_dec + dt_com + dt_ver)
    return {
        "train_med": round(statistics.median(t_tr), 3),
        "decomp_med": round(statistics.median(t_dec), 3),
        "commit_med": round(statistics.median(t_com), 3),
        "verify_med": round(statistics.median(t_ver), 3),
        "e2e_med": round(statistics.median(t_e2e), 3),
        "e2e_rounds": [round(x, 3) for x in t_e2e],
    }


def main():
    rng = random.Random(2026)
    imgs, labels = E1.get_mnist()
    n = len(imgs)
    idx = list(range(n))
    rng.shuffle(idx)
    per = n // E1.M_CLIENTS
    parts = [idx[i * per:(i + 1) * per] for i in range(E1.M_CLIENTS)]
    binary_y = [1 if labels[i] > 4 else 0 for i in range(n)]

    PD.init_gens()
    global TABLE_G
    TABLE_G = {v: E2.gamma_teich(v) for v in CODEBOOK}

    out = {}
    for kappa in (1, 4):
        runs = []
        for r in range(3):
            res = run_once(imgs, binary_y, parts, per, kappa=kappa, rounds=5, seed=2026 + r)
            runs.append(res)
            print(f"[E12-CLEAN k={kappa} run {r+1}/3] e2e={res['e2e_med']}s "
                  f"(train={res['train_med']}, dec={res['decomp_med']}, "
                  f"com={res['commit_med']}, ver={res['verify_med']})")
        out[f"kappa_{kappa}"] = {
            "runs": runs,
            "train_median_s": round(statistics.median(x["train_med"] for x in runs), 3),
            "decomp_median_s": round(statistics.median(x["decomp_med"] for x in runs), 3),
            "commit_median_s": round(statistics.median(x["commit_med"] for x in runs), 3),
            "verify_median_s": round(statistics.median(x["verify_med"] for x in runs), 3),
            "e2e_median_s": round(statistics.median(x["e2e_med"] for x in runs), 3),
            "e2e_range_s": [min(x["e2e_med"] for x in runs), max(x["e2e_med"] for x in runs)],
        }
    (RES / "e12_tifs_clean.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved {RES / 'e12_tifs_clean.json'}")


if __name__ == "__main__":
    main()
