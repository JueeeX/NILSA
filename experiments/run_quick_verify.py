#!/usr/bin/env python3
"""Fast end-to-end verification suite for the NILSA artifact (< 10 seconds, offline).

Verifies:
1. Ed25519 Pedersen RFC 8032 test vectors & Pippenger MSM correctness.
2. Three-way bitwise equality (Python == Rust == C11) on honest queries and Theorem 1
   nilpotent collisions across all five schemes (naive_ring, field_ident, nilsa_min,
   nilsa_canon, coord_split).
3. Native Z_{2^32} parity-evading collision (u=1, t=2^16, both forged values odd).
4. Constructive Theorem 1 & Theorem 2 sanity checks on Z_4, Z_9, Z_25, and Z_{p^2}.
5. Integrity of archived JSON result ledgers backing the paper's tables and figures.
"""
import json
import os
import pathlib
import random
import subprocess
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "python"))

import e2_real as E2
import pedersen as PD
import ringlib as RL

EXT = ".exe" if os.name == "nt" else ""
BIN = REPO / "bin"
RUST_EXE = BIN / f"ringlookup_tifs_rs{EXT}"
C_EXE = BIN / f"ringlookup_tifs_c{EXT}"
RES = REPO / "results"


def check_ed25519():
    PD.self_test()
    print("[PASS] 1/5 Ed25519 RFC 8032 vectors + Pippenger MSM self-test")


def check_three_way(c_only=False):
    if not C_EXE.exists():
        raise FileNotFoundError(f"Missing C11 binary in {BIN}; run `make c` or `make all` first.")
    cmd = [sys.executable, str(REPO / "experiments" / "run_compiled_bench.py"), "--check-only"]
    if c_only:
        cmd.append("--c-only")
    elif not RUST_EXE.exists():
        raise FileNotFoundError(f"Missing Rust binary in {BIN}; run `make all` (or pass --c-only).")
    out = subprocess.run(cmd, capture_output=True, text=True, check=True)
    for line in out.stdout.strip().splitlines():
        print("       " + line)
    label = "Two-way (Python == C11)" if c_only else "Three-way (Python == Rust == C11)"
    print(f"[PASS] 2/5 {label} bitwise equality across all 5 schemes")


def check_z2_32_collision():
    mod32 = 1 << 32
    u = 1
    t = 1 << 16
    assert (t * t) % mod32 == 0 and t != 0
    u_plus, u_minus = (u + t) % mod32, (u - t) % mod32
    assert (u_plus, u_minus) == (65537, 4294901761)
    assert u_plus % 2 == 1 and u_minus % 2 == 1  # both odd units
    rng = random.Random(2026)
    for _ in range(100):
        z = rng.randrange(0, mod32, 2)  # even z => z - odd is a unit in Z_{2^32}
        lhs = (pow((z - u_plus) % mod32, -1, mod32) + pow((z - u_minus) % mod32, -1, mod32)) % mod32
        rhs = (2 * pow((z - u) % mod32, -1, mod32)) % mod32
        assert lhs == rhs
    print("[PASS] 3/5 Native Z_{2^32} parity-evading Theorem 1 collision (100/100 challenges)")


def check_small_rings():
    for n in (4, 9, 25):
        R = RL.z_ring(n)
        full, K = RL.power_data(R)
        units, nils, _, _, reduced, _ = RL.classify(R, full)
        assert not reduced
        neg = [next(x for x in range(R.n) if R.add[r][x] == 0) for r in range(R.n)]
        sq0 = [x for x in nils if x != 0 and R.mul[x][x] == 0]
        assert sq0, f"expected nonzero square-zero nilpotent in Z_{n}"
        u, t = next(iter(units)), sq0[0]
        assert RL.sig(R, full, (R.add[u][t], R.add[u][neg[t]]), K) == RL.sig(R, full, (u, u), K)
    # Teichmuller repair rejects Z_{p^2} collision
    p, q = E2.P, E2.Q
    u = 511
    t = (7 * p) % q
    forged = [(u + t) % q, (u - t) % q]
    z = (p - 1) % q
    naive_ok = E2.run_scheme("naive_ring", forged, [u], z, {u: 2})[-1]
    nilsa_ok = E2.run_scheme("c3_teich", forged, [u], z, {u: 2})[-1]
    assert naive_ok is True and nilsa_ok is False
    print("[PASS] 4/5 Small-ring Theorem 1 collisions (Z_4, Z_9, Z_25) & Z_{p^2} NILSA rejection")


def check_archived_jsons():
    expected = [
        "b0_audit.json",
        "c5_multidigit.json",
        "compiled_tifs_bench.json",
        "e4_dropout.json",
        "e5_bytes.json",
        "e6_soundness_scan.json",
        "e7_scaling.json",
        "e8_scale_attacks.json",
        "e9_ops.json",
        "e10_commit.json",
        "e12_tifs_clean.json",
        "e13_parallel.json",
        "fl_tifs_collision.json",
    ]
    for name in expected:
        data = json.loads((RES / name).read_text(encoding="utf-8"))
        assert data is not None
    b0 = json.loads((RES / "b0_audit.json").read_text(encoding="utf-8"))
    non_red = [r for r in b0 if not r["reduced"]]
    assert len(b0) == 122 and len(non_red) == 49
    assert all(r["c1_ok"] for r in non_red)
    fl = json.loads((RES / "fl_tifs_collision.json").read_text(encoding="utf-8"))
    assert sum(fl["arms"]["attack_thm1_naive"]["rejected"]) == 0
    assert sum(fl["arms"]["attack_thm1_nilsa"]["rejected"]) == 200
    assert fl["aux_tests"]["A6_input_mask_substitution"]["detected"] == 100
    assert fl["aux_tests"]["z2_32_parity_evading"]["naive_z2_32_accept"] == 100
    assert fl["aux_tests"]["z2_32_parity_evading"]["f2_32_embed_accept"] == 0
    print(f"[PASS] 5/5 All {len(expected)} archived JSON ledgers verified (122 rings / 49 non-reduced; FL 200/200)")


def main():
    c_only = "--c-only" in sys.argv
    check_ed25519()
    check_three_way(c_only=c_only)
    check_z2_32_collision()
    check_small_rings()
    check_archived_jsons()
    print("\nALL NILSA ARTIFACT VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
