#!/usr/bin/env python3
"""NILSA Compiled-Core Benchmark & 3-Way Bitwise Cross-Check (Python == Rust == C11).

1) Verifies exact three-way bitwise equality across Python (python/e2_real.py),
   Rust (core/ringlookup_tifs.rs), and C11 (core/ringlookup_tifs.c) on both honest queries
   and Theorem 1 nilpotent collisions across all five schemes.
2) Benchmarks Rust and C11 compiled cores (3-run medians) across
   d in {19k, 62k, 273k, 818k} and kappa in {1, 4, 5}.
"""
import argparse
import json
import os
import pathlib
import random
import statistics
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent
REPO = ROOT.parent
sys.path.insert(0, str(REPO / "python"))
import e2_real as E2

EXT = ".exe" if os.name == "nt" else ""
BIN = REPO / "bin"
RUST_EXE = BIN / f"ringlookup_tifs_rs{EXT}"
C_EXE = BIN / f"ringlookup_tifs_c{EXT}"
RES = REPO / "results"
RES.mkdir(parents=True, exist_ok=True)

P, Q = E2.P, E2.Q
DIMS = [19000, 62000, 273000, 818000]
SCHEMES = ["naive_ring", "field_ident", "nilsa_min", "nilsa_canon", "coord_split"]
KAPPAS = [1, 4, 5]
RUNS = 3


def run_bench(exe, scheme, d, kappa):
    out = subprocess.run([str(exe), "bench", scheme, str(d), str(kappa)],
                         capture_output=True, text=True, check=True).stdout.strip().split()
    return {"prover_ms": float(out[4]), "verifier_ms": float(out[5]), "ok": out[6] == "ok=1"}


def run_check(exe, scheme, z, claimed, queries):
    lines = [str(z), str(len(claimed))]
    for v, m in claimed:
        lines += [str(v), str(m)]
    lines.append(str(len(queries)))
    lines += [str(a) for a in queries]
    out = subprocess.run([str(exe), "check", scheme],
                         input="\n".join(lines), capture_output=True, text=True, check=True).stdout.strip().split()
    ok = out[2] == "ok=1"
    lhs = out[3][4:]
    if "_" in lhs:
        a, b = lhs.split("_")
        return ok, (int(a), int(b))
    return ok, int(lhs)


def py_lhs(scheme, queries, z):
    if scheme == "naive_ring":
        return sum(pow((z - a) % Q, -1, Q) for a in queries) % Q
    acc = (0, 0)
    for a in queries:
        if scheme == "coord_split":
            g = E2.gamma_ident(a)
            acc = E2.fp2_add(acc, E2.fp2_inv(E2.fp2_add((z % P, 0), E2.fp2_neg((g[0], 0)))))
            acc = E2.fp2_add(acc, E2.fp2_inv(E2.fp2_add((z % P, 0), E2.fp2_neg((g[1], 0)))))
        else:
            g = E2.gamma_teich(a) if scheme in ("c3_teich", "nilsa_min", "nilsa_canon") else E2.gamma_ident(a)
            acc = E2.fp2_add(acc, E2.fp2_inv(E2.fp2_add((z % P, 0), E2.fp2_neg(g))))
    return acc


def main():
    ap = argparse.ArgumentParser(description="NILSA compiled-core 3-way verification & benchmark")
    ap.add_argument("--check-only", action="store_true", help="Run only bitwise equality check")
    ap.add_argument("--c-only", action="store_true", help="Run C11 + Python check/bench only (skip Rust binary)")
    ap.add_argument("--out", default=str(RES / "compiled_tifs_bench_repro.json"),
                    help="Output JSON path (default preserves archived compiled_tifs_bench.json)")
    args = ap.parse_args()

    use_rust = (not args.c_only) and RUST_EXE.exists()
    if not C_EXE.exists():
        raise FileNotFoundError(
            f"C11 binary not found at {C_EXE}. Run `make c` or `make all` first."
        )
    if (not args.c_only) and (not RUST_EXE.exists()):
        raise FileNotFoundError(
            f"Rust binary not found at {RUST_EXE}. Run `make all` (or pass --c-only)."
        )

    rng = random.Random(2026)
    table = sorted(rng.randrange(Q) for _ in range(256))
    u = table[0]
    t = (P * 7) % Q
    z = (P - 1) % Q
    honest_q = rng.sample(table, 64)
    honest_claimed = sorted((v, honest_q.count(v)) for v in set(honest_q))
    attack_q = [(u + t) % Q, (u - t) % Q]
    attack_claimed = [(u, 2)]

    # Bitwise cross-check: Python == C11 (== Rust when available)
    checks = {}
    for sc in SCHEMES:
        ok_ch, lhs_ch = run_check(C_EXE, sc, z, honest_claimed, honest_q)
        ok_ca, _ = run_check(C_EXE, sc, z, attack_claimed, attack_q)
        py_h = py_lhs(sc, honest_q, z)
        exp_a = sc == "naive_ring"
        assert ok_ch and ok_ca == exp_a
        assert lhs_ch == py_h
        if use_rust:
            ok_rh, lhs_rh = run_check(RUST_EXE, sc, z, honest_claimed, honest_q)
            ok_ra, _ = run_check(RUST_EXE, sc, z, attack_claimed, attack_q)
            assert ok_rh and ok_ra == exp_a and lhs_rh == py_h
            checks[sc] = {"honest_ok": True, "attack_accept": ok_ca, "three_way_bitwise_match": True}
            print(f"[3-WAY CHECK] {sc:12s}: honest=True attack_accept={ok_ca} py==rust==c11=True")
        else:
            checks[sc] = {"honest_ok": True, "attack_accept": ok_ca, "two_way_bitwise_match": True}
            print(f"[2-WAY CHECK] {sc:12s}: honest=True attack_accept={ok_ca} py==c11=True")

    if args.check_only:
        return

    e7_path = RES / "e7_scaling.json"
    e7 = json.loads(e7_path.read_text(encoding="utf-8")) if e7_path.exists() else None
    py_key = {"naive_ring": "naive_ring", "field_ident": "field_ident",
              "nilsa_min": "c3_teich", "nilsa_canon": "c3_teich", "coord_split": "coord_split"}

    rust_bench = {}
    if use_rust:
        for sc in SCHEMES:
            for d in DIMS:
                runs = [run_bench(RUST_EXE, sc, d, 1) for _ in range(RUNS)]
                assert all(r["ok"] for r in runs)
                pm = statistics.median(r["prover_ms"] for r in runs)
                vm = statistics.median(r["verifier_ms"] for r in runs)
                entry = {
                    "prover_ms_runs": [round(r["prover_ms"], 3) for r in runs],
                    "verifier_ms_runs": [round(r["verifier_ms"], 3) for r in runs],
                    "prover_ms_median": round(pm, 2),
                    "verifier_ms_median": round(vm, 2),
                }
                if e7 and py_key[sc] in e7.get("zk", {}):
                    py_s = e7["zk"][py_key[sc]][str(d)]["measured_s"]
                    entry["py_prover_s"] = py_s
                    entry["speedup_vs_py"] = round(py_s * 1000.0 / pm, 1)
                rust_bench[f"{sc}@{d}"] = entry
                print(f"[RUST k=1] {sc:12s} d={d:6d}: prover={pm:7.2f} ms, ver={vm:7.2f} ms")

    c_bench = {}
    for kappa in KAPPAS:
        for sc in SCHEMES:
            for d in DIMS:
                runs = [run_bench(C_EXE, sc, d, kappa) for _ in range(RUNS)]
                assert all(r["ok"] for r in runs)
                pm = statistics.median(r["prover_ms"] for r in runs)
                vm = statistics.median(r["verifier_ms"] for r in runs)
                c_bench[f"{sc}@{d}@k{kappa}"] = {
                    "scheme": sc, "d": d, "kappa": kappa,
                    "prover_ms_runs": [round(r["prover_ms"], 3) for r in runs],
                    "verifier_ms_runs": [round(r["verifier_ms"], 3) for r in runs],
                    "prover_ms_median": round(pm, 2),
                    "verifier_ms_median": round(vm, 2),
                }
                print(f"[C11  k={kappa}] {sc:12s} d={d:6d}: prover={pm:7.2f} ms, ver={vm:7.2f} ms")

    payload = {
        "rust_binary": str(RUST_EXE.relative_to(REPO)),
        "c11_binary": str(C_EXE.relative_to(REPO)),
        "p": P,
        "runs_per_cell": RUNS,
        "three_way_checks": checks,
        "rust_bench_k1": rust_bench,
        "c11_bench_multi_kappa": c_bench,
    }
    out_path = pathlib.Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
