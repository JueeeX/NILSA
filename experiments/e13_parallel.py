#!/usr/bin/env python3
"""Parallel Ed25519 Pedersen chunk-MSM benchmark (multiprocessing, stdlib only) & 3-run medians.

Measures serial vs. multi-process wall-clock time for committing 818k (omega, tau) pairs
(1598 chunks x 1024 scalars) using Python standard-library multiprocessing, alongside
3-run medians for the reference Python and compiled Rust cores.
"""
import json
import multiprocessing as mp
import os
import pathlib
import random
import statistics
import subprocess
import sys
import time

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "python"))

import e2_real as E2
import pedersen as PD

EXT = ".exe" if os.name == "nt" else ""
EXE = REPO / "bin" / f"ringlookup_tifs_rs{EXT}"
D818 = 818000
CHUNK_PAIRS = 512

_W = None


def _worker_init():
    global _W
    PD.init_gens()
    _W = PD


def _worker_chunk(args):
    sc, r = args
    return _W.commit_msm(sc, r)


def run_serial_msms(chunks_with_r, reps=3):
    ts = []
    for _ in range(reps):
        t0 = time.perf_counter()
        for sc, r in chunks_with_r:
            PD.commit_msm(sc, r)
        ts.append(time.perf_counter() - t0)
    return ts


def run_parallel_msms(chunks_with_r, reps=3, procs=None):
    procs = procs or os.cpu_count() or 4
    ts = []
    with mp.Pool(processes=procs, initializer=_worker_init) as pool:
        pool.map(_worker_chunk, chunks_with_r[:procs])   # 预热：worker 全部起来
        for _ in range(reps):
            t0 = time.perf_counter()
            pool.map(_worker_chunk, chunks_with_r)
            ts.append(time.perf_counter() - t0)
    return ts, procs


def main():
    rng = random.Random(2026)
    print(f"# E13 并行 MSM + N7 三次中位（单机，独占运行）\n")
    PD.init_gens()

    print("## 1. 并行 chunk-MSM（818k 对 = 1598 chunks，e10 同负载；各 3 次取中位）\n")
    table = sorted(rng.randrange(E2.Q) for _ in range(256))
    qs = [rng.randrange(E2.Q) if i % 2 else table[i % 256] for i in range(D818)]
    t0 = time.perf_counter()
    pairs = [E2.teich_decompose(a) for a in qs]
    t_dec = time.perf_counter() - t0
    chunks = []
    for c0 in range(0, D818, CHUNK_PAIRS):
        seg = pairs[c0:c0 + CHUNK_PAIRS]
        sc = [x for w, tau in seg for x in (w % E2.P, tau)]
        chunks.append((sc, rng.randrange(PD.L)))
    print(f"- 数据生成：{D818} 对分解 {t_dec:.1f}s；{len(chunks)} chunks（每 chunk "
          f"{CHUNK_PAIRS * 2} 标量）\n")

    ser = run_serial_msms(chunks, reps=3)
    par, procs = run_parallel_msms(chunks, reps=3)
    ser_med, par_med = statistics.median(ser), statistics.median(par)
    print(f"- 串行 3 次：{['%.1f' % t for t in ser]} s → 中位 {ser_med:.1f}s")
    print(f"- 并行 3 次（{procs} 进程）：{['%.1f' % t for t in par]} s → 中位 {par_med:.1f}s"
          f"（含池内通信；Windows spawn 的 worker 启动 ~{PD.GEN_N} 生成元派生在预热段摊销）")
    print(f"- **并行加速比 = {ser_med / par_med:.2f}×**（核数上限 {os.cpu_count()}；"
          "单机声明：多机实验 = 环境限制）\n")

    print("## 2. N7 三次中位（头条数字清偿）\n")
    med_tab = {}
    # e2：c3/field 每查询 ms（3×500 采样）
    qs500 = [rng.randrange(E2.Q) if i % 2 else table[i % 256] for i in range(500)]
    z = (E2.P - 1) % E2.Q
    for name in ["c3_teich", "field_ident", "naive_ring"]:
        ms = []
        for _ in range(3):
            r = E2.run_scheme(name, qs500, table, z, {table[0]: 1})
            ms.append(r[0])
        med_tab[f"e2/{name}_pms"] = {"runs": ms, "median": statistics.median(ms)}
        print(f"- e2 {name}: 3 次 pms = {['%.4f' % m for m in ms]} → 中位 "
              f"{statistics.median(ms):.4f} ms/查询")
    # Compiled core bench (3-run medians)
    for scheme in ["nilsa_min", "naive_ring", "field_ident"]:
        ms = []
        for _ in range(3):
            out = subprocess.run([str(EXE), "bench", scheme, "818000", "1"],
                                 capture_output=True, text=True, check=True).stdout
            ms.append(float(out.split()[4]))
        med_tab[f"compiled/{scheme}@818k_prover_ms"] = {"runs": ms, "median": statistics.median(ms)}
        print(f"- compiled {scheme}@818k: 3 runs prover = {['%.1f' % m for m in ms]} ms -> median "
              f"{statistics.median(ms):.1f} ms")
    print(f"- serial 818k MSM median: {ser_med:.1f}s\n")

    print("## 3. Scope Declaration\n")
    print("- External verifiable aggregation systems (RoFL, ACORN, LZKSA, WhiteCloak) are positioned "
          "using published table values rather than cross-hardware re-runs.")
    print("- Multi-machine networking is outside the single-workstation scope.\n")

    payload = {"serial_msms": ser, "parallel_msms": par, "procs": procs,
               "speedup": ser_med / par_med, "medians": med_tab}
    (REPO / "results" / "e13_parallel.json").write_text(
        json.dumps(payload, ensure_ascii=False, indent=1), encoding="utf-8")
    print("JSON: results/e13_parallel.json")


if __name__ == "__main__":
    from resultrun import run_with_md
    run_with_md(main, "e13_parallel.md")
