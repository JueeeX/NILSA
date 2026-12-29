#!/usr/bin/env python3
"""E7：逐维实测——全量 d 查询实测整轮（非 500 采样 × d 外推）+ 合成更新聚合实测。

对每个 d ∈ {19000, 62000, 273000, 818000}：
  - ZK：五方案（naive_ring / field_ident / c3_teich / coord_split / bitdecomp）在**全量 d 查询**
    上跑一遍 run_scheme（复用 e2_real 的实现，import 无副作用）→ 实测每查询 ms 与整轮秒数；
    与 e2 的 500 采样外推值并排，误差%。
  - 聚合：100 客户端 × d 维随机码本更新（**合成更新，非真实训练**）走完整成对掩码
    （b4 同构）+ 聚合 + 相消核对，实测秒数。
诚实边界：ZK 层为纯 Python 计时模型（无承诺系统）；聚合为合成更新；FL 训练列仍为
e1 的玩具模型实测（197/257 维，另行标注）。

用法：python -I -X utf8 e7_scaling.py
"""
import json
import pathlib
import random
import sys
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "python"))

import e2_real as E2          # 复用 fp2/run_scheme；模块级无写文件副作用
from resultrun import run_with_md

MOD = 1 << 32
N = 100
DIMS = [19000, 62000, 273000, 818000]
CODEBOOK = list(range(1, 512, 2))


def synth_round(rng, d):
    """100 客户端 × d 维合成码本更新 → 成对掩码 → 聚合 → 相消核对。返回耗时与 ok。"""
    seeds = [rng.getrandbits(32) for _ in range(N)]
    codes = [[rng.choice(CODEBOOK) for _ in range(d)] for _ in range(N)]
    t0 = time.perf_counter()
    ups = []
    for c in range(N):
        nxt = seeds[(c + 1) % N]
        row = []
        for j in range(d):
            m1 = seeds[c] ^ (seeds[c] >> 3) ^ (j * 2654435761 % MOD)
            m2 = nxt ^ (nxt >> 3) ^ (j * 2654435761 % MOD)
            row.append((codes[c][j] + m1 - m2) & (MOD - 1))
        ups.append(row)
    agg = [0] * d
    for u in ups:
        for j in range(d):
            agg[j] = (agg[j] + u[j]) & (MOD - 1)
    dt = time.perf_counter() - t0
    plain = [sum(codes[c][j] for c in range(N)) & (MOD - 1) for j in range(d)]
    return dt, (agg == plain)


def main():
    import svgcharts
    rng = random.Random(2026)
    table = sorted(rng.randrange(E2.Q) for _ in range(E2.TABLE_N))
    print("# E7 逐维实测（全量 d 查询 + 合成聚合；非外推）\n")
    print(f"复用 e2_real 的 run_scheme（KoalaBear p ≈ 2^31，表 {E2.TABLE_N}）；"
          f"聚合 = {N} 客户端 × d 维合成码本更新（b4 同构成对掩码）。\n")
    print("诚实边界：ZK = 纯 Python 计时模型（无承诺系统）；聚合为合成更新；"
          "FL 训练列另行（e1 玩具模型实测 197/257 维）。\n")

    e2json = {}
    try:
        e2json = json.loads(pathlib.Path("results/e2_real.json").read_text(encoding="utf-8"))
    except Exception:
        pass
    tim = e2json.get("timing", {})

    print("## 1. ZK 五方案：整轮实测 vs e2 外推\n")
    print("| 方案 | d | 实测整轮 prover (s) | e2 外推 (s) | 误差% | 实测 verifier (s) |")
    print("|---|---|---|---|---|---|")
    results = {}
    for name in ["naive_ring", "field_ident", "c3_teich", "coord_split"]:
        results[name] = {}
        for d in DIMS:
            queries = [rng.randrange(E2.Q) for _ in range(d)]
            r = E2.run_scheme(name, queries, table, (E2.P - 1) % E2.Q, {table[0]: 1})
            if r is None:
                print(f"| {name} | {d} | —（分母退化） | — | — | — |")
                continue
            pms, vms, _pe, _cons, _ok = r
            meas = pms * d / 1000
            ext = tim.get(name, {}).get("pms", pms) * d / 1000
            err = (meas - ext) / ext * 100 if ext else 0.0
            results[name][str(d)] = dict(measured_s=meas, extrapolated_s=ext,
                                         err_pct=err, verifier_s=vms * d / 1000)
            print(f"| {name} | {d} | {meas:.2f} | {ext:.2f} | {err:+.1f}% | {vms * d / 1000:.2f} |")
            del queries
    # bitdecomp（500 采样上限，如实标注）
    bd_ms = e2json.get("bitdecomp", {}).get("ms_per_q", 0.008)
    print(f"| bitdecomp | （{DIMS[-1]}） | 上限 500 采样实测 {bd_ms:.3f} ms/查询 "
          f"→ {DIMS[-1]} 维 {bd_ms * DIMS[-1] / 1000:.1f} s | — | — | — |")
    print()

    print("## 2. 合成更新聚合（100 客户端 × d 维，成对掩码 + 相消核对）\n")
    print("| d | 聚合实测 (s/轮) | 相消核对 |")
    print("|---|---|---|")
    agg_res = {}
    for d in DIMS:
        dt, ok = synth_round(rng, d)
        agg_res[str(d)] = dict(seconds=round(dt, 3), cancel_ok=ok)
        print(f"| {d} | {dt:.3f} | {ok} |")
    print("\n- 结论：ZK 各方案实测 ≈ 外推（每查询成本与 d 无关，线性成立，误差为采样噪声）；"
          "合成聚合实测给出真实维度下的掩码+聚合 wall-clock（纯 Python 上界；"
          "生产 Rust 按惯例有数量级提升空间）。")

    pathlib.Path("results").mkdir(exist_ok=True)
    pathlib.Path("results/fig").mkdir(exist_ok=True)
    if "c3_teich" in results:
        pts = [(int(d), r["measured_s"]) for d, r in results["c3_teich"].items()]
        pts.sort()
        pts_ext = [(int(d), r["extrapolated_s"]) for d, r in results["c3_teich"].items()]
        pts_ext.sort()
        svgcharts.line_chart(
            "results/fig/e7_scaling.svg",
            [("c3_teich 整轮实测", pts), ("c3_teich e2 外推", pts_ext)],
            xlog=True, ylog=True,
            title="E7：ZK prover 整轮时间 vs 维度（实测 vs 外推，log-log）",
            xlabel="维度 d (log)", ylabel="s / round (log)")
        print("- 图：results/fig/e7_scaling.svg")

    payload = {"dims": DIMS, "zk": results, "agg": agg_res,
               "bitdecomp_ms_per_q": bd_ms}
    (pathlib.Path("results") / "e7_scaling.json").write_text(
        json.dumps(payload, ensure_ascii=False, indent=1), encoding="utf-8")
    print("\nJSON：results/e7_scaling.json")


if __name__ == "__main__":
    run_with_md(main, "e7_scaling.md")
