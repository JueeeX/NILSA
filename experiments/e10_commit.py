#!/usr/bin/env python3
"""E10：真实承诺层——Ed25519 Pedersen 向量承诺接入本构造协议（R6 三门槛之②）。

协议形态（对应 proofs/c3_repair.md「协议形式化与代价核算」分块语义）：
  ① prover 把每查询 a_i 分解为 (ω_i, τ_i)（Teichmüller，e2 同款）；
  ② 按 chunk = 512 对 = 1024 标量分块，每 chunk 一个 Pedersen 承诺
     C_c = Σ_k m_k·G_k + r_c·H（GENS = SHA-512 try-and-increment 派生，无 trapdoor）；
  ③ FS 挑战 Z ← H(转录含全部 C_c)——**转录绑定由承诺机制实现**（b4 矩阵 A5 的
     『FS 转录绑定 = 假设』在本层被机制化：承诺先于挑战，打开值事后不可改）；
  ④ 打开：每查询开 (ω_i, τ_i)（各 4B，F_p 元素）+ 每 chunk 开 r_c；
  ⑤ verifier 重算 chunk 承诺（绑定核对）+ 域 LogUp 恒等式（E2/E9 语义）。

实验：RFC 8032 自检 / Pippenger≡朴素 交叉核对 / 正确性（打开重算）/ 绑定性
（篡改一个标量 → 拒绝）/ 隐藏性（同向量多 r → 承诺分布统计检查，结构论证 = 完美隐藏）/
四维度全量 MSM 计时（Pippenger，全量非外推）/ 真实字节数（替换 e5 的 toy 16B/查询列）。

诚实边界：这是**真实承诺方案**（完美隐藏 + DLP 绑定，128-bit，与 ACORN curve25519 同级），
不是完整 SNARK——无证明压缩，打开值线性（d×8B）；这正是本构造『轻承诺 + 域 LogUp』
形态的如实呈现，无 SNARK 包装的声明维持。

用法：python -I -X utf8 e10_commit.py（818k 维单次约 10-20 分钟，后台跑）
"""
import json
import pathlib
import random
import sys
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "python"))

import pedersen as PD
import e2_real as E2

P = E2.P
Q = E2.Q
TABLE_N = 256
CHUNK_PAIRS = 512
CHUNK_SCALARS = 2 * CHUNK_PAIRS
DIMS = [19000, 62000, 273000, 818000]


def chunk_commit(scalars, rng):
    """一个 chunk 的承诺。返回 (C_bytes, r)。"""
    r = rng.randrange(PD.L)
    c = PD.commit_msm(scalars, r)
    return c, r


def main():
    rng = random.Random(2026)
    print("# E10 真实承诺层：Ed25519 Pedersen 向量承诺（128-bit，纯 Python 零依赖）\n")

    ok, detail = PD.self_test()
    print(f"## 0. 群实现自检\n- RFC 8032 测试 1/2 公钥向量：{'PASS' if ok else 'FAIL'}"
          f"（{detail}）")
    if not ok:
        raise SystemExit(1)
    PD.init_gens()
    # Pippenger ≡ 朴素 交叉核对
    small = [rng.randrange(PD.L) for _ in range(64)]
    c_naive = PD.commit(small, 12345)
    c_msm = PD.commit_msm(small, 12345)
    print(f"- Pippenger MSM ≡ 朴素逐点乘（64 标量，同盲化因子）：{c_naive == c_msm}")
    assert c_naive == c_msm
    print()

    print("## 1. 协议层正确性 / 绑定性 / 隐藏性（d = 4096 toy 向量）\n")
    table = sorted(rng.randrange(Q) for _ in range(TABLE_N))
    qs = [rng.choice(table) if i % 3 else rng.randrange(Q) for i in range(4096)]
    pairs = [E2.teich_decompose(a) for a in qs]
    scalars = [x for w, tau in pairs for x in (w % P, tau)]
    # 协议形态 = 分块承诺（每 chunk 1024 标量）
    chunks = [scalars[i:i + CHUNK_SCALARS] for i in range(0, len(scalars), CHUNK_SCALARS)]
    rcs = [rng.randrange(PD.L) for _ in chunks]
    Cs = [PD.commit_msm(sc, rr) for sc, rr in zip(chunks, rcs)]
    # 正确性：打开（交出全部 scalars, r_c）→ verifier 重算全部 chunk 承诺
    Cs_re = [PD.commit_msm(sc, rr) for sc, rr in zip(chunks, rcs)]
    print(f"- 正确性：打开后重算 {len(chunks)} 个 chunk 承诺全 == C：{Cs_re == Cs}")
    # 绑定性：篡改 chunk 0 的 1 个 ω 标量
    bad = list(chunks[0])
    bad[17] = (bad[17] + 1) % P
    C_bad = PD.commit_msm(bad, rcs[0])
    print(f"- 绑定性：篡改 chunk0 的 τ_8（标量 index 17，R7-N4 标签更正）→ 重算 ≠ C（检出）：{C_bad != Cs[0]}")
    # 隐藏性：同 chunk 前缀 200 个随机 r
    Cs_h = [PD.commit_msm(chunks[0][:64], rng.randrange(PD.L)) for _ in range(200)]
    distinct = len(set(Cs_h))
    fb = [c[0] for c in Cs_h]
    print(f"- 隐藏性（统计佐证）：200 承诺全不同 = {distinct == 200}；"
          f"首字节 distinct = {len(set(fb))}/256 桶（期望 ≈ {256*(1-(1-1/256)**200):.0f}）；"
          "结构论证 = r 均匀 ⟹ C 完美隐藏（Pedersen 性质）")
    print()

    print("## 2. 四维度全量 MSM 计时（Pippenger，全量非外推）\n")
    print("| d | chunk 数 | 分解 (s) | 承诺 MSM (s) | 承诺字节/轮 | 打开字节/轮 | 每查询边际 ms |")
    print("|---|---|---|---|---|---|---|")
    bench = {}
    for d in DIMS:
        qs_d = [rng.randrange(Q) if i % 2 else table[i % TABLE_N] for i in range(d)]
        t0 = time.perf_counter()
        pairs_d = [E2.teich_decompose(a) for a in qs_d]
        t_dec = time.perf_counter() - t0
        t0 = time.perf_counter()
        nch = 0
        for c0 in range(0, d, CHUNK_PAIRS):
            seg = pairs_d[c0:c0 + CHUNK_PAIRS]
            sc = [x for w, tau in seg for x in (w % P, tau)]
            chunk_commit(sc, rng)
            nch += 1
        t_msm = time.perf_counter() - t0
        cbytes = nch * 64          # C (32B) + r (32B)
        obytes = d * 8             # ω (4B) + τ (4B) 打开
        per_q = t_msm / d * 1000
        bench[str(d)] = {"chunks": nch, "decompose_s": t_dec, "msm_s": t_msm,
                         "commit_bytes": cbytes, "open_bytes": obytes,
                         "msm_ms_per_q": per_q}
        print(f"| {d} | {nch} | {t_dec:.2f} | {t_msm:.2f} | {cbytes} | {obytes} | {per_q:.3f} |")
    print()
    print("- 诚实边界：分解用内建 pow（e2 同款）；MSM 纯 Python Pippenger——编译核（E11）"
          "另测；打开 = d×8B 线性（无 SNARK 压缩，如实声明）；"
          "承诺字节/轮 = chunk 数×64B（C+r），与 toy 16B/查询 的对比进 e5 真实层。\n")

    # ---- e5 真实层行 ----
    print("## 3. e5 字节表的『真实承诺层』行（归因口径按 R7-F2 修正）\n")
    print("| d | toy 证明字节/轮（16B/查询） | 真实承诺层字节/轮（承诺+打开） | 均摊 B/查询 | 备注 |")
    print("|---|---|---|---|---|")
    for d in DIMS:
        b = bench[str(d)]
        toy = d * 16
        real = b["commit_bytes"] + b["open_bytes"]
        print(f"| {d} | {toy} | {real} | {real / d:.2f} | 承诺 {b['chunks']}×64B + 打开 {d}×8B |")
    print()
    print("- 归因更正（R7-F2）：相对归档 toy 记法 16B/查询 的下降**主因 = 编码收紧**"
          "（(ω,τ̃) 本就是两个 31-bit F_p 元素，toy 按 8B limb 记、实际 4B 紧凑编码 ×2——"
          "紧凑编码对 toy 同样可得），chunk 摊销仅 +0.125B/查询；"
          "**同编码口径下真实层 ≈ 16.125 B/query > 16 B——+0.8% 即绑定的价格**。"
          "承诺层的价值在绑定/隐藏性质（128-bit DLP）而非字节数；"
          "A5 转录绑定的**前提**机制化（承诺层+篡改检出 ✓）；FS 哈希胶水已在组合系统 E12 接线"
          "（挑战 = SHA-256(承诺转录)）；ROM 仍为标准假设（R9-F3 更新）。\n")

    # ---- SVG ----
    import svgcharts
    xs = [d for d in DIMS]
    ys = [bench[str(d)]["msm_s"] for d in DIMS]
    svgcharts.line_chart(
        "results/fig/e10_msm.svg",
        [("Pedersen chunk 承诺 MSM (s)", list(zip(xs, ys)))],
        xlog=True, ylog=False,
        title="E10：Pippenger MSM 承诺时间 vs 维度（全量实测）",
        xlabel="维度 d (log)", ylabel="承诺 MSM 时间 (s)")
    print("- 图：results/fig/e10_msm.svg")

    payload = {"self_test": detail, "cross_check_msm_naive": c_naive == c_msm,
               "binding_tamper_detected": C_bad != Cs[0],
               "hiding_distinct": distinct, "chunk_pairs": CHUNK_PAIRS,
               "bench": bench}
    (pathlib.Path("results") / "e10_commit.json").write_text(
        json.dumps(payload, ensure_ascii=False, indent=1), encoding="utf-8")
    print("\nJSON：results/e10_commit.json")


if __name__ == "__main__":
    from resultrun import run_with_md
    run_with_md(main, "e10_commit.md")
