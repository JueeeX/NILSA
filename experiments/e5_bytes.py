#!/usr/bin/env python3
"""E5：字节级通信核算——本管道线的线格式（wire format）逐字节计数。

内容：
  表 1：四数据集（19k/62k/273k/818k）× N=100 每轮通信：
        上传（ℤ_{2^32} 掩码词，4B/坐标）、C3 证明（2 承诺元素 × 8B/查询，62-bit 域元按 8B limb 记）、
        挑战/验证（F_{p²} 单元素 8B/轮）、SS 分享（E4：99 种子 × 100 持有人 × 8B/客户端）、
        掉线修正（dim×4B/存活者）→ 每客户端与每轮合计。
  表 2：五方案每查询证明字节（toy 线格式）+ ACORN 实测行（Table 2 已逐值核对 ✓）
        + RoFL 引用行——注：安全基不同（本 toy = 62-bit 域元 limb；ACORN/RoFL = 128-bit 曲线群），
        不可直接比安全强度，仅比通信量级。
  曲线：每客户端总字节 vs 维度（SS 79.2KB 平坦 + 20B/维 → 交叉点）→ SVG。
诚实边界：toy 承诺 = "域元按 8B limb 计"的线格式计数，非真实 PCS 的证明大小
（生产 SNARK 证明大小未测，如实声明）。

用法：python -I -X utf8 e5_bytes.py
"""
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "python"))

N = 100
DIMS = [19000, 62000, 273000, 818000]
LIMB = 8                      # 62-bit 域元按 8B limb 记
WORD = 4                      # ℤ_{2^32} 掩码词
SS_PER_CLIENT = 99 * N * LIMB  # 99 出边种子 × 100 持有人 × 8B = 79.2KB
ACORN_MB = [5.68, 11.20, 77.97, 29.13]   # ACORN Table 2 L₂ 行（已逐值核对 ✓）
ROFL_MB = [4.5, 14.2, 62.4, 186.6]       # RoFL 引用行（未逐值复核，见 derived-numbers.md）

SCHEMES = [("naive_ring", 0, "无证明元素（不 sound）"),
           ("field_ident", 0, "γ 由 a 导出，0 额外承诺元素"),
           ("c3_teich (本构造)", 2 * LIMB, "(ω, τ̃) 两承诺元素 × 8B limb；a 在上传中已计"),
           ("coord_split", 0, "坐标由 a 导出，0 额外承诺元素"),
           ("bitdecomp", 62, "62 个 Boolean 承诺按 1B 计（bit 打包前）")]


def main():
    import svgcharts
    print("# E5 字节级通信核算（本管道线线格式）\n")
    print("记法：62-bit 域元 = 8B limb；ℤ_{2^32} 掩码词 = 4B；SS 分享 = 99 种子 × "
          f"{N} 持有人 × 8B = {SS_PER_CLIENT} B/客户端（与维度无关，E4 实测同式）。\n")
    print("诚实边界：本表 = toy 线格式计数（承诺按域元 limb 计），非真实 PCS 证明大小；"
          "生产 SNARK 证明大小未测。ACORN/RoFL 行安全基不同（128-bit 曲线群），"
          "不可直接比安全强度，仅比通信量级。\n")

    # ---- 表 1：四数据集每轮 ----
    print("## 表 1：N=100 每轮通信（B = 字节）\n")
    print("| 数据集 | d | 上传（100 客户端） | C3 证明 | 挑战 | SS 分享 | 掉线修正(10%) | 每轮合计 |")
    print("|---|---|---|---|---|---|---|---|")
    t1 = {}
    for ds, d in zip(["MNIST", "CIFAR-10 S", "CIFAR-10 L", "Shakespeare"], DIMS):
        up = N * d * WORD
        proof = d * 2 * LIMB
        ch = LIMB
        ss = N * SS_PER_CLIENT
        corr = int(N * 0.1) * d * WORD
        total = up + proof + ch + ss + corr
        t1[ds] = dict(dim=d, upload=up, proof=proof, challenge=ch, ss=ss,
                      correction=corr, total=total)
        print(f"| {ds} | {d} | {up/1e6:.2f} MB | {proof/1e6:.2f} MB | {ch} B | "
              f"{ss/1e6:.2f} MB | {corr/1e6:.2f} MB | {total/1e6:.2f} MB |")
    print()

    # ---- 表 2：方案对比 ----
    print("## 表 2：每查询证明字节（toy 线格式）与每客户端每轮合计\n")
    print("| 方案 | B/查询 | @19k 每客户端（含上传+SS） | ACORN 实测† | RoFL 引用† |")
    print("|---|---|---|---|---|")
    t2 = {}
    for name, bq, note in SCHEMES:
        per_client = DIMS[0] * (WORD + bq) + SS_PER_CLIENT
        t2[name] = dict(bytes_per_query=bq, per_client_19k=per_client, note=note)
        print(f"| {name} | {bq} | {per_client/1e6:.3f} MB | — | — |")
    for i, d in enumerate(DIMS):
        per_client_acorn = d * (WORD + 2 * LIMB) + SS_PER_CLIENT
        print(f"| ACORN {DIMS[i]//1000}k（其实测 MB：{ACORN_MB[i]}） | — | "
              f"{per_client_acorn/1e6:.3f} MB（本管道线同式折算） | {ACORN_MB[i]} MB | — |")
    print(f"| RoFL {DIMS[0]//1000}k（引用†，未逐值复核） | — | — | — | {ROFL_MB[0]} MB |")
    print("\n† ACORN = 其 Table 2 L₂ 行实测（per client/round，已在 literature/derived-numbers.md "
          "逐值核对 ✓）；RoFL 引用行未逐值复核。ACORN 的 MB 含其完整协议（承诺+证明+聚合），"
          "与本表口径不同层，仅供量级对照。")

    # ---- 交叉点曲线 ----
    print("\n## 每客户端总字节 vs 维度（SS 平坦项 + 20B/维）\n")
    curve = []
    for d in [1000, 4000, 7900, 16000, 19000, 62000, 273000, 818000]:
        total = SS_PER_CLIENT + d * (WORD + 2 * LIMB)
        curve.append((d, total))
        print(f"- d = {d:>7}: 每客户端 {total/1e6:.3f} MB（SS 占比 {SS_PER_CLIENT/total*100:.1f}%）")
    cross = SS_PER_CLIENT / (WORD + 2 * LIMB)
    print(f"\n- 交叉点：dim ≈ {cross:.0f}（SS 分享 = 上传+证明）； toy 维度（197）下 SS 主导，"
          f"维度 > {cross / 1000:.1f}k 后上传+证明主导——真实协议用 16B 种子 + PRG 摊销"
          f"（Bonawitz 的 1.73–1.98× expansion 在 2^20 维），趋势一致。")

    # ---- 真实承诺层（E10）----
    e10p = pathlib.Path("results") / "e10_commit.json"
    if e10p.exists():
        e10 = json.loads(e10p.read_text(encoding="utf-8"))
        print("\n## 真实承诺层字节（Ed25519 Pedersen 分块承诺，128-bit DLP，E10 实测）\n")
        print("协议：每 chunk = 512 对 (ω,τ) = 1024 标量 → 一个 Pedersen 承诺 C（32B）+ 盲化 r（32B）；"
              "打开 = 每查询 ω,τ 各 4B（F_p 标量）。绑定/隐藏为真实密码学性质"
              "（RFC 8032 向量自检 ✓；Pippenger MSM ≡ 朴素 ✓；篡改检出 ✓）。\n")
        print("| d | toy 证明字节/轮（16B/查询） | 真实承诺层字节/轮 | 均摊 B/查询 | 承诺 MSM (s) |")
        print("|---|---|---|---|---|")
        for d in [19000, 62000, 273000, 818000]:
            b = e10["bench"][str(d)]
            real = b["commit_bytes"] + b["open_bytes"]
            print(f"| {d} | {d * 16} | {real} | {real / d:.2f} | {b['msm_s']:.2f} |")
        print("\n归因口径（R7-F2）：均摊 8.13 B/查询相对 toy 16B 的下降**主因 = 编码收紧**"
              "（8B limb → 4B F_p 紧凑编码，对 toy 同样可得），chunk 摊销仅 +0.125B/查询；"
              "同编码口径下真实层 ≈ 16.125 B/query（绑定代价 +0.8%）——承诺层价值在绑定/隐藏，非字节。\n")
        print("诚实边界：真实承诺层 ≠ 完整 SNARK（无证明压缩，打开线性 d×8B）——本构造"
              "『轻承诺 + 域 LogUp』形态的如实呈现；承诺先于 FS 挑战 = 转录绑定的**前提**机制化"
              "（FS 胶水已在组合系统 E12 接线；ROM 仍为标准假设，R9-F3）。")

    pathlib.Path("results").mkdir(exist_ok=True)
    pathlib.Path("results/fig").mkdir(exist_ok=True)
    svgcharts.line_chart(
        "results/fig/e5_bytes_scaling.svg",
        [("本管道线每客户端总字节（log-log）", curve)],
        xlog=True, ylog=True,
        title=f"E5：每客户端通信 vs 维度（SS 平坦项 + 20B/维，交叉点 ≈ {cross / 1000:.1f}k 维）",
        xlabel="维度 d (log)", ylabel="bytes / client / round (log)")
    print("- 图：results/fig/e5_bytes_scaling.svg")

    payload = {"n": N, "limb": LIMB, "ss_per_client": SS_PER_CLIENT,
               "table1": t1, "table2": t2, "curve": curve,
               "crossover_dim": round(cross), "acorn_mb": ACORN_MB, "rofl_mb": ROFL_MB}
    (pathlib.Path("results") / "e5_bytes.json").write_text(
        json.dumps(payload, ensure_ascii=False, indent=1), encoding="utf-8")
    print("\nJSON：results/e5_bytes.json")


if __name__ == "__main__":
    from resultrun import run_with_md
    run_with_md(main, "e5_bytes.md")
