#!/usr/bin/env python3
"""E9：实现无关代价层——五方案每查询操作计数（同层对比的地基，R6 三门槛之①）。

动机：e2/e7 的墙钟是纯 Python 实测，e3 的引用行是 Rust/端到端口径——不可直比。
唯一实现无关的同层轴 = **操作计数**（域乘/平方/求逆、约束数、承诺元素数）。
本脚本对五方案逐查询精确计数（复制 e2_real.py 的算法语义，逐 op 仪表化）：

  naive_ring   ℤ_{p²} 直接 LogUp（不 sound，C1 对照）
  field_ident  γ(a)=(a mod p, a//p) 恒等嵌入，F_{p²} LogUp
  c3_teich     Teichmüller 分解 + 3 约束 + F_{p²} LogUp
  coord_split  (ω,τ) 两次子 lookup（表需笛卡尔积）
  bitdecomp    62-bit 分解 + Boolean 零检查（仅 range）

计数口径（与 e2 的实现一致，如实声明）：
  - F_p 乘/平方：逐次计；fp2_mul = 5 次 F_p 乘、fp2_sqr = 3 次（schoolbook + ν 折叠，
    换算在报告层做，计数器只记原语层）；
  - F_{p²} 求逆：e2 用 Fermat（fp2_pow(P²−2)）——其内部的 fp2 乘/平方**已被逐次计入**
    fp2_mul/fp2_sqr 计数器，"求逆"列只记调用次数（算法层）；
  - ℤ_{p²} 求逆：e2 用内建 pow(dd,-1,Q)（扩展欧几里得），计 1 次原语 + 脚注声明；
  - ℤ_{p²} Frobenius pow（a^P mod Q）：平方-乘逐次计 zn_mul/zn_sqr（e2 用内建 pow，算法语义相同）；
  - 域加法/移位不计（标准惯例：只计乘法性运算）；
  - 约束数 = 电路条目数（c3 = 3；bitdecomp = 62 Boolean + 1 线性 = 63）；
  - 承诺元素数 = 协议层计数（c3 = 2/query 的 toy 记法；真实承诺层见 E10）。

用法：python -I -X utf8 e9_ops.py
"""
import json
import pathlib
import random
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "python"))

P = (1 << 31) - (1 << 24) + 1          # KoalaBear（与 e2 同参数）
Q = P * P
TABLE_N = 256
SAMPLE = 500

C = {"fp_mul": 0, "fp_sqr": 0, "fp2_mul": 0, "fp2_sqr": 0, "fp2_inv": 0,
     "fp_pow": 0, "zn_mul": 0, "zn_sqr": 0, "zn_inv": 0, "zn_pow": 0}


def reset():
    for k in C:
        C[k] = 0


def snap():
    return dict(C)


def _acc(acc, s):
    for k, v in s.items():
        acc[k] = acc.get(k, 0) + v
    return acc


# ---------- 计数版算术（语义 = e2_real.py） ----------

def fp_mul(a, b):
    C["fp_mul"] += 1
    return a * b % P


def fp_sqr(a):
    C["fp_sqr"] += 1
    return a * a % P


def fp2_mul(u, v):
    C["fp2_mul"] += 1
    return ((u[0] * v[0] + NU * u[1] * v[1]) % P, (u[0] * v[1] + u[1] * v[0]) % P)


def fp2_sqr(u):
    C["fp2_sqr"] += 1
    return ((u[0] * u[0] + NU * u[1] * u[1]) % P, (2 * u[0] * u[1]) % P)


def fp2_add(u, v):
    return ((u[0] + v[0]) % P, (u[1] + v[1]) % P)


def fp2_neg(u):
    return ((P - u[0]) % P, (P - u[1]) % P)


def fp_pow(a, e):
    C["fp_pow"] += 1
    r = 1
    b = a
    while e:
        if e & 1:
            r = fp_mul(r, b)
        b = fp_sqr(b)
        e >>= 1
    return r


def fp2_pow(u, e):
    r = (1, 0)
    b = u
    while e:
        if e & 1:
            r = fp2_mul(r, b)
        b = fp2_sqr(b)
        e >>= 1
    return r


def fp2_inv(u):
    C["fp2_inv"] += 1
    return fp2_pow(u, P * P - 2)   # Fermat，与 e2 同（内部乘/平方已逐次计数）


def zn_mul(a, b):
    C["zn_mul"] += 1
    return a * b % Q


def zn_sqr(a):
    C["zn_sqr"] += 1
    return a * a % Q


def zn_inv(a):
    C["zn_inv"] += 1               # 原语计数（e2 = 内建扩展欧几里得）
    return pow(a, -1, Q)


def zn_pow(a, e):
    C["zn_pow"] += 1
    r = 1
    b = a
    while e:
        if e & 1:
            r = zn_mul(r, b)
        b = zn_sqr(b)
        e >>= 1
    return r


def find_nu():
    e = (P - 1) // 2
    x = 2
    while pow(x, e, P) != P - 1:
        x += 1
    return x


NU = find_nu()
Z_FIXED = (P - 1) % Q               # 挑战（与 e2 同）


def teich_decompose(a):
    """a = ω + p·τ；ω = a^p mod p²（Frobenius 不动点）。计数版。"""
    w = zn_pow(a, P)
    tau = ((a - w) // P) % P
    return w, tau


def gamma_teich(a):
    w, tau = teich_decompose(a)
    return (w % P, tau)


def gamma_ident(a):
    return (a % P, a // P)


# ---------- 五方案逐查询操作序列（语义 = e2.run_scheme） ----------

def ops_prover(name, queries):
    acc = {}
    for a in queries:
        reset()
        if name == "naive_ring":
            zn_inv((Z_FIXED - a) % Q)
        elif name in ("field_ident", "coord_split"):
            g = gamma_ident(a)                     # 恒等编码：0 乘
            if name == "field_ident":
                dd = fp2_add((Z_FIXED % P, 0), fp2_neg(g))
                fp2_inv(dd)
            else:
                # R7-F4 语义修正：坐标拆分 = ω-子 lookup + τ-子 lookup（2 次求逆/查询）
                dd_w = fp2_add((Z_FIXED % P, 0), fp2_neg((g[0], 0)))
                fp2_inv(dd_w)
                dd_t = fp2_add((Z_FIXED % P, 0), fp2_neg((g[1], 0)))
                fp2_inv(dd_t)
        elif name == "c3_teich":
            g = gamma_teich(a)
            dd = fp2_add((Z_FIXED, 0), fp2_neg(g))
            fp2_inv(dd)
        elif name == "bitdecomp":
            for i in range(62):
                b = (a >> i) & 1
                fp_mul(b, b)                       # Boolean 零检查 b·b−b 的乘法部分
        acc = _acc(acc, snap())
    return {k: v / len(queries) for k, v in acc.items()}


def ops_verifier(name, queries, table):
    """返回 (每查询边际计数, 每轮表侧计数 O(|T|))。"""
    acc = {}
    for a in queries:
        reset()
        if name == "naive_ring":
            zn_inv((Z_FIXED - a) % Q)
        elif name == "coord_split":
            g = gamma_ident(a)
            fp2_inv(fp2_add((Z_FIXED % P, 0), fp2_neg((g[0], 0))))
            fp2_inv(fp2_add((Z_FIXED % P, 0), fp2_neg((g[1], 0))))
        else:
            g = gamma_teich(a) if name == "c3_teich" else gamma_ident(a)
            dd = fp2_add((Z_FIXED, 0), fp2_neg(g))
            fp2_inv(dd)
            if name == "c3_teich":
                # 3 约束的验证器侧展开：
                zn_pow(g[0], P)                    # ok1: ω^P = ω 于 ℤ_{p²}（ω < P，Zn 语义）
                fp_pow(g[1], P)                    # ok2: τ̃^P = τ̃ 于 F_p
                _ = (g[0] + P * g[1] - a) % Q      # ok3: 重构（0 乘）
        acc = _acc(acc, snap())
    per_q = {k: v / len(queries) for k, v in acc.items()}
    # 表侧：RHS 对声称重数表的遍历（每元素 m=1，O(|T|)/轮，与 d 无关；naive 用 ℤ_{p²} 原语）
    reset()
    for v in table:
        if name == "naive_ring":
            zn_inv((Z_FIXED - v) % Q)
        elif name == "coord_split":
            g = gamma_ident(v)
            fp2_inv(fp2_add((Z_FIXED % P, 0), fp2_neg((g[0], 0))))
            fp2_inv(fp2_add((Z_FIXED % P, 0), fp2_neg((g[1], 0))))
        else:
            g = gamma_teich(v) if name == "c3_teich" else gamma_ident(v)
            dd = fp2_add((Z_FIXED, 0), fp2_neg(g))
            fp2_inv(dd)
    return per_q, snap()


def main():
    rng = random.Random(2026)
    table = sorted(rng.randrange(Q) for _ in range(TABLE_N))
    qs = [rng.randrange(Q) if i % 2 else table[i % TABLE_N] for i in range(SAMPLE)]

    print(f"# E9 操作计数（实现无关代价层）：p = 2^31−2^24+1，|R| = p²，表 {TABLE_N}，采样 {SAMPLE} 查询\n")
    print("口径：F_p 乘/平方逐次计（加法/移位不计）；fp2_mul = 5×F_p 乘、fp2_sqr = 3×F_p 乘"
          "（换算在当量图做，计数器只记原语）；F_{p²} 求逆 = e2 同款 Fermat，其内部 fp2 乘/平方"
          "已逐次计入，本表『求逆』列只记调用次数；ℤ_{p²} 求逆 = 扩展欧几里得原语计 1"
          "（e2 用内建 pow(-1)）；ℤ_{p²} Frobenius pow 按平方-乘逐次计。"
          "约束 = 电路条目数；承诺元素 = 协议层 toy 记法（真实承诺层 = E10）。"
          "**语言因子不造数**：本表不与任何 Rust 墙钟换算。\n")

    rows = {}
    cons_map = {"naive_ring": 0, "field_ident": 0, "c3_teich": 3, "coord_split": 0,
                "bitdecomp": 63}
    pe_map = {"naive_ring": 0, "field_ident": 0, "c3_teich": 2, "coord_split": 0,
              "bitdecomp": 62}
    print("## Table III：每查询操作计数（prover 侧，实现无关）\n")
    print("| 方案 | F_p 乘 | F_p 平方 | F_{p²} 乘 | F_{p²} 平方 | F_{p²} 求逆 | ℤ_{p²} 乘 | ℤ_{p²} 平方 | ℤ_{p²} 求逆 | 约束/查询 | 承诺元素/查询 |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    for name in ["naive_ring", "field_ident", "c3_teich", "coord_split", "bitdecomp"]:
        pc = ops_prover(name, qs)
        rows[name] = {"prover_per_q": pc, "cons": cons_map[name], "pe": pe_map[name]}
        print(f"| {name} | {pc['fp_mul']:.0f} | {pc['fp_sqr']:.0f} | "
              f"{pc['fp2_mul']:.0f} | {pc['fp2_sqr']:.0f} | {pc['fp2_inv']:.0f} | "
              f"{pc['zn_mul']:.0f} | {pc['zn_sqr']:.0f} | {pc['zn_inv']:.0f} | "
              f"{cons_map[name]} | {pe_map[name]} |")
    print()

    print("## verifier 侧（每查询边际 与 每轮 O(|T|) 表侧 分开计）\n")
    print("| 方案 | 查询侧 F_{p²} 求逆/查询 | 查询侧 ℤ_{p²} pow/查询 | 查询侧 F_p pow/查询 | 表侧 F_{p²} 求逆/轮 | 表侧 ℤ_{p²} 求逆/轮 |")
    print("|---|---|---|---|---|---|")
    vrows = {}
    for name in ["naive_ring", "field_ident", "c3_teich", "coord_split"]:
        pq, tbl = ops_verifier(name, qs, table)
        vrows[name] = {"inv_per_q": pq["fp2_inv"], "zn_pow_per_q": pq["zn_pow"],
                       "fp_pow_per_q": pq["fp_pow"], "inv_table_round": tbl["fp2_inv"],
                       "zn_inv_table_round": tbl["zn_inv"],
                       "zn_mul_per_q": pq["zn_mul"], "zn_sqr_per_q": pq["zn_sqr"]}
        print(f"| {name} | {pq['fp2_inv']:.0f} | {pq['zn_pow']:.0f} | {pq['fp_pow']:.0f} | {tbl['fp2_inv']} | {tbl['zn_inv']} |")
    print()
    nbit_p = P.bit_length()
    print(f"- 关键读法：①c3 的 verifier 逐查询边际在 3 约束的**验证器侧展开**——ok1 的 "
          f"ℤ_{{p²}} Frobenius 是 {nbit_p} 位平方-乘（ok1 单次 ≈{rows['c3_teich']['prover_per_q']['zn_sqr']:.0f} zn 平方；"
          f"验证器每查询共 2 次 pow：ok1+ok2，见 verifier 表），"
          "但电路内它只是 3 条约束（承诺系统开门检查承担展开）；②RHS 表侧遍历 = O(|T|)/轮"
          f"（{TABLE_N} 次求逆，与 d 无关，naive 为 ℤ_{{p²}} 原语）——818k 维时逐查询成本被 d 摊薄；③F_{{p²}} 求逆"
          "（Fermat）主导 prover 每查询成本——c3 与 field_ident 同为 1 次求逆/查询，"
          "差值 = Teichmüller 分解的一次 Frobenius pow。\n")

    # ---- 同层引用锚点（仅已核对 ✓ 的）----
    print("## 同层引用锚点（pdftotext 逐值核对 ✓，2026-11-26，见 literature/derived-numbers.md §2a/§1）\n")
    print("| 来源 | 数字 | 口径 |")
    print("|---|---|---|")
    print("| RoFL §4.2（Rust，Bulletproofs/Pedersen，曲线群） | 客户端证明创建 @262k：L₂ 157 s / L∞ 154 s（强客户端）；514/477 s（弱客户端，3×） | 每客户端、一次证明创建 |")
    print("| RoFL §4.2 | 服务器验证 + 承诺聚合 @262k：19–20 s/客户端 | 每客户端、每轮 |")
    print("| RoFL §4.2 | 服务器 dlog 求解：390 ms @262k、464 ms @524k | 逐参数、一次 |")
    print("| ACORN Table 2（curve25519，n=500，i7-1185G7） | L₂ Round：6.65/18.81/100.33/519.92 s（19k/62k/273k/818k）；Total 5.68/11.20/77.97/29.13 MB | 端到端每轮**含训练**（训练 1.17/0.83/20.75/284.16 s/轮） |")
    print()
    print("口径对齐说明：Table III 与上表锚点的可比轴 = **每查询域运算数/约束数/证明字节数**"
          "（实现无关）；墙钟列按语言分列（纯 Python 实测 = E7，编译核 = E11），互相不换算。"
          "LZKSA 0.01 s 与 ACORN 17.9/10.4 s 两行维持『未逐值复核』标注，不入本表。\n")

    # ---- SVG：每查询 F_p 乘法当量（全部程序化计数，非语言基准）----
    import svgcharts
    pathlib.Path("results/fig").mkdir(exist_ok=True)
    labels = ["naive_ring", "field_ident", "c3_teich", "coord_split", "bitdecomp"]
    equiv = []
    for name in labels:
        pc = rows[name]["prover_per_q"]
        # R7-F3 口径统一 (4,3)：只计变量乘（fp2_mul = a0b0,a1b1,a0b1,a1b0 = 4；
        # fp2_sqr = a0²,a1²,a0a1 = 3；ν-常数折叠不计——同约定下两式一致）
        equiv.append(pc["fp_mul"] + pc["fp_sqr"] + 4 * pc["fp2_mul"] + 3 * pc["fp2_sqr"])
    svgcharts.bar_chart(
        "results/fig/e9_ops_per_query.svg", labels, equiv,
        title="E9：每查询 F_p 变量乘当量（(4,3) 口径；ℤ_{p²} 操作不在图内）",
        ylabel="F_p 变量乘当量/查询")
    print("- 图：results/fig/e9_ops_per_query.svg（口径：只计变量乘，ν-常数折叠不计；"
          "**ℤ_{p²} 操作不在本当量内**——c3 另 +8 乘 +31 平方/查询（Teichmüller Frobenius）、"
          "naive 另 1 次 ℤ_{p²} 求逆/查询（其 ℤ_{p²} 侧无法折入 F_p 当量）——"
          "coord_split 柱 = 2×field_ident（两子 lookup 口径，R7-F4）；"
          "完整代价看 Table III 各列）")

    pathlib.Path("results").mkdir(exist_ok=True)
    payload = {"p": P, "table_n": TABLE_N, "sample": SAMPLE,
               "schemes": rows, "verifier": vrows,
               "anchors": {"rofl": ["157/154s proof creation @262k strong client",
                                    "19-20s per client server verify @262k",
                                    "390ms@262k 464ms@524k server dlog"],
                           "acorn": ["6.65/18.81/100.33/519.92 s L2 Round (n=500, incl training)",
                                     "5.68/11.20/77.97/29.13 MB Total"],
                           "verified": "pdftotext 2026-11-26"}}
    (pathlib.Path("results") / "e9_ops.json").write_text(
        json.dumps(payload, ensure_ascii=False, indent=1), encoding="utf-8")
    print("\nJSON：results/e9_ops.json")


if __name__ == "__main__":
    from resultrun import run_with_md
    run_with_md(main, "e9_ops.md")
