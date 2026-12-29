#!/usr/bin/env python3
"""E2：真实域参数 lookup——本构造 + 四基线 + 维度扫描（对齐 RoFL/ACORN/LZKSA 套件）。

环 R = ℤ_{p²}（p = KoalaBear 素数 2^31−2^24+1，m² = 0 模型环，|R| = p² ≈ 2^62）；
域 F = F_{p²} = F_p[ι]/(ι² − ν)，ν 为最小二次非剩余。

五方案（每查询：prover 工作 / verifier 检查 / 证明元素 / 约束数）：
  naive_ring   ℤ_{p²} 中直接 1/(Z−a)          —— C1 碰撞攻击演示（不 sound）
  field_ident  恒等嵌入 γ(a)=(a mod p, a//p)   —— sound，零额外约束（最便宜的正确基线）
  c3_teich     Teichmüller 分解 γ=(ω̄, τ)+3 约束 —— sound，支持数字级属性声明
  coord_split  ω̄、τ 两次子 lookup              —— sound 当且仅当表为笛卡尔积（如实标注）
  bitdecomp    62-bit 分解 + Boolean 零检查     —— range-check 前置（不含成员性）

维度 d ∈ {19000, 62000, 273000, 818000}（RoFL/ACORN/LZKSA 套件）；计时采样 500 查询外推。

用法：python -I -X utf8 e2_real.py
"""
import json
import random
import time

P = (1 << 31) - (1 << 24) + 1          # KoalaBear
Q = P * P                              # |ℤ_{p²}|
SAMPLE = 500                           # 计时采样查询数
TABLE_N = 256
DIMS = [19000, 62000, 273000, 818000]

# ---------- F_{p²} = F_p[ι]/(ι² − ν) ----------

def find_nu():
    e = (P - 1) // 2
    x = 2
    while pow(x, e, P) != P - 1:
        x += 1
    return x

NU = find_nu()

def fp2_add(u, v):
    return ((u[0] + v[0]) % P, (u[1] + v[1]) % P)

def fp2_neg(u):
    return ((P - u[0]) % P, (P - u[1]) % P)

def fp2_mul(u, v):
    return ((u[0] * v[0] + NU * u[1] * v[1]) % P,
            (u[0] * v[1] + u[1] * v[0]) % P)

def fp2_pow(u, e):
    r = (1, 0)
    b = u
    while e:
        if e & 1:
            r = fp2_mul(r, b)
        b = fp2_mul(b, b)
        e >>= 1
    return r

def fp2_inv(u):
    return fp2_pow(u, P * P - 2)

ONE = (1, 0)

# ---------- 分解与编码 ----------

def teich_decompose(a):
    """a = ω + p·τ；ω = a^p mod p²。"""
    w = pow(a, P, Q)
    tau = ((a - w) // P) % P
    return w, tau

def gamma_teich(a):
    w, tau = teich_decompose(a)
    return (w % P, tau)

def gamma_ident(a):
    return (a % P, a // P)

# ---------- 计时与统计 ----------

def timed(fn, queries, table, z):
    t0 = time.perf_counter()
    fn(queries, table, z)
    return (time.perf_counter() - t0) / len(queries)


def run_scheme(name, queries, table, z, claimed):
    """返回 (prover_ms_per_q, verifier_ms_per_q, proof_elements_per_q, ok, constraints_per_q)。"""
    # prover：计算承诺元素 + 分式和（LHS）
    t0 = time.perf_counter()
    if name == "naive_ring":
        enc = None
        lhs = 0
        for a in queries:
            dd = (z - a) % Q
            if dd % P == 0:
                return None
            lhs += pow(dd, -1, Q)
        lhs %= Q
        proof_elems = 0
        cons = 0
    elif name == "field_ident":
        enc = [gamma_ident(a) for a in queries]
        lhs = (0, 0)
        for g in enc:
            dd = fp2_add((z, 0), fp2_neg(g))
            lhs = fp2_add(lhs, fp2_inv(dd))
        proof_elems = 0   # γ 由承诺的 a 决定，无额外承诺元素
        cons = 0
    elif name == "c3_teich":
        enc, decs = [], []
        for a in queries:
            w, tau = teich_decompose(a)
            enc.append((w % P, tau))
            decs.append((w, tau))
        lhs = (0, 0)
        for g in enc:
            dd = fp2_add((z, 0), fp2_neg(g))
            lhs = fp2_add(lhs, fp2_inv(dd))
        proof_elems = 2
        cons = 3
    elif name == "coord_split":
        # R7-F4 语义修正：坐标拆分 = ω-子 lookup + τ-子 lookup（两次子 lookup，各一逆）
        enc2 = [gamma_ident(a) for a in queries]
        lhs = (0, 0)
        for g in enc2:
            dd_w = fp2_add((z, 0), fp2_neg((g[0], 0)))   # ω-子 lookup
            lhs = fp2_add(lhs, fp2_inv(dd_w))
            dd_t = fp2_add((z, 0), fp2_neg((g[1], 0)))   # τ-子 lookup
            lhs = fp2_add(lhs, fp2_inv(dd_t))
        proof_elems = 0
        cons = 0
    else:
        raise ValueError(name)
    prover_ms = (time.perf_counter() - t0) / len(queries) * 1000

    # verifier：约束检查 + RHS 恒等式核对（1 个挑战）
    t1 = time.perf_counter()
    rhs = 0 if name == "naive_ring" else (0, 0)
    if name == "coord_split":
        # 两次子 lookup 的 RHS（声称 = 查询多重集，诚实）
        for v, m in claimed.items():
            g = gamma_ident(v)
            dd_w = fp2_add((z, 0), fp2_neg((g[0], 0)))
            dd_t = fp2_add((z, 0), fp2_neg((g[1], 0)))
            iw, it = fp2_inv(dd_w), fp2_inv(dd_t)
            for _ in range(m):
                rhs = fp2_add(rhs, iw)
                rhs = fp2_add(rhs, it)
    elif name in ("naive_ring", "field_ident", "c3_teich"):
        for v, m in claimed.items():
            if name == "naive_ring":
                dd = (z - v) % Q
                if dd % P == 0:
                    return None
                inv = pow(dd, -1, Q)
                for _ in range(m):
                    rhs = (rhs + inv) % Q
            else:
                g = gamma_teich(v) if name == "c3_teich" else gamma_ident(v)
                dd = fp2_add((z, 0), fp2_neg(g))
                inv = fp2_inv(dd)
                for _ in range(m):
                    rhs = fp2_add(rhs, inv)
        if name == "c3_teich":
            for (w, tau), a in zip(decs, queries):
                ok1 = pow(w, P, Q) == w
                ok2 = pow(tau, P, P) == tau
                ok3 = (w + P * tau - a) % Q == 0
                if not (ok1 and ok2 and ok3):
                    return None
    verifier_ms = (time.perf_counter() - t1) / len(queries) * 1000
    ok = (lhs == rhs)
    return prover_ms, verifier_ms, proof_elems, cons, ok


def bitdecomp_cost(queries):
    t0 = time.perf_counter()
    n_bits = Q.bit_length()   # 62
    for a in queries[:500]:
        for i in range(n_bits):
            b = (a >> i) & 1
            _ = b * b - b      # Boolean 零检查
        _ = sum(b << i for i, b in
                enumerate(((a >> i) & 1 for i in range(n_bits))))
    ms = (time.perf_counter() - t0) / min(len(queries), 500) * 1000
    return ms, n_bits + 1      # ms/查询, 约束数/查询（62 Boolean + 1 线性重构）


def main():
    rng = random.Random(2026)
    table = sorted(rng.randrange(Q) for _ in range(TABLE_N))
    u = table[0]
    t = P * 7 % Q                    # t = p·7：t² ≡ 0 mod p²，t ≠ 0
    attack = [(u + t) % Q, (u - t) % Q]
    honest2 = [u, u]

    print(f"# E2 真实域参数 lookup（p = 2^31−2^24+1，|R| = p² ≈ 2^62，ν = {NU}）\n")
    print(f"表大小 {TABLE_N}，计时采样 {SAMPLE} 查询，挑战 Z 固定（分母非 p-倍数）。\n")

    # ---- 攻击演示（C1）----
    print("## 1. C1 碰撞攻击演示（查询 {u+t, u−t}，声称 m(u) = 2，u ∈ 表）\n")
    print("| 方案 | 恒等式成立（=接受） | sound? |")
    print("|---|---|---|")
    attack_rows = {}
    attack_claimed = {u: 2}
    for name in ["naive_ring", "field_ident", "c3_teich", "coord_split"]:
        r = run_scheme(name, attack, table, (P - 1) % Q, attack_claimed)
        if r is None:
            print(f"| {name} | —（分母退化） | — |")
            continue
        pms, vms, pe, cons, ok = r
        verdict = "接受（不 sound）" if (name == "naive_ring" and ok) else \
                  ("接受" if ok else "拒绝")
        sound = {"naive_ring": "否", "field_ident": "是", "c3_teich": "是",
                 "coord_split": "部分（表需为笛卡尔积）"}[name]
        attack_rows[name] = dict(accept=ok, sound=sound, pms=pms, vms=vms,
                                 pe=pe, cons=cons)
        print(f"| {name} | {'接受' if ok else '拒绝'} | {sound} |")
    print()

    # ---- 诚实案例 ----
    honest_q = rng.sample(table, min(64, TABLE_N))
    print("## 2. 诚实案例（查询全在表内，重数 = 真实计数）\n")
    honest_claimed = {v: 1 for v in honest_q}
    for name in ["naive_ring", "field_ident", "c3_teich", "coord_split"]:
        r = run_scheme(name, honest_q, table, (P - 1) % Q, honest_claimed)
        if r and r[4]:
            print(f"- {name}: 接受 ✓ (completeness)")
        elif r:
            print(f"- {name}: 拒绝（诚实被拒——实现错误！）")
    print()

    # ---- 维度扫描 ----
    print("## 3. 维度扫描（每查询实测 × d 外推；采样 500 查询）\n")
    print("| 方案 | d | prover ms/查询 | 全轮 prover (s) | verifier ms/查询 | 全轮 verifier (s) | 证明元素/查询 | 约束/查询 |")
    print("|---|---|---|---|---|---|---|---|")
    timing = {}
    qs_sample = [rng.randrange(Q) for _ in range(SAMPLE)]
    # 保持查询在码本附近语义：混合表元素与随机值
    qs_sample = [qs_sample[i] if i % 2 else table[i % TABLE_N]
                 for i in range(SAMPLE)]
    schemes = ["naive_ring", "field_ident", "c3_teich", "coord_split"]
    for name in schemes:
        pms, vms, pe, cons = None, None, 0, 0
        try:
            r = run_scheme(name, qs_sample, table, (P - 1) % Q, {table[0]: 1})
            if r:
                pms, vms, pe, cons = r[0], r[1], r[2], r[3]
        except Exception:
            pass
        if pms is None:
            for d in DIMS:
                print(f"| {name} | {d} | — | — | — | — | — | — |")
            continue
        timing[name] = dict(pms=pms, vms=vms, pe=pe, cons=cons)
        for d in DIMS:
            print(f"| {name} | {d} | {pms:.3f} | {pms * d / 1000:.1f} | "
                  f"{vms:.3f} | {vms * d / 1000:.1f} | {pe} | {cons} |")
    # bit-decomp（range-check 前置）
    bd_ms, bd_cons = bitdecomp_cost(qs_sample)
    timing["bitdecomp"] = dict(pms=bd_ms, vms=0.0, pe=n_bits if False else 62, cons=bd_cons)
    for d in DIMS:
        print(f"| bitdecomp(range) | {d} | {bd_ms:.3f} | {bd_ms * d / 1000:.1f} | — | — | 62 | {bd_cons} |")
    print()
    print("注：时间为纯 Python 实测；生产 Rust 实现按 LZKSA 先例有数量级提升空间"
          "（其正文注明实测远慢于理论值，实现效率问题）。\n")

    # ---- 位分解补充说明 ----
    print("## 4. 方案语义与 soundness 矩阵\n")
    print("| 方案 | sound | 支持数字级属性 | 抗 C1 | 每查询约束 |")
    print("|---|---|---|---|---|")
    print("| naive_ring | 否（C1 碰撞） | — | 否 | 0 |")
    print("| field_ident | 是 | 否（仅集合成员） | 是 | 0 |")
    print("| c3_teich | 是 | **是**（ω/τ 数字级） | 是 | 3 |")
    print("| coord_split | 部分（表需笛卡尔积） | 是 | 是 | 0（两次 lookup） |")
    print("| bitdecomp(range) | 是（仅 range） | 范围 | 是 | 63 |")
    print()
    print("结论：ℤ_{p²} 原生算术上 sound 的方案 = field_ident（最省，仅集合成员）与 "
          "c3_teich（需数字级属性声明时）；对称朴素环版被 C1 原理性排除。")

    import pathlib
    out = pathlib.Path("results")
    out.mkdir(exist_ok=True)
    payload = {"p": P, "nu": NU, "table_n": TABLE_N, "sample": SAMPLE,
               "dims": DIMS, "attack": attack_rows, "timing": timing,
               "bitdecomp": {"ms_per_q": bd_ms, "cons_per_q": bd_cons}}
    (out / "e2_real.json").write_text(json.dumps(payload, ensure_ascii=False, indent=1),
                                      encoding="utf-8")
    print("\nJSON：results/e2_real.json")


if __name__ == "__main__":
    main()
