#!/usr/bin/env python3
"""B0：系统化有限交换环库 + 全库 LogUp 碰撞审计。

两级审计：
  FULL（n <= 32）：pilot 同款全空间穷举（exp1 单查询 / exp2 诚实重数 / exp3 ℤ_{p²} 不变量）。
  CONSTRUCTIVE（全部环）：C1 碰撞定理的构造式验证——u=单位元、t 为 t²=0 的非零幂零元，
  数值核对幂和 (u+t)^k + (u−t)^k == 2·u^k（k <= K），并核对 u±t 是单元、
  u±t 与 u 同剩余类（mod 幂零理想）、带标签变体（固定标签 c·x1）同样成立。

约定与不变式：
  - 元素用 0..n−1 下标表示；0 恒为零元；单位元由乘法表搜索得出（不假设下标 1）。
  - 幂序列在有限环上最终周期；moment 截断长度 K = 全环最大预周期 + 各元素周期 lcm。
  - FULL 层算法与 pilot/ring_lookup_audit.py 逐行同源（回归对照要求）。

用法：python -I -X utf8 ringlib.py            # 回归 + 全库
      python -I -X utf8 ringlib.py --regression-only
"""
import itertools
import json
import sys
from math import gcd


def lcm(a, b):
    return a * b // gcd(a, b)


class Ring:
    def __init__(self, name, n, add, mul):
        self.name, self.n, self.add, self.mul = name, n, add, mul
        self.one = next(e for e in range(n) if all(mul[e][a] == a for a in range(n)))
        acc, self.char = self.one, 1
        while acc != 0:
            acc = add[acc][self.one]
            self.char += 1

    def power(self, a, k):
        r = self.one
        for _ in range(k):
            r = self.mul[r][a]
        return r


def z_ring(n):
    return Ring(f"Z_{n}", n,
                [[(i + j) % n for j in range(n)] for i in range(n)],
                [[(i * j) % n for j in range(n)] for i in range(n)])


def quotient_ring(m, f, name):
    """Z_m[X]/(f)。f 首一，系数低次在前。"""
    d = len(f) - 1
    elems = list(itertools.product(range(m), repeat=d))
    index = {e: i for i, e in enumerate(elems)}
    n = len(elems)

    def polymul(a, b):
        c = [0] * (2 * d - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] = (c[i + j] + x * y) % m
        for deg in range(2 * d - 2, d - 1, -1):
            coef = c[deg]
            if coef:
                for j in range(d + 1):
                    c[deg - d + j] = (c[deg - d + j] - coef * f[j]) % m
        return tuple(c[:d])

    add = [[index[tuple((x + y) % m for x, y in zip(elems[i], elems[j]))]
            for j in range(n)] for i in range(n)]
    mul = [[index[polymul(elems[i], elems[j])] for j in range(n)] for i in range(n)]
    return Ring(name, n, add, mul)


def poly_name(p, f):
    """pilot 风格多项式名：降幂、系数 1 省略。"""
    d = len(f) - 1
    terms = []
    for i in range(d, -1, -1):
        c = f[i]
        if c == 0:
            continue
        if i == 0:
            terms.append(str(c))
        elif i == 1:
            terms.append("X" if c == 1 else f"{c}X")
        else:
            terms.append(f"X^{i}" if c == 1 else f"{c}X^{i}")
    return "+".join(terms) if terms else "0"


def power_data(R):
    seq, per = [], []
    for a in range(R.n):
        s, seen = [R.one], {R.one: 0}
        while True:
            nxt = R.mul[a][s[-1]]
            if nxt in seen:
                t = seen[nxt]
                per.append((t, len(s) - t))
                break
            seen[nxt] = len(s)
            s.append(nxt)
        seq.append(s)
    T = max(t for t, _ in per)
    L = 1
    for _, p in per:
        L = lcm(L, p)
    K = T + L - 1
    full = []
    for s, (t, p) in zip(seq, per):
        out = list(s)
        while len(out) <= K:
            k = len(out)
            out.append(s[t + (k - t) % p])
        full.append(out)
    return full, K


def classify(R, full):
    """units, nil, is_field, is_local, reduced, cls（mod 幂零理想的剩余类编号）。"""
    neg = [next(x for x in range(R.n) if R.add[r][x] == 0) for r in range(R.n)]
    units = {a for a in range(R.n) if any(R.mul[a][b] == R.one for b in range(R.n))}
    nil = {a for a in range(R.n) if 0 in full[a]}
    nonunits = set(range(R.n)) - units
    is_field = R.n > 1 and R.one != 0 and len(units) == R.n - 1
    is_local = all(R.add[a][b] == 0 or R.add[a][b] in nonunits
                   for a in nonunits for b in nonunits)
    reps, cls = [], []
    for a in range(R.n):
        for i, r in enumerate(reps):
            if R.add[a][neg[r]] in nil:
                cls.append(i)
                break
        else:
            reps.append(a)
            cls.append(len(reps) - 1)
    return units, nil, is_field, is_local, len(nil) <= 1, cls


# ---------- 签名与实验（与 pilot 逐行同源，回归对照要求） ----------

def sig(R, full, A, K):
    out = []
    for k in range(K + 1):
        acc = 0
        for a in A:
            acc = R.add[acc][full[a][k]]
        out.append(acc)
    return tuple(out)


def sig_weighted(R, full, pairs, K):
    out = []
    for k in range(K + 1):
        acc = 0
        for m, v in pairs:
            acc = R.add[acc][R.mul[m][full[v][k]]]
        out.append(acc)
    return tuple(out)


def sym_norm(R, m):
    return max(min(x, R.n - x) for x in m)


def norm_key(norm):
    return (1, 0) if norm is None else (0, norm)


def exp1(R, full, K):
    size = 2
    single = {}
    for a in range(R.n):
        single.setdefault(sig(R, full, [a], K), []).append(a)
    tested, hit = 0, 0
    best = None
    for T in itertools.combinations(range(R.n), size):
        Tset = set(T)
        solved = {}
        for m in itertools.product(range(R.n), repeat=size):
            S = sig_weighted(R, full, list(zip(m, T)), K)
            for a in single.get(S, ()):
                if a in Tset:
                    continue
                norm = sym_norm(R, m)
                if a not in solved or norm_key(norm) < norm_key(solved[a][0]):
                    solved[a] = (norm, m)
        tested += R.n - size
        hit += len(solved)
        for a, (norm, m) in solved.items():
            if best is None or norm_key(norm) < norm_key(best[0]):
                best = (norm, T, a, m)
    return tested, hit, best


def exp2(R, full, K, cls, N):
    by_sig = {}
    for A in itertools.combinations_with_replacement(range(R.n), N):
        by_sig.setdefault(sig(R, full, A, K), []).append(A)
    total, broken, pres, example = 0, 0, 0, None
    for size in (1, 2, 3):
        for T in itertools.combinations(range(R.n), size):
            Tset = set(T)
            total += 1
            found, found_pres = None, None
            for m in itertools.product(range(N + 1), repeat=size):
                if sum(m) != N:
                    continue
                honest = [v for v, c in zip(T, m) for _ in range(c)]
                S = sig(R, full, honest, K)
                for A in by_sig.get(S, ()):
                    if any(a not in Tset for a in A):
                        found = found or (T, m, A)
                        if sorted(cls[a] for a in A) == sorted(cls[v] for v in honest):
                            found_pres = (T, m, A)
                            break
                if found_pres:
                    break
            if found:
                broken += 1
                example = example or found
            if found_pres:
                pres += 1
    return total, broken, pres, example


def invariant_p2(A, p):
    q = p * p
    acc = {}
    for a in A:
        if a % p == 0:
            key, digit = 0, (a // p) % p
        else:
            w = pow(a, p, q)
            key = w
            digit = ((a * pow(w, -1, q) - 1) // p) % p
        cnt, s = acc.get(key, (0, 0))
        acc[key] = (cnt + 1, s + digit)
    # 理论只看数字和 mod p（kp·s 项），这里必须取模，否则不变量比签名类更严
    return tuple(sorted((c, n, s % p) for c, (n, s) in acc.items()))


def exp3(R, p, N):
    full, K = power_data(R)
    sig_classes, inv_classes = {}, {}
    count = 0
    for A in itertools.combinations_with_replacement(range(R.n), N):
        count += 1
        sig_classes.setdefault(sig(R, full, A, K), set()).add(A)
        inv_classes.setdefault(invariant_p2(A, p), set()).add(A)
    same = ({frozenset(v) for v in sig_classes.values()}
            == {frozenset(v) for v in inv_classes.values()})
    return count, len(sig_classes), len(inv_classes), same


# ---------- C1 构造式验证 ----------

def constructive_c1(R, full, K, tag_samples=16):
    """非既约环上按定理构造碰撞；既约环返回 None。"""
    _, nil, _, _, _, _ = classify(R, full)
    if len(nil) <= 1:
        return None
    ts = sorted(t for t in nil if t != 0 and full[t][2] == 0)
    if not ts:
        return {"error": "non-reduced but no t with t^2==0 (violates C1 lemma)"}
    t = ts[0]
    u = R.one
    neg_t = next(x for x in range(R.n) if R.add[t][x] == 0)
    neg_u = next(x for x in range(R.n) if R.add[u][x] == 0)
    ut, unt = R.add[u][t], R.add[u][neg_t]
    S_a = sig(R, full, [ut, unt], K)
    S_h = sig_weighted(R, full, [(R.add[R.one][R.one], u)], K)
    moments_ok = S_a == S_h
    units_ok = (0 not in full[ut][:K + 1]) and (0 not in full[unt][:K + 1])
    residue_ok = (R.add[ut][neg_u] in nil) and (R.add[unt][neg_u] in nil)
    xs = list(range(min(R.n, tag_samples)))
    tag_ok = True
    for c in xs:
        for x1 in xs:
            ux = R.add[u][R.mul[c][x1]]
            for k in range(1, K + 1):
                two = R.add[R.power(ux, k)][R.power(ux, k)]
                lhs = R.add[R.power(R.add[ux][t], k)][R.power(R.add[ux][neg_t], k)]
                if lhs != two:
                    tag_ok = False
                    break
            if not tag_ok:
                break
        if not tag_ok:
            break
    return {"t": t, "moment_equal": moments_ok, "units_ok": units_ok,
            "residue_preserved": residue_ok, "tagged_ok": tag_ok}


# ---------- 环库 ----------

def library():
    rings, seen_name, seen_f = [], set(), set()

    def add(R, fkey=None):
        if R.name not in seen_name and (fkey is None or fkey not in seen_f):
            seen_name.add(R.name)
            if fkey is not None:
                seen_f.add(fkey)
            rings.append(R)

    # pilot 命名的环先注册（回归按名字查）
    specials = [
        (2, (0, 0, 1), "F2[X]/(X^2)"), (2, (1, 0, 1), "F2[X]/(X^2+1)"),
        (2, (0, 1, 1), "F2[X]/(X^2+X)"), (2, (1, 1, 1), "F2[X]/(X^2+X+1)"),
        (2, (0, 0, 0, 1), "F2[X]/(X^3)"), (2, (1, 1, 1, 1), "F2[X]/((X+1)^3)"),
        (2, (1, 0, 0, 1), "F2[X]/(X^3+1)"), (2, (1, 1, 0, 1), "F2[X]/(X^3+X+1)"),
        (3, (0, 0, 1), "F3[X]/(X^2)"), (3, (1, 2, 1), "F3[X]/((X+1)^2)"),
        (3, (2, 1, 1), "F3[X]/(X^2+X+2)"), (3, (0, 1, 1), "F3[X]/(X^2+X)"),
        (3, (1, 0, 1), "F3[X]/(X^2+1)"),
        (4, (1, 1, 1), "GR(4,2)=Z4[X]/(X^2+X+1)"),
        (9, (1, 0, 1), "GR(9,2)=Z9[X]/(X^2+1)"),
    ]
    for m, f, nm in specials:
        add(quotient_ring(m, f, nm), fkey=(m, f))
    for n in range(2, 65):
        add(z_ring(n))
    for p in (2, 3):
        for d in (1, 2, 3):
            for coeffs in itertools.product(range(p), repeat=d):
                f = tuple(coeffs) + (1,)
                add(quotient_ring(p, f, f"F{p}[X]/({poly_name(p, f)})"),
                    fkey=(p, f))
    for k in (2, 3, 4):
        m = 2 ** k
        for d in (2, 4):
            if m ** d <= 256:
                add(quotient_ring(m, tuple([0] * (d - 1)) + (1, 1),
                                  f"Z{m}[X]/(X^{d}+1)"))
    return rings


# ---------- 回归（SANITY_FIRST） ----------

REGRESSION_RINGS = ["Z_4", "Z_5", "Z_6", "Z_7", "Z_8", "Z_9", "Z_12", "Z_15",
                    "Z_16", "Z_25", "Z_27", "F2[X]/(X^2)", "F2[X]/(X^2+1)",
                    "F2[X]/(X^2+X)", "F2[X]/(X^2+X+1)", "F3[X]/(X^2)",
                    "F3[X]/((X+1)^2)", "F3[X]/(X^2+X)", "F3[X]/(X^2+1)"]
# 期望值取自 pilot/ring_lookup_audit_final.md（exp1: tested,hit；exp2 N=2: total,broken,pres）
REGRESSION_EXPECT = {
    "Z_4":        {"exp1": (12, 0),    "exp2": (14, 12, 12),    "class": (2, 2, False, True)},
    "Z_5":        {"exp1": (30, 0),    "exp2": (25, 0, 0),      "class": (4, 1, True, True)},
    "Z_6":        {"exp1": (60, 12),   "exp2": (41, 38, 0),     "class": (2, 1, False, False)},
    "Z_7":        {"exp1": (105, 0),   "exp2": (63, 0, 0),      "class": (6, 1, True, True)},
    "Z_8":        {"exp1": (168, 16),  "exp2": (92, 92, 92),    "class": (4, 4, False, True)},
    "Z_9":        {"exp1": (252, 9),   "exp2": (129, 126, 126), "class": (6, 3, False, True)},
    "Z_12":       {"exp1": (660, 72),  "exp2": (298, 292, 292), "class": (4, 2, False, False)},
    "Z_15":       {"exp1": (1365, 120), "exp2": (575, 480, 0),  "class": (8, 1, False, False)},
    "Z_16":       {"exp1": (1680, 96), "exp2": (696, 696, 696), "class": (8, 8, False, True)},
    "Z_25":       {"exp1": (6900, 150), "exp2": (2625, 2625, 2625), "class": (20, 5, False, True)},
    "Z_27":       {"exp1": (8775, 351), "exp2": (3303, 3294, 3294), "class": (18, 9, False, True)},
    "F2[X]/(X^2)":     {"exp1": (12, 0),  "exp2": (14, 14, 12),  "class": (2, 2, False, True)},
    "F2[X]/(X^2+1)":   {"exp1": (12, 0),  "exp2": (14, 14, 12),  "class": (2, 2, False, True)},
    "F2[X]/(X^2+X)":   {"exp1": (12, 4),  "exp2": (14, 14, 0),   "class": (1, 1, False, False)},
    "F2[X]/(X^2+X+1)": {"exp1": (12, 0),  "exp2": (14, 14, 0),   "class": (3, 1, True, True)},
    "F3[X]/(X^2)":     {"exp1": (252, 9),  "exp2": (129, 126, 126), "class": (6, 3, False, True)},
    "F3[X]/((X+1)^2)": {"exp1": (252, 9),  "exp2": (129, 126, 126), "class": (6, 3, False, True)},
    "F3[X]/(X^2+X)":   {"exp1": (252, 36), "exp2": (129, 96, 0),  "class": (4, 1, False, False)},
    "F3[X]/(X^2+1)":   {"exp1": (252, 0),  "exp2": (129, 0, 0),   "class": (8, 1, True, True)},
}


def regression(rings):
    fails = []
    for name in REGRESSION_RINGS:
        R = next((r for r in rings if r.name == name), None)
        if R is None:
            fails.append((name, "ring missing from library"))
            continue
        exp = REGRESSION_EXPECT[name]
        full, K = power_data(R)
        units, nil, is_field, is_local, reduced, cls = classify(R, full)
        got_class = (len(units), len(nil), is_field, is_local)
        t1, h1, _ = exp1(R, full, K)
        tot, brk, pres, _ = exp2(R, full, K, cls, 2)
        if not (got_class == exp["class"] and (t1, h1) == exp["exp1"]
                and (tot, brk, pres) == exp["exp2"]):
            fails.append((name, got_class, (t1, h1), (tot, brk, pres)))
    return fails


def main():
    regression_only = "--regression-only" in sys.argv
    rings = library()
    print(f"# B0 全库审计（环数 = {len(rings)}）\n")

    print("## 0. Sanity：回归 pilot 结果\n")
    fails = regression(rings)
    if fails:
        print("回归失败——先查架子，不进全库：\n")
        for f in fails:
            print(f"- {f}")
        sys.exit(2)
    print(f"回归通过：{len(REGRESSION_RINGS)} 个 pilot 环的分类 / exp1 / exp2 逐一复现。\n")
    if regression_only:
        return

    records = []
    print(f"## 1. 全库构造式 C1 验证（{len(rings)} 个环）\n")
    print("| 环 | n | char | 域 | 局部 | 既约 | t | 幂和相等 | u±t 单元 | 保持剩余类 | 带标签 |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    for R in rings:
        full, K = power_data(R)
        units, nil, is_field, is_local, reduced, cls = classify(R, full)
        rec = {"name": R.name, "n": R.n, "char": R.char, "units": len(units),
               "nilpotents": len(nil), "field": is_field, "local": is_local,
               "reduced": reduced}
        c1 = constructive_c1(R, full, K)
        rec["c1"] = c1
        if c1 is None:
            print(f"| {R.name} | {R.n} | {R.char} | {'是' if is_field else '否'} | "
                  f"{'是' if is_local else '否'} | 是 | - | - | - | - | - |")
        else:
            ok = (c1.get("moment_equal") and c1.get("units_ok")
                  and c1.get("residue_preserved") and c1.get("tagged_ok"))
            rec["c1_ok"] = ok
            print(f"| {R.name} | {R.n} | {R.char} | {'是' if is_field else '否'} | "
                  f"{'是' if is_local else '否'} | {'否' if not reduced else '是'} | {c1['t']} | "
                  f"{'✓' if c1['moment_equal'] else '✗'} | {'✓' if c1['units_ok'] else '✗'} | "
                  f"{'✓' if c1['residue_preserved'] else '✗'} | {'✓' if c1['tagged_ok'] else '✗'} |")
        records.append(rec)
    print()

    nonreduced = [r for r in records if r.get("c1") is not None]
    bad_c1 = [r["name"] for r in nonreduced if not r.get("c1_ok")]
    errs = [r["name"] for r in nonreduced if "error" in r["c1"]]
    print(f"C1 构造式核对：非既约环 {len(nonreduced)} 个，全部通过 = "
          f"{len(nonreduced) - len(bad_c1) - len(errs)}"
          + (f"；失败：{bad_c1}" if bad_c1 else "")
          + (f"；异常：{errs}" if errs else "") + "\n")

    full_rings = [R for R in rings if R.n <= 32]
    print(f"## 2. FULL 层穷举（n ≤ 32，{len(full_rings)} 个环）\n")
    print("| 环 | exp1 tested/hit | exp2 N=2 total/broken/pres | exp3 ℤ_{p²} 不变量 |")
    print("|---|---|---|---|")
    byname = {r["name"]: r for r in records}
    for R in full_rings:
        full, K = power_data(R)
        units, nil, is_field, is_local, reduced, cls = classify(R, full)
        t1, h1, _ = exp1(R, full, K)
        tot, brk, pres, _ = exp2(R, full, K, cls, 2)
        e3 = "-"
        rec = byname[R.name]
        rec["exp1"] = [t1, h1]
        rec["exp2_N2"] = [tot, brk, pres]
        for pp in (2, 3, 5):
            if R.name == f"Z_{pp * pp}":
                cnt, ns, ni, same2 = exp3(R, pp, 2)
                cnt3, ns3, ni3, same3 = exp3(R, pp, 3)
                e3 = f"p={pp}: N=2 {'✓' if same2 else '✗'}, N=3 {'✓' if same3 else '✗'}"
                rec["exp3"] = {"p": pp, "N2_same": same2, "N3_same": same3}
        print(f"| {R.name} | {t1}/{h1} | {tot}/{brk}/{pres} | {e3} |")
    print()

    import pathlib
    out = pathlib.Path("results")
    out.mkdir(exist_ok=True)
    (out / "b0_audit.json").write_text(json.dumps(records, ensure_ascii=False, indent=1),
                                       encoding="utf-8")
    print("JSON：results/b0_audit.json")


if __name__ == "__main__":
    main()
