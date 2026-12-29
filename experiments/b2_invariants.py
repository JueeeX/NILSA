#!/usr/bin/env python3
"""B2：不变量定理的扩展穷举验证。

定理 C2（ℤ_{p²}）：同大小多重集 A, B 幂和全同 ⟺ 每个剩余类的 (计数 mod p², 数字和 mod p) 相同。
   关键新预测：N ≥ p² 时应出现"计数平移 p² 仍同幂和"的碰撞（如 ℤ_4 中 {0×4,1} 与 {1×5}）。
   pilot 的 (计数精确, 数字和 mod p) 在 N < p² 时与 mod 版本不可区分，N ≥ p² 时精确版会失配。
变体（F_p[X]/(X²)，char = p）：⟺ 每类（含理想类）(计数 mod p, 数字和 ∈ F_p 精确相等)。
   理想类（ω=0）元素 a = τX 满足 a¹ = τX ≠ 0——其数字和仅在 k=1 可见（p·τ=0 只保证
   p 拷贝相消，并非"不可见"），恒含于不变量（profile_fpxt 已包含，正确）。
GR(p², r)（§C，2026-11-25 新增）：m²=0、char=p²、剩余域 F_q（q=p^r）——
   不变量 = 每 Teichmüller 类 (计数 mod p², 数字和的 F_p 坐标)；ω(a) = a^q。

用法：python -I -X utf8 b2_invariants.py
"""
import itertools
import sys

import pathlib as _pl
sys.path.insert(0, str(_pl.Path(__file__).resolve().parent.parent / "python"))
from ringlib import z_ring, quotient_ring, power_data, sig, classify


def profile_p2(A, p):
    """ℤ_{p²} 稠密标注向量：全 p 个 Teichmüller 类的 (计数 mod p², 数字和 mod p)。
    数字用加法约定 δ = (a − ω)/p（ω = a^p mod p²）。空类必须以 (0, 0) 出现。"""
    q = p * p
    acc = {}
    for a in A:
        if a % p == 0:
            key, digit = 0, (a // p) % p
        else:
            w = pow(a, p, q)
            key = w
            digit = ((a - w) // p) % p
        cnt, s = acc.get(key, (0, 0))
        acc[key] = (cnt + 1, s + digit)
    # 全部 q 个类恒出现（缺席类 = 计数 0、数字和 0）——缺失条目会造成虚假失配
    W = [0] + sorted({pow(x, p, q) for x in range(1, p)})
    return tuple((k, acc.get(k, (0, 0))[0] % q, acc.get(k, (0, 0))[1] % p)
                 for k in W)


def profile_fpxt(A, p):
    """F_p[X]/(X²) 稠密标注向量：理想类 (计数 mod p, 数字和 mod p) +
    全 p−1 个单元类 (计数 mod p, 数字和 mod p)。理想类的 τ 只在 k=1 处可见。"""
    acc = {}
    for a in A:
        c0, c1 = a // p, a % p
        if c0 == 0:
            cnt, s = acc.get("m", (0, 0))
            acc["m"] = (cnt + 1, (s + c1) % p)
        else:
            cnt, s = acc.get(("u", c0), (0, 0))
            acc[("u", c0)] = (cnt + 1, (s + c1) % p)
    ukeys = sorted(k[1] for k in acc if isinstance(k, tuple))
    ukeys = sorted(set(list(range(1, p)) + ukeys))
    out = [("m", acc.get("m", (0, 0))[0] % p, acc.get("m", (0, 0))[1] % p)]
    out += [("u", c0, acc.get(("u", c0), (0, 0))[0] % p,
             acc.get(("u", c0), (0, 0))[1])
            for c0 in ukeys]
    return tuple(out)


def check_partition(R, N, prof_fn, full, K):
    ms = list(itertools.combinations_with_replacement(range(R.n), N))
    sigc, invc = {}, {}
    for A in ms:
        S = sig(R, full, A, K)
        sigc.setdefault(S, set()).add(A)
        invc.setdefault(prof_fn(A), set()).add(A)
    same = ({frozenset(v) for v in sigc.values()}
            == {frozenset(v) for v in invc.values()})
    return len(ms), len(sigc), len(invc), same


def profile_gr_factory(R, p, q):
    """GR(p², r)（m²=0，char=p²，剩余域 F_q）的稠密 profile：
    每 Teichmüller 类 ω ∈ W={x: x^q=x}（|W|=q）的 (计数 mod p², 数字和的 F_p 坐标)。
    分解：ω(a) = a^q（单元侧由 u^{q(q−1)}=1 ∈ W；a ∈ 𝔪 时 a^q=0 → ω=0），τ = a − ω ∈ 𝔪。"""
    full, K = power_data(R)
    units, nil, is_field, is_local, reduced, cls = classify(R, full)
    assert is_local, R.name
    mset = set(range(R.n)) - units          # 𝔪 = 非单元理想（含 0）
    W = [x for x in range(R.n) if R.power(x, q) == x]
    assert len(W) == q, (R.name, "Teichmüller 集大小", len(W))
    neg = {x: next(y for y in range(R.n) if R.add[x][y] == 0) for x in range(R.n)}
    # 𝔪 的 F_p 基（贪心；dim(𝔪) = r ≤ 2，穷举可行）
    basis = []
    for x in sorted(mset):
        if x == 0:
            continue
        span = {0}
        for mask in range(p ** len(basis)):
            acc = 0
            for idx, b in enumerate(basis):
                for _ in range((mask // (p ** idx)) % p):
                    acc = R.add[acc][b]
            span.add(acc)
        if x not in span:
            basis.append(x)
    assert len(basis) >= 1

    def coords(x):
        assert x in mset, (x, "not in m")
        for combo in itertools.product(range(p), repeat=len(basis)):
            acc = 0
            for c, b in zip(combo, basis):
                for _ in range(c):
                    acc = R.add[acc][b]
            if acc == x:
                return combo
        raise AssertionError((x, "coords not found"))

    def decompose(a):
        w = R.power(a, q)
        tau = R.add[a][neg[w]]
        assert tau in mset, (a, w, tau)
        return w, tau

    def profile(A):
        acc = {}
        for a in A:
            w, tau = decompose(a)
            cnt, s = acc.get(w, (0, 0))
            acc[w] = (cnt + 1, R.add[s][tau])
        return tuple((acc.get(w, (0, 0))[0] % (p * p),
                      coords(acc.get(w, (0, 0))[1])) for w in W)

    return profile, full, K


def main():
    ok = True
    print("# B2 不变量扩展验证\n")
    print("## A. ℤ_{p²}：不变量 = (计数 mod p², 数字和 mod p)\n")
    print("预测：N ≥ p² 时出现计数平移碰撞（如 ℤ_4 中 {0,0,0,0,1} 与 {1,1,1,1,1}）；"
          "精确计数版本在 N ≥ p² 时应失配（mod 版本成立）。\n")
    print("| 环 | N | 多重集数 | 签名类 | mod类 | 精确类 | mod匹配 | 精确匹配(预测否) |")
    print("|---|---|---|---|---|---|---|---|")
    for (p, Ns) in [(2, [2, 3, 4, 5, 6, 9, 10]), (3, [2, 3, 4, 9, 10]),
                    (5, [2, 3, 5, 6])]:
        R = z_ring(p * p)
        full, K = power_data(R)

        def prof_mod(A, p=p):
            return profile_p2(A, p)

        def prof_exact(A, p=p):
            def exact(A, p):
                q = p * p
                acc = {}
                for a in A:
                    if a % p == 0:
                        key, digit = 0, (a // p) % p
                    else:
                        w = pow(a, p, q)
                        key = w
                        digit = ((a - w) // p) % p
                    cnt, s = acc.get(key, (0, 0))
                    acc[key] = (cnt + 1, s + digit)
                keys = sorted(set([0, 1] + list(acc.keys())))
                return tuple((k, acc.get(k, (0, 0))[0], acc.get(k, (0, 0))[1])
                             for k in keys)
            return exact(A, p)

        for N in Ns:
            cnt, ns_mod, ni_mod, ok_mod = check_partition(R, N, prof_mod, full, K)
            _, ns_ex, ni_ex, ok_ex = check_partition(R, N, prof_exact, full, K)
            pred = "否" if N >= p * p else "是"
            ok &= ok_mod
            print(f"| Z_{p*p} | {N} | {cnt} | {ns_mod} | {ni_mod} | {ni_ex} | "
                  f"{'✓' if ok_mod else '✗'} | {('✓' if ok_ex else '✗')}{'' if N < p*p else '（应✗）'} |")
    print()

    print("## B. F_p[X]/(X²)：不变量 = 每类（含理想类）(计数 mod p, 数字和 ∈ F_p)；理想类数字和仅 k=1 可见\n")
    print("| 环 | N | 多重集数 | 签名类 | 不变量类 | 匹配 |")
    print("|---|---|---|---|---|---|")
    for (p, nm, Ns) in [(3, (0, 0, 1), [2, 3, 4, 5, 6]),
                        (2, (0, 0, 1), [2, 3, 4, 5])]:
        R = quotient_ring(p, nm, f"F{p}[X]/(X^2)")
        full, K = power_data(R)
        for N in Ns:
            cnt, ns, ni, same = check_partition(
                R, N, lambda A, p=p: profile_fpxt(A, p), full, K)
            ok &= same
            print(f"| F{p}[X]/(X^2) | {N} | {cnt} | {ns} | {ni} | {'✓' if same else '✗'} |")
    print()

    print("## C. GR(p², r)（m²=0，一般 q=p^r）：不变量 = 每类 (计数 mod p², 数字和的 F_p 坐标)\n")
    print("| 环 | N | 多重集数 | 签名类 | 不变量类 | 匹配 |")
    print("|---|---|---|---|---|---|")
    for (m, f, nm, p, q, Ns) in [(4, (1, 1, 1), "GR(4,2)=Z4[X]/(X^2+X+1)", 2, 4, [2, 3]),
                                 (9, (1, 0, 1), "GR(9,2)=Z9[X]/(X^2+1)", 3, 9, [2, 3])]:
        R = quotient_ring(m, f, nm)
        profile, full, K = profile_gr_factory(R, p, q)
        for N in Ns:
            cnt, ns, ni, same = check_partition(R, N, profile, full, K)
            ok &= same
            print(f"| {nm} (q={q}) | {N} | {cnt} | {ns} | {ni} | {'✓' if same else '✗'} |")
            if not same:
                ms = list(itertools.combinations_with_replacement(range(R.n), N))
                bysig = {}
                for A in ms:
                    bysig.setdefault(sig(R, full, A, K), set()).add(A)
                shown = 0
                for S, As in bysig.items():
                    ps = {profile(A) for A in As}
                    if len(ps) > 1:
                        for A in sorted(As)[:2]:
                            print(f"   失配例: {sorted(A)} profile: {profile(A)}")
                        shown += 1
                        if shown >= 2:
                            break
    print()
    print(f"总体：{'全部一致——C2 表述（计数 mod char²、数字和 mod p / ∈F_p）成立' if ok else '存在失配——需修正定理表述'}")


if __name__ == "__main__":
    main()
