#!/usr/bin/env python3
"""C5：ℤ_{p^k} 多层数字不变量的机器验证（m^e 推广的实证部分）。

分解（ℤ_{p^k}，Teichmüller ω(a) = a^{p^{k-1}} mod p^k）：
  单元：a = ω + p·δ_1 + p²·δ_2 + … + p^{k−1}·δ_{k−1}，ω ∈ W（Teichmüller 代表），
        δ_j ∈ {0,…,p−1} 逐层 p-adic 数字；
  非单元（a ≡ 0 mod p）：a = p·v，ω = 0，δ_j = v 的逐层数字。

猜想不变量（C5）：同大小多重集幂和全同 ⟺ 每个剩余类 x ∈ F_p 上
  (计数 mod p^k, 逐层数字和 δ_j mod p, j = 1..k−1) 相同。

用法：python -I -X utf8 c5_multidigit.py
"""
import itertools
import json
import sys

import pathlib as _pl
sys.path.insert(0, str(_pl.Path(__file__).resolve().parent.parent / "python"))
from ringlib import z_ring, power_data, sig


def decompose_digits(a, p, k):
    """返回 (ω, [δ_1, …, δ_{k−1}])，全部 mod p 整数。"""
    q = p ** k
    w = pow(a, p ** (k - 1), q)
    r = (a - w) // p            # a ≡ w (mod p) 保证整除（单元）；a ∈ pR 时 a − 0 = a 亦整除
    digits = []
    for _ in range(k - 1):
        digits.append(r % p)
        r //= p
    # 修正：非单元（ω = 0）时 r 直接是 p-幂商链；单元的 δ_j 定义为 (a − ω)/p 的逐层数字
    return w % p, digits


def profile_multilevel(A, p, k):
    """猜想不变量：每剩余类 (计数 mod p^k, 逐层数字和 mod p)。"""
    q = p ** k
    acc = {}
    for a in A:
        w, digits = decompose_digits(a, p, k)
        key = w % p
        cnt, sums = acc.get(key, (0, [0] * (k - 1)))
        sums = [(s + d) % p for s, d in zip(sums, digits)]
        acc[key] = (cnt + 1, sums)
    out = []
    for x in range(p):
        cnt, sums = acc.get(x, (0, [0] * (k - 1)))
        out.append((cnt % q, tuple(sums)))
    return tuple(out)


def main():
    print("# C5：ℤ_{p^k} 多层数字不变量验证\n")
    print("猜想：同大小多重集幂和全同 ⟺ 每剩余类 (计数 mod p^k, 逐层数字和 mod p) 相同。\n")
    all_ok = True
    cases = [(2, 4, [2, 3, 4]), (2, 5, [2, 3]), (3, 3, [2, 3]), (3, 4, [2]),
             (5, 4, [2])]
    for (p, k, Ns) in cases:
        R = z_ring(p ** k)
        full, K = power_data(R)
        for N in Ns:
            ms = list(itertools.combinations_with_replacement(range(R.n), N))
            sigc, invc = {}, {}
            for A in ms:
                S = sig(R, full, A, K)
                P = profile_multilevel(A, p, k)
                sigc.setdefault(S, set()).add(A)
                invc.setdefault(P, set()).add(A)
            same = ({frozenset(v) for v in sigc.values()}
                    == {frozenset(v) for v in invc.values()})
            all_ok &= same
            print(f"ℤ_{p ** k} (p={p}, k={k}) N={N}: 多重集 {len(ms)}, "
                  f"签名类 {len(sigc)}, 不变量类 {len(invc)}, "
                  f"匹配 {'✓' if same else '✗'}")
            if not same:
                # 找一个失配对
                for S, As in sigc.items():
                    ps = {profile_multilevel(A, p, k) for A in As}
                    if len(ps) > 1:
                        for A in As:
                            print("   失配例:", sorted(A),
                                  "profile:", profile_multilevel(A, p, k))
                        break
    print()
    print("总体：", "猜想成立——C5 不变量（计数 mod p^k + 逐层数字和 mod p）"
          "与签名划分逐一相同" if all_ok else "存在失配——猜想需修正")
    import pathlib
    pathlib.Path("results").mkdir(exist_ok=True)
    pathlib.Path("results/c5_multidigit.json").write_text(
        json.dumps({"all_ok": all_ok}, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    main()
