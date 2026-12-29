#!/usr/bin/env python3
"""环上 LogUp 的穷举审计。

形式化。有限交换环 R，把 1/(Z-a) 取成形式 Laurent 级数 sum_{k>=0} a^k Z^{-k-1}。
这与在全分式环 Q(R[Z]) 里比较是同一件事：x-a 是首一多项式，所以不是零因子；
通分后分子为零，当且仅当级数为零。于是多重集 A 与重数 m: T -> R 满足
    sum_i 1/(Z-a_i) = sum_{v in T} m(v)/(Z-v)
当且仅当对所有 k >= 0，sum_i a_i^k = sum_v m(v) v^k。
有限环里每条幂序列最终周期，所以这个无限方程组等价于有限的一段。

四个实验：
  0. 环清单及其类别（域、域的乘积、含幂零元）。
  1. 单查询、重数不受限：表外元素是否存在伪重数解。
  2. 多重集、重数必须是诚实的非负整数且和为 N：是否存在含表外元素的碰撞，
     以及碰撞是否保持剩余类。保持剩余类的碰撞不是 CRT 分量交换。
  3. Z_{p^2} 上的碰撞类是否恰好等于猜想的不变量。
  4. 带标签的恒等式（Bootle 等人的 Ring-LogUp 关系）在标签相同时是否仍有碰撞。

用法：python -I ring_lookup_audit.py
"""
import itertools
from math import gcd


def lcm(a, b):
    return a * b // gcd(a, b)


class Ring:
    """元素用 0..n-1 的下标表示，0 是零元，1 是单位元。"""

    def __init__(self, name, n, add, mul, modulus=None):
        self.name, self.n, self.add, self.mul = name, n, add, mul
        self.modulus = modulus  # 仅 Z_n：用于计算重数的对称代表
        # 单位元：对乘法表逐行验证，避免 "下标 1 一定是单位元" 的错误假设
        self.one = next(e for e in range(n) if all(mul[e][a] == a for a in range(n)))
        # 特征：one 的加法阶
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
                [[(i * j) % n for j in range(n)] for i in range(n)], modulus=n)


def quotient_ring(m, f, name):
    """Z_m[X]/(f)。f 是首一多项式的系数表，低次在前。"""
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


def power_data(R):
    """每条幂序列的 (预周期, 周期)，以及截到公共长度 K 的幂表。"""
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
    """单位、幂零元、是否为域、是否为局部环、剩余类编号。
    有限交换环的 Jacobson 根就是幂零元集合；a 与 b 同类当且仅当 a-b 幂零。"""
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
    return units, nil, is_field, is_local, cls


def sig(R, full, A, K):
    out = []
    for k in range(K + 1):
        acc = 0
        for a in A:
            acc = R.add[acc][full[a][k]]
        out.append(acc)
    return tuple(out)


def sig_weighted(R, full, pairs, K):
    """pairs 是 (重数, 表元素) 的列表，重数按环元素相乘。"""
    out = []
    for k in range(K + 1):
        acc = 0
        for m, v in pairs:
            acc = R.add[acc][R.mul[m][full[v][k]]]
        out.append(acc)
    return tuple(out)


def sym_norm(R, m):
    if R.modulus is None:
        return None
    return max(min(x, R.modulus - x) for x in m)


def norm_key(norm):
    """范数排序键；None（非 Z_n 环没有自然范数）视为并列最后，保证可比较。"""
    return (1, 0) if norm is None else (0, norm)


def exp1(R, full, K, size):
    """单查询、重数不受限。返回 (测试的 (T,a) 对数, 有伪解的对数, 最小范数示例)。"""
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
    """多重集、诚实重数。返回 (表数, 被破坏的表数, 存在保持剩余类碰撞的表数, 示例)。"""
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
                example = example or found_pres
    return total, broken, pres, example


def invariant_p2(A, p):
    """Z_{p^2} 上多重集的猜想不变量。
    单元 a = w(1 + p*beta)，w 是 Teichmuller 代表，w = a^p；类 w 上的 (个数, sum beta mod p)。
    非单元 a = p*gamma：只记录 sum gamma mod p。"""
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
    return tuple(sorted((c, n if c == 0 else n, s % p) for c, (n, s) in acc.items()))


def exp3(p, N):
    R = z_ring(p * p)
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


def exp4(R, K, units, nil):
    """带标签的恒等式 sum 1/(a_i + c*x1 - x2)，两个查询 u+t 与 u-t 带同一个标签。
    对每个 c、x1 与 k <= K 数值核对 (u + c x1 + t)^k + (u + c x1 - t)^k == 2 (u + c x1)^k。
    这是必要条件的抽样核对，不是证明。返回 (u, t, 是否全部通过)，没有合适的 u 或 t 时返回 None。"""
    sq = sorted(t for t in nil if t != 0 and R.mul[t][t] == 0)
    if not sq or not units:
        return None
    u, t = min(units), sq[0]
    neg_t = next(x for x in range(R.n) if R.add[t][x] == 0)
    for c in range(R.n):
        for x1 in range(R.n):
            ux = R.add[u][R.mul[c][x1]]
            up, um = R.add[ux][t], R.add[ux][neg_t]
            for k in range(1, K + 1):
                two = R.add[R.power(ux, k)][R.power(ux, k)]
                if R.add[R.power(up, k)][R.power(um, k)] != two:
                    return u, t, False
    return u, t, True


def main():
    rings = [z_ring(n) for n in (5, 7, 4, 6, 8, 9, 10, 12, 15, 16, 25, 27, 35)]
    rings += [
        quotient_ring(2, (0, 0, 1), "F2[X]/(X^2)"),
        quotient_ring(2, (1, 0, 1), "F2[X]/(X^2+1)"),
        quotient_ring(2, (0, 1, 1), "F2[X]/(X^2+X)"),
        quotient_ring(2, (1, 1, 1), "F2[X]/(X^2+X+1)"),
        quotient_ring(3, (0, 0, 1), "F3[X]/(X^2)"),
        quotient_ring(3, (1, 2, 1), "F3[X]/((X+1)^2)"),
        quotient_ring(3, (2, 1, 1), "F3[X]/(X^2+X+2)"),
        quotient_ring(3, (0, 1, 1), "F3[X]/(X^2+X)"),
        quotient_ring(3, (1, 0, 1), "F3[X]/(X^2+1)"),
        quotient_ring(2, (0, 0, 0, 1), "F2[X]/(X^3)"),
        quotient_ring(2, (1, 1, 1, 1), "F2[X]/((X+1)^3)"),
        quotient_ring(2, (1, 0, 0, 1), "F2[X]/(X^3+1)"),
        quotient_ring(2, (1, 1, 0, 1), "F2[X]/(X^3+X+1)"),
        quotient_ring(4, (1, 1, 1), "Z4[X]/(X^2+X+1)"),
        quotient_ring(4, (1, 0, 1), "Z4[X]/(X^2+1)"),
        quotient_ring(4, (0, 1, 1), "Z4[X]/(X^2+X)"),
    ]

    print("# 环上 LogUp 穷举审计\n")
    info = {}
    print("## 0. 环清单\n")
    print("| 环 | 元素数 | 单位数 | 幂零元数 | 特征 | 是域 | 是局部环 |")
    print("|---|---|---|---|---|---|---|")
    for R in rings:
        full, K = power_data(R)
        units, nil, is_field, is_local, cls = classify(R, full)
        info[R.name] = (R, full, K, units, nil, cls)
        print(f"| {R.name} | {R.n} | {len(units)} | {len(nil)} | {R.char} | {'是' if is_field else '否'} | {'是' if is_local else '否'} |")
    print()

    print("## 1. 单查询、重数不受限：表长 2\n")
    print("对每个二元表 T 和每个表外元素 a，是否存在 m ∈ R² 使恒等式成立。范数是重数的对称代表的最大绝对值，仅对 Z_n 有定义。\n")
    print("| 环 | (T,a) 对数 | 有伪解 | 占比 | 最小范数 | 示例 (T, a, m) |")
    print("|---|---|---|---|---|---|")
    for R in rings:
        _, full, K, _, _, _ = info[R.name]
        tested, hit, best = exp1(R, full, K, 2)
        ex = "-" if best is None else f"T={best[1]}, a={best[2]}, m={best[3]}"
        norm = "-" if best is None or best[0] is None else str(best[0])
        print(f"| {R.name} | {tested} | {hit} | {hit / tested:.3f} | {norm} | {ex} |")
    print()

    print("## 2. 多重集、诚实重数：N = 2 与 N = 3\n")
    print("表长至多 3。重数必须是非负整数且和恰为 N。被破坏指存在含表外元素的 N 元多重集，其幂和与某个诚实重数向量完全相同。")
    print("保持剩余类指该多重集与诚实多重集在每个元素模幂零理想下的像的多重集相同。CRT 分量交换做不到这一点。\n")
    print("| 环 | N | N≥特征 | 表数 | 被破坏 | 其中保持剩余类 | 示例 (T, m, A) |")
    print("|---|---|---|---|---|---|---|")
    for R in rings:
        _, full, K, _, _, cls = info[R.name]
        for N in (2, 3):
            total, broken, pres, example = exp2(R, full, K, cls, N)
            ex = "-" if example is None else f"T={example[0]}, m={example[1]}, A={example[2]}"
            print(f"| {R.name} | {N} | {'是' if N >= R.char else '否'} | {total} | {broken} | {pres} | {ex} |")
    print()

    print("## 3. Z_{p^2} 上的碰撞类是否等于猜想不变量\n")
    print("猜想：幂和相同当且仅当每个 Teichmuller 代表类上的 (个数, 高位数字和 mod p) 相同，且非单元的数字和 mod p 相同。\n")
    print("| 环 | N | 多重集数 | 幂和等价类数 | 不变量等价类数 | 两种划分相同 |")
    print("|---|---|---|---|---|---|")
    for (p, N) in ((2, 2), (2, 3), (3, 2), (3, 3), (5, 2), (5, 3)):
        count, ns, ni, same = exp3(p, N)
        print(f"| Z_{p * p} | {N} | {count} | {ns} | {ni} | {'是' if same else '否'} |")
    print()

    print("## 4. 带标签的恒等式在标签相同时是否仍有碰撞\n")
    print("Bootle 等人的 Ring-LogUp 关系是 sum 1/(a_i + c_i x1 - x2)。取单元 u、非零平方为零的 t，两个查询 u+t 与 u-t 带同一个标签。")
    print("下面对每个 x1 和每个 k <= K 数值核对 (u + c x1 + t)^k + (u + c x1 - t)^k == 2 (u + c x1)^k。这是必要条件的抽样核对，不是证明；证明是二项式展开，t² = 0 时高于一次的项全部消失。\n")
    print("| 环 | u | t | 数值核对 |")
    print("|---|---|---|---|")
    for R in rings:
        _, _, K, units, nil, _ = info[R.name]
        res = exp4(R, K, units, nil)
        if res is None:
            continue
        print(f"| {R.name} | {res[0]} | {res[1]} | {'全部通过' if res[2] else '有不通过'} |")
    print()


if __name__ == "__main__":
    main()
