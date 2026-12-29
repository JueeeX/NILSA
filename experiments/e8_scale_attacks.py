#!/usr/bin/env python3
"""E8：100 客户端统计攻防——把 b4 的 12 客户端单例演示升级到统计规模。

设定：N=100 客户端（197 维逻辑回归 toy，二值化 MNIST 任务），**20 轮 = 20 次独立试验**
（每轮重抽 10% 恶意子集 + 每客户端重抽 90% 训练子采样；非 FL 训练轮次链接）：
  A1 C1 碰撞伪造（前 10 轮）：恶意客户端在第 1-2 坐标提交 {1+2^16, 1−2^16}（1 ∈ 码本），
     声称 m(1) = 2（重数诚实、查询表外）→ 朴素环 LogUp vs 域嵌入修复的接受率；
  A2 重数伪造（前 10 轮）：声称重数 +1 → 修复版拒绝率（语义：与声称不一致被拒）；
  B1 码本内毒化（后 10 轮）：恶意客户端全 511（码本内极值）→ 均值 vs 坐标中位数的
     最大坐标偏差（10 轮分布）。
诚实边界：toy FL（单轮逻辑回归，无模型链接）；A1/A2 在每恶意客户端前 8 分量上检验
（b4 同法）；码本 = 256 级奇数；ZK 层为验证器侧检查。

用法：python -I -X utf8 e8_scale_attacks.py
"""
import json
import pathlib
import random
import statistics
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "python"))

from e1_datasets import get_mnist, M_CLIENTS, MASK32

MOD = 1 << 32
ROUNDS = 20
MAL_CNT = 10
CODEBOOK = set(range(1, 512, 2))
MAXC = 511
FPOLY = (1 << 32) | (1 << 7) | (1 << 6) | (1 << 2) | 1


def gf_mul(a, b):
    acc = 0
    for i in range(32):
        if (b >> i) & 1:
            acc ^= a << i
    for i in range(63, 31, -1):
        if (acc >> i) & 1:
            acc ^= FPOLY << (i - 32)
    return acc & (MOD - 1)


def gf_inv(a):
    assert a != 0
    r = a
    for i in range(30, -1, -1):
        r = gf_mul(r, r)
        if ((1 << 32) - 2) >> i & 1:
            r = gf_mul(r, a)
    return r


def naive_logup(queries, z, claimed):
    lhs = 0
    for a in queries:
        dd = (z - a) % MOD
        if dd % 2 == 0:
            return None
        lhs = (lhs + pow(dd, -1, MOD)) & (MOD - 1)
    rhs = 0
    for v, m in claimed.items():
        dd = (z - v) % MOD
        if dd % 2 == 0:
            return None
        inv = pow(dd, -1, MOD)
        for _ in range(m):
            rhs = (rhs + inv) & (MOD - 1)
    return lhs == rhs


def field_logup(queries, z, claimed):
    lhs = 0
    for a in queries:
        lhs ^= gf_inv(z ^ a)
    rhs = 0
    for v, m in claimed.items():
        for _ in range(m):
            rhs ^= gf_inv(z ^ v)
    return lhs == rhs


def local_train(xs, ys, lr=0.1):
    dim = len(xs[0]) + 1
    w = [0.0] * dim
    for x, y in zip(xs, ys):
        xx = x + [1.0]
        z = sum(wi * xi for wi, xi in zip(w, xx))
        p = 1 / (1 + pow(2.718281828, -min(max(z, -30), 30)))
        g = p - y
        for k in range(dim):
            w[k] -= lr * g * xx[k]
    return w


def quantize(v):
    return max(0, min(255, int(abs(v) / 2.0 * 256))) * 2 + 1


def main():
    rng = random.Random(2026)
    imgs, labels = get_mnist()
    n = len(imgs)
    idx = list(range(n))
    rng.shuffle(idx)
    per = n // M_CLIENTS
    parts = [idx[i * per:(i + 1) * per] for i in range(M_CLIENTS)]
    dim = len(imgs[0]) + 1
    binary_y = [1 if labels[i] > 4 else 0 for i in range(n)]

    print(f"# E8：{M_CLIENTS} 客户端统计攻防（{ROUNDS} 轮 = 20 次独立试验，"
          f"每轮随机 {MAL_CNT}% 恶意，dim = {dim}）\n")
    print("诚实边界：toy（单轮逻辑回归，无模型链接；每轮重抽恶意子集 + 90% 数据子采样）；"
          "A1/A2 在每恶意客户端前 8 分量上检验（b4 同法）；码本 = 256 级奇数。\n")

    a1_naive = a1_fixed = a1_tests = 0
    a2_fixed = a2_tests = 0
    dev_mean_all, dev_med_all = [], []
    agg_ok_all = True

    for rd in range(ROUNDS):
        scenario = "A1/A2" if rd < ROUNDS // 2 else "B1"
        mal = set(rng.sample(range(M_CLIENTS), MAL_CNT))
        updates = []
        clean = [None] * M_CLIENTS
        for cid in range(M_CLIENTS):
            sub = rng.sample(parts[cid], int(per * 0.9))
            xs = [imgs[i] for i in sub]
            ys = [1 if labels[i] > 4 else 0 for i in sub]
            w = local_train(xs, ys)
            codes = [quantize(v) for v in w]
            clean[cid] = list(codes)
            if cid in mal:
                if scenario == "A1/A2":
                    codes[0], codes[1] = (1 + (1 << 16)) % MOD, (1 - (1 << 16)) % MOD
                else:
                    codes = [MAXC] * dim
            updates.append(codes)
        # 聚合（成对掩码 + 相消核对）
        seeds = [rng.getrandbits(32) for _ in range(M_CLIENTS)]
        ups = []
        for c in range(M_CLIENTS):
            nxt = seeds[(c + 1) % M_CLIENTS]
            ups.append([(updates[c][j] + (seeds[c] ^ (seeds[c] >> 3) ^ (j * 2654435761 % MOD))
                         - (nxt ^ (nxt >> 3) ^ (j * 2654435761 % MOD))) & MASK32()
                        for j in range(dim)])
        agg = [0] * dim
        for u in ups:
            for j in range(dim):
                agg[j] = (agg[j] + u[j]) & MASK32()
        plain = [sum(c_[j] for c_ in updates) & MASK32() for j in range(dim)]
        agg_ok_all &= (agg == plain)

        if scenario == "A1/A2":
            # A1：恶意客户端的碰撞伪造（前 8 分量含 1±2^16 对；声称 = 码本内重数 + m(1)=2）
            for cid in mal:
                qs = updates[cid][:8]
                claimed = {v: qs.count(v) for v in set(qs) if v in CODEBOOK}
                claimed[1] = claimed.get(1, 0) + 2
                nv = nn = None
                for i in range(32):
                    r = naive_logup(qs, 2 + 2 * i, claimed)
                    if r is not None:
                        nv = r if nv is None else (nv and r)
                for i in range(32):
                    r = field_logup(qs, 0x1000 + i, claimed)
                    nn = r if nn is None else (nn and r)
                a1_tests += 1
                a1_naive += bool(nv)
                a1_fixed += bool(nn)
            # A2：重数伪造（真实重数 +1）
            for cid in mal:
                qs = updates[cid][:8]
                real = {v: qs.count(v) for v in set(qs)}
                forged = {v: c + 1 for v, c in real.items()}
                r = None
                for i in range(32):
                    r = field_logup(qs, 0x1000 + i, forged)
                a2_tests += 1
                a2_fixed += (r is False)
        else:
            # B1：毒化拖偏（同批 100 客户端：毒化值 vs 其诚实值的对照——同队列、只毒化数值）
            mean_with = [sum(c[j] for c in updates) // M_CLIENTS for j in range(dim)]
            mean_ref = [sum(c[j] for c in clean) // M_CLIENTS for j in range(dim)]
            med_with = [sorted(c[j] for c in updates)[M_CLIENTS // 2] for j in range(dim)]
            med_ref = [sorted(c[j] for c in clean)[M_CLIENTS // 2] for j in range(dim)]
            dev_mean_all.append(max(abs(a - b) for a, b in zip(mean_with, mean_ref)))
            dev_med_all.append(max(abs(a - b) for a, b in zip(med_with, med_ref)))

    print(f"- 掩码相消核对（{ROUNDS} 轮全部）：{agg_ok_all}")
    print(f"- A1 C1 碰撞伪造（{a1_tests} 次检验）：朴素环接受率 "
          f"{a1_naive}/{a1_tests} = {a1_naive / max(1, a1_tests):.2f}；"
          f"域嵌入修复接受率 {a1_fixed}/{a1_tests} = {a1_fixed / max(1, a1_tests):.2f}")
    print(f"- A2 重数伪造（{a2_tests} 次检验）：修复版拒绝率 "
          f"{a2_fixed}/{a2_tests} = {a2_fixed / max(1, a2_tests):.2f}")
    print(f"- B1 码本内毒化（{len(dev_mean_all)} 轮，同批 100 客户端 毒化 vs 诚实值 对照）："
          f"均值聚合最大坐标拖偏 中位数 = {statistics.median(dev_mean_all):.0f}"
          f"（max {max(dev_mean_all)}，≈ 10%×511 的线性效应）；"
          f"坐标中位数聚合拖偏 中位数 = {statistics.median(dev_med_all):.0f}"
          f"（max {max(dev_med_all)}）")
    print()
    print("- 结论（统计版，修正 b4 的结论）：朴素环对 C1 碰撞伪造的接受率 ≈ 1"
          "（确定性漏洞的统计确认）；域嵌入修复 ≈ 0；重数伪造恒拒。"
          "B1 的诚实发现：码本内毒化下均值拖偏线性（+51/坐标 @10%）；"
          "**坐标中位数并不中和毒化**——幅度码本（abs 量化）的每坐标诚实分布高度双峰"
          "（每客户端的恒黑像素 → 码字 1；信号像素 → 触顶 511），中位秩在悬崖坐标上"
          "随参与集合变化跳变（机制为双峰悬崖；10 轮拖偏分布 178–334，中位数 256）——"
          "b4 的『中位数中和（85 vs 0）』结论是其码字全 1（退化量化）的 artifact，"
          "在此撤回；鲁棒聚合的正确设计（带符号码本 / 修剪均值 / 加权中位数）"
          "与格式证明的组合 = 未来工作；格式证明不防毒化（语义边界不变）。")

    pathlib.Path("results").mkdir(exist_ok=True)
    payload = {"n": M_CLIENTS, "dim": dim, "trials": ROUNDS, "mal_per_round": MAL_CNT,
               "agg_cancel_all": agg_ok_all,
               "A1": {"tests": a1_tests, "naive_accept": a1_naive,
                      "fixed_accept": a1_fixed},
               "A2": {"tests": a2_tests, "fixed_reject": a2_fixed},
               "B1": {"rounds": len(dev_mean_all),
                      "mean_dev_median": statistics.median(dev_mean_all),
                      "mean_dev_max": max(dev_mean_all),
                      "med_dev_median": statistics.median(dev_med_all),
                      "med_dev_max": max(dev_med_all)}}
    (pathlib.Path("results") / "e8_scale_attacks.json").write_text(
        json.dumps(payload, ensure_ascii=False, indent=1), encoding="utf-8")
    print("\nJSON：results/e8_scale_attacks.json")


if __name__ == "__main__":
    from resultrun import run_with_md
    run_with_md(main, "e8_scale_attacks.md")
