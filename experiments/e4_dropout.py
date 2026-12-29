#!/usr/bin/env python3
"""E4：掉线实验——100 客户端成对掩码聚合 + Shamir 掉线重建（Bonawitz CCS'17 协议 2-3 的 toy 级）。

设计（对齐 Bonawitz arXiv v1 的成对掩码 + 秘密分享结构，PRG 版）：
  - 掩码：成对种子 seed_{u,w} = 32-bit（有序对一个，u 随机采样并交换给 w）；
    每坐标掩码 = f(seed, j)（PRF，与 b4_fl_experiment 同式）；成对掩码
    p_{u,w}[j] = f(seed_{u,w}, j) − f(seed_{w,u}, j)；
    upload_u[j] = codes_u[j] + Σ_w p_{u,w}[j] (mod 2^32)——全员在时严格相消（p 斜对称）。
  - SS 轮（上传前，全员在线）：每个客户端把自己的 99 个出边种子逐个按 (t=10, n=100)
    Shamir 分享于 GF(2^61−1)（Mersenne 素数），每持有人一份（8B/份）。
  - 掉线轮：掉线者 upload 缺失 + 其份额已在上轮送达；服务器从 ≥ t=10 份存活份额
    Lagrange 重建掉线者的出边种子 → 补服务器侧掩码；存活者发自身侧修正 δ_u
    （其对掉线者的 PRF 掩码和，dim×4B）；聚合 = Σ存活上传 − Σδ_u + Σ重建掩码
    == 存活者明文和 mod 2^32。
指标（掉线率 d ∈ {0,10,30,50,90,95}% × 3 轮随机掉线集）：
  重建成功率、聚合正确性、每轮总通信字节（上传 + SS 分享 + 修正）。
诚实边界：PRF 为 toy（非 AES-PRG）；Shamir 用 GF(2^61−1) 整值（真实协议按字节 GF(2^8)）；
种子 32-bit（真实协议 128-bit PRG key）；隐私不重证（引 Bonawitz）。

用法：python -I -X utf8 e4_dropout.py
"""
import json
import pathlib
import random
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "python"))

MOD = 1 << 32
P = (1 << 61) - 1          # Mersenne 素数 2^61−1，Shamir 域
T = 10                     # Shamir 阈值
N = 100
DIM = 197
ROUNDS = 3
RATES = [0, 10, 30, 50, 90, 95]
CODEBOOK = list(range(1, 512, 2))


def prf(seed, j):
    return (seed ^ (seed >> 3) ^ (j * 2654435761 % MOD)) & (MOD - 1)


def shamir_split(secret, holder_ids, rng):
    """(T, len(holder_ids))-Shamir 于 GF(P)：f(x) = secret + Σ_{l=1..T-1} a_l x^l。
    holder_ids 必须 ≥ 1（x=0 即秘密本身，不可作为持有点）。"""
    coeffs = [secret] + [rng.randrange(P) for _ in range(T - 1)]
    shares = {}
    for j in holder_ids:
        acc = 0
        for l in range(T - 1, -1, -1):
            acc = (acc * j + coeffs[l]) % P
        shares[j] = acc
    return shares


def lagrange_zero(points):
    """points: [(x, y)]，|points| = t → f(0) mod P。"""
    sec = 0
    for i, (xi, yi) in enumerate(points):
        num, den = 1, 1
        for l, (xl, _) in enumerate(points):
            if l == i:
                continue
            num = (num * xl) % P
            den = (den * (xl - xi)) % P
        lam = num * pow(den, P - 2, P) % P
        sec = (sec + yi * lam) % P
    return sec


def main():
    import svgcharts
    rng = random.Random(2026)
    print(f"# E4 掉线实验：{N} 客户端成对掩码聚合 + Shamir(t={T}) 掉线重建\n")
    print(f"参数：dim={DIM}（e1 的 MNIST 玩具模型维度），种子 32-bit，"
          f"Shamir 于 GF(2^61−1)，每率 {ROUNDS} 轮随机掉线集。\n")

    results = {}
    comm_curve = []
    ok_all = True
    for rate in RATES:
        n_drop = round(rate / 100 * N)
        succ = 0
        correct = 0
        recon_cnt = 0
        comm = 0
        for rd in range(ROUNDS):
            # ---- SS 轮（全员在线）：成对种子 + 分享 ----
            seeds = {}
            for u in range(N):
                for w in range(N):
                    if u != w:
                        seeds[(u, w)] = rng.getrandbits(32)
            sharebooks = {}
            for u in range(N):
                myseeds = {w: seeds[(u, w)] for w in range(N) if w != u}
                holders = [j + 1 for j in range(N)]   # 持有点 1..100（避开 x=0）
                sharebooks[u] = {}
                for w, s in myseeds.items():
                    # 键 = 持有人客户端号；值 = 该持有人在持有点 j+1 处的份额
                    sharebooks[u][w] = {j: v for j, v in zip(range(N), shamir_split(s, holders, rng).values())}
            comm += N * (N - 1) * N * 8          # SS 分享字节：每客户端 99 种子 × 100 持有人 × 8B

            # ---- 上传轮（掉线发生）----
            drop = set(rng.sample(range(N), n_drop))
            surv = [u for u in range(N) if u not in drop]
            codes = {}
            for u in range(N):
                codes[u] = [rng.choice(CODEBOOK) for _ in range(DIM)]
            uploads = {}
            for u in surv:
                row = []
                for j in range(DIM):
                    m = codes[u][j]
                    for w in range(N):
                        if w != u:
                            m += prf(seeds[(u, w)], j) - prf(seeds[(w, u)], j)
                    row.append(m % MOD)
                uploads[u] = row
            comm += len(surv) * DIM * 4

            # ---- 服务器重建 + 存活者修正 ----
            reseed = {}
            failed = False
            for w in drop:
                for u in surv:
                    pts = [(j + 1, sharebooks[w][u][j]) for j in surv]
                    if len(pts) < T:
                        failed = True
                        break
                    reseed[(w, u)] = lagrange_zero(pts[:T])
                    recon_cnt += 1
                if failed:
                    break
            if failed:
                continue
            # 存活者修正 δ_u[j] = Σ_{w∈D} f(seed_{u,w}, j)（自身侧，掩码对掉线者不再相消）
            delta = {}
            for u in surv:
                delta[u] = []
                for j in range(DIM):
                    s = 0
                    for w in drop:
                        s += prf(seeds[(u, w)], j)
                    delta[u].append(s % MOD)
            comm += len(surv) * DIM * 4
            # 服务器侧重建掩码：Σ_{w∈D} f(s_{w,u}^rec, j)
            recon_mask = [[0] * DIM for _ in range(len(surv))]
            for w in drop:
                for ui, u in enumerate(surv):
                    for j in range(DIM):
                        recon_mask[ui][j] += prf(reseed[(w, u)], j)

            # ---- 聚合与核对 ----
            agg = [0] * DIM
            for u in surv:
                for j in range(DIM):
                    agg[j] = (agg[j] + uploads[u][j]) % MOD
            for ui, u in enumerate(surv):
                for j in range(DIM):
                    agg[j] = (agg[j] - delta[u][j]) % MOD
            for ui in range(len(surv)):
                for j in range(DIM):
                    agg[j] = (agg[j] + recon_mask[ui][j]) % MOD
            plain = [sum(codes[u][j] for u in surv) % MOD for j in range(DIM)]
            ok = (agg == plain)
            correct += ok
            succ += 1
        ok_all &= (succ > 0 and correct == succ)
        results[str(rate)] = {
            "rounds": ROUNDS, "recon_success_rounds": succ,
            "aggregate_correct_rounds": correct,
            "server_reconstructions_per_round": recon_cnt // ROUNDS,
            "comm_bytes_per_round": comm // ROUNDS,
        }
        comm_curve.append((rate, comm // ROUNDS))
        print(f"- 掉线率 {rate}%（每轮掉 {n_drop}）：重建成功 {succ}/{ROUNDS} 轮，"
              f"聚合 == 存活者明文和：{correct}/{succ} 轮，"
              f"服务器重建 {recon_cnt // ROUNDS} 次/轮，通信 {comm // ROUNDS} B/轮")

    print()
    d30 = comm_curve[2]
    print(f"- 结论：掉线率 ≤ 90%（= n − t）时重建与聚合全部成功；95% 低于阈值 t={T}，轮失败"
          f"（与 Bonawitz 的 1/3 掉线容忍同一机制的 toy 版）。通信 = SS 分享 "
          f"{N * (N - 1) * N * 8} B/轮（与维度无关）+ 上传/修正（∝ dim）；"
          f"toy 维度 197 下 SS 轮主导（占 {N * (N - 1) * N * 8}/{d30[1]}）。")
    pathlib.Path("results").mkdir(exist_ok=True)
    pathlib.Path("results/fig").mkdir(exist_ok=True)
    svgcharts.line_chart(
        "results/fig/e4_dropout_comm.svg", [("每轮总通信字节", comm_curve)],
        title="E4：掉线率 vs 每轮总通信（SS 分享 + 上传 + 修正）",
        xlabel="掉线率 (%)", ylabel="bytes / round")
    print("- 图：results/fig/e4_dropout_comm.svg")

    payload = {"n": N, "t": T, "dim": DIM, "rounds_per_rate": ROUNDS,
               "rates": RATES, "results": results,
               "all_ok": ok_all}
    (pathlib.Path("results") / "e4_dropout.json").write_text(
        json.dumps(payload, ensure_ascii=False, indent=1), encoding="utf-8")
    print("\nJSON：results/e4_dropout.json")


if __name__ == "__main__":
    from resultrun import run_with_md
    run_with_md(main, "e4_dropout.md")
