#!/usr/bin/env python3
"""E1：数据集获取（MNIST/CIFAR-10）+ 100 客户端量化 FL 基座。

数据源（直连尝试，失败则提示手动下载到 data/）：
  MNIST   https://ossci-datasets.s3.amazonaws.com/mnist/*.gz
  CIFAR-10 https://www.cs.toronto.edu/~kriz/cifar-10-binary.tar.gz（二进制版，纯 Python 可解析）
Shakespeare：引用路线（RoFL/ACORN 原文数字，脚注标明）。

FL 基座：N=100 客户端 IID 划分；本地模型 = 逻辑回归（下采样 14×14 → 197 维）；
每客户端 1 epoch；聚合走 Bonawitz 式成对掩码 mod 2^32（与 b4_fl_experiment 同构：
上传 = 码字 + f(s_c) − f(s_{c+1})，全员在线时严格相消；显式核对 聚合 == 明文和 mod 2^32）；
量化到 256 级奇数码本（level = |v|/SCALE·256，SCALE=2 → 码本覆盖 |v| ≤ 2，步长 1/128）。
掉线/恶意客户端攻防不在本脚本（见 b4_fl_experiment.py 的威胁模型评估）。

输出：results/e1_fl.md + results/e1_fl.json（Table II 的 FL 训练列填充值）。
用法：python -I -X utf8 e1_datasets.py
"""
import gzip
import json
import os
import pickle
import random
import sys
import tarfile
import time
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
MOD = 1 << 32
M_CLIENTS = 100
SCALE = 2.0   # 码本 level = |v|/SCALE·256（256 级奇数码本 1..511，覆盖 |v| ≤ 2）


def fetch(url, dst):
    if dst.exists() and dst.stat().st_size > 0:
        return True
    try:
        dst.parent.mkdir(parents=True, exist_ok=True)
        urllib.request.urlretrieve(url, dst)
        return dst.stat().st_size > 0
    except Exception as e:
        print(f"  下载失败 {url}: {type(e).__name__}")
        return False


def get_mnist():
    base = "https://ossci-datasets.s3.amazonaws.com/mnist/"
    files = ["train-images-idx3-ubyte.gz", "train-labels-idx1-ubyte.gz",
             "t10k-images-idx3-ubyte.gz", "t10k-labels-idx1-ubyte.gz"]
    ok = all(fetch(base + f, DATA / f) for f in files)
    if not ok:
        return None
    path = DATA / files[0]
    with gzip.open(path, "rb") as f:
        data = f.read()
    n = int.from_bytes(data[4:8], "big")
    rows = int.from_bytes(data[8:12], "big")
    cols = int.from_bytes(data[12:16], "big")
    imgs = []
    off = 16
    for i in range(n):               # 14×14 下采样（2×2 块均值）
        px = data[off + i * rows * cols: off + (i + 1) * rows * cols]
        small = [sum(px[(r2 * 2 + r) * cols + (c * 2 + cc)] for r in range(2) for cc in range(2)) // 4
                 for r2 in range(rows // 2) for c in range(cols // 2)]
        imgs.append(small)
    with gzip.open(DATA / files[1], "rb") as f:
        lab = f.read()
    labels = [lab[8 + i] for i in range(n)]
    return imgs, labels


def get_cifar():
    """二进制版（纯 Python 可解析）：每记录 1 字节标签 + 3072 字节像素。"""
    url = "https://www.cs.toronto.edu/~kriz/cifar-10-binary.tar.gz"
    dst = DATA / "cifar-10-binary.tar.gz"
    if not fetch(url, dst):
        return None
    with tarfile.open(dst, "r:gz") as tf:
        member = next(m for m in tf.getmembers() if m.name.endswith("data_batch_1.bin"))
        fsrc = tf.extractfile(member)
        buf = fsrc.read()
    n_rec = len(buf) // 3073
    imgs, labels = [], []
    for i in range(min(n_rec, 2000)):     # 取前 2000 张控时
        base = i * 3073
        labels.append(buf[base])
        px = buf[base + 1: base + 3073]   # 32×32×3 通道交织（R,G,B 逐平面）
        gray = [(px[j] + px[1024 + j] + px[2048 + j]) // 3 for j in range(1024)]
        small = [sum(gray[(r2 + rr) * 32 + c * 2 + cc] for rr in range(2) for cc in range(2)) // 4
                 for r2 in range(16) for c in range(16)]
        imgs.append(small)                # 16×16 = 256 维
    return imgs, labels


def fl_round(imgs, labels, seed=0):
    """N=100 客户端 IID 划分 + 本地 1 epoch 逻辑回归 + 成对掩码聚合。计时返回。"""
    rng = random.Random(seed)
    n = len(imgs)
    idx = list(range(n))
    rng.shuffle(idx)
    per = n // M_CLIENTS
    parts = [idx[i * per:(i + 1) * per] for i in range(M_CLIENTS)]
    dim = len(imgs[0]) + 1
    t0 = time.perf_counter()
    updates = []
    for cid in range(M_CLIENTS):
        w = [0.0] * dim
        for i in parts[cid]:
            x = imgs[i] + [1.0]
            z = sum(wi * xi for wi, xi in zip(w, x))
            p = 1 / (1 + pow(2.718281828, -min(max(z, -30), 30)))
            y = 1 if labels[i] > 4 else 0      # 二值化任务
            g = p - y
            for k in range(dim):
                w[k] -= lr_g(g) * x[k]         # 逻辑回归梯度：(p−y)·x_k
        updates.append([max(0, min(255, int(abs(v) / SCALE * 256))) * 2 + 1 for v in w])
    t_train = time.perf_counter() - t0
    # Bonawitz 式成对掩码 mod 2^32（与 b4_fl_experiment 同构）：m_c = f(s_c) − f(s_{c+1})
    s = [rng.getrandbits(32) for _ in range(M_CLIENTS)]
    ups = []
    for cid in range(M_CLIENTS):
        nxt = s[(cid + 1) % M_CLIENTS]
        row = []
        for j in range(dim):
            m1 = s[cid] ^ (s[cid] >> 3) ^ (j * 2654435761 % MOD)
            m2 = nxt ^ (nxt >> 3) ^ (j * 2654435761 % MOD)
            row.append((updates[cid][j] + m1 - m2) & MASK32())
        ups.append(row)
    agg = [0] * dim
    for u in ups:
        for j in range(dim):
            agg[j] = (agg[j] + u[j]) & MASK32()
    plain_sum = [sum(u[j] for u in updates) & MASK32() for j in range(dim)]
    cancel_ok = (agg == plain_sum)
    codes_distinct = len({c for u in updates for c in u})
    return t_train, dim, agg, len(ups), cancel_ok, codes_distinct


def MASK32():
    return (1 << 32) - 1


def lr_g(g):
    return 0.1 * g


def main():
    print("# E1 数据集与 FL 基座\n")
    res = {}
    print("## 1. 数据集下载尝试\n")
    m = get_mnist()
    print(f"- MNIST：{'✓ 已下载并下采样 14×14' if m else '✗ 下载失败——请手动下载四个 .gz 到 data/ 后重跑'}")
    c = get_cifar()
    print(f"- CIFAR-10：{'✓ 已下载并下采样 16×16 灰度' if c else '✗ 下载失败——请手动下载 tar.gz 到 data/ 后重跑'}")
    print("- Shakespeare：引用路线（RoFL/ACORN 原文数字，脚注 derived from）\n")

    print(f"## 2. FL 基座（N = {M_CLIENTS} 客户端，全员在线；掉线/恶意攻防见 b4_fl_experiment.py）\n")
    for name, ds in [("MNIST", m), ("CIFAR-10", c)]:
        if ds is None:
            print(f"- {name}：数据缺失，FL 训练列保持 E1-pending")
            res[name] = None
            continue
        imgs, labels = ds
        t_train, dim, agg, non, cancel_ok, n_codes = fl_round(imgs, labels)
        res[name] = {"train_s_per_round": round(t_train, 2), "dim": dim,
                     "clients_online": non, "mask_cancel": cancel_ok,
                     "distinct_codes": n_codes}
        print(f"- {name}：{len(imgs)} 样本 → {M_CLIENTS} 客户端，每轮训练 {t_train:.2f}s，"
              f"维度 {dim}，在线 {non}/{M_CLIENTS}")
        print(f"- {name}：掩码相消核对（聚合 == 明文和 mod 2^32）：{cancel_ok}；"
              f"码字 distinct {n_codes}/256（奇数码本）")
    print()
    print("## 3. Table II FL-训练列（回填值）\n")
    v = res.get("MNIST")
    print(f"- MNIST（d=19000）：FL 训练实测 {v['train_s_per_round']}s/轮"
          f"（{v['clients_online']}/{M_CLIENTS} 在线，14×14 下采样模型——如实标注）" if v
          else "- MNIST（d=19000）：数据缺失")
    v = res.get("CIFAR-10")
    print(f"- CIFAR-10 S（d=62000）：FL 训练实测 {v['train_s_per_round']}s/轮"
          f"（{v['clients_online']}/{M_CLIENTS} 在线，16×16 下采样模型——如实标注）" if v
          else "- CIFAR-10 S（d=62000）：数据缺失")
    print("- CIFAR-10 L（d=273000）：n/a（未实测该规模模型）")
    print("- Shakespeare（d=818000）：引用路线")

    out = {"mnist": bool(m), "cifar": bool(c),
           "fl": {k: v for k, v in res.items() if v}}
    (Path("results")).mkdir(exist_ok=True)
    (Path("results/e1_fl.json")).write_text(json.dumps(out, indent=1), encoding="utf-8")
    print("\nJSON：results/e1_fl.json")
    print("MD：results/e1_fl.md（随本次运行再生）")


if __name__ == "__main__":
    # stdout 同步写入 results/e1_fl.md（docstring 所述输出成真；A3 修复）
    import pathlib

    class _Tee:
        def __init__(self, *streams):
            self.streams = streams

        def write(self, s):
            for st in self.streams:
                st.write(s)
            return len(s)

        def flush(self):
            for st in self.streams:
                st.flush()

    _out = pathlib.Path("results")
    _out.mkdir(exist_ok=True)
    _f = open(_out / "e1_fl.md", "w", encoding="utf-8", newline="\n")
    sys.stdout = _Tee(sys.__stdout__, _f)
    try:
        main()
        sys.stdout.flush()
    finally:
        sys.stdout = sys.__stdout__
        _f.close()
