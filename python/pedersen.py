#!/usr/bin/env python3
"""pedersen.py：Ed25519 群上的 Pedersen 向量承诺（纯 Python，零依赖，R6 三门槛之②）。

群：twisted Edwards（a=−1）curve25519，域 p = 2^255−19，群阶 l ≈ 2^252 → **128-bit DLP**
（与 ACORN 的 curve25519 同安全级——derived-numbers.md §1）。
实现：RFC 8032 §5.1 编码/解码 + extended 坐标 (X:Y:Z:T) 统一加法公式；
基点 B = 标准基点；生成元族 G_i 与盲化点 H = hash-to-point（SHA-512 try-and-increment
+ 去掉余因子 8）——无 trapdoor 的 nothing-up-my-sleeve 派生，绑定于 DLP。

承诺语义（协议层，对应 proofs/c3_repair.md「协议形式化与代价核算」的分块语义）：
  chunk 承诺 C = Σ_k m_k·G_k + r·H（每 chunk ≤ CHUNK_SCALARS 个标量，r ←Z_l）；
  完美隐藏（r 均匀 ⟹ C 均匀）、计算绑定（不知 G_k 间关系，DLP 假设）。
  chunk 内绑定即协议绑定（分块与 char-2 N<p 分块同构）。

自检：RFC 8032 测试 1/2 的公钥向量（标量乘 + 编码正确性）。

用法：import pedersen as PD；PD.self_test() 必须全过后方可使用。
"""
import hashlib

# ---------- 域与曲线参数 ----------

P = (1 << 255) - 19
L = (1 << 252) + 27742317777372353535851937790883648493
D = (-121665 * pow(121666, P - 2, P)) % P
SQRT_M1 = pow(2, (P - 1) // 4, P)

BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
BY = 46316835694926478169428394003475163141307993866256225615783033603165251855960


def fp_inv(a):
    return pow(a, P - 2, P)


# ---------- extended 坐标点运算（统一加法，RFC 8032 §5.1.4） ----------

PT0 = (0, 1, 1, 0)   # 单位点 (0:1:1:0)


def pt_add(p1, p2):
    X1, Y1, Z1, T1 = p1
    X2, Y2, Z2, T2 = p2
    A = (Y1 - X1) * (Y2 - X2) % P
    B = (Y1 + X1) * (Y2 + X2) % P
    C = 2 * T1 * T2 * D % P
    Dd = 2 * Z1 * Z2 % P
    E = (B - A) % P
    F = (Dd - C) % P
    G = (Dd + C) % P
    H = (A + B) % P
    return (E * F % P, G * H % P, F * G % P, E * H % P)


def pt_double(p1):
    return pt_add(p1, p1)   # 慢 2× 但公式唯一，降低公式错误风险


def pt_mul(s, pt):
    r = PT0
    b = pt
    while s:
        if s & 1:
            r = pt_add(r, b)
        b = pt_double(b)
        s >>= 1
    return r


def pt_encode(p1):
    X, Y, Z, T = p1
    zinv = fp_inv(Z)
    x = X * zinv % P
    y = Y * zinv % P
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


def pt_decompress(b32):
    y = int.from_bytes(b32, "little")
    sign = (y >> 255) & 1
    y &= (1 << 255) - 1
    if y >= P:
        return None
    # x² = (y²−1)/(d·y²+1)
    u = (y * y - 1) % P
    v = (D * y * y + 1) % P
    x2 = u * fp_inv(v) % P
    x = pow(x2, (P + 3) // 8, P)
    if x * x % P != x2:
        x = x * SQRT_M1 % P
    if x * x % P != x2:
        return None
    if (x & 1) != sign:
        x = P - x
    return (x, y, 1, x * y % P)


def pt_is_on_curve(p1):
    X, Y, Z, T = p1
    # −X²+Y² = Z² + d·T²（afine 检查）
    lhs = (Y * Y - X * X) % P
    rhs = (Z * Z + D * T * T) % P
    return lhs == rhs


def hash_to_point(tag):
    """SHA-512 try-and-increment → 8·(decompressed) = 阶 l 点。"""
    for ctr in range(1000):
        h = hashlib.sha512(tag + ctr.to_bytes(4, "little")).digest()[:32]
        pt = pt_decompress(h)
        if pt is not None and pt[2] != 0:
            return pt_mul(8, pt)   # 去余因子 → 阶 l（或单位点）
    raise RuntimeError("hash_to_point: 1000 次未成功（不可能）")


# ---------- 生成元族与承诺 ----------

GEN_N = 1024          # 每 chunk 的生成元池（1024 标量 = 512 对 (ω,τ)）
GENS = None
H_PT = None


def init_gens():
    global GENS, H_PT
    if GENS is None:
        GENS = [hash_to_point(b"zkp-ringlookup/gen/" + i.to_bytes(4, "little"))
                for i in range(GEN_N)]
        H_PT = hash_to_point(b"zkp-ringlookup/H")


def commit(scalars, r):
    """C = Σ m_k·G_k + r·H。len(scalars) ≤ GEN_N。返回编码 32B。（朴素版，供交叉核对）"""
    init_gens()
    assert len(scalars) <= GEN_N
    acc = PT0
    for m, g in zip(scalars, GENS):
        if m:
            acc = pt_add(acc, pt_mul(m % L, g))
    acc = pt_add(acc, pt_mul(r % L, H_PT))
    return pt_encode(acc)


def msm(scalars):
    """Pippenger 桶法 MSM（w=8 位窗，32 窗）：Σ m_k·G_k。与 commit 的朴素版交叉核对。"""
    init_gens()
    n = len(scalars)
    assert n <= GEN_N
    W = 8
    NW = (L.bit_length() + W - 1) // W      # 32 窗
    buckets = [[PT0] * 256 for _ in range(NW)]
    for m, g in zip(scalars, GENS[:n]):
        m %= L
        if m == 0:
            continue
        for j in range(NW):
            idx = (m >> (W * j)) & 0xFF
            if idx:
                buckets[j][idx] = pt_add(buckets[j][idx], g)
    total = PT0
    for j in range(NW):
        acc = PT0
        run = PT0
        for idx in range(255, 0, -1):
            run = pt_add(run, buckets[j][idx])
            acc = pt_add(acc, run)
        total = pt_add(total, pt_mul(1 << (W * j), acc))
    return total


def commit_msm(scalars, r):
    """commit 的 Pippenger 版（计时用）；与 commit 朴素版语义相同。"""
    return pt_encode(pt_add(msm(scalars), pt_mul(r % L, H_PT)))


# ---------- RFC 8032 自检（仅标量乘 + 编码路径） ----------

def _clamp(secret32):
    h = hashlib.sha512(secret32).digest()
    s = int.from_bytes(h[:32], "little")
    s &= (1 << 254) - 8
    s |= (1 << 254)
    return s


def self_test():
    """RFC 8032 §7 测试 1/2 公钥向量。返回 (ok, 详情)。"""
    vectors = [
        ("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
         "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"),
        ("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
         "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"),
    ]
    B = (BX % P, BY % P, 1, BX * BY % P)
    for sk_hex, pk_hex in vectors:
        s = _clamp(bytes.fromhex(sk_hex))
        pk = pt_encode(pt_mul(s, B)).hex()
        if pk != pk_hex:
            return False, f"RFC8032 向量失败: {sk_hex[:8]}… → {pk[:16]}… ≠ {pk_hex[:16]}…"
    # 曲线检查 + 单位点
    if not pt_is_on_curve(pt_mul(7, B)):
        return False, "标量乘后不在曲线上"
    return True, "RFC 8032 测试 1/2 公钥 ✓ + 曲线方程 ✓"


if __name__ == "__main__":
    ok, detail = self_test()
    print("pedersen.self_test:", "PASS" if ok else "FAIL", "-", detail)
    if not ok:
        raise SystemExit(1)
