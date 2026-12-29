/* ringlookup_tifs.c — Zero-dependency C11 compiled core for NILSA over Z_{p^2} / F_{p^2}.
 * Bit-exact against both Python (python/e2_real.py) and Rust (core/ringlookup_tifs.rs).
 * Evaluates:
 *   naive_ring  : Z_{p^2} rational sum (unsound, Theorem 1 baseline)
 *   field_ident : plaintext (a mod p, floor(a/p)) embedding into F_{p^2}
 *   nilsa_min   : 2-constraint minimal Teichmuller repair (w^p=w mod p^2, a=w+p*tau mod p^2; 1 exp)
 *   nilsa_canon : 3-constraint canonical-lift Teichmuller repair (w^p=w, tt^p=tt, a=w+p*tt mod p^2; 2 exp)
 *   coord_split : two F_{p^2} sub-lookups (sound only for Cartesian tables)
 * Supports multi-challenge amplification kappa >= 1 (decomposition & constraints run ONCE; LogUp runs kappa times).
 */
#ifndef _WIN32
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#include <windows.h>
static double now_ms(void) {
    static LARGE_INTEGER freq = {0};
    LARGE_INTEGER t;
    if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&t);
    return (double)t.QuadPart * 1000.0 / (double)freq.QuadPart;
}
#else
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}
#endif

typedef unsigned __int128 u128;
typedef __int128 i128;

static const uint64_t P = 2130706433ULL; /* 2^31 - 2^24 + 1 (KoalaBear) */
static const uint64_t Q64 = 2130706433ULL * 2130706433ULL; /* < 2^62 */
static const u128 Q128 = (u128)2130706433ULL * (u128)2130706433ULL;

typedef struct { uint64_t a, b; } F2;
typedef struct { uint64_t v, m; } Claim;
typedef struct { uint64_t w, t; } Pair;

static inline uint64_t fp_mul(uint64_t a, uint64_t b) {
    return (uint64_t)(((u128)a * (u128)b) % P);
}

static uint64_t fp_pow(uint64_t a, uint64_t e) {
    uint64_t r = 1;
    while (e) {
        if (e & 1) r = fp_mul(r, a);
        a = fp_mul(a, a);
        e >>= 1;
    }
    return r;
}

static uint64_t fp_inv(uint64_t a) {
    i128 t = 0, newt = 1;
    i128 r = (i128)P, newr = (i128)a;
    while (newr != 0) {
        i128 q = r / newr;
        i128 tt = t - q * newt; t = newt; newt = tt;
        i128 rr = r - q * newr; r = newr; newr = rr;
    }
    i128 res = t % (i128)P;
    if (res < 0) res += (i128)P;
    return (uint64_t)res;
}

static uint64_t find_nu(void) {
    uint64_t e = (P - 1) / 2;
    uint64_t x = 2;
    while (fp_pow(x, e) != P - 1) x++;
    return x;
}

static inline F2 fp2_add(F2 u, F2 v) {
    uint64_t a = u.a + v.a; if (a >= P) a -= P;
    uint64_t b = u.b + v.b; if (b >= P) b -= P;
    return (F2){a, b};
}

static inline F2 fp2_sub(F2 u, F2 v) {
    uint64_t a = (u.a >= v.a) ? (u.a - v.a) : (u.a + P - v.a);
    uint64_t b = (u.b >= v.b) ? (u.b - v.b) : (u.b + P - v.b);
    return (F2){a, b};
}

static inline F2 fp2_inv(F2 u, uint64_t nu) {
    u128 num = (u128)u.a * (u128)u.a + (u128)4 * (u128)P * (u128)P
             - (u128)nu * ((u128)u.b * (u128)u.b);
    uint64_t den = (uint64_t)(num % P);
    uint64_t dinv = fp_inv(den);
    uint64_t nb = (u.b == 0) ? 0 : (P - u.b);
    return (F2){fp_mul(u.a, dinv), fp_mul(nb, dinv)};
}

static inline uint64_t zn_mul(uint64_t a, uint64_t b) {
    return (uint64_t)(((u128)a * (u128)b) % Q128);
}

static uint64_t zn_pow(uint64_t a, uint64_t e) {
    uint64_t r = 1;
    while (e) {
        if (e & 1) r = zn_mul(r, a);
        a = zn_mul(a, a);
        e >>= 1;
    }
    return r;
}

static uint64_t zn_inv(uint64_t a) {
    i128 t = 0, newt = 1;
    i128 r = (i128)Q128, newr = (i128)a;
    while (newr != 0) {
        i128 q = r / newr;
        i128 tt = t - q * newt; t = newt; newt = tt;
        i128 rr = r - q * newr; r = newr; newr = rr;
    }
    i128 res = t % (i128)Q128;
    if (res < 0) res += (i128)Q128;
    return (uint64_t)res;
}

static inline Pair teich_min(uint64_t a) {
    uint64_t w = zn_pow(a, P);
    uint64_t diff = (a >= w) ? (a - w) : (uint64_t)(((u128)a + Q128 - w) % Q128);
    uint64_t tau = (diff / P) % P;
    return (Pair){w, tau};
}

static inline Pair teich_canon(uint64_t a) {
    Pair p = teich_min(a);
    uint64_t tt = zn_pow(p.t, P);
    return (Pair){p.w, tt};
}

static inline F2 gamma_ident(uint64_t a) {
    return (F2){a % P, (a / P) % P};
}

static int cmp_u64(const void *x, const void *y) {
    uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y;
    return (a > b) - (a < b);
}

static size_t build_honest_claim(const uint64_t *queries, size_t d, Claim *out) {
    uint64_t *tmp = (uint64_t *)malloc(d * sizeof(uint64_t));
    memcpy(tmp, queries, d * sizeof(uint64_t));
    qsort(tmp, d, sizeof(uint64_t), cmp_u64);
    size_t n = 0;
    for (size_t i = 0; i < d; i++) {
        if (n > 0 && out[n - 1].v == tmp[i]) {
            out[n - 1].m++;
        } else {
            out[n].v = tmp[i];
            out[n].m = 1;
            n++;
        }
    }
    free(tmp);
    return n;
}

static F2 lhs_sum(const char *scheme, const F2 *gammas, size_t d, F2 z, uint64_t nu) {
    F2 acc = {0, 0};
    if (strcmp(scheme, "coord_split") == 0) {
        for (size_t i = 0; i < d; i++) {
            F2 gw = {gammas[i].a, 0};
            F2 gt = {gammas[i].b, 0};
            acc = fp2_add(acc, fp2_inv(fp2_sub(z, gw), nu));
            acc = fp2_add(acc, fp2_inv(fp2_sub(z, gt), nu));
        }
    } else {
        for (size_t i = 0; i < d; i++) {
            acc = fp2_add(acc, fp2_inv(fp2_sub(z, gammas[i]), nu));
        }
    }
    return acc;
}

static F2 rhs_sum(const char *scheme, const Claim *cl, size_t cn, F2 z, uint64_t nu) {
    F2 rhs = {0, 0};
    int is_split = (strcmp(scheme, "coord_split") == 0);
    int is_nilsa = (strncmp(scheme, "nilsa", 5) == 0);
    for (size_t i = 0; i < cn; i++) {
        uint64_t m_mod = cl[i].m % P;
        if (is_split) {
            F2 g = gamma_ident(cl[i].v);
            F2 iw = fp2_inv(fp2_sub(z, (F2){g.a, 0}), nu);
            F2 it = fp2_inv(fp2_sub(z, (F2){g.b, 0}), nu);
            rhs = fp2_add(rhs, (F2){fp_mul(iw.a, m_mod), fp_mul(iw.b, m_mod)});
            rhs = fp2_add(rhs, (F2){fp_mul(it.a, m_mod), fp_mul(it.b, m_mod)});
        } else {
            F2 g;
            if (is_nilsa) {
                Pair pr = teich_min(cl[i].v);
                g = (F2){pr.w % P, pr.t};
            } else {
                g = gamma_ident(cl[i].v);
            }
            F2 inv = fp2_inv(fp2_sub(z, g), nu);
            rhs = fp2_add(rhs, (F2){fp_mul(inv.a, m_mod), fp_mul(inv.b, m_mod)});
        }
    }
    return rhs;
}

static volatile uint64_t g_sink = 0;

static void run_bench(const char *scheme, size_t d, size_t kappa, uint64_t nu) {
    uint64_t s = 0x9E3779B97F4A7C15ULL;
    uint64_t table[256];
    for (int i = 0; i < 256; i++) {
        s ^= s << 13; s ^= s >> 7; s ^= s << 17;
        table[i] = s % Q64;
    }
    uint64_t *queries = (uint64_t *)malloc(d * sizeof(uint64_t));
    for (size_t i = 0; i < d; i++) {
        s ^= s << 13; s ^= s >> 7; s ^= s << 17;
        queries[i] = table[s & 255];
    }
    Claim *claimed = (Claim *)malloc(256 * sizeof(Claim));
    size_t cn = build_honest_claim(queries, d, claimed);
    F2 *chals = (F2 *)malloc(kappa * sizeof(F2));
    for (size_t k = 0; k < kappa; k++) {
        chals[k] = (F2){(P - 1 - (uint64_t)k * 17) % P, (13 + (uint64_t)k * 31) % P};
    }

    F2 *gammas = (F2 *)malloc(d * sizeof(F2));
    Pair *witness = (Pair *)malloc(d * sizeof(Pair));

    double t0 = now_ms();
    if (strcmp(scheme, "naive_ring") == 0) {
        uint64_t sink = 0;
        for (size_t k = 0; k < kappa; k++) {
            uint64_t z = (P - 1 - (uint64_t)k * 17) % Q64;
            u128 acc = 0;
            for (size_t i = 0; i < d; i++) {
                uint64_t a = queries[i] % Q64;
                uint64_t dd = (z >= a) ? (z - a) : (z + Q64 - a);
                acc = (acc + zn_inv(dd)) % Q128;
            }
            sink ^= (uint64_t)acc;
        }
        g_sink = sink;
    } else {
        int is_min = (strcmp(scheme, "nilsa_min") == 0);
        int is_canon = (strcmp(scheme, "nilsa_canon") == 0);
        for (size_t i = 0; i < d; i++) {
            if (is_min) {
                Pair pr = teich_min(queries[i]);
                witness[i] = pr;
                gammas[i] = (F2){pr.w % P, pr.t};
            } else if (is_canon) {
                Pair pr = teich_canon(queries[i]);
                witness[i] = pr;
                gammas[i] = (F2){pr.w % P, pr.t % P};
            } else {
                gammas[i] = gamma_ident(queries[i]);
            }
        }
        uint64_t sink = 0;
        for (size_t k = 0; k < kappa; k++) {
            F2 lhs = lhs_sum(scheme, gammas, d, chals[k], nu);
            sink ^= lhs.a ^ lhs.b;
        }
        g_sink = sink;
    }
    double t_prover = now_ms() - t0;

    double t1 = now_ms();
    int all_ok = 1;
    if (strcmp(scheme, "naive_ring") == 0) {
        for (size_t k = 0; k < kappa; k++) {
            uint64_t z = (P - 1 - (uint64_t)k * 17) % Q64;
            u128 lhs = 0, rhs = 0;
            for (size_t i = 0; i < d; i++) {
                uint64_t a = queries[i] % Q64;
                uint64_t dd = (z >= a) ? (z - a) : (z + Q64 - a);
                lhs = (lhs + zn_inv(dd)) % Q128;
            }
            for (size_t i = 0; i < cn; i++) {
                uint64_t v = claimed[i].v % Q64;
                uint64_t dd = (z >= v) ? (z - v) : (z + Q64 - v);
                rhs = (rhs + (u128)zn_inv(dd) * (u128)claimed[i].m) % Q128;
            }
            all_ok &= (lhs == rhs);
        }
    } else {
        int is_min = (strcmp(scheme, "nilsa_min") == 0);
        int is_canon = (strcmp(scheme, "nilsa_canon") == 0);
        if (is_min) {
            for (size_t i = 0; i < d; i++) {
                uint64_t w = witness[i].w, tau = witness[i].t;
                uint64_t rec = (uint64_t)(((u128)w + (u128)P * (u128)tau) % Q128);
                if (zn_pow(w, P) != w || rec != queries[i]) { all_ok = 0; break; }
            }
        } else if (is_canon) {
            for (size_t i = 0; i < d; i++) {
                uint64_t w = witness[i].w, tt = witness[i].t;
                uint64_t rec = (uint64_t)(((u128)w + (u128)P * (u128)tt) % Q128);
                if (zn_pow(w, P) != w || zn_pow(tt, P) != tt || rec != queries[i]) { all_ok = 0; break; }
            }
        }
        if (all_ok) {
            for (size_t k = 0; k < kappa; k++) {
                F2 lhs = lhs_sum(scheme, gammas, d, chals[k], nu);
                F2 rhs = rhs_sum(scheme, claimed, cn, chals[k], nu);
                all_ok &= (lhs.a == rhs.a && lhs.b == rhs.b);
            }
        }
    }
    double t_ver = now_ms() - t1;
    printf("BENCH %s %zu %zu %.3f %.3f ok=%d\n", scheme, d, kappa, t_prover, t_ver, all_ok);

    free(queries); free(claimed); free(chals); free(gammas); free(witness);
}

static void run_check(const char *scheme, uint64_t nu) {
    uint64_t z0;
    size_t cn, qn;
    if (scanf("%llu %zu", (unsigned long long *)&z0, &cn) != 2) exit(2);
    Claim *cl = (Claim *)malloc(cn * sizeof(Claim));
    for (size_t i = 0; i < cn; i++) {
        if (scanf("%llu %llu", (unsigned long long *)&cl[i].v, (unsigned long long *)&cl[i].m) != 2) exit(2);
    }
    if (scanf("%zu", &qn) != 1) exit(2);
    uint64_t *qs = (uint64_t *)malloc(qn * sizeof(uint64_t));
    for (size_t i = 0; i < qn; i++) {
        if (scanf("%llu", (unsigned long long *)&qs[i]) != 1) exit(2);
    }
    if (strcmp(scheme, "naive_ring") == 0) {
        u128 lhs = 0, rhs = 0;
        int degen = 0;
        for (size_t i = 0; i < qn; i++) {
            uint64_t a = qs[i] % Q64;
            uint64_t dd = (z0 >= a) ? (z0 - a) : (z0 + Q64 - a);
            if (dd % P == 0) degen = 1; else lhs = (lhs + zn_inv(dd)) % Q128;
        }
        for (size_t i = 0; i < cn; i++) {
            uint64_t v = cl[i].v % Q64;
            uint64_t dd = (z0 >= v) ? (z0 - v) : (z0 + Q64 - v);
            if (dd % P == 0) degen = 1; else rhs = (rhs + (u128)zn_inv(dd) * (u128)cl[i].m) % Q128;
        }
        printf("CHECK %s ok=%d lhs=%llu\n", scheme, (!degen && lhs == rhs) ? 1 : 0, (unsigned long long)lhs);
    } else {
        F2 *gammas = (F2 *)malloc(qn * sizeof(F2));
        int ok = 1;
        int is_min = (strcmp(scheme, "nilsa_min") == 0);
        int is_canon = (strcmp(scheme, "nilsa_canon") == 0);
        for (size_t i = 0; i < qn; i++) {
            if (is_min) {
                Pair pr = teich_min(qs[i]);
                ok &= (zn_pow(pr.w, P) == pr.w && (uint64_t)(((u128)pr.w + (u128)P * pr.t) % Q128) == qs[i]);
                gammas[i] = (F2){pr.w % P, pr.t};
            } else if (is_canon) {
                Pair pr = teich_canon(qs[i]);
                ok &= (zn_pow(pr.w, P) == pr.w && zn_pow(pr.t, P) == pr.t
                       && (uint64_t)(((u128)pr.w + (u128)P * pr.t) % Q128) == qs[i]);
                gammas[i] = (F2){pr.w % P, pr.t % P};
            } else {
                gammas[i] = gamma_ident(qs[i]);
            }
        }
        F2 z = {z0 % P, 0};
        F2 lhs = lhs_sum(scheme, gammas, qn, z, nu);
        F2 rhs = rhs_sum(scheme, cl, cn, z, nu);
        ok &= (lhs.a == rhs.a && lhs.b == rhs.b);
        printf("CHECK %s ok=%d lhs=%llu_%llu\n", scheme, ok, (unsigned long long)lhs.a, (unsigned long long)lhs.b);
        free(gammas);
    }
    free(cl); free(qs);
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    uint64_t nu = find_nu();
    if (strcmp(argv[1], "bench") == 0) {
        size_t d = (size_t)strtoull(argv[3], NULL, 10);
        size_t kappa = (argc > 4) ? (size_t)strtoull(argv[4], NULL, 10) : 1;
        run_bench(argv[2], d, kappa, nu);
    } else if (strcmp(argv[1], "check") == 0) {
        run_check(argv[2], nu);
    } else {
        return 2;
    }
    return 0;
}
