// ringlookup_tifs.rs — Compiled arithmetic core for NILSA over Z_{p^2} / F_{p^2} (zero-dependency Rust).
// Evaluates:
//   1) naive_ring   : Z_{p^2} rational sum (unsound, C1 collision baseline)
//   2) field_ident  : plaintext (a mod p, floor(a/p)) embedding into F_{p^2} (requires range proofs in-circuit)
//   3) nilsa_min    : minimal 2-constraint Teichmuller repair (w^p = w mod p^2, a = w + p*tau mod p^2)
//   4) nilsa_canon  : 3-constraint canonical-lift Teichmuller repair (w^p = w, tilde_tau^p = tilde_tau mod p^2, a = w + p*tilde_tau)
//   5) coord_split  : two independent F_{p^2} sub-lookups (sound only for Cartesian tables)
// Supports multi-challenge amplification kappa >= 1 (decomposition & constraints run ONCE; LogUp runs kappa times).

use std::io::{self, Read, Write};
use std::time::Instant;

const P: u64 = 2130706433; // 2^31 - 2^24 + 1 (KoalaBear)
const Q: u128 = (P as u128) * (P as u128);
const Q64: u64 = (P * P) as u64; // < 2^62

type F2 = (u64, u64);

#[inline(always)]
fn fp_mul(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % (P as u128)) as u64
}

fn fp_pow(mut a: u64, mut e: u64) -> u64 {
    let mut r: u64 = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = fp_mul(r, a);
        }
        a = fp_mul(a, a);
        e >>= 1;
    }
    r
}

fn fp_inv(a: u64) -> u64 {
    debug_assert!(a != 0);
    let (mut t, mut newt) = (0i128, 1i128);
    let (mut r, mut newr) = (P as i128, a as i128);
    while newr != 0 {
        let q = r / newr;
        let tt = t - q * newt;
        t = newt;
        newt = tt;
        let rr = r - q * newr;
        r = newr;
        newr = rr;
    }
    debug_assert_eq!(r, 1);
    ((t % P as i128) + P as i128) as u64 % P
}

fn find_nu() -> u64 {
    let e = (P - 1) / 2;
    let mut x: u64 = 2;
    while fp_pow(x, e) != P - 1 {
        x += 1;
    }
    x
}

#[inline(always)]
fn fp2_add(u: F2, v: F2) -> F2 {
    ((u.0 + v.0) % P, (u.1 + v.1) % P)
}

#[inline(always)]
fn fp2_neg(u: F2) -> F2 {
    ((P - u.0) % P, (P - u.1) % P)
}

#[inline(always)]
fn fp2_inv(u: F2, nu: u64) -> F2 {
    debug_assert!(nu <= 4);
    let den = ((u.0 as u128 * u.0 as u128 + 4 * (P as u128) * (P as u128)
        - nu as u128 * (u.1 as u128 * u.1 as u128)) % (P as u128)) as u64;
    let dinv = fp_inv(den);
    (fp_mul(u.0, dinv), fp_mul((P - u.1) % P, dinv))
}

#[inline(always)]
fn zn_mul(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % Q) as u64
}

fn zn_pow(mut a: u64, mut e: u64) -> u64 {
    let mut r: u64 = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = zn_mul(r, a);
        }
        a = zn_mul(a, a);
        e >>= 1;
    }
    r
}

fn zn_inv(a: u64) -> u64 {
    debug_assert!(a != 0);
    let (mut t, mut newt) = (0i128, 1i128);
    let (mut r, mut newr) = (Q as i128, a as i128);
    while newr != 0 {
        let q = r / newr;
        let tt = t - q * newt;
        t = newt;
        newt = tt;
        let rr = r - q * newr;
        r = newr;
        newr = rr;
    }
    debug_assert_eq!(r, 1);
    ((t % Q as i128) + Q as i128) as u64 % Q as u64
}

#[inline(always)]
fn teich_decompose_min(a: u64) -> (u64, u64) {
    let w = zn_pow(a, P);
    let diff = ((a as u128 + Q - w as u128) % Q) as u64;
    let tau = (diff / P) % P;
    (w, tau)
}

#[inline(always)]
fn teich_decompose_canon(a: u64) -> (u64, u64) {
    let (w, tau) = teich_decompose_min(a);
    let tilde_tau = zn_pow(tau, P); // canonical Teichmuller lift in W subset Z_{p^2}
    (w, tilde_tau)
}

#[inline(always)]
fn gamma_ident(a: u64) -> F2 {
    (a % P, (a / P) % P)
}

fn encode_queries(scheme: &str, queries: &[u64]) -> (Vec<F2>, Vec<(u64, u64)>) {
    let n = queries.len();
    let mut gammas = Vec::with_capacity(n);
    let mut witness = Vec::new();
    match scheme {
        "field_ident" | "coord_split" => {
            for &a in queries {
                gammas.push(gamma_ident(a));
            }
        }
        "nilsa_min" => {
            witness.reserve(n);
            for &a in queries {
                let (w, tau) = teich_decompose_min(a);
                witness.push((w, tau));
                gammas.push((w % P, tau));
            }
        }
        "nilsa_canon" => {
            witness.reserve(n);
            for &a in queries {
                let (w, tt) = teich_decompose_canon(a);
                witness.push((w, tt));
                gammas.push((w % P, tt % P));
            }
        }
        _ => panic!("unexpected field scheme"),
    }
    (gammas, witness)
}

fn lhs_from_gammas(scheme: &str, gammas: &[F2], z: F2, nu: u64) -> F2 {
    let mut acc: F2 = (0, 0);
    if scheme == "coord_split" {
        for &g in gammas {
            let dd_w = fp2_add(z, fp2_neg((g.0, 0)));
            acc = fp2_add(acc, fp2_inv(dd_w, nu));
            let dd_t = fp2_add(z, fp2_neg((g.1, 0)));
            acc = fp2_add(acc, fp2_inv(dd_t, nu));
        }
    } else {
        for &g in gammas {
            let dd = fp2_add(z, fp2_neg(g));
            acc = fp2_add(acc, fp2_inv(dd, nu));
        }
    }
    acc
}

fn rhs_from_claimed(scheme: &str, claimed: &[(u64, u64)], z: F2, nu: u64) -> F2 {
    let mut rhs: F2 = (0, 0);
    for &(v, m) in claimed {
        if scheme == "coord_split" {
            let g = gamma_ident(v);
            let iw = fp2_inv(fp2_add(z, fp2_neg((g.0, 0))), nu);
            let it = fp2_inv(fp2_add(z, fp2_neg((g.1, 0))), nu);
            let m_mod = m % P;
            rhs = fp2_add(rhs, (fp_mul(iw.0, m_mod), fp_mul(iw.1, m_mod)));
            rhs = fp2_add(rhs, (fp_mul(it.0, m_mod), fp_mul(it.1, m_mod)));
        } else {
            let g = if scheme == "nilsa_min" || scheme == "nilsa_canon" {
                let (w, tau) = teich_decompose_min(v);
                (w % P, tau)
            } else {
                gamma_ident(v)
            };
            let inv = fp2_inv(fp2_add(z, fp2_neg(g)), nu);
            let m_mod = m % P;
            rhs = fp2_add(rhs, (fp_mul(inv.0, m_mod), fp_mul(inv.1, m_mod)));
        }
    }
    rhs
}

fn honest_claim(queries: &[u64]) -> Vec<(u64, u64)> {
    let mut qs = queries.to_vec();
    qs.sort_unstable();
    let mut out: Vec<(u64, u64)> = Vec::new();
    for &a in &qs {
        if let Some(last) = out.last_mut() {
            if last.0 == a {
                last.1 += 1;
                continue;
            }
        }
        out.push((a, 1));
    }
    out
}

fn bench(scheme: &str, d: usize, kappa: usize, nu: u64) {
    let mut s: u64 = 0x9E3779B97F4A7C15;
    let mut nxt = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let table: Vec<u64> = (0..256).map(|_| nxt() % Q64).collect();
    let queries: Vec<u64> = (0..d).map(|_| table[(nxt() % 256) as usize]).collect();
    let claimed = honest_claim(&queries);
    let challenges: Vec<F2> = (0..kappa)
        .map(|k| ((P - 1 - (k as u64) * 17) % P, (13 + (k as u64) * 31) % P))
        .collect();

    let t0 = Instant::now();
    if scheme == "naive_ring" {
        let mut sink: u128 = 0;
        for k in 0..kappa {
            let z = (P - 1 - (k as u64) * 17) % Q64;
            let mut acc: u128 = 0;
            for &a in &queries {
                let dd = (z + Q64 - a % Q64) % Q64;
                if dd % P == 0 {
                    panic!("degenerate challenge");
                }
                acc = (acc + zn_inv(dd) as u128) % Q;
            }
            sink ^= acc;
        }
        std::hint::black_box(sink);
    } else {
        // Decompose ONCE, then evaluate LogUp LHS for kappa challenges
        let (gammas, witness) = encode_queries(scheme, &queries);
        let mut sink: u64 = 0;
        for &z in &challenges {
            let lhs = lhs_from_gammas(scheme, &gammas, z, nu);
            sink ^= lhs.0 ^ lhs.1;
        }
        std::hint::black_box((sink, witness.len()));
    }
    let t_prover = t0.elapsed().as_secs_f64() * 1000.0;

    // Verifier: constraints run ONCE (on witness pairs); LogUp checks run kappa times
    let t1 = Instant::now();
    let ok = if scheme == "naive_ring" {
        let mut all_ok = true;
        for k in 0..kappa {
            let z = (P - 1 - (k as u64) * 17) % Q64;
            let mut lhs: u128 = 0;
            for &a in &queries {
                let dd = (z + Q64 - a % Q64) % Q64;
                lhs = (lhs + zn_inv(dd) as u128) % Q;
            }
            let mut rhs: u128 = 0;
            for &(v, m) in &claimed {
                let dd = (z + Q64 - v % Q64) % Q64;
                let inv = zn_inv(dd) as u128;
                rhs = (rhs + inv * (m as u128)) % Q;
            }
            all_ok &= lhs == rhs;
        }
        all_ok
    } else {
        let (gammas, witness) = encode_queries(scheme, &queries);
        let mut all_ok = true;
        if scheme == "nilsa_min" {
            for (&(w, tau), &a) in witness.iter().zip(queries.iter()) {
                if zn_pow(w, P) != w || ((w as u128 + (P as u128) * (tau as u128)) % Q) as u64 != a {
                    all_ok = false;
                    break;
                }
            }
        } else if scheme == "nilsa_canon" {
            for (&(w, tt), &a) in witness.iter().zip(queries.iter()) {
                if zn_pow(w, P) != w
                    || zn_pow(tt, P) != tt
                    || ((w as u128 + (P as u128) * (tt as u128)) % Q) as u64 != a
                {
                    all_ok = false;
                    break;
                }
            }
        }
        if all_ok {
            for &z in &challenges {
                let lhs = lhs_from_gammas(scheme, &gammas, z, nu);
                let rhs = rhs_from_claimed(scheme, &claimed, z, nu);
                all_ok &= lhs == rhs;
            }
        }
        all_ok
    };
    let t_ver = t1.elapsed().as_secs_f64() * 1000.0;
    println!(
        "BENCH {} {} {} {:.3} {:.3} ok={}",
        scheme, d, kappa, t_prover, t_ver, ok as u8
    );
}

fn check(scheme: &str, nu: u64) {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let nums: Vec<u64> = input
        .split_whitespace()
        .map(|t| t.parse::<u64>().unwrap())
        .collect();
    let z0 = nums[0];
    let cn = nums[1] as usize;
    let mut claimed: Vec<(u64, u64)> = Vec::with_capacity(cn);
    for k in 0..cn {
        claimed.push((nums[2 + 2 * k], nums[3 + 2 * k]));
    }
    let qn = nums[2 + 2 * cn] as usize;
    let queries = nums[3 + 2 * cn..3 + 2 * cn + qn].to_vec();
    if scheme == "naive_ring" {
        let mut acc: u128 = 0;
        let mut degen = false;
        for &a in &queries {
            let dd = (z0 + Q64 - a % Q64) % Q64;
            if dd % P == 0 {
                degen = true;
            } else {
                acc = (acc + zn_inv(dd) as u128) % Q;
            }
        }
        let mut rhs: u128 = 0;
        for &(v, m) in &claimed {
            let dd = (z0 + Q64 - v % Q64) % Q64;
            if dd % P == 0 {
                degen = true;
            } else {
                rhs = (rhs + (zn_inv(dd) as u128) * (m as u128)) % Q;
            }
        }
        println!("CHECK {} ok={} lhs={}", scheme, (!degen && acc == rhs) as u8, acc);
    } else {
        let z = (z0 % P, 0u64);
        let (gammas, witness) = encode_queries(scheme, &queries);
        let mut ok = true;
        if scheme == "nilsa_min" {
            for (&(w, tau), &a) in witness.iter().zip(queries.iter()) {
                ok &= zn_pow(w, P) == w && ((w as u128 + (P as u128) * (tau as u128)) % Q) as u64 == a;
            }
        } else if scheme == "nilsa_canon" {
            for (&(w, tt), &a) in witness.iter().zip(queries.iter()) {
                ok &= zn_pow(w, P) == w
                    && zn_pow(tt, P) == tt
                    && ((w as u128 + (P as u128) * (tt as u128)) % Q) as u64 == a;
            }
        }
        let lhs = lhs_from_gammas(scheme, &gammas, z, nu);
        let rhs = rhs_from_claimed(scheme, &claimed, z, nu);
        ok &= lhs == rhs;
        println!("CHECK {} ok={} lhs={}_{}", scheme, ok as u8, lhs.0, lhs.1);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    const SCHEMES: [&str; 5] = ["naive_ring", "field_ident", "nilsa_min", "nilsa_canon", "coord_split"];
    let nu = find_nu();
    match args[1].as_str() {
        "bench" => {
            assert!(SCHEMES.contains(&args[2].as_str()), "unknown scheme");
            let d: usize = args[3].parse().unwrap();
            let kappa: usize = if args.len() > 4 { args[4].parse().unwrap() } else { 1 };
            bench(&args[2], d, kappa, nu);
        }
        "check" => {
            assert!(SCHEMES.contains(&args[2].as_str()), "unknown scheme");
            check(&args[2], nu);
        }
        _ => {
            eprintln!("usage: ringlookup_tifs bench <scheme> <d> [kappa] | check <scheme>");
            std::process::exit(2);
        }
    }
    let _ = io::stdout().flush();
}
