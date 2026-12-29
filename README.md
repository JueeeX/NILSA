# NILSA: Verifiable Secure Aggregation via Sound Lookup Arguments over Rings with Nilpotents

Official research artifact accompanying the paper:

> **NILSA: Verifiable Secure Aggregation via Sound Lookup Arguments over Rings with Nilpotents**

This repository provides the zero-dependency Python reference implementation, bit-exact compiled C11 and Rust algebraic IOP cores, Lean 4.36 core-library formalization, reproducible experiment drivers, and archived JSON logs backing every theorem audit, table, and figure in the paper and its Supplementary Material.

> **Security & Scope Notice (Research Prototype)**  
> The executable Python/C11/Rust harness implements the exact algebraic prover/verifier, $\kappa$-challenge Fiat–Shamir server-beacon derivation, Ed25519 Pedersen commitments, Shamir dropout recovery over $\mathrm{GF}(2^{61}-1)$, and homomorphic aggregate input-mask consistency check via a **non-zero-knowledge commit-and-open audit harness**. Client privacy and $O(\kappa \log^2 d)$ succinct verification come from compiling the single-ring $\mathrm{GR}(p^2, 2)$ IOP with a hiding Galois-ring polynomial commitment scheme (Section VI-B of the paper), which is not implemented as a production SNARK here. This code is **not constant-time, not audited for side channels, and must not be deployed in production**.

---

## Repository Layout

```text
NILSA/
├── core/                         # Zero-dependency compiled algebraic IOP cores (128-bit limbs)
│   ├── ringlookup_tifs.c         # C11 core: 5 schemes x kappa in {1, 4, 5}
│   └── ringlookup_tifs.rs        # Rust 2021 core: 5 schemes x kappa >= 1
├── lean/                         # Lean 4.36 formalization (zero Mathlib; propext & Quot.sound only)
│   ├── RingLookup.lean           # Machine-checked kernels for Theorems 1–2 & Lemmas S3–S6
│   ├── lakefile.lean
│   ├── lake-manifest.json
│   └── lean-toolchain
├── python/                       # Pure-Python stdlib reference stack (zero third-party deps)
│   ├── ringlib.py                # 122-ring finite commutative ring library & audit engine
│   ├── pedersen.py               # Ed25519 (RFC 8032 extended coords) + Pippenger bucket MSM
│   ├── e2_real.py                # Reference Z_{p^2} / F_{p^2} lookup schemes at KoalaBear p
│   ├── e1_datasets.py            # MNIST / CIFAR-10 downloader & binary parser
│   ├── resultrun.py              # Tee runner utility
│   └── svgcharts.py              # Minimal zero-dependency SVG helper
├── experiments/                  # Reproducible experiment drivers
│   ├── run_quick_verify.py       # Fast (<10 s) offline verification & 3-way bitwise check
│   ├── run_compiled_bench.py     # Compiled Rust & C11 3-run median benchmarks (Table IV, Table S2)
│   ├── run_fl_collision.py       # Unified Z_{p^2} FL training, stealthy Thm. 1 attack & A6 (Table VII, Fig. 4)
│   ├── run_e12_clean.py          # Clean finalized round timing kappa=1 vs kappa=4 (Fig. 2e)
│   ├── ring_lookup_audit.py      # Initial 17-ring exhaustive lookup audit
│   ├── b2_invariants.py          # Theorem 2 exact partition & count-shift verification
│   ├── c5_multidigit.py          # Higher-nilpotency e >= 3 separation (Supplementary §S4)
│   ├── e4_dropout.py             # Shamir GF(2^61-1) dropout recovery sweep (up to 90% / 95%)
│   ├── e5_bytes.py               # Communication breakdown accounting (Table S3)
│   ├── e6_soundness_scan.py      # Exact p=37 small-field soundness enumeration (Fig. 3b)
│   ├── e7_scaling.py             # Pure-Python reference scaling baseline (d <= 818k)
│   ├── e8_scale_attacks.py       # 100-trial statistical attack–defense probes (Table VI, Fig. 3)
│   ├── e9_ops.py                 # Algebraic operation & constraint accounting (Table II, Fig. 2d)
│   ├── e10_commit.py             # Serial Ed25519 Pedersen chunk-MSM benchmarks
│   └── e13_parallel.py           # 16-process parallel chunk-MSM speedup (Fig. 2f)
├── results/                      # Archived JSON logs backing every claim in the paper
├── Makefile                      # Cross-platform C11 / Rust build & verification targets
└── LICENSE                       # MIT License
```

---

## Quick Start

### Prerequisites
- **Python 3.10+** (standard library only; no `pip install` required)
- **C11 compiler** (`gcc` with `__int128` support) and/or **Rust** (`rustc`, edition 2021)
- *(Optional)* **Lean 4.36.0** (`lake`) to re-check `lean/RingLookup.lean`

### 1. Build Compiled Cores & Run Fast Verification (< 10 s, Offline)

```bash
# Compile both C11 and Rust cores into bin/
make all

# Or compile manually without make:
mkdir -p bin
gcc -O3 -std=c11 -march=native core/ringlookup_tifs.c -o bin/ringlookup_tifs_c
rustc -O --edition 2021 -C target-cpu=native core/ringlookup_tifs.rs -o bin/ringlookup_tifs_rs

# Run the fast 5-part verification suite (RFC 8032, 3-way Python==Rust==C11, Z_{2^32}, small rings, JSONs)
python3 experiments/run_quick_verify.py
```

### 2. Re-check Lean 4 Formalization

```bash
cd lean
lake build
```

`RingLookup.lean` uses only the Lean 4.36 core library (no Mathlib, axioms `propext` and `Quot.sound` only) and machine-checks:
- Lemma S3 (square-zero witness $t = x^{e-1}$) & Lemma S4 (unit $\pm$ nilpotent via explicit geometric inverse)
- Lemma S6 ($\mathfrak{m}^2 = 0$ binomial truncation)
- Theorem 1 in both power-sum and challenge-level explicit-inverse forms
- Theorem 2 $(\Leftarrow)$ linear core in characteristic $p^2$ and concrete non-vacuity checks in $\mathbb{Z}_4$ and $\mathbb{Z}_9$

---

## Reproducing Paper Results (Paper $\leftrightarrow$ Code $\leftrightarrow$ JSON Mapping)

| Paper Section / Table / Figure | Description | Reproduction Command | Archived Evidence |
| :--- | :--- | :--- | :--- |
| **§V / §VIII-B / Table S1** | 122-ring audit (49/49 non-reduced pass 5/5 Thm. 1 checks; 86 small-ring tier) | `python3 python/ringlib.py` | `results/b0_audit.json` |
| **§V-C / §VIII-B** | Theorem 2 exact partition & count-shift checks ($\mathbb{Z}_4, \mathbb{Z}_9, \mathbb{Z}_{25}, \mathbb{F}_p[X]/(X^2)$) | `python3 experiments/b2_invariants.py` | *(stdout verified)* |
| **Supp. §S4** | Higher-nilpotency ($e \ge 3$) separation ($\mathbb{Z}_{16}, \mathbb{Z}_{32}, \mathbb{Z}_{27}, \mathbb{Z}_{81}$) | `python3 experiments/c5_multidigit.py` | `results/c5_multidigit.json` |
| **Table II / Fig. 2(d)** | Per-query Boolean bits & quadratic multiplication gate / op counts | `python3 experiments/e9_ops.py` | `results/e9_ops.json` |
| **Table IV / Fig. 2(a–c) / Table S2** | 3-way bitwise check + Rust ($\kappa=1$) & C11 ($\kappa \in \{1,4,5\}$) 3-run medians | `python3 experiments/run_compiled_bench.py` | `results/compiled_tifs_bench.json` |
| **Table IV footnote** | Pure-Python scaling baseline ($d \le 818\text{k}$) | `python3 experiments/e7_scaling.py` | `results/e7_scaling.json` |
| **§VIII-E / Fig. 2(f)** | Serial & 16-process parallel Ed25519 Pedersen chunk-MSM ($d=818\text{k}$) | `python3 experiments/e13_parallel.py` | `results/e10_commit.json`, `results/e13_parallel.json` |
| **§VIII-E / Table S3** | Per-client & 100-client communication accounting | `python3 experiments/e5_bytes.py` | `results/e5_bytes.json` |
| **§VIII-E / Fig. 2(e)** | Clean finalized audit-round timing ($\kappa=1$ vs. $\kappa=4$, 3 exclusive runs) | `python3 experiments/run_e12_clean.py` | `results/e12_tifs_clean.json` |
| **Table VI / Fig. 3(a,c,d)** | 100-trial attack–defense probes (A1–A5'-d) & Shamir dropout sweep | `python3 experiments/e8_scale_attacks.py` & `e4_dropout.py` | `results/e8_scale_attacks.json`, `results/e4_dropout.json` |
| **§VIII-F / Fig. 3(b)** | Exact $p=37$ small-field soundness enumeration & $\kappa$-amplification | `python3 experiments/e6_soundness_scan.py` | `results/e6_soundness_scan.json` |
| **Table VII / Fig. 4 / A1', A6** | Unified $\mathbb{Z}_{p^2}$ FL training under stealthy Thm. 1 collision, $\mathbb{Z}_{2^{32}}$ parity-evading collision, & A6 substitution | `python3 experiments/run_fl_collision.py` | `results/fl_tifs_collision.json` |

> **Note on MNIST dataset:** Scripts `run_fl_collision.py`, `run_e12_clean.py`, and `e8_scale_attacks.py` automatically fetch MNIST `.gz` files into `data/` on first run if not already present.

---

## Citation

If you find this work or artifact useful, please cite:

```bibtex
@article{nilsa2026,
  title   = {{NILSA}: Verifiable Secure Aggregation via Sound Lookup Arguments over Rings with Nilpotents},
  author  = {NILSA Authors},
  journal = {Manuscript under review},
  year    = {2026},
  url     = {https://github.com/JueeeX/NILSA}
}
```

## License

Released under the [MIT License](LICENSE).
