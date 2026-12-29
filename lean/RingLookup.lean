/-!
# Ring lookup: C1 collision core and C2 truncation core

Lean 4 formalization using **only the core library** (no Mathlib — offline constraint).

Formalizes the algebraic core of NILSA (Theorems 1–2 and Supplementary Material
Section S1, Lemmas S3–S6).

Formalized content:

* A minimal `CommRing'` class (the commutative-ring axioms) with a hand-rolled API:
  cancellation, negation, `npow` (repeated multiplication), `nsmul` (repeated addition)
  with distribution / transitivity lemmas.
* **Lemma D** (unit + nilpotent is a unit): `s^e = 0 → 1 - s` is invertible with the
  explicit geometric inverse `Σ_{j<e} s^j`.
* **Lemma C** (square-zero witness): a nilpotent with minimal vanishing index `e ≥ 2`
  yields `t = x^(e-1) ≠ 0` with `t * t = 0`.
* **C2 truncation core**: `τ * τ = 0 → (ω + τ)^k = ω^k + k • (ω^(k-1) * τ)` for `k ≥ 1`
  (the `m² = 0` binomial truncation behind the C2 invariant).
* **C1 binomial annihilation** (power-sum form, no unit hypothesis): `t * t = 0` implies
  `(u + t)^k + (u + -t)^k = u^k + u^k` for every base `u` and every `k`.
* **C1 at the challenge level** (protocol form, no localization): if `z - u` is
  invertible with inverse `x`, then `z - (u+t)` and `z - (u-t)` are invertible with the
  explicit inverses `x + x*x*t` and `x + x*x*(-t)`, and the two contributions sum to
  `(1+1) * x`.  So the LogUp identity passes at *every* admissible challenge with honest
  `m(u) = 2` while the queries leave the table.
* **C2 profile-(⇐) linear core** in characteristic `p*p`.
* The concrete ring ℤ_n (`Zn`, canonical representatives) and non-vacuity checks in
  ℤ₄ / ℤ₉.

Scope (declared, matching the proof packages): the ⇒ direction of C2 (Vandermonde
extraction over `F_q`), the Laurent-expansion Lemma A, and the full finite-class profile
sum are out of scope here; the machine-checked content is the algebraic core above.
-/

/- ## A minimal commutative ring class -/

class CommRing' (R : Type) extends Add R, Mul R, Neg R, Zero R, One R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_zero : ∀ a : R, a + 0 = a
  zero_add : ∀ a : R, 0 + a = a
  add_comm : ∀ a b : R, a + b = b + a
  add_left_neg : ∀ a : R, -a + a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_one : ∀ a : R, a * 1 = a
  one_mul : ∀ a : R, 1 * a = a
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  right_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  zero_mul : ∀ a : R, 0 * a = 0
  mul_zero : ∀ a : R, a * 0 = 0
  one_ne_zero : (1 : R) ≠ 0

namespace CommRing'

variable {R : Type} [CommRing' R]

/- ### Addition / negation API -/

theorem add_right_neg {a : R} : a + -a = 0 := by
  rw [add_comm]; exact add_left_neg a

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  have h1 : (a + c) + -c = (b + c) + -c := by rw [h]
  rw [add_assoc, add_assoc, add_right_neg, add_zero, add_zero] at h1
  exact h1

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  have h1 : -a + a = a + b := by rw [add_left_neg]; exact h.symm
  rw [add_comm a b] at h1
  exact add_right_cancel h1

theorem neg_neg {a : R} : -(-a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_zero : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (zero_add (0 : R))

theorem neg_add_distrib {a b : R} : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
    add_right_neg, add_zero, add_right_neg]

theorem neg_mul {a b : R} : -a * b = -(a * b) := by
  have h : a * b + -a * b = 0 := by
    rw [← left_distrib, add_right_neg, zero_mul]
  exact (neg_eq_of_add_eq_zero h).symm

theorem mul_neg {a b : R} : a * -b = -(a * b) := by
  have h : a * b + a * -b = 0 := by
    rw [← right_distrib, add_right_neg, mul_zero]
  exact (neg_eq_of_add_eq_zero h).symm

theorem neg_mul_neg {a b : R} : -a * -b = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

/- ### Powers -/

/-- Right-growing power: `npow a n = a^n` with `a^(n+1) = a^n * a`. -/
def npow [CommRing' R] (a : R) : Nat → R
  | 0 => 1
  | n + 1 => npow a n * a

theorem npow_zero {a : R} : npow a 0 = 1 := rfl

theorem npow_succ {a : R} (n : Nat) : npow a (n + 1) = npow a n * a := rfl

theorem npow_succ' {a : R} (n : Nat) : npow a (n + 1) = a * npow a n := by
  induction n with
  | zero => rw [npow_succ, npow_zero, mul_one, one_mul]
  | succ n ih => rw [npow_succ, ih, mul_assoc, mul_comm (npow a n) a]

theorem npow_one {a : R} : npow a 1 = a := by rw [npow_succ, npow_zero, one_mul]

theorem npow_add {a : R} (m n : Nat) : npow a (m + n) = npow a m * npow a n := by
  induction n with
  | zero => rw [Nat.add_zero, npow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, npow_succ, npow_succ, ih, mul_assoc]

/- ### Repeated addition (`nsmul`), head convention: `(n+1) • x = x + n • x` -/

def nsmul [CommRing' R] : Nat → R → R
  | 0, _ => 0
  | n + 1, x => x + nsmul n x

theorem nsmul_zero' {x : R} : nsmul 0 x = 0 := rfl

theorem nsmul_succ' (n : Nat) {x : R} : nsmul (n + 1) x = x + nsmul n x := rfl

theorem nsmul_one {x : R} : nsmul 1 x = x := by
  rw [nsmul_succ', nsmul_zero', add_zero]

theorem nsmul_two {x : R} : nsmul 2 x = x + x := by
  show x + nsmul 1 x = x + x
  rw [nsmul_one]

theorem nsmul_zero_right (n : Nat) : nsmul n (0 : R) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsmul_succ', ih, add_zero]

theorem nsmul_mul_right (n : Nat) (a b : R) : nsmul n (a * b) = nsmul n a * b := by
  induction n with
  | zero => rw [nsmul_zero', nsmul_zero', zero_mul]
  | succ n ih => rw [nsmul_succ', nsmul_succ', left_distrib, ih]

theorem nsmul_add_right (m n : Nat) (x : R) :
    nsmul (m + n) x = nsmul m x + nsmul n x := by
  induction n with
  | zero => rw [Nat.add_zero, nsmul_zero', add_zero]
  | succ n ih =>
    rw [Nat.add_succ, nsmul_succ', nsmul_succ', ih, ← add_assoc,
      add_comm x (nsmul m x), add_assoc]

theorem nsmul_add_distrib (n : Nat) (a b : R) :
    nsmul n (a + b) = nsmul n a + nsmul n b := by
  induction n with
  | zero => rw [nsmul_zero', nsmul_zero', nsmul_zero', add_zero]
  | succ n ih =>
    rw [nsmul_succ', nsmul_succ', nsmul_succ', ih, add_assoc,
      ← add_assoc b (nsmul n a) (nsmul n b), add_comm b (nsmul n a),
      add_assoc (nsmul n a) b (nsmul n b),
      ← add_assoc a (nsmul n a) (b + nsmul n b)]

theorem nsmul_mul_left (m n : Nat) (x : R) : nsmul (m * n) x = nsmul m (nsmul n x) := by
  induction n with
  | zero => rw [Nat.mul_zero, nsmul_zero', nsmul_zero_right]
  | succ n ih =>
    rw [Nat.mul_succ, nsmul_add_right, ih, nsmul_succ', nsmul_add_distrib, add_comm]

/- ## Lemma D: unit + nilpotent is a unit (geometric inverse) -/

/-- `Σ_{j<e} s^j`. -/
def geoSum [CommRing' R] (s : R) : Nat → R
  | 0 => 0
  | e + 1 => geoSum s e + npow s e

theorem geoSum_neg_mul (s : R) (e : Nat) :
    (1 + -s) * geoSum s e = 1 + -(npow s e) := by
  induction e with
  | zero => rw [geoSum, mul_zero, npow_zero, add_comm, add_left_neg]
  | succ e ih =>
    rw [geoSum, right_distrib, ih, left_distrib, one_mul, neg_mul, npow_succ,
      add_assoc, ← add_assoc (-(npow s e)) (npow s e) (-(s * npow s e)), add_left_neg,
      zero_add, mul_comm (npow s e) s]

/-- **Lemma D.** If `s^e = 0` then `1 - s` is invertible with the explicit geometric
inverse. -/
theorem unit_sub_nilpotent (s : R) (e : Nat) (hse : npow s e = 0) :
    (1 + -s) * geoSum s e = 1 ∧ geoSum s e * (1 + -s) = 1 := by
  rw [geoSum_neg_mul, hse, neg_zero, add_zero]
  constructor
  · rfl
  · rw [mul_comm, geoSum_neg_mul, hse, neg_zero, add_zero]

/- ## Lemma C: existence of a square-zero witness -/

/-- **Lemma C.** A nilpotent with minimal vanishing index `e ≥ 2` yields `t = x^(e-1)`:
nonzero with `t * t = 0`. -/
theorem nilpotent_sq_zero (x : R) (e : Nat) (he2 : 2 ≤ e)
    (hprev : npow x (e - 1) ≠ 0) (he : npow x e = 0) :
    npow x (e - 1) ≠ 0 ∧ npow x (e - 1) * npow x (e - 1) = 0 := by
  refine ⟨hprev, ?_⟩
  have hsplit : (e - 1) + (e - 1) = e + (e - 2) := by omega
  rw [← npow_add, hsplit, npow_add, he, zero_mul]

/- ## C2 truncation core -/

/-- **C2 truncation.** If `τ * τ = 0` (the `m² = 0` condition, elementwise) then for
`k ≥ 1` the binomial expansion truncates: `(ω + τ)^k = ω^k + k • (ω^(k-1) * τ)`. -/
theorem truncation (ω τ : R) (h : τ * τ = 0) :
    ∀ k : Nat, 1 ≤ k → npow (ω + τ) k = npow ω k + nsmul k (npow ω (k - 1) * τ) := by
  intro k
  induction k with
  | zero => intro hle; exact absurd hle (by omega)
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · subst h0
      rw [npow_succ, npow_zero, one_mul, npow_one, nsmul_one, npow_zero, one_mul]
    · have h1 : npow (ω + τ) (k + 1) = npow (ω + τ) k * ω + npow (ω + τ) k * τ := by
        rw [npow_succ, right_distrib]
      have hk1 : (k - 1) + 1 = k := by omega
      have hωk : npow ω k = npow ω (k - 1) * ω := by
        have hstep : npow ω ((k - 1) + 1) = npow ω (k - 1) * ω := npow_succ (k - 1)
        rw [hk1] at hstep
        exact hstep
      have hω2 : nsmul k (npow ω (k - 1) * τ) * ω = nsmul k (npow ω k * τ) := by
        rw [← nsmul_mul_right, mul_assoc, mul_comm τ ω, ← mul_assoc, ← hωk]
      have hτ2 : nsmul k (npow ω (k - 1) * τ) * τ = 0 := by
        rw [← nsmul_mul_right, mul_assoc, h, mul_zero, nsmul_zero_right]
      rw [h1, ih hp, left_distrib, left_distrib, hω2, hτ2, add_zero, ← npow_succ]
      have hk' : k + 1 - 1 = k := by omega
      rw [hk', nsmul_succ', add_assoc,
        add_comm (nsmul k (npow ω k * τ)) (npow ω k * τ)]

/- ## C1: binomial annihilation (the collision core) -/

/-- **C1, power-sum form (no unit hypothesis).** If `t * t = 0` then for every base `u`
(even a non-unit) and every `k`:
`(u + t)^k + (u + -t)^k = u^k + u^k` — the honest-multiplicity collision of the
symmetric power-sum test.  Proof: two applications of the `m² = 0` truncation
(τ = t and τ = -t) plus cancellation of the digit terms. -/
theorem collision_powersum (u t : R) (t2 : t * t = 0) (k : Nat) :
    npow (u + t) k + npow (u + -t) k = nsmul 2 (npow u k) := by
  have hneg : -t * -t = 0 := by rw [neg_mul_neg, t2]
  rcases Nat.eq_zero_or_pos k with h0 | hp
  · subst h0
    rw [npow_zero, npow_zero, npow_zero, nsmul_two]
  · rw [truncation u t t2 k hp, truncation u (-t) hneg k hp]
    have hpair : nsmul k (npow u (k - 1) * t) + nsmul k (npow u (k - 1) * -t) = 0 := by
      rw [← nsmul_add_distrib, mul_neg, add_right_neg, nsmul_zero_right]
    rw [add_assoc (npow u k) (nsmul k (npow u (k - 1) * t))
          (npow u k + nsmul k (npow u (k - 1) * -t)),
      ← add_assoc (nsmul k (npow u (k - 1) * t)) (npow u k)
        (nsmul k (npow u (k - 1) * -t)),
      add_comm (nsmul k (npow u (k - 1) * t)) (npow u k),
      ← add_assoc (npow u k) (npow u k + nsmul k (npow u (k - 1) * t))
        (nsmul k (npow u (k - 1) * -t)),
      ← add_assoc (npow u k) (npow u k) (nsmul k (npow u (k - 1) * t)),
      add_assoc (npow u k + npow u k) (nsmul k (npow u (k - 1) * t))
        (nsmul k (npow u (k - 1) * -t)),
      hpair, add_zero, ← nsmul_two]

/- ## C1 at the challenge level (protocol form: explicit inverses) -/

/-- One half of the challenge-level collision: `(A - t) · (x + x²t) = 1` when
`A · x = 1` and `t² = 0`. -/
theorem inv_add_neg (A t x : R) (hAx : A * x = 1) (t2 : t * t = 0) :
    (A + -t) * (x + x * x * t) = 1 := by
  have hAx' : A * (x * x * t) = x * t := by
    rw [mul_assoc x x t, ← mul_assoc A x (x * t), hAx, one_mul]
  have hneg : -t * (x * x * t) = 0 := by
    rw [neg_mul, mul_comm t ((x * x) * t), mul_assoc (x * x) t t, t2, mul_zero, neg_zero]
  calc (A + -t) * (x + x * x * t)
      = (A * x + A * (x * x * t)) + (-t * x + -t * (x * x * t)) := by
        rw [left_distrib, right_distrib, right_distrib]
    _ = 1 + x * t + (-(t * x) + 0) := by
        rw [hAx, hAx', neg_mul, hneg]
    _ = 1 := by
        rw [add_zero, add_assoc, mul_comm t x, add_right_neg, add_zero]

/-- **C1, challenge level.** If `z - u` is invertible with inverse `x` and `t * t = 0`,
then `z - (u+t)` and `z - (u-t)` are invertible with the explicit inverses
`x + x·x·t` and `x + x·x·(-t)`, and their contributions sum to `2 * x`.  Hence the
LogUp identity passes at this challenge with the honest multiplicity `m(u) = 2` while
the queries `u ± t` leave the table. -/
theorem collision_at_challenge (u t z x : R) (t2 : t * t = 0)
    (hx : (z + -u) * x = 1) :
    ∃ L M : R, (z + -(u + t)) * L = 1 ∧ (z + -(u + -t)) * M = 1 ∧ L + M = (1 + 1) * x := by
  have hnegt : -t * -t = 0 := by rw [neg_mul_neg, t2]
  have hrw : z + -(u + -t) = (z + -u) + t := by
    rw [neg_add_distrib, neg_neg, ← add_assoc]
  refine ⟨x + x * x * t, x + x * x * -t, ?_, ?_, ?_⟩
  · rw [neg_add_distrib, ← add_assoc]
    exact inv_add_neg (z + -u) t x hx t2
  · have h := inv_add_neg (z + -u) (-t) x hx hnegt
    rw [hrw]
    rw [neg_neg] at h
    exact h
  · have hpair : (x * x * t) + (x * x * -t) = 0 := by
      rw [← right_distrib, add_right_neg, mul_zero]
    have hrhs : (1 + 1) * x = x + x := by
      rw [left_distrib, one_mul]
    rw [hrhs]
    calc (x + x * x * t) + (x + x * x * -t)
        = x + (x * x * t + (x + x * x * -t)) := by rw [add_assoc]
      _ = x + (x + (x * x * t + x * x * -t)) := by
            rw [← add_assoc (x * x * t) x (x * x * -t), add_comm (x * x * t) x,
              add_assoc x (x * x * t) (x * x * -t)]
      _ = x + x := by rw [hpair, add_zero]

/- ## C2 profile-(⇐) linear core -/

/-- **C2 (⇐) linear core.** In characteristic `p*p` (i.e. `p² • x = 0` for all `x`,
as in ℤ_{p²}), a class contribution whose digit part enters factored by `p*p`
(the profile equality `s ≡ 0 mod p`, transported through the explicit `p` factor of
the digit in the truncated expansion) contributes `0` to every power sum. -/
theorem profile_left_core (p : Nat) (ω f : R) (k : Nat)
    (char : ∀ x : R, nsmul (p * p) x = 0) :
    nsmul k (npow ω (k - 1) * nsmul (p * p) f) = 0 := by
  rw [mul_comm (npow ω (k - 1)) (nsmul (p * p) f), ← nsmul_mul_right, ← nsmul_mul_left,
    Nat.mul_comm k (p * p), nsmul_mul_left, char]

/-- Digit-factored form: the digit's `p` factor doubled. -/
theorem profile_left_digit (p : Nat) (ω f : R) (k : Nat)
    (char : ∀ x : R, nsmul (p * p) x = 0) :
    nsmul k (npow ω (k - 1) * nsmul p (nsmul p f)) = 0 := by
  rw [← nsmul_mul_left]
  exact profile_left_core p ω f k char

end CommRing'

/- ## The concrete ring ℤ_n -/

/-- ℤ_n with canonical representatives `0 ≤ idx < n`. -/
structure Zn (n : Nat) where
  idx : Nat
  lt : idx < n

namespace Zn

theorem ext' {n : Nat} {a b : Zn n} (h : a.idx = b.idx) : a = b := by
  cases a
  cases b
  subst h
  rfl

def mk0 (n : Nat) (h : 0 < n) : Zn n := ⟨0, h⟩
def mk1 (n : Nat) (h : 1 < n) : Zn n := ⟨1, h⟩
def mkadd (n : Nat) (h : 0 < n) (a b : Zn n) : Zn n :=
  ⟨(a.idx + b.idx) % n, Nat.mod_lt _ h⟩
def mkmul (n : Nat) (h : 0 < n) (a b : Zn n) : Zn n :=
  ⟨(a.idx * b.idx) % n, Nat.mod_lt _ h⟩
def mkneg (n : Nat) (h : 0 < n) (a : Zn n) : Zn n :=
  ⟨(n - a.idx) % n, Nat.mod_lt _ h⟩

theorem zero_idx (n : Nat) (h : 0 < n) : (Zn.mk0 n h).idx = 0 := rfl

theorem mod_add_right (n : Nat) (h : 0 < n) (x y : Nat) :
    (x + y % n) % n = (x + y) % n := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.mod_lt y h), ← Nat.add_mod]

theorem mod_mul_right (n : Nat) (h : 0 < n) (x y : Nat) :
    (x * (y % n)) % n = (x * y) % n := by
  rw [Nat.mul_mod, Nat.mod_eq_of_lt (Nat.mod_lt y h), ← Nat.mul_mod]

theorem mod_mul_left (n : Nat) (h : 0 < n) (x y : Nat) :
    (x % n * y) % n = (x * y) % n := by
  rw [Nat.mul_mod, Nat.mod_eq_of_lt (Nat.mod_lt x h), ← Nat.mul_mod]

theorem add_assoc_pf (n : Nat) (h : 0 < n) (a b c : Zn n) :
    Zn.mkadd n h (Zn.mkadd n h a b) c = Zn.mkadd n h a (Zn.mkadd n h b c) := by
  refine ext' ?_
  show (((a.idx + b.idx) % n + c.idx) % n) = (a.idx + ((b.idx + c.idx) % n)) % n
  rw [Nat.mod_add_mod (a.idx + b.idx) n c.idx, Nat.add_assoc a.idx b.idx c.idx,
    mod_add_right n h a.idx (b.idx + c.idx)]

theorem add_zero_pf (n : Nat) (h : 0 < n) (a : Zn n) :
    Zn.mkadd n h a (Zn.mk0 n h) = a := by
  refine ext' ?_
  show ((a.idx + 0) % n) = a.idx
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.lt]

theorem zero_add_pf (n : Nat) (h : 0 < n) (a : Zn n) :
    Zn.mkadd n h (Zn.mk0 n h) a = a := by
  refine ext' ?_
  show ((0 + a.idx) % n) = a.idx
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.lt]

theorem add_comm_pf (n : Nat) (h : 0 < n) (a b : Zn n) :
    Zn.mkadd n h a b = Zn.mkadd n h b a := by
  refine ext' ?_
  show ((a.idx + b.idx) % n) = ((b.idx + a.idx) % n)
  rw [Nat.add_comm]

theorem add_left_neg_pf (n : Nat) (h : 0 < n) (a : Zn n) :
    Zn.mkadd n h (Zn.mkneg n h a) a = Zn.mk0 n h := by
  refine ext' ?_
  show (((n - a.idx) % n + a.idx) % n) = (Zn.mk0 n h).idx
  rw [Nat.mod_add_mod (n - a.idx) n a.idx, Nat.sub_add_cancel (Nat.le_of_lt a.lt),
    Nat.mod_self, zero_idx]

theorem mul_assoc_pf (n : Nat) (h : 0 < n) (a b c : Zn n) :
    Zn.mkmul n h (Zn.mkmul n h a b) c = Zn.mkmul n h a (Zn.mkmul n h b c) := by
  refine ext' ?_
  show (((a.idx * b.idx) % n * c.idx) % n) = (a.idx * ((b.idx * c.idx) % n)) % n
  rw [mod_mul_left n h (a.idx * b.idx) c.idx, Nat.mul_assoc a.idx b.idx c.idx,
    mod_mul_right n h a.idx (b.idx * c.idx)]

theorem mul_one_pf (n : Nat) (h0 : 0 < n) (h1 : 1 < n) (a : Zn n) :
    Zn.mkmul n h0 a (Zn.mk1 n h1) = a := by
  refine ext' ?_
  show ((a.idx * 1) % n) = a.idx
  rw [Nat.mul_one, Nat.mod_eq_of_lt a.lt]

theorem one_mul_pf (n : Nat) (h0 : 0 < n) (h1 : 1 < n) (a : Zn n) :
    Zn.mkmul n h0 (Zn.mk1 n h1) a = a := by
  refine ext' ?_
  show ((1 * a.idx) % n) = a.idx
  rw [Nat.one_mul, Nat.mod_eq_of_lt a.lt]

theorem mul_comm_pf (n : Nat) (h : 0 < n) (a b : Zn n) :
    Zn.mkmul n h a b = Zn.mkmul n h b a := by
  refine ext' ?_
  show ((a.idx * b.idx) % n) = ((b.idx * a.idx) % n)
  rw [Nat.mul_comm]

theorem left_distrib_pf (n : Nat) (h : 0 < n) (a b c : Zn n) :
    Zn.mkmul n h (Zn.mkadd n h a b) c
      = Zn.mkadd n h (Zn.mkmul n h a c) (Zn.mkmul n h b c) := by
  refine ext' ?_
  show (((a.idx + b.idx) % n * c.idx) % n)
      = (((a.idx * c.idx) % n + (b.idx * c.idx) % n) % n)
  rw [mod_mul_left n h (a.idx + b.idx) c.idx, Nat.right_distrib a.idx b.idx c.idx,
    Nat.add_mod (a.idx * c.idx) (b.idx * c.idx) n]

theorem right_distrib_pf (n : Nat) (h : 0 < n) (a b c : Zn n) :
    Zn.mkmul n h a (Zn.mkadd n h b c)
      = Zn.mkadd n h (Zn.mkmul n h a b) (Zn.mkmul n h a c) := by
  refine ext' ?_
  show ((a.idx * ((b.idx + c.idx) % n)) % n)
      = (((a.idx * b.idx) % n + (a.idx * c.idx) % n) % n)
  rw [mod_mul_right n h a.idx (b.idx + c.idx), Nat.left_distrib a.idx b.idx c.idx,
    Nat.add_mod (a.idx * b.idx) (a.idx * c.idx) n]

theorem zero_mul_pf (n : Nat) (h : 0 < n) (a : Zn n) :
    Zn.mkmul n h (Zn.mk0 n h) a = Zn.mk0 n h := by
  refine ext' ?_
  show ((0 * a.idx) % n) = (Zn.mk0 n h).idx
  rw [Nat.zero_mul, Nat.zero_mod, zero_idx]

theorem mul_zero_pf (n : Nat) (h : 0 < n) (a : Zn n) :
    Zn.mkmul n h a (Zn.mk0 n h) = Zn.mk0 n h := by
  refine ext' ?_
  show ((a.idx * 0) % n) = (Zn.mk0 n h).idx
  rw [Nat.mul_zero, Nat.zero_mod, zero_idx]

theorem one_ne_zero_pf (n : Nat) (h2 : 2 ≤ n) :
    Zn.mk1 n (by omega) ≠ Zn.mk0 n (by omega) := by
  intro heq
  have h1idx : (Zn.mk1 n (by omega : 1 < n)).idx = 1 := rfl
  have h0idx : (Zn.mk0 n (by omega : 0 < n)).idx = 0 := rfl
  have hcongr : (Zn.mk1 n (by omega : 1 < n)).idx = (Zn.mk0 n (by omega : 0 < n)).idx :=
    congrArg Zn.idx heq
  rw [h1idx, h0idx] at hcongr
  omega

set_option warn.classDefReducibility false in
/-- The commutative-ring structure for ℤ_n, `n ≥ 2`. （semireducible 为有意选择：本文件
无 Mathlib，结构仅由本文件的引理使用。） -/
def znRing (n : Nat) (h2 : 2 ≤ n) : CommRing' (Zn n) where
  toAdd := ⟨Zn.mkadd n (by omega)⟩
  toMul := ⟨Zn.mkmul n (by omega)⟩
  toNeg := ⟨Zn.mkneg n (by omega)⟩
  toZero := ⟨Zn.mk0 n (by omega)⟩
  toOne := ⟨Zn.mk1 n (by omega)⟩
  add_assoc := Zn.add_assoc_pf n (by omega)
  add_zero := Zn.add_zero_pf n (by omega)
  zero_add := Zn.zero_add_pf n (by omega)
  add_comm := Zn.add_comm_pf n (by omega)
  add_left_neg := Zn.add_left_neg_pf n (by omega)
  mul_assoc := Zn.mul_assoc_pf n (by omega)
  mul_one := Zn.mul_one_pf n (by omega) (by omega)
  one_mul := Zn.one_mul_pf n (by omega) (by omega)
  mul_comm := Zn.mul_comm_pf n (by omega)
  left_distrib := Zn.left_distrib_pf n (by omega)
  right_distrib := Zn.right_distrib_pf n (by omega)
  zero_mul := Zn.zero_mul_pf n (by omega)
  mul_zero := Zn.mul_zero_pf n (by omega)
  one_ne_zero := Zn.one_ne_zero_pf n h2

end Zn

/- ## Non-vacuity: the collision instantiated in ℤ₄ and ℤ₉ -/

section Examples

open CommRing'

abbrev Z4 := Zn 4
abbrev Z9 := Zn 9

local instance : CommRing' Z4 := Zn.znRing 4 (by omega)
local instance : CommRing' Z9 := Zn.znRing 9 (by omega)

/-- ℤ₄: the square-zero element `t = 2` (2² = 4 ≡ 0), base `u = 1` (a unit). -/
def t4 : Z4 := ⟨2, by omega⟩
def u4 : Z4 := ⟨1, by omega⟩

theorem t4_sq_zero : t4 * t4 = 0 := by
  refine Zn.ext' ?_
  rfl

/-- ℤ₄ challenge-level collision at `Z = 0` (inverse of `Z - u = 3` is `x = 3`):
both attack inverses exist and `L + M = 2x` — the false claim `m(1) = 2` passes. -/
example : ∃ L M : Z4,
    (⟨0, by omega⟩ + -(u4 + t4)) * L = 1 ∧
    (⟨0, by omega⟩ + -(u4 + -t4)) * M = 1 ∧
    L + M = (1 + 1) * ⟨3, by omega⟩ := by
  have hx : (⟨0, by omega⟩ + -u4) * ⟨3, by omega⟩ = 1 := by
    refine Zn.ext' ?_
    rfl
  exact collision_at_challenge u4 t4 ⟨0, by omega⟩ ⟨3, by omega⟩ t4_sq_zero hx

/-- The C1 power-sum collision in ℤ₄ at k = 1: `3 + 3 ≡ 1 + 1 (mod 4)`. -/
example : npow (u4 + t4) 1 + npow (u4 + -t4) 1 = nsmul 2 (npow u4 1) :=
  collision_powersum u4 t4 t4_sq_zero 1

/-- ℤ₉: the square-zero element `t = 3` (3² = 9 ≡ 0), base `u = 1`. -/
def t9 : Z9 := ⟨3, by omega⟩
def u9 : Z9 := ⟨1, by omega⟩

theorem t9_sq_zero : t9 * t9 = 0 := by
  refine Zn.ext' ?_
  rfl

/-- The C1 power-sum collision in ℤ₉ at k = 2:
`(1+3)² + (1-3)² = 16 + 49 ≡ 2 (mod 9) = 2 · 1²` — the `{4,7} vs {1,1}` collision of
`b3_repair.py` §1, machine-checked. -/
example : npow (u9 + t9) 2 + npow (u9 + -t9) 2 = nsmul 2 (npow u9 2) :=
  collision_powersum u9 t9 t9_sq_zero 2

end Examples
