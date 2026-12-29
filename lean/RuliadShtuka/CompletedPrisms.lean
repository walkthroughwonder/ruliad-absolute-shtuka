/-
  RuliadShtuka/CompletedPrisms.lean
  Closing Round 6 LOW-1 at the Theorem Level (v1.2.0):
  Constructive `p`-adic Integers `Z_p`, Completed Dual Numbers `Z_p[ε]/(ε^2)`, and a
  Genuinely Complete Bhatt–Scholze Oriented Prism `(Z_2[ε]/(ε^2), (2 + ε))` from Scratch.

  In `DeltaRingPrisms.lean`, Theorem 8C.2 proved that `(Z[ε]/(ε^2), (2 + ε))` is an algebraic
  distinguished `δ`-pair / pre-prism, explicitly disclosing that `Z[ε]/(ε^2)` is NOT `2`-adically
  complete. This module constructs the full `p`-adic completion and closes that gap cleanly:

    1. Theorem 14A (`padicInt_comm_ring_and_complete`, `padicIntFrobLiftRing`):
       Constructs the `p`-adic integers `PadicInt p = lim_{← n} Z / p^n Z` from scratch for every
       prime `p`: proves all 8 commutative unital ring axioms, `p`-torsion-freeness, the exact
       divisibility characterization `(∃ y, x = p^m • y) ↔ x.approx m = 0`, `p`-adic separation,
       `p`-adic Cauchy completeness (via diagonal limits), and `FrobLiftRing (PadicInt p) p`
       (using Fermat's Little Theorem at `n = 1` for `φ = id`).
    2. Theorem 14B (`dualPadicFrobLiftRing`, `dualPadicDeltaRing`):
       Constructs the completed dual-number ring `DualPadicInt p = Z_p[ε]/(ε^2)` with non-trivial
       Frobenius lift `φ(a + b ε) = a`, proving it is a `p`-torsion-free `FrobLiftRing` and hence
       (via Theorem 8C.1) a canonical Joyal `δ`-ring `dualPadicDeltaRing p hp`.
    3. Theorem 14C (`CompleteOrientedPrism`, `dualPadic_p2_complete_bhatt_scholze_prism`):
       Defines `InTwoGenIdealPow D a b n x` (exact algebraic ideal power `(a, b)^n`) and the
       `CompleteOrientedPrism` structure requiring all four Bhatt–Scholze oriented prism axioms
       (Bhatt–Scholze, *Annals of Math.* 2022, Def. 3.2):
         • (1) Joyal `δ`-ring `(A, δ)` over prime `p`,
         • (2) Cartier divisor (non-zero-divisor) `ξ ∈ A`,
         • (3) Bhatt–Scholze distinguishedness `δ(ξ) ∈ A^×`,
         • (4) Classical `(p, ξ)`-adic separation (`⋂_n (p, ξ)^n = {0}`) AND completeness (every
               `(p, ξ)`-adic Cauchy sequence has a unique limit in `A`),
       plus our strictly stronger Observer Axiom (O3) non-crystalline / characteristic-0 slice condition:
         • (5) Non-degeneracy `p • 1 ∉ (ξ)` (ruling out crystalline prisms `(W(k), (p))` and forcing
               non-invariant prismatic leg `φ(ξ) ∉ (ξ)` and `φ(ξ) ≠ ξ`).
       Proves the exact ideal-power equivalence `(2, ξ)^(n+1) ⊆ (2^n) ⊆ (2, ξ)^n` in
       `Z_2[ε]/(ε^2)` and constructs `(Z_2[ε]/(ε^2), (2 + ε))` as a concrete, non-vacuous
       `CompleteOrientedPrism` witness!
       (Scope note: classical `(p, ξ)`-adic completeness agrees with derived `(p, ξ)`-adic
       completeness for Noetherian / bounded `p`-torsion rings such as `Z_2[ε]/(ε^2)` [Bhatt–Scholze
       2022, Stacks Tag 091N]; general derived completeness in non-Noetherian rings and initiality
       of `A_inf(R)` remain literature citations.)
-/
import RuliadShtuka.DeltaRingPrisms

namespace RuliadShtuka

/-! ### Part 1: Constructive `p`-adic Integers `PadicInt p = lim_{← n} Z / p^n Z` -/

/-- A `p`-adic integer represented constructively as a coherent projective system
    `approx n ∈ {0, ..., p^n - 1}` with `approx (n + 1) % p^n = approx n`. -/
structure PadicInt (p : Nat) where
  approx : Nat → Nat
  bound : ∀ n : Nat, approx n < p ^ n
  compat : ∀ n : Nat, approx (n + 1) % p ^ n = approx n

theorem PadicInt.ext {p : Nat} {x y : PadicInt p} (h : ∀ n : Nat, x.approx n = y.approx n) : x = y := by
  cases x; cases y
  have ha : _ = _ := funext h
  subst ha; rfl

/-- Helper: `(a % (p ^ (n + 1))) % (p ^ n) = a % (p ^ n)`. -/
theorem mod_pow_succ_mod_pow (p n a : Nat) : (a % p ^ (n + 1)) % p ^ n = a % p ^ n := by
  rw [Nat.pow_succ]
  exact Nat.mod_mul_right_mod a (p ^ n) p

theorem mod_add_eq (a b n : Nat) : (a % n + b % n) % n = (a + b) % n := by
  rw [Nat.mod_add_mod, Nat.add_mod_mod]

theorem mod_mul_eq (a b n : Nat) : (a % n * (b % n)) % n = (a * b) % n := by
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- Coherence helper for arbitrary `m ≤ k`: `x.approx k % p^m = x.approx m`. -/
theorem PadicInt.compat_le {p : Nat} (x : PadicInt p) :
    ∀ {m k : Nat}, m ≤ k → x.approx k % p ^ m = x.approx m := by
  intro m k hmk
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; simp [Nat.mod_one]; exact (Nat.lt_one_iff.mp (x.bound 0)).symm
  | succ k ih =>
    by_cases hmk' : m = k + 1
    · subst hmk'; exact Nat.mod_eq_of_lt (x.bound (k + 1))
    · have hle : m ≤ k := by omega
      have hdiv : p ^ m ∣ p ^ k := Nat.pow_dvd_pow p hle
      rcases hdiv with ⟨q, hq⟩
      calc
        x.approx (k + 1) % p ^ m
            = (x.approx (k + 1) % (p ^ m * q)) % p ^ m := (Nat.mod_mul_right_mod _ _ _).symm
        _ = (x.approx (k + 1) % p ^ k) % p ^ m := by rw [← hq]
        _ = x.approx k % p ^ m := by rw [x.compat k]
        _ = x.approx m := ih hle

/-- Natural number embedding `ofNat : Nat -> PadicInt p`. -/
def PadicInt.ofNat {p : Nat} (hp : IsPrime p) (k : Nat) : PadicInt p where
  approx := fun n => k % p ^ n
  bound := fun _ => Nat.mod_lt k (Nat.pow_pos hp.pos)
  compat := fun n => mod_pow_succ_mod_pow p n k

def PadicInt.zero {p : Nat} (hp : IsPrime p) : PadicInt p := PadicInt.ofNat hp 0
def PadicInt.one {p : Nat} (hp : IsPrime p) : PadicInt p := PadicInt.ofNat hp 1

def PadicInt.add {p : Nat} (hp : IsPrime p) (x y : PadicInt p) : PadicInt p where
  approx := fun n => (x.approx n + y.approx n) % p ^ n
  bound := fun n => Nat.mod_lt _ (Nat.pow_pos hp.pos)
  compat := fun n => by
    rw [mod_pow_succ_mod_pow, Nat.add_mod, x.compat n, y.compat n]

def PadicInt.neg {p : Nat} (hp : IsPrime p) (x : PadicInt p) : PadicInt p where
  approx := fun n => (p ^ n - x.approx n) % p ^ n
  bound := fun n => Nat.mod_lt _ (Nat.pow_pos hp.pos)
  compat := fun n => by
    rw [mod_pow_succ_mod_pow]
    have hlt1 := x.bound (n + 1)
    have hlt0 := x.bound n
    have hpow_split : p ^ (n + 1) = p ^ n * p := Nat.pow_succ p n
    have hdm := Nat.div_add_mod (x.approx (n + 1)) (p ^ n)
    rw [x.compat n] at hdm
    let q := x.approx (n + 1) / p ^ n
    have hdm' : p ^ n * q + x.approx n = x.approx (n + 1) := hdm
    have hq_lt : q < p := by
      by_cases hge : p ≤ q
      · exfalso
        have h1 : p ^ n * p ≤ p ^ n * q := Nat.mul_le_mul_left (p ^ n) hge
        omega
      · omega
    by_cases hx0 : x.approx n = 0
    · have hsub : p ^ (n + 1) - x.approx (n + 1) = p ^ n * (p - q) := by
        rw [hpow_split, ← hdm', hx0, Nat.add_zero, ← Nat.mul_sub_left_distrib]
      rw [hsub, Nat.mul_mod_right, hx0, Nat.sub_zero, Nat.mod_self]
    · have hsub : p ^ (n + 1) - x.approx (n + 1) = (p ^ n - x.approx n) + p ^ n * (p - 1 - q) := by
        have h1 : p ^ n * (p - 1 - q) + p ^ n = p ^ n * (p - q) := by
          have : p - 1 - q + 1 = p - q := by omega
          rw [← Nat.mul_add_one, this]
        have h2 : p ^ n * (p - q) + p ^ n * q = p ^ (n + 1) := by
          rw [← Nat.mul_add, show p - q + q = p by omega, ← hpow_split]
        omega
      rw [hsub, Nat.add_mul_mod_self_left]

def PadicInt.mul {p : Nat} (hp : IsPrime p) (x y : PadicInt p) : PadicInt p where
  approx := fun n => (x.approx n * y.approx n) % p ^ n
  bound := fun n => Nat.mod_lt _ (Nat.pow_pos hp.pos)
  compat := fun n => by
    rw [mod_pow_succ_mod_pow, Nat.mul_mod, x.compat n, y.compat n]

theorem PadicInt.add_assoc {p : Nat} (hp : IsPrime p) (x y z : PadicInt p) :
    PadicInt.add hp (PadicInt.add hp x y) z = PadicInt.add hp x (PadicInt.add hp y z) := by
  apply PadicInt.ext; intro n
  change ((x.approx n + y.approx n) % p ^ n + z.approx n) % p ^ n
       = (x.approx n + (y.approx n + z.approx n) % p ^ n) % p ^ n
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem PadicInt.add_comm {p : Nat} (hp : IsPrime p) (x y : PadicInt p) :
    PadicInt.add hp x y = PadicInt.add hp y x := by
  apply PadicInt.ext; intro n
  change (x.approx n + y.approx n) % p ^ n = (y.approx n + x.approx n) % p ^ n
  rw [Nat.add_comm]

theorem PadicInt.zero_add {p : Nat} (hp : IsPrime p) (x : PadicInt p) :
    PadicInt.add hp (PadicInt.zero hp) x = x := by
  apply PadicInt.ext; intro n
  change (0 % p ^ n + x.approx n) % p ^ n = x.approx n
  rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt (x.bound n)]

theorem PadicInt.add_left_neg {p : Nat} (hp : IsPrime p) (x : PadicInt p) :
    PadicInt.add hp (PadicInt.neg hp x) x = PadicInt.zero hp := by
  apply PadicInt.ext; intro n
  change ((p ^ n - x.approx n) % p ^ n + x.approx n) % p ^ n = 0 % p ^ n
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt (x.bound n)), Nat.mod_self, Nat.zero_mod]

theorem PadicInt.mul_assoc {p : Nat} (hp : IsPrime p) (x y z : PadicInt p) :
    PadicInt.mul hp (PadicInt.mul hp x y) z = PadicInt.mul hp x (PadicInt.mul hp y z) := by
  apply PadicInt.ext; intro n
  change ((x.approx n * y.approx n) % p ^ n * z.approx n) % p ^ n
       = (x.approx n * ((y.approx n * z.approx n) % p ^ n)) % p ^ n
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem PadicInt.mul_comm {p : Nat} (hp : IsPrime p) (x y : PadicInt p) :
    PadicInt.mul hp x y = PadicInt.mul hp y x := by
  apply PadicInt.ext; intro n
  change (x.approx n * y.approx n) % p ^ n = (y.approx n * x.approx n) % p ^ n
  rw [Nat.mul_comm]

theorem PadicInt.one_mul {p : Nat} (hp : IsPrime p) (x : PadicInt p) :
    PadicInt.mul hp (PadicInt.one hp) x = x := by
  apply PadicInt.ext; intro n
  change ((1 % p ^ n) * x.approx n) % p ^ n = x.approx n
  rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (x.bound n)]

theorem PadicInt.mul_add {p : Nat} (hp : IsPrime p) (x y z : PadicInt p) :
    PadicInt.mul hp x (PadicInt.add hp y z) = PadicInt.add hp (PadicInt.mul hp x y) (PadicInt.mul hp x z) := by
  apply PadicInt.ext; intro n
  change (x.approx n * ((y.approx n + z.approx n) % p ^ n)) % p ^ n
       = ((x.approx n * y.approx n) % p ^ n + (x.approx n * z.approx n) % p ^ n) % p ^ n
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

/-- Formula for `ringNsmul` on `PadicInt p`. -/
theorem PadicInt.nsmul_approx {p : Nat} (hp : IsPrime p) (k : Nat) (x : PadicInt p) (n : Nat) :
    (ringNsmul (PadicInt.zero hp) (PadicInt.add hp) k x).approx n = (k * x.approx n) % p ^ n := by
  induction k with
  | zero =>
    change 0 % p ^ n = (0 * x.approx n) % p ^ n
    simp
  | succ k ih =>
    change ((ringNsmul (PadicInt.zero hp) (PadicInt.add hp) k x).approx n + x.approx n) % p ^ n = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

/-- Formula for `ringRpow` on `PadicInt p`. -/
theorem PadicInt.rpow_approx {p : Nat} (hp : IsPrime p) (x : PadicInt p) (k n : Nat) :
    (ringRpow (PadicInt.one hp) (PadicInt.mul hp) x k).approx n = (x.approx n ^ k) % p ^ n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((ringRpow (PadicInt.one hp) (PadicInt.mul hp) x k).approx n * x.approx n) % p ^ n = _
    rw [ih, Nat.mod_mul_mod, Nat.pow_succ]

/-- Exact shift formula for multiplication by `p` in `PadicInt p`:
      `(p • x).approx (n + 1) = p * x.approx n`! -/
theorem PadicInt.p_nsmul_approx_succ {p : Nat} (hp : IsPrime p) (x : PadicInt p) (n : Nat) :
    (ringNsmul (PadicInt.zero hp) (PadicInt.add hp) p x).approx (n + 1) = p * x.approx n := by
  rw [PadicInt.nsmul_approx]
  have hdm := Nat.div_add_mod (x.approx (n + 1)) (p ^ n)
  rw [x.compat n] at hdm
  have hmul : p * x.approx (n + 1) = p * x.approx n + p ^ (n + 1) * (x.approx (n + 1) / p ^ n) := by
    have hrearr : p * (p ^ n * (x.approx (n + 1) / p ^ n)) = p ^ (n + 1) * (x.approx (n + 1) / p ^ n) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm p (p ^ n)]
    have h1 : p * x.approx (n + 1) = p * (p ^ n * (x.approx (n + 1) / p ^ n)) + p * x.approx n := by
      conv => lhs; rw [← hdm]
      rw [Nat.mul_add]
    omega
  rw [hmul, Nat.add_mul_mod_self_left]
  have hlt : p * x.approx n < p ^ (n + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm (p ^ n) p]
    exact Nat.mul_lt_mul_of_pos_left (x.bound n) hp.pos
  exact Nat.mod_eq_of_lt hlt

/-- `PadicInt p` is `p`-torsion-free! -/
theorem PadicInt.p_torsion_free {p : Nat} (hp : IsPrime p) (x y : PadicInt p)
    (h : ringNsmul (PadicInt.zero hp) (PadicInt.add hp) p x
       = ringNsmul (PadicInt.zero hp) (PadicInt.add hp) p y) : x = y := by
  apply PadicInt.ext; intro n
  have h1 := congrArg (fun z => z.approx (n + 1)) h
  rw [PadicInt.p_nsmul_approx_succ, PadicInt.p_nsmul_approx_succ] at h1
  exact Nat.eq_of_mul_eq_mul_left hp.pos h1

/-- Exact divisibility by `p^m` in `PadicInt p`:
      `(∃ y, x = p^m • y) ↔ x.approx m = 0`! -/
theorem PadicInt.p_pow_dvd_iff_approx_zero {p : Nat} (hp : IsPrime p) (m : Nat) (x : PadicInt p) :
    (∃ y : PadicInt p, x = ringNsmul (PadicInt.zero hp) (PadicInt.add hp) (p ^ m) y)
    ↔ x.approx m = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [PadicInt.nsmul_approx, Nat.mul_mod_right]
  · intro hxm
    let y : PadicInt p :=
      { approx := fun n => x.approx (n + m) / p ^ m
        bound := fun n => by
          have hlt := x.bound (n + m)
          rw [Nat.pow_add, Nat.mul_comm (p ^ n) (p ^ m)] at hlt
          exact Nat.div_lt_of_lt_mul hlt
        compat := fun n => by
          have hdiv_mod : ∀ A : Nat, (A / p ^ m) % p ^ n = (A % (p ^ n * p ^ m)) / p ^ m := by
            intro A
            have hpm_pos : 0 < p ^ m := Nat.pow_pos hp.pos
            have hpn_pos : 0 < p ^ n := Nat.pow_pos hp.pos
            have hdm1 := Nat.div_add_mod A (p ^ n * p ^ m)
            have h1 : A / p ^ m = (A % (p ^ n * p ^ m)) / p ^ m + p ^ n * (A / (p ^ n * p ^ m)) := by
              have hlt : A % (p ^ n * p ^ m) < p ^ n * p ^ m := Nat.mod_lt A (Nat.mul_pos hpn_pos hpm_pos)
              have hrearr : A = A % (p ^ n * p ^ m) + p ^ m * (p ^ n * (A / (p ^ n * p ^ m))) := by
                have hassoc : p ^ m * (p ^ n * (A / (p ^ n * p ^ m))) = p ^ n * p ^ m * (A / (p ^ n * p ^ m)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (p ^ m) (p ^ n)]
                omega
              conv => lhs; rw [hrearr]
              rw [Nat.add_mul_div_left _ _ hpm_pos]
            rw [h1, Nat.add_mul_mod_self_left]
            have hlt_q : (A % (p ^ n * p ^ m)) / p ^ m < p ^ n := by
              have hlt : A % (p ^ n * p ^ m) < p ^ m * p ^ n := by
                have h := Nat.mod_lt A (Nat.mul_pos hpn_pos hpm_pos)
                rw [Nat.mul_comm (p ^ n) (p ^ m)] at h
                simpa [Nat.mul_comm] using h
              exact Nat.div_lt_of_lt_mul hlt
            exact Nat.mod_eq_of_lt hlt_q
          rw [hdiv_mod, ← Nat.pow_add, show n + 1 + m = (n + m) + 1 by omega, x.compat (n + m)] }
    refine ⟨y, ?_⟩
    apply PadicInt.ext; intro k
    rw [PadicInt.nsmul_approx]
    by_cases hkm : k ≤ m
    · have hxk : x.approx k = 0 := by
        rw [← x.compat_le hkm, hxm, Nat.zero_mod]
      have hdiv : p ^ k ∣ p ^ m := Nat.pow_dvd_pow p hkm
      rcases hdiv with ⟨q, hq⟩
      rw [hxk, hq, Nat.mul_assoc, Nat.mul_mod_right]
    · obtain ⟨r, hr⟩ : ∃ r, k = r + m := ⟨k - m, by omega⟩
      subst hr
      have hmod0 : x.approx (r + m + m) % p ^ m = 0 := by
        rw [x.compat_le (by omega : m ≤ r + m + m), hxm]
      have hmul : p ^ m * (x.approx (r + m + m) / p ^ m) = x.approx (r + m + m) := by
        have := Nat.div_add_mod (x.approx (r + m + m)) (p ^ m); omega
      change x.approx (r + m) = (p ^ m * (x.approx (r + m + m) / p ^ m)) % p ^ (r + m)
      rw [hmul, x.compat_le (by omega : r + m ≤ r + m + m)]

/-- Helper: `(a + (-b)).approx n = 0 ↔ a.approx n = b.approx n` in `PadicInt p`. -/
theorem PadicInt.sub_approx_zero_iff {p : Nat} (hp : IsPrime p) (a b : PadicInt p) (n : Nat) :
    (PadicInt.add hp a (PadicInt.neg hp b)).approx n = 0 ↔ a.approx n = b.approx n := by
  change (a.approx n + (p ^ n - b.approx n) % p ^ n) % p ^ n = 0 ↔ a.approx n = b.approx n
  rw [Nat.add_mod_mod]
  have ha := a.bound n
  have hb := b.bound n
  constructor
  · intro h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
    have hq1 : q = 1 := by
      by_cases hq0 : q = 0
      · rw [hq0, Nat.mul_zero] at hq; omega
      · by_cases hq2 : 2 ≤ q
        · have := Nat.mul_le_mul_left (p ^ n) hq2; omega
        · omega
    rw [hq1, Nat.mul_one] at hq; omega
  · intro heq
    rw [heq, Nat.add_sub_of_le (Nat.le_of_lt hb), Nat.mod_self]

/-- Theorem 14A.1 (`p`-adic Separation & Cauchy Completeness of `PadicInt p`):
    1. Separation: if `x ∈ (p^n)` for all `n`, then `x = 0`.
    2. Completeness: every `p`-adic Cauchy sequence `s : Nat -> PadicInt p`
       (`∀ n, s (n + 1) - s n ∈ (p^n)`) converges to a UNIQUE limit `L : PadicInt p`
       (`∀ n, L - s n ∈ (p^n)`)! -/
theorem padicInt_separated_and_complete {p : Nat} (hp : IsPrime p) :
    (∀ x : PadicInt p,
      (∀ n : Nat, ∃ y : PadicInt p, x = ringNsmul (PadicInt.zero hp) (PadicInt.add hp) (p ^ n) y) →
      x = PadicInt.zero hp) ∧
    (∀ s : Nat → PadicInt p,
      (∀ n : Nat, ∃ y : PadicInt p,
        PadicInt.add hp (s (n + 1)) (PadicInt.neg hp (s n))
          = ringNsmul (PadicInt.zero hp) (PadicInt.add hp) (p ^ n) y) →
      ∃ L : PadicInt p,
        (∀ n : Nat, ∃ y : PadicInt p,
          PadicInt.add hp L (PadicInt.neg hp (s n))
            = ringNsmul (PadicInt.zero hp) (PadicInt.add hp) (p ^ n) y) ∧
        (∀ L' : PadicInt p,
          (∀ n : Nat, ∃ y : PadicInt p,
            PadicInt.add hp L' (PadicInt.neg hp (s n))
              = ringNsmul (PadicInt.zero hp) (PadicInt.add hp) (p ^ n) y) →
          L' = L)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    apply PadicInt.ext; intro n
    have h0 := (PadicInt.p_pow_dvd_iff_approx_zero hp n x).mp (hx n)
    change x.approx n = 0 % p ^ n
    rw [h0, Nat.zero_mod]
  · intro s hs
    have hstep : ∀ n : Nat, (s (n + 1)).approx n = (s n).approx n := fun n =>
      (PadicInt.sub_approx_zero_iff hp (s (n + 1)) (s n) n).mp
        ((PadicInt.p_pow_dvd_iff_approx_zero hp n _).mp (hs n))
    let L : PadicInt p :=
      { approx := fun n => (s n).approx n
        bound := fun n => (s n).bound n
        compat := fun n => by rw [(s (n + 1)).compat n, hstep n] }
    refine ⟨L, ?_, ?_⟩
    · intro n
      apply (PadicInt.p_pow_dvd_iff_approx_zero hp n _).mpr
      exact (PadicInt.sub_approx_zero_iff hp L (s n) n).mpr rfl
    · intro L' hL'
      apply PadicInt.ext; intro n
      exact (PadicInt.sub_approx_zero_iff hp L' (s n) n).mp
        ((PadicInt.p_pow_dvd_iff_approx_zero hp n _).mp (hL' n))

/-- Theorem 14A.2 (`PadicInt p` is a `p`-Torsion-Free `FrobLiftRing` with `φ = id`):
    Using Fermat's Little Theorem at `n = 1`, `x - x^p ∈ p * Z_p` for EVERY `x ∈ Z_p`! -/
def padicIntFrobLiftRing (p : Nat) (hp : IsPrime p) : FrobLiftRing (PadicInt p) p where
  zero := PadicInt.zero hp
  one := PadicInt.one hp
  add := PadicInt.add hp
  neg := PadicInt.neg hp
  mul := PadicInt.mul hp
  phi := fun x => x
  add_assoc := PadicInt.add_assoc hp
  add_comm := PadicInt.add_comm hp
  zero_add := PadicInt.zero_add hp
  add_left_neg := PadicInt.add_left_neg hp
  mul_assoc := PadicInt.mul_assoc hp
  mul_comm := PadicInt.mul_comm hp
  one_mul := PadicInt.one_mul hp
  mul_add := PadicInt.mul_add hp
  phi_zero := rfl
  phi_one := rfl
  phi_add := fun _ _ => rfl
  phi_neg := fun _ => rfl
  phi_mul := fun _ _ => rfl
  p_torsion_free := PadicInt.p_torsion_free hp
  phi_lift := fun x => by
    have hdiff0 : (PadicInt.add hp x (PadicInt.neg hp (ringRpow (PadicInt.one hp) (PadicInt.mul hp) x p))).approx 1 = 0 := by
      apply (PadicInt.sub_approx_zero_iff hp x _ 1).mpr
      rw [PadicInt.rpow_approx, Nat.pow_one]
      have hferm := fermat_nat hp (x.approx 1)
      have hmeq : (x.approx 1 ^ p) % p = x.approx 1 % p := by
        rcases hferm with ⟨k, hk⟩
        have h1 : ((x.approx 1 ^ p : Nat) : Int) - ((x.approx 1 : Nat) : Int) = (p : Int) * k := by
          simpa [Int.natCast_pow] using hk
        have hle : x.approx 1 ≤ x.approx 1 ^ p := by
          cases h0 : x.approx 1 with
          | zero => simp
          | succ m =>
            obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.1; omega⟩
            rw [hr, Nat.pow_succ]
            have h1 := Nat.one_le_pow r (m + 1) (by omega)
            have h2 := Nat.mul_le_mul_right (m + 1) h1
            omega
        have hk_nn : 0 ≤ k := by
          have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
          by_cases hkn : k < 0
          · exfalso
            have : (p : Int) * (-k) > 0 := Int.mul_pos hp_pos (by omega)
            rw [Int.mul_neg] at this; omega
          · omega
        have hnat : x.approx 1 ^ p = x.approx 1 + p * k.natAbs := by
          have hkn : (k.natAbs : Int) = k := Int.natAbs_of_nonneg hk_nn
          rw [← hkn] at h1
          have hcast : ((x.approx 1 ^ p : Nat) : Int) = ((x.approx 1 + p * k.natAbs : Nat) : Int) := by
            rw [Int.natCast_add, Int.natCast_mul]; omega
          exact Int.ofNat.inj hcast
        rw [hnat, Nat.add_mul_mod_self_left]
      rw [hmeq, Nat.mod_eq_of_lt (by simpa [Nat.pow_one] using x.bound 1)]
    rcases (PadicInt.p_pow_dvd_iff_approx_zero hp 1 _).mpr hdiff0 with ⟨y, hy⟩
    rw [Nat.pow_one] at hy
    refine ⟨y, ?_⟩
    -- From `x + (-x^p) = p • y`, add `x^p` to both sides!
    have hadd := congrArg (PadicInt.add hp (ringRpow (PadicInt.one hp) (PadicInt.mul hp) x p)) hy
    rw [PadicInt.add_comm hp (ringRpow _ _ x p) (PadicInt.add hp x _),
        PadicInt.add_assoc hp x, PadicInt.add_left_neg hp,
        PadicInt.add_comm hp x (PadicInt.zero hp), PadicInt.zero_add hp] at hadd
    exact hadd

/-! ### Part 2: Completed Dual Numbers `DualPadicInt p = Z_p[ε]/(ε^2)` as a Joyal `δ`-Ring -/

/-- Completed dual-number ring `Z_p[ε]/(ε^2) = PadicInt p × PadicInt p`
    with multiplication `(a, b) * (c, d) = (a * c, a * d + b * c)` and non-trivial Frobenius
    lift `φ(a, b) = (a, 0)`! -/
abbrev DualPadicInt (p : Nat) := PadicInt p × PadicInt p

def dualPadicZero {p : Nat} (hp : IsPrime p) : DualPadicInt p := (PadicInt.zero hp, PadicInt.zero hp)
def dualPadicOne {p : Nat} (hp : IsPrime p) : DualPadicInt p := (PadicInt.one hp, PadicInt.zero hp)

def dualPadicAdd {p : Nat} (hp : IsPrime p) (x y : DualPadicInt p) : DualPadicInt p :=
  (PadicInt.add hp x.1 y.1, PadicInt.add hp x.2 y.2)

def dualPadicNeg {p : Nat} (hp : IsPrime p) (x : DualPadicInt p) : DualPadicInt p :=
  (PadicInt.neg hp x.1, PadicInt.neg hp x.2)

def dualPadicMul {p : Nat} (hp : IsPrime p) (x y : DualPadicInt p) : DualPadicInt p :=
  (PadicInt.mul hp x.1 y.1,
   PadicInt.add hp (PadicInt.mul hp x.1 y.2) (PadicInt.mul hp x.2 y.1))

def dualPadicPhi {p : Nat} (hp : IsPrime p) (x : DualPadicInt p) : DualPadicInt p :=
  (x.1, PadicInt.zero hp)

theorem PadicInt.add_zero {p : Nat} (hp : IsPrime p) (x : PadicInt p) :
    PadicInt.add hp x (PadicInt.zero hp) = x := by
  rw [PadicInt.add_comm, PadicInt.zero_add]

theorem PadicInt.mul_zero {p : Nat} (hp : IsPrime p) (x : PadicInt p) :
    PadicInt.mul hp x (PadicInt.zero hp) = PadicInt.zero hp := by
  apply PadicInt.ext; intro n
  change (x.approx n * (0 % p ^ n)) % p ^ n = 0 % p ^ n
  simp

theorem PadicInt.zero_mul {p : Nat} (hp : IsPrime p) (x : PadicInt p) :
    PadicInt.mul hp (PadicInt.zero hp) x = PadicInt.zero hp := by
  rw [PadicInt.mul_comm, PadicInt.mul_zero]

theorem PadicInt.mul_one {p : Nat} (hp : IsPrime p) (x : PadicInt p) :
    PadicInt.mul hp x (PadicInt.one hp) = x := by
  rw [PadicInt.mul_comm, PadicInt.one_mul]

theorem PadicInt.add_mul {p : Nat} (hp : IsPrime p) (x y z : PadicInt p) :
    PadicInt.mul hp (PadicInt.add hp x y) z = PadicInt.add hp (PadicInt.mul hp x z) (PadicInt.mul hp y z) := by
  rw [PadicInt.mul_comm, PadicInt.mul_add, PadicInt.mul_comm hp z x, PadicInt.mul_comm hp z y]

theorem dualPadic_nsmul_eq {p : Nat} (hp : IsPrime p) (k : Nat) (x : DualPadicInt p) :
    ringNsmul (dualPadicZero hp) (dualPadicAdd hp) k x
    = (ringNsmul (PadicInt.zero hp) (PadicInt.add hp) k x.1,
       ringNsmul (PadicInt.zero hp) (PadicInt.add hp) k x.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change dualPadicAdd hp (ringNsmul (dualPadicZero hp) (dualPadicAdd hp) k x) x = _
    rw [ih]; rfl

theorem dualPadic_rpow_eq {p : Nat} (hp : IsPrime p) (x : DualPadicInt p) :
    ∀ k : Nat,
      ringRpow (dualPadicOne hp) (dualPadicMul hp) x k
      = (ringRpow (PadicInt.one hp) (PadicInt.mul hp) x.1 k,
         if k = 0 then PadicInt.zero hp
         else ringNsmul (PadicInt.zero hp) (PadicInt.add hp) k
                (PadicInt.mul hp (ringRpow (PadicInt.one hp) (PadicInt.mul hp) x.1 (k - 1)) x.2)) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change dualPadicMul hp (ringRpow (dualPadicOne hp) (dualPadicMul hp) x k) x = _
    rw [ih]
    unfold dualPadicMul
    apply Prod.ext
    · rfl
    · simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]
      cases k with
      | zero =>
        simp only [↓reduceIte, ringRpow, ringNsmul, PadicInt.zero_mul, PadicInt.add_zero, PadicInt.zero_add]
      | succ k =>
        simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]
        have hns_mul : ∀ (m : Nat) (u v : PadicInt p),
            PadicInt.mul hp (ringNsmul (PadicInt.zero hp) (PadicInt.add hp) m u) v
            = ringNsmul (PadicInt.zero hp) (PadicInt.add hp) m (PadicInt.mul hp u v) := by
          intro m u v
          induction m with
          | zero => exact PadicInt.zero_mul hp v
          | succ m ihm =>
            change PadicInt.mul hp (PadicInt.add hp _ u) v = PadicInt.add hp _ (PadicInt.mul hp u v)
            rw [PadicInt.add_mul, ihm]
        rw [hns_mul]
        have hrearr :
            PadicInt.mul hp (PadicInt.mul hp (ringRpow (PadicInt.one hp) (PadicInt.mul hp) x.1 k) x.2) x.1
            = PadicInt.mul hp (ringRpow (PadicInt.one hp) (PadicInt.mul hp) x.1 (k + 1)) x.2 := by
          change PadicInt.mul hp (PadicInt.mul hp (ringRpow _ _ x.1 k) x.2) x.1
               = PadicInt.mul hp (PadicInt.mul hp (ringRpow _ _ x.1 k) x.1) x.2
          rw [PadicInt.mul_assoc, PadicInt.mul_comm hp x.2 x.1, ← PadicInt.mul_assoc]
        rw [hrearr]
        change PadicInt.add hp (PadicInt.mul hp (ringRpow _ _ x.1 (k + 1)) x.2)
                 (ringNsmul _ _ (k + 1) (PadicInt.mul hp (ringRpow _ _ x.1 (k + 1)) x.2))
             = PadicInt.add hp (ringNsmul _ _ (k + 1) (PadicInt.mul hp (ringRpow _ _ x.1 (k + 1)) x.2))
                 (PadicInt.mul hp (ringRpow _ _ x.1 (k + 1)) x.2)
        exact PadicInt.add_comm hp _ _

/-- Theorem 14B.1 (`DualPadicInt p = Z_p[ε]/(ε^2)` is a `p`-Torsion-Free `FrobLiftRing`
    with Non-Trivial Frobenius Lift `φ(a + b ε) = a`):
    Combines `padicIntFrobLiftRing` on the first component with `p • (a^(p-1) * b)` on the
    nilpotent second component! -/
def dualPadicFrobLiftRing (p : Nat) (hp : IsPrime p) : FrobLiftRing (DualPadicInt p) p where
  zero := dualPadicZero hp
  one := dualPadicOne hp
  add := dualPadicAdd hp
  neg := dualPadicNeg hp
  mul := dualPadicMul hp
  phi := dualPadicPhi hp
  add_assoc := fun x y z => Prod.ext (PadicInt.add_assoc hp _ _ _) (PadicInt.add_assoc hp _ _ _)
  add_comm := fun x y => Prod.ext (PadicInt.add_comm hp _ _) (PadicInt.add_comm hp _ _)
  zero_add := fun x => Prod.ext (PadicInt.zero_add hp _) (PadicInt.zero_add hp _)
  add_left_neg := fun x => Prod.ext (PadicInt.add_left_neg hp _) (PadicInt.add_left_neg hp _)
  mul_assoc := fun x y z => by
    apply Prod.ext
    · exact PadicInt.mul_assoc hp _ _ _
    · change PadicInt.add hp (PadicInt.mul hp (PadicInt.mul hp x.1 y.1) z.2)
               (PadicInt.mul hp (PadicInt.add hp (PadicInt.mul hp x.1 y.2) (PadicInt.mul hp x.2 y.1)) z.1)
           = PadicInt.add hp (PadicInt.mul hp x.1 (PadicInt.add hp (PadicInt.mul hp y.1 z.2) (PadicInt.mul hp y.2 z.1)))
               (PadicInt.mul hp x.2 (PadicInt.mul hp y.1 z.1))
      simp only [PadicInt.add_mul, PadicInt.mul_add, PadicInt.mul_assoc, PadicInt.add_assoc]
  mul_comm := fun x y => by
    apply Prod.ext
    · exact PadicInt.mul_comm hp _ _
    · change PadicInt.add hp (PadicInt.mul hp x.1 y.2) (PadicInt.mul hp x.2 y.1)
           = PadicInt.add hp (PadicInt.mul hp y.1 x.2) (PadicInt.mul hp y.2 x.1)
      rw [PadicInt.add_comm, PadicInt.mul_comm hp x.1 y.2, PadicInt.mul_comm hp x.2 y.1]
  one_mul := fun x => by
    apply Prod.ext
    · exact PadicInt.one_mul hp _
    · change PadicInt.add hp (PadicInt.mul hp (PadicInt.one hp) x.2) (PadicInt.mul hp (PadicInt.zero hp) x.1) = x.2
      rw [PadicInt.one_mul, PadicInt.zero_mul, PadicInt.add_zero]
  mul_add := fun x y z => by
    apply Prod.ext
    · exact PadicInt.mul_add hp _ _ _
    · change PadicInt.add hp (PadicInt.mul hp x.1 (PadicInt.add hp y.2 z.2))
               (PadicInt.mul hp x.2 (PadicInt.add hp y.1 z.1))
           = PadicInt.add hp (PadicInt.add hp (PadicInt.mul hp x.1 y.2) (PadicInt.mul hp x.2 y.1))
               (PadicInt.add hp (PadicInt.mul hp x.1 z.2) (PadicInt.mul hp x.2 z.1))
      rw [PadicInt.mul_add, PadicInt.mul_add]
      calc
        PadicInt.add hp (PadicInt.add hp (PadicInt.mul hp x.1 y.2) (PadicInt.mul hp x.1 z.2))
          (PadicInt.add hp (PadicInt.mul hp x.2 y.1) (PadicInt.mul hp x.2 z.1))
            = PadicInt.add hp (PadicInt.mul hp x.1 y.2)
                (PadicInt.add hp (PadicInt.mul hp x.1 z.2)
                  (PadicInt.add hp (PadicInt.mul hp x.2 y.1) (PadicInt.mul hp x.2 z.1))) := PadicInt.add_assoc hp _ _ _
        _ = PadicInt.add hp (PadicInt.mul hp x.1 y.2)
              (PadicInt.add hp (PadicInt.mul hp x.2 y.1)
                (PadicInt.add hp (PadicInt.mul hp x.1 z.2) (PadicInt.mul hp x.2 z.1))) := by
              congr 1; rw [← PadicInt.add_assoc, PadicInt.add_comm hp (PadicInt.mul hp x.1 z.2), PadicInt.add_assoc]
        _ = _ := (PadicInt.add_assoc hp _ _ _).symm
  phi_zero := rfl
  phi_one := rfl
  phi_add := fun _ _ => Prod.ext rfl (PadicInt.zero_add hp _).symm
  phi_neg := fun _ => Prod.ext rfl (by
    apply PadicInt.ext; intro n
    change 0 % p ^ n = (p ^ n - 0 % p ^ n) % p ^ n
    simp)
  phi_mul := fun _ _ => Prod.ext rfl (by
    change PadicInt.zero hp = PadicInt.add hp (PadicInt.mul hp _ (PadicInt.zero hp)) (PadicInt.mul hp (PadicInt.zero hp) _)
    rw [PadicInt.mul_zero, PadicInt.zero_mul, PadicInt.zero_add])
  p_torsion_free := fun x y h => by
    rw [dualPadic_nsmul_eq, dualPadic_nsmul_eq] at h
    exact Prod.ext (PadicInt.p_torsion_free hp _ _ (congrArg Prod.fst h))
                   (PadicInt.p_torsion_free hp _ _ (congrArg Prod.snd h))
  phi_lift := fun x => by
    have ⟨y1, hy1⟩ := (padicIntFrobLiftRing p hp).phi_lift x.1
    let term2 := PadicInt.mul hp (ringRpow (PadicInt.one hp) (PadicInt.mul hp) x.1 (p - 1)) x.2
    refine ⟨(y1, PadicInt.neg hp term2), ?_⟩
    rw [dualPadic_rpow_eq, dualPadic_nsmul_eq]
    have hp_ne0 : p ≠ 0 := by have := hp.1; omega
    simp only [hp_ne0, ↓reduceIte]
    apply Prod.ext
    · exact hy1
    · change PadicInt.zero hp
           = PadicInt.add hp (ringNsmul (PadicInt.zero hp) (PadicInt.add hp) p term2)
               (ringNsmul (PadicInt.zero hp) (PadicInt.add hp) p (PadicInt.neg hp term2))
      have hns_neg : ∀ (m : Nat) (u : PadicInt p),
          ringNsmul (PadicInt.zero hp) (PadicInt.add hp) m (PadicInt.neg hp u)
          = PadicInt.neg hp (ringNsmul (PadicInt.zero hp) (PadicInt.add hp) m u) := by
        intro m u
        let A := padicIntFrobLiftRing p hp
        exact A.nsmul_neg m u
      rw [hns_neg, PadicInt.add_comm, PadicInt.add_left_neg]

/-- Canonical Joyal `δ`-ring structure on `Z_p[ε]/(ε^2)` derived via Theorem 8C.1! -/
noncomputable def dualPadicDeltaRing (p : Nat) (hp : IsPrime p) : DeltaRing (DualPadicInt p) p :=
  (dualPadicFrobLiftRing p hp).toDeltaRing hp

/-! ### Part 3: Complete Bhatt–Scholze Oriented Prisms & Concrete Witness `(Z_2[ε]/(ε^2), (2 + ε))` -/

/-- Exact membership in the `n`-th power of the two-generator ideal `(a, b)^n` inside ANY
    Joyal `δ`-ring `D`:
      `x ∈ (a, b)^n  ⟺  ∃ c : Nat → A, x = ∑_{k=0}^n c(k) * a^k * b^(n - k)`. -/
def InTwoGenIdealPow {A : Type} {p : Nat} (D : DeltaRing A p) (a b : A) (n : Nat) (x : A) : Prop :=
  ∃ c : Nat → A,
    x = ringSum D.zero D.add (n + 1) (fun k => D.mul (c k) (D.mul (D.rpow a k) (D.rpow b (n - k))))

theorem InTwoGenIdealPow.zero_mem {A : Type} {p : Nat} (D : DeltaRing A p) (a b : A) (n : Nat) :
    InTwoGenIdealPow D a b n D.zero := by
  refine ⟨fun _ => D.zero, ?_⟩
  have h0 : ∀ m : Nat, ringSum D.zero D.add m (fun k => D.mul D.zero (D.mul (D.rpow a k) (D.rpow b (n - k)))) = D.zero := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => change D.add _ _ = D.zero; dsimp only; rw [ih, D.zero_mul, D.zero_add]
  exact (h0 (n + 1)).symm

theorem InTwoGenIdealPow.add_mem {A : Type} {p : Nat} (D : DeltaRing A p) (a b : A) (n : Nat)
    {x y : A} (hx : InTwoGenIdealPow D a b n x) (hy : InTwoGenIdealPow D a b n y) :
    InTwoGenIdealPow D a b n (D.add x y) := by
  rcases hx with ⟨cx, rfl⟩
  rcases hy with ⟨cy, rfl⟩
  refine ⟨fun k => D.add (cx k) (cy k), ?_⟩
  have hsum_add : ∀ m : Nat,
      D.add (ringSum D.zero D.add m (fun k => D.mul (cx k) (D.mul (D.rpow a k) (D.rpow b (n - k)))))
            (ringSum D.zero D.add m (fun k => D.mul (cy k) (D.mul (D.rpow a k) (D.rpow b (n - k)))))
      = ringSum D.zero D.add m (fun k => D.mul (D.add (cx k) (cy k)) (D.mul (D.rpow a k) (D.rpow b (n - k)))) := by
    intro m; induction m with
    | zero => exact D.zero_add D.zero
    | succ m ih =>
      change D.add (D.add _ _) (D.add _ _) = D.add _ (D.mul (D.add (cx m) (cy m)) _)
      rw [D.add_mul, ← ih]
      calc
        D.add (D.add (ringSum D.zero D.add m _) (D.mul (cx m) _))
              (D.add (ringSum D.zero D.add m _) (D.mul (cy m) _))
            = D.add (ringSum D.zero D.add m _)
                (D.add (D.mul (cx m) _) (D.add (ringSum D.zero D.add m _) (D.mul (cy m) _))) := D.add_assoc _ _ _
        _ = D.add (ringSum D.zero D.add m _)
              (D.add (ringSum D.zero D.add m _) (D.add (D.mul (cx m) _) (D.mul (cy m) _))) := by
              congr 1; rw [← D.add_assoc, D.add_comm (D.mul (cx m) _), D.add_assoc]
        _ = _ := (D.add_assoc _ _ _).symm
  exact hsum_add (n + 1)

theorem InTwoGenIdealPow.neg_mem {A : Type} {p : Nat} (D : DeltaRing A p) (a b : A) (n : Nat)
    {x : A} (hx : InTwoGenIdealPow D a b n x) :
    InTwoGenIdealPow D a b n (D.neg x) := by
  rcases hx with ⟨c, rfl⟩
  refine ⟨fun k => D.neg (c k), ?_⟩
  have hsum_neg : ∀ m : Nat,
      D.neg (ringSum D.zero D.add m (fun k => D.mul (c k) (D.mul (D.rpow a k) (D.rpow b (n - k)))))
      = ringSum D.zero D.add m (fun k => D.mul (D.neg (c k)) (D.mul (D.rpow a k) (D.rpow b (n - k)))) := by
    intro m; induction m with
    | zero => exact D.neg_zero
    | succ m ih =>
      change D.neg (D.add _ _) = D.add _ (D.mul (D.neg (c m)) _)
      rw [D.neg_add, D.neg_mul, ih]
  exact hsum_neg (n + 1)

/-- Any multiple `w * a^n` belongs to `(a, b)^n`! -/
theorem InTwoGenIdealPow.left_pow_mul_mem {A : Type} {p : Nat} (D : DeltaRing A p)
    (a b : A) (n : Nat) (w : A) :
    InTwoGenIdealPow D a b n (D.mul w (D.rpow a n)) := by
  refine ⟨fun k => if k = n then w else D.zero, ?_⟩
  have hpre : ∀ m : Nat, m ≤ n →
      ringSum D.zero D.add m
        (fun k => D.mul (if k = n then w else D.zero) (D.mul (D.rpow a k) (D.rpow b (n - k)))) = D.zero := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih =>
      change D.add _ _ = D.zero
      have hne : m ≠ n := by omega
      simp only [hne, ↓reduceIte, D.zero_mul, ih (by omega), D.zero_add]
  change D.mul w (D.rpow a n)
       = D.add (ringSum D.zero D.add n (fun k => D.mul (if k = n then w else D.zero) (D.mul (D.rpow a k) (D.rpow b (n - k)))))
               (D.mul (if n = n then w else D.zero) (D.mul (D.rpow a n) (D.rpow b (n - n))))
  rw [hpre n (Nat.le_refl n), D.zero_add]
  simp only [↓reduceIte, Nat.sub_self, D.rpow_zero, D.mul_one]

/-- Complete Non-Crystalline Bhatt–Scholze Oriented Prism `(A, (ξ))` over prime `p`:
    Requires all four Bhatt–Scholze oriented prism axioms (*Annals of Math.* 2022, Def. 3.2):
      (1) Joyal `δ`-ring `D : DeltaRing A p`,
      (2) Cartier divisor (`xi` is a non-zero-divisor in `A`),
      (3) Distinguishedness (`D.IsDistinguished xi`, forcing `p • 1 ∈ (ξ, φ(ξ))`),
      (4) Classical `(p, ξ)`-adic separation (`⋂_n (p, ξ)^n = {0}`) AND completeness
          (every `(p, ξ)`-adic Cauchy sequence has a limit in `A`),
    together with our strictly stronger Observer Axiom (O3) non-crystalline / char-0 slice condition:
      (5) Non-degeneracy (`p • 1 ∉ (ξ)`, excluding crystalline prisms `(W(k), (p))` and forcing
          `φ(ξ) ∉ (ξ)` and `φ(ξ) ≠ ξ`). -/
structure CompleteOrientedPrism (A : Type) (p : Nat) where
  deltaRing : DeltaRing A p
  xi : A
  xi_non_zero_divisor : ∀ x : A, deltaRing.mul xi x = deltaRing.zero → x = deltaRing.zero
  xi_distinguished : deltaRing.IsDistinguished xi
  adically_separated :
    ∀ x : A, (∀ n : Nat, InTwoGenIdealPow deltaRing (deltaRing.nsmul p deltaRing.one) xi n x) →
      x = deltaRing.zero
  adically_complete :
    ∀ s : Nat → A,
      (∀ n : Nat, InTwoGenIdealPow deltaRing (deltaRing.nsmul p deltaRing.one) xi n
                    (deltaRing.add (s (n + 1)) (deltaRing.neg (s n)))) →
      ∃ L : A, ∀ n : Nat, InTwoGenIdealPow deltaRing (deltaRing.nsmul p deltaRing.one) xi n
                            (deltaRing.add L (deltaRing.neg (s n)))
  p_not_in_xi : ¬ deltaRing.IdealMem xi (deltaRing.nsmul p deltaRing.one)

/-- Every `CompleteOrientedPrism` has unique `(p, ξ)`-adic limits AND non-invariant prismatic
    leg `φ(ξ) ∉ (ξ)` and `φ(ξ) ≠ ξ`! -/
theorem CompleteOrientedPrism.unique_limits_and_leg_non_invariant {A : Type} {p : Nat}
    (P : CompleteOrientedPrism A p) (hp : IsPrime p) :
    (∀ (s : Nat → A) (L1 L2 : A),
      (∀ n : Nat, InTwoGenIdealPow P.deltaRing (P.deltaRing.nsmul p P.deltaRing.one) P.xi n
                    (P.deltaRing.add L1 (P.deltaRing.neg (s n)))) →
      (∀ n : Nat, InTwoGenIdealPow P.deltaRing (P.deltaRing.nsmul p P.deltaRing.one) P.xi n
                    (P.deltaRing.add L2 (P.deltaRing.neg (s n)))) →
      L1 = L2) ∧
    (¬ P.deltaRing.IdealMem P.xi (P.deltaRing.phi P.xi) ∧ P.deltaRing.phi P.xi ≠ P.xi) := by
  let D := P.deltaRing
  refine ⟨?_, D.distinguished_leg_non_invariant hp P.xi_distinguished P.p_not_in_xi⟩
  intro s L1 L2 hL1 hL2
  have hdiff : D.add L1 (D.neg L2) = D.zero := by
    apply P.adically_separated
    intro n
    have h1 := hL1 n
    have h2 := InTwoGenIdealPow.neg_mem D _ _ n (hL2 n)
    have hadd := InTwoGenIdealPow.add_mem D _ _ n h1 h2
    have hneg_neg : ∀ z : A, D.neg (D.neg z) = z := by
      intro z
      apply D.add_left_cancel (a := D.neg z)
      rw [D.add_right_neg, D.add_left_neg]
    have heq : D.add (D.add L1 (D.neg (s n))) (D.neg (D.add L2 (D.neg (s n)))) = D.add L1 (D.neg L2) := by
      rw [D.neg_add, hneg_neg]
      calc
        D.add (D.add L1 (D.neg (s n))) (D.add (D.neg L2) (s n))
            = D.add L1 (D.add (D.neg (s n)) (D.add (D.neg L2) (s n))) := D.add_assoc _ _ _
        _ = D.add L1 (D.add (D.neg L2) (D.add (D.neg (s n)) (s n))) := by
              congr 1; rw [← D.add_assoc, D.add_comm (D.neg (s n)) (D.neg L2), D.add_assoc]
        _ = D.add L1 (D.neg L2) := by rw [D.add_left_neg, D.add_zero]
    rw [heq] at hadd; exact hadd
  have hadd := congrArg (fun z => D.add z L2) hdiff
  rw [D.add_assoc, D.add_left_neg, D.add_zero, D.zero_add] at hadd
  exact hadd

/-- Helper: in `DualPadicInt 2`, `(2 • 1)^k * (2, 1)^m` is divisible by `2^(k + m - 1)` whenever `1 ≤ k + m`,
    hence EVERY element of `(2, 2 + ε)^(n + 1)` vanishes mod `2^n` in BOTH coordinates! -/
theorem dualPadic_p2_ideal_pow_subset_2pow (n : Nat) (x : DualPadicInt 2)
    (hx : InTwoGenIdealPow (dualPadicDeltaRing 2 isPrime_two_witness)
            ((dualPadicDeltaRing 2 isPrime_two_witness).nsmul 2 (dualPadicDeltaRing 2 isPrime_two_witness).one)
            (PadicInt.ofNat isPrime_two_witness 2, PadicInt.one isPrime_two_witness) (n + 1) x) :
    x.1.approx n = 0 ∧ x.2.approx n = 0 := by
  let hp2 := isPrime_two_witness
  let D := dualPadicDeltaRing 2 hp2
  let xi : DualPadicInt 2 := (PadicInt.ofNat hp2 2, PadicInt.one hp2)
  let two : DualPadicInt 2 := D.nsmul 2 D.one
  have htwo_eq : two = (PadicInt.ofNat hp2 2, PadicInt.zero hp2) := by
    apply Prod.ext
    · apply PadicInt.ext; intro m
      change ((0 % 2 ^ m + 1 % 2 ^ m) % 2 ^ m + 1 % 2 ^ m) % 2 ^ m = 2 % 2 ^ m
      rw [Nat.zero_mod, Nat.zero_add, Nat.mod_mod, mod_add_eq]
    · apply PadicInt.ext; intro m
      change ((0 % 2 ^ m + 0 % 2 ^ m) % 2 ^ m + 0 % 2 ^ m) % 2 ^ m = 0 % 2 ^ m
      simp
  -- For any `r`, `two ^ r = (ofNat (2^r), 0)`
  have htwo_pow : ∀ r : Nat, D.rpow two r = (PadicInt.ofNat hp2 (2 ^ r), PadicInt.zero hp2) := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
      change dualPadicMul hp2 (D.rpow two r) two = _
      rw [ih, htwo_eq]
      apply Prod.ext
      · apply PadicInt.ext; intro m
        change ((2 ^ r % 2 ^ m) * (2 % 2 ^ m)) % 2 ^ m = 2 ^ (r + 1) % 2 ^ m
        rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.pow_succ]
      · change PadicInt.add hp2 (PadicInt.mul hp2 _ (PadicInt.zero hp2)) (PadicInt.mul hp2 (PadicInt.zero hp2) _) = _
        rw [PadicInt.mul_zero, PadicInt.zero_mul, PadicInt.zero_add]
  -- For any `r`, `xi ^ r` has `.1 = ofNat (2^r)` and for `r ≥ 1`, `.2 = ofNat (r * 2^(r - 1))`
  have hxi_pow : ∀ r : Nat,
      (D.rpow xi r).1 = PadicInt.ofNat hp2 (2 ^ r) ∧
      (D.rpow xi r).2 = if r = 0 then PadicInt.zero hp2 else PadicInt.ofNat hp2 (r * 2 ^ (r - 1)) := by
    intro r
    have hr := dualPadic_rpow_eq hp2 xi r
    have hpow2 : ∀ t : Nat, ringRpow (PadicInt.one hp2) (PadicInt.mul hp2) (PadicInt.ofNat hp2 2) t
        = PadicInt.ofNat hp2 (2 ^ t) := by
      intro t; apply PadicInt.ext; intro m
      rw [PadicInt.rpow_approx]
      change ((2 % 2 ^ m) ^ t) % 2 ^ m = 2 ^ t % 2 ^ m
      clear hr
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Nat.pow_succ, Nat.mul_mod, iht, mod_mul_eq, Nat.mul_mod_mod, ← Nat.pow_succ]
    have h1 : (D.rpow xi r).1 = PadicInt.ofNat hp2 (2 ^ r) := by
      change (ringRpow (dualPadicOne hp2) (dualPadicMul hp2) xi r).1 = _
      rw [hr]; exact hpow2 r
    have h2 : (D.rpow xi r).2 = if r = 0 then PadicInt.zero hp2 else PadicInt.ofNat hp2 (r * 2 ^ (r - 1)) := by
      change (ringRpow (dualPadicOne hp2) (dualPadicMul hp2) xi r).2 = _
      rw [hr]
      by_cases hr0 : r = 0
      · simp [hr0]
      · simp only [hr0, ↓reduceIte]
        rw [hpow2 (r - 1)]
        apply PadicInt.ext; intro m
        rw [PadicInt.nsmul_approx]
        change (r * ((2 ^ (r - 1) % 2 ^ m * (1 % 2 ^ m)) % 2 ^ m)) % 2 ^ m = (r * 2 ^ (r - 1)) % 2 ^ m
        rw [mod_mul_eq, Nat.mul_one, Nat.mul_mod_mod]
    exact ⟨h1, h2⟩
  -- For EVERY `k ≤ n + 1`, the monomial `M_k = two^k * xi^(n + 1 - k)` vanishes mod `2^n` in BOTH coordinates!
  have hmon_zero : ∀ k : Nat, k ≤ n + 1 →
      (D.mul (D.rpow two k) (D.rpow xi (n + 1 - k))).1.approx n = 0 ∧
      (D.mul (D.rpow two k) (D.rpow xi (n + 1 - k))).2.approx n = 0 := by
    intro k hk
    have ⟨hxi1, hxi2⟩ := hxi_pow (n + 1 - k)
    change (dualPadicMul hp2 (D.rpow two k) (D.rpow xi (n + 1 - k))).1.approx n = 0 ∧
           (dualPadicMul hp2 (D.rpow two k) (D.rpow xi (n + 1 - k))).2.approx n = 0
    unfold dualPadicMul
    rw [htwo_pow k, hxi1, hxi2]
    refine ⟨?_, ?_⟩
    · change ((2 ^ k % 2 ^ n) * (2 ^ (n + 1 - k) % 2 ^ n)) % 2 ^ n = 0
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add,
          show k + (n + 1 - k) = n + 1 by omega, Nat.pow_succ, Nat.mul_mod_right]
    · by_cases hrem0 : n + 1 - k = 0
      · simp only [hrem0, ↓reduceIte, PadicInt.mul_zero, PadicInt.zero_mul, PadicInt.zero_add]
        change 0 % 2 ^ n = 0; exact Nat.zero_mod _
      · simp only [hrem0, ↓reduceIte, PadicInt.zero_mul, PadicInt.add_zero]
        change ((2 ^ k % 2 ^ n) * (((n + 1 - k) * 2 ^ (n + 1 - k - 1)) % 2 ^ n)) % 2 ^ n = 0
        rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
        have hrearr : 2 ^ k * ((n + 1 - k) * 2 ^ (n + 1 - k - 1)) = 2 ^ n * (n + 1 - k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) (n + 1 - k), Nat.mul_assoc, ← Nat.pow_add,
              show k + (n + 1 - k - 1) = n by omega, Nat.mul_comm]
        rw [hrearr, Nat.mul_mod_right]
  -- Now sum over `k < m ≤ n + 2`: every term `c k * M_k` vanishes mod `2^n` in BOTH coordinates!
  rcases hx with ⟨c, rfl⟩
  have hsum_zero : ∀ m : Nat, m ≤ n + 2 →
      (ringSum D.zero D.add m (fun k => D.mul (c k) (D.mul (D.rpow two k) (D.rpow xi (n + 1 - k))))).1.approx n = 0 ∧
      (ringSum D.zero D.add m (fun k => D.mul (c k) (D.mul (D.rpow two k) (D.rpow xi (n + 1 - k))))).2.approx n = 0 := by
    intro m hm; induction m with
    | zero => exact ⟨Nat.zero_mod _, Nat.zero_mod _⟩
    | succ m ih =>
      have ⟨ih1, ih2⟩ := ih (by omega)
      have ⟨hm1, hm2⟩ := hmon_zero m (by omega)
      have hterm1 : (D.mul (c m) (D.mul (D.rpow two m) (D.rpow xi (n + 1 - m)))).1.approx n = 0 := by
        change ((c m).1.approx n * (D.mul (D.rpow two m) (D.rpow xi (n + 1 - m))).1.approx n) % 2 ^ n = 0
        rw [hm1, Nat.mul_zero, Nat.zero_mod]
      have hterm2 : (D.mul (c m) (D.mul (D.rpow two m) (D.rpow xi (n + 1 - m)))).2.approx n = 0 := by
        change (((c m).1.approx n * (D.mul (D.rpow two m) (D.rpow xi (n + 1 - m))).2.approx n) % 2 ^ n
              + ((c m).2.approx n * (D.mul (D.rpow two m) (D.rpow xi (n + 1 - m))).1.approx n) % 2 ^ n) % 2 ^ n = 0
        rw [hm1, hm2, Nat.mul_zero, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.zero_mod]
      refine ⟨?_, ?_⟩
      · change ((ringSum D.zero D.add m _).1.approx n + (D.mul (c m) _).1.approx n) % 2 ^ n = 0
        rw [ih1, hterm1, Nat.zero_add, Nat.zero_mod]
      · change ((ringSum D.zero D.add m _).2.approx n + (D.mul (c m) _).2.approx n) % 2 ^ n = 0
        rw [ih2, hterm2, Nat.zero_add, Nat.zero_mod]
  exact hsum_zero (n + 2) (Nat.le_refl _)

/-- Theorem 14C (Full Theorem-Level Closure of Round 6 LOW-1 — Concrete Complete Bhatt–Scholze
    Oriented Prism Witness `(Z_2[ε]/(ε^2), (2 + ε))`):
    Constructs `(Z_2[ε]/(ε^2), (2 + ε))` as a concrete `CompleteOrientedPrism` verifying all
    four Bhatt–Scholze oriented prism axioms (1)–(4) plus our strictly stronger Observer Axiom
    (O3) non-crystalline slice condition (5):
      (1) Joyal `δ`-ring `dualPadicDeltaRing 2`,
      (2) Cartier divisor (`xi = 2 + ε` is a non-zero-divisor),
      (3) Distinguishedness (`δ(ξ) = (-1, -2)` with explicit inverse `(-1, 2)`),
      (4) Classical `(2, ξ)`-adic separation AND completeness (via `(2, ξ)^(n+1) ⊆ (2^n) ⊆ (2, ξ)^n`),
      (5) Observer (O3) non-crystalline slice (`2 • 1 ∉ (ξ)`, forcing `φ(ξ) ∉ (ξ)` and `φ(ξ) ≠ ξ`)! -/
noncomputable def dualPadic_p2_complete_bhatt_scholze_prism :
    CompleteOrientedPrism (DualPadicInt 2) 2 :=
  let hp2 := isPrime_two_witness
  let A := dualPadicFrobLiftRing 2 hp2
  let D := dualPadicDeltaRing 2 hp2
  let xi : DualPadicInt 2 := (PadicInt.ofNat hp2 2, PadicInt.one hp2)
  have htwo_eq : D.nsmul 2 D.one = (PadicInt.ofNat hp2 2, PadicInt.zero hp2) := by
    apply Prod.ext
    · apply PadicInt.ext; intro m
      change ((0 % 2 ^ m + 1 % 2 ^ m) % 2 ^ m + 1 % 2 ^ m) % 2 ^ m = 2 % 2 ^ m
      rw [Nat.zero_mod, Nat.zero_add, Nat.mod_mod, mod_add_eq]
    · apply PadicInt.ext; intro m
      change ((0 % 2 ^ m + 0 % 2 ^ m) % 2 ^ m + 0 % 2 ^ m) % 2 ^ m = 0 % 2 ^ m
      simp
  have h2pow_in_ideal : ∀ (n : Nat) (x : DualPadicInt 2),
      x.1.approx n = 0 → x.2.approx n = 0 →
      InTwoGenIdealPow D (D.nsmul 2 D.one) xi n x := by
    intro n x hx1 hx2
    rcases (PadicInt.p_pow_dvd_iff_approx_zero hp2 n x.1).mpr hx1 with ⟨w1, hw1⟩
    rcases (PadicInt.p_pow_dvd_iff_approx_zero hp2 n x.2).mpr hx2 with ⟨w2, hw2⟩
    have htwo_pow : D.rpow (D.nsmul 2 D.one) n = (PadicInt.ofNat hp2 (2 ^ n), PadicInt.zero hp2) := by
      clear hx1 hx2 w1 hw1 w2 hw2
      induction n with
      | zero => rfl
      | succ n ih =>
        change dualPadicMul hp2 (D.rpow (D.nsmul 2 D.one) n) (D.nsmul 2 D.one) = _
        rw [ih, htwo_eq]
        apply Prod.ext
        · apply PadicInt.ext; intro m
          change ((2 ^ n % 2 ^ m) * (2 % 2 ^ m)) % 2 ^ m = 2 ^ (n + 1) % 2 ^ m
          rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.pow_succ]
        · change PadicInt.add hp2 (PadicInt.mul hp2 _ (PadicInt.zero hp2)) (PadicInt.mul hp2 (PadicInt.zero hp2) _) = _
          rw [PadicInt.mul_zero, PadicInt.zero_mul, PadicInt.zero_add]
    have hx_eq : x = D.mul (w1, w2) (D.rpow (D.nsmul 2 D.one) n) := by
      rw [htwo_pow]
      apply Prod.ext
      · rw [hw1]; apply PadicInt.ext; intro m
        rw [PadicInt.nsmul_approx]
        change (2 ^ n * w1.approx m) % 2 ^ m = (w1.approx m * (2 ^ n % 2 ^ m)) % 2 ^ m
        rw [Nat.mul_mod_mod, Nat.mul_comm]
      · rw [hw2]; apply PadicInt.ext; intro m
        rw [PadicInt.nsmul_approx]
        change (2 ^ n * w2.approx m) % 2 ^ m
             = ((w1.approx m * (0 % 2 ^ m)) % 2 ^ m + (w2.approx m * (2 ^ n % 2 ^ m)) % 2 ^ m) % 2 ^ m
        rw [Nat.zero_mod, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, Nat.mul_mod_mod, Nat.mul_comm]
    rw [hx_eq]
    exact InTwoGenIdealPow.left_pow_mul_mem D (D.nsmul 2 D.one) xi n (w1, w2)
  { deltaRing := D
    xi := xi
    xi_non_zero_divisor := fun x hx => by
      have hx1 : PadicInt.mul hp2 (PadicInt.ofNat hp2 2) x.1 = PadicInt.zero hp2 := congrArg Prod.fst hx
      have h2x1 : ringNsmul (PadicInt.zero hp2) (PadicInt.add hp2) 2 x.1
          = ringNsmul (PadicInt.zero hp2) (PadicInt.add hp2) 2 (PadicInt.zero hp2) := by
        apply PadicInt.ext; intro m
        rw [PadicInt.nsmul_approx, PadicInt.nsmul_approx]
        have hm := congrArg (fun z => z.approx m) hx1
        change ((2 % 2 ^ m) * x.1.approx m) % 2 ^ m = 0 % 2 ^ m at hm
        rw [Nat.mod_mul_mod] at hm
        change (2 * x.1.approx m) % 2 ^ m = (2 * (0 % 2 ^ m)) % 2 ^ m
        rw [hm, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod]
      have ha0 : x.1 = PadicInt.zero hp2 := PadicInt.p_torsion_free hp2 _ _ h2x1
      have hx2 : PadicInt.add hp2 (PadicInt.mul hp2 (PadicInt.ofNat hp2 2) x.2)
                   (PadicInt.mul hp2 (PadicInt.one hp2) x.1) = PadicInt.zero hp2 := congrArg Prod.snd hx
      rw [ha0, PadicInt.mul_zero, PadicInt.add_zero] at hx2
      have h2x2 : ringNsmul (PadicInt.zero hp2) (PadicInt.add hp2) 2 x.2
          = ringNsmul (PadicInt.zero hp2) (PadicInt.add hp2) 2 (PadicInt.zero hp2) := by
        apply PadicInt.ext; intro m
        rw [PadicInt.nsmul_approx, PadicInt.nsmul_approx]
        have hm := congrArg (fun z => z.approx m) hx2
        change ((2 % 2 ^ m) * x.2.approx m) % 2 ^ m = 0 % 2 ^ m at hm
        rw [Nat.mod_mul_mod] at hm
        change (2 * x.2.approx m) % 2 ^ m = (2 * (0 % 2 ^ m)) % 2 ^ m
        rw [hm, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod]
      have hb0 : x.2 = PadicInt.zero hp2 := PadicInt.p_torsion_free hp2 _ _ h2x2
      exact Prod.ext ha0 hb0
    xi_distinguished := by
      -- Prove `D.delta xi = (-1, -2)` and exhibit its exact inverse `(-1, 2)`!
      let m1 : PadicInt 2 := PadicInt.neg hp2 (PadicInt.one hp2)
      let p2 : PadicInt 2 := PadicInt.ofNat hp2 2
      let m2 : PadicInt 2 := PadicInt.neg hp2 p2
      have hdelta : D.delta xi = (m1, m2) := by
        have hspec : A.phi xi = A.add (A.rpow xi 2) (A.nsmul 2 (D.delta xi)) :=
          Classical.choose_spec (A.phi_lift xi)
        apply A.p_torsion_free
        change A.nsmul 2 (D.delta xi) = A.nsmul 2 (m1, m2)
        apply A.add_left_cancel (a := A.rpow xi 2)
        rw [← hspec]
        -- Check `A.phi xi = A.add (A.rpow xi 2) (A.nsmul 2 (m1, m2))` coordinate-by-coordinate!
        apply Prod.ext
        · apply PadicInt.ext; intro m
          have h1 : (A.rpow xi 2).1.approx m = 4 % 2 ^ m := by
            change ((1 % 2 ^ m * (2 % 2 ^ m)) % 2 ^ m * (2 % 2 ^ m)) % 2 ^ m = 4 % 2 ^ m
            rw [mod_mul_eq 1 2, Nat.one_mul, mod_mul_eq]
          have h2 : (A.nsmul 2 (m1, m2)).1.approx m = ((2 ^ m - 1 % 2 ^ m) + (2 ^ m - 1 % 2 ^ m)) % 2 ^ m := by
            change ((0 % 2 ^ m + (2 ^ m - 1 % 2 ^ m) % 2 ^ m) % 2 ^ m + (2 ^ m - 1 % 2 ^ m) % 2 ^ m) % 2 ^ m = _
            rw [Nat.zero_mod, Nat.zero_add, Nat.mod_mod, mod_add_eq]
          change 2 % 2 ^ m = ((A.rpow xi 2).1.approx m + (A.nsmul 2 (m1, m2)).1.approx m) % 2 ^ m
          rw [h1, h2, mod_add_eq]
          cases m with
          | zero => simp
          | succ m =>
            have h1lt : 1 < 2 ^ (m + 1) := by
              rw [Nat.pow_succ]; have := Nat.one_le_pow m 2 (by omega); omega
            rw [Nat.mod_eq_of_lt h1lt]
            have heq : 4 + ((2 ^ (m + 1) - 1) + (2 ^ (m + 1) - 1)) = 2 + 2 ^ (m + 1) * 2 := by omega
            rw [heq, Nat.add_mul_mod_self_left]
        · apply PadicInt.ext; intro m
          have h1 : (A.rpow xi 2).2.approx m = 4 % 2 ^ m := by
            have hr := dualPadic_rpow_eq hp2 xi 2
            have h2s : (A.rpow xi 2).2 = ringNsmul (PadicInt.zero hp2) (PadicInt.add hp2) 2
                (PadicInt.mul hp2 (ringRpow (PadicInt.one hp2) (PadicInt.mul hp2) (PadicInt.ofNat hp2 2) 1) (PadicInt.one hp2)) := by
              change (ringRpow (dualPadicOne hp2) (dualPadicMul hp2) xi 2).2 = _
              rw [hr]; rfl
            rw [h2s, PadicInt.nsmul_approx]
            change (2 * ((((1 % 2 ^ m * (2 % 2 ^ m)) % 2 ^ m) * (1 % 2 ^ m)) % 2 ^ m)) % 2 ^ m = 4 % 2 ^ m
            rw [mod_mul_eq 1 2, Nat.one_mul, mod_mul_eq, Nat.mul_one, Nat.mul_mod_mod]
          have h2 : (A.nsmul 2 (m1, m2)).2.approx m = ((2 ^ m - 2 % 2 ^ m) + (2 ^ m - 2 % 2 ^ m)) % 2 ^ m := by
            change ((0 % 2 ^ m + (2 ^ m - 2 % 2 ^ m) % 2 ^ m) % 2 ^ m + (2 ^ m - 2 % 2 ^ m) % 2 ^ m) % 2 ^ m = _
            rw [Nat.zero_mod, Nat.zero_add, Nat.mod_mod, mod_add_eq]
          change 0 % 2 ^ m = ((A.rpow xi 2).2.approx m + (A.nsmul 2 (m1, m2)).2.approx m) % 2 ^ m
          rw [h1, h2, mod_add_eq]
          cases m with
          | zero => simp
          | succ m =>
            cases m with
            | zero => simp
            | succ m =>
              have h2lt : 2 < 2 ^ (m + 2) := by
                rw [Nat.pow_succ, Nat.pow_succ]; have := Nat.one_le_pow m 2 (by omega); omega
              rw [Nat.mod_eq_of_lt h2lt]
              have heq : 4 + ((2 ^ (m + 2) - 2) + (2 ^ (m + 2) - 2)) = 2 ^ (m + 2) * 2 := by omega
              rw [heq, Nat.mul_mod_right, Nat.zero_mod]
      refine ⟨(m1, p2), ?_⟩
      rw [hdelta]
      apply Prod.ext
      · apply PadicInt.ext; intro m
        change (((2 ^ m - 1 % 2 ^ m) % 2 ^ m) * ((2 ^ m - 1 % 2 ^ m) % 2 ^ m)) % 2 ^ m = 1 % 2 ^ m
        rw [mod_mul_eq]
        cases m with
        | zero => simp
        | succ m =>
          have h1lt : 1 < 2 ^ (m + 1) := by
            rw [Nat.pow_succ]; have := Nat.one_le_pow m 2 (by omega); omega
          rw [Nat.mod_eq_of_lt h1lt]
          have hsq : (2 ^ (m + 1) - 1) * (2 ^ (m + 1) - 1) = 1 + 2 ^ (m + 1) * (2 ^ (m + 1) - 2) := by
            have hge2 : 2 ≤ 2 ^ (m + 1) := by omega
            have h1 : (2 ^ (m + 1) - 1) * (2 ^ (m + 1) - 1) + (2 ^ (m + 1) - 1)
                = (2 ^ (m + 1) - 1) * 2 ^ (m + 1) := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
            have h2 : 2 ^ (m + 1) * (2 ^ (m + 1) - 2) + 2 ^ (m + 1)
                = 2 ^ (m + 1) * (2 ^ (m + 1) - 1) := by
              rw [← Nat.mul_add_one, show 2 ^ (m + 1) - 2 + 1 = 2 ^ (m + 1) - 1 by omega]
            have hcomm : (2 ^ (m + 1) - 1) * 2 ^ (m + 1) = 2 ^ (m + 1) * (2 ^ (m + 1) - 1) := Nat.mul_comm _ _
            omega
          rw [hsq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]
      · apply PadicInt.ext; intro m
        change ((((2 ^ m - 1 % 2 ^ m) % 2 ^ m) * (2 % 2 ^ m)) % 2 ^ m
              + (((2 ^ m - 2 % 2 ^ m) % 2 ^ m) * ((2 ^ m - 1 % 2 ^ m) % 2 ^ m)) % 2 ^ m) % 2 ^ m = 0 % 2 ^ m
        rw [mod_mul_eq, mod_mul_eq, mod_add_eq,
            Nat.mul_comm (2 ^ m - 2 % 2 ^ m), ← Nat.mul_add]
        have hlt2 := Nat.mod_lt 2 (Nat.pow_pos hp2.pos (n := m))
        have hsum0 : (2 + (2 ^ m - 2 % 2 ^ m)) % 2 ^ m = 0 := by
          rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt hlt2), Nat.mod_self]
        rw [Nat.mul_mod, hsum0, Nat.mul_zero, Nat.zero_mod]
    adically_separated := fun x hx => by
      apply Prod.ext
      · apply PadicInt.ext; intro n
        have ⟨h1, _⟩ := dualPadic_p2_ideal_pow_subset_2pow n x (hx (n + 1))
        change x.1.approx n = 0 % 2 ^ n
        rw [h1, Nat.zero_mod]
      · apply PadicInt.ext; intro n
        have ⟨_, h2⟩ := dualPadic_p2_ideal_pow_subset_2pow n x (hx (n + 1))
        change x.2.approx n = 0 % 2 ^ n
        rw [h2, Nat.zero_mod]
    adically_complete := fun s hs => by
      -- Shifted sequence `t n = s (n + 1)` is `2`-adic Cauchy in BOTH coordinates!
      have ht_cauchy : ∀ n : Nat,
          (s (n + 2)).1.approx n = (s (n + 1)).1.approx n ∧
          (s (n + 2)).2.approx n = (s (n + 1)).2.approx n := by
        intro n
        have ⟨h1, h2⟩ := dualPadic_p2_ideal_pow_subset_2pow n _ (hs (n + 1))
        exact ⟨(PadicInt.sub_approx_zero_iff hp2 _ _ n).mp h1,
               (PadicInt.sub_approx_zero_iff hp2 _ _ n).mp h2⟩
      let L1 : PadicInt 2 :=
        { approx := fun n => (s (n + 1)).1.approx n
          bound := fun n => (s (n + 1)).1.bound n
          compat := fun n => by rw [(s (n + 2)).1.compat n, (ht_cauchy n).1] }
      let L2 : PadicInt 2 :=
        { approx := fun n => (s (n + 1)).2.approx n
          bound := fun n => (s (n + 1)).2.bound n
          compat := fun n => by rw [(s (n + 2)).2.compat n, (ht_cauchy n).2] }
      refine ⟨(L1, L2), fun n => ?_⟩
      -- Write `L - s n = (L - s (n + 1)) + (s (n + 1) - s n)`:
      -- First piece lies in `(2^n) ⊆ (2, ξ)^n`, second piece lies in `(2, ξ)^n` by `hs n`!
      have hpiece1 : InTwoGenIdealPow D (D.nsmul 2 D.one) xi n (D.add (L1, L2) (D.neg (s (n + 1)))) :=
        h2pow_in_ideal n _
          ((PadicInt.sub_approx_zero_iff hp2 L1 (s (n + 1)).1 n).mpr rfl)
          ((PadicInt.sub_approx_zero_iff hp2 L2 (s (n + 1)).2 n).mpr rfl)
      have hsum := InTwoGenIdealPow.add_mem D (D.nsmul 2 D.one) xi n hpiece1 (hs n)
      have heq : D.add (D.add (L1, L2) (D.neg (s (n + 1)))) (D.add (s (n + 1)) (D.neg (s n)))
          = D.add (L1, L2) (D.neg (s n)) := by
        calc
          D.add (D.add (L1, L2) (D.neg (s (n + 1)))) (D.add (s (n + 1)) (D.neg (s n)))
              = D.add (L1, L2) (D.add (D.neg (s (n + 1))) (D.add (s (n + 1)) (D.neg (s n)))) := D.add_assoc _ _ _
          _ = D.add (L1, L2) (D.add (D.add (D.neg (s (n + 1))) (s (n + 1))) (D.neg (s n))) := by
                congr 1; exact (D.add_assoc _ _ _).symm
          _ = D.add (L1, L2) (D.neg (s n)) := by rw [D.add_left_neg, D.zero_add]
      rw [heq] at hsum
      exact hsum
    p_not_in_xi := by
      rintro ⟨⟨u, v⟩, h⟩
      rw [htwo_eq] at h
      have h1 : PadicInt.ofNat hp2 2 = PadicInt.mul hp2 u (PadicInt.ofNat hp2 2) := congrArg Prod.fst h
      have h2u : ringNsmul (PadicInt.zero hp2) (PadicInt.add hp2) 2 u
          = ringNsmul (PadicInt.zero hp2) (PadicInt.add hp2) 2 (PadicInt.one hp2) := by
        apply PadicInt.ext; intro m
        rw [PadicInt.nsmul_approx, PadicInt.nsmul_approx]
        have hm := congrArg (fun z => z.approx m) h1
        change 2 % 2 ^ m = (u.approx m * (2 % 2 ^ m)) % 2 ^ m at hm
        rw [Nat.mul_mod_mod, Nat.mul_comm] at hm
        change (2 * u.approx m) % 2 ^ m = (2 * (1 % 2 ^ m)) % 2 ^ m
        rw [← hm, Nat.mul_mod_mod, Nat.mul_one]
      have hu1 : u = PadicInt.one hp2 := PadicInt.p_torsion_free hp2 _ _ h2u
      have h2 : PadicInt.zero hp2 = PadicInt.add hp2 (PadicInt.mul hp2 u (PadicInt.one hp2))
                  (PadicInt.mul hp2 v (PadicInt.ofNat hp2 2)) := congrArg Prod.snd h
      rw [hu1, PadicInt.one_mul] at h2
      have h2_at1 := congrArg (fun z => z.approx 1) h2
      change 0 % 2 = (1 % 2 + ((v.approx 1 * (2 % 2)) % 2)) % 2 at h2_at1
      simp at h2_at1 }

/-- Theorem 14C.2 (Complete Oriented Prism Leg Non-Invariance on `(Z_2[ε]/(ε^2), (2 + ε))`):
    Direct instantiation of `CompleteOrientedPrism.unique_limits_and_leg_non_invariant` on our
    concrete complete Bhatt–Scholze prism witness `dualPadic_p2_complete_bhatt_scholze_prism`! -/
theorem dualPadic_p2_prism_leg_non_invariant :
    let P := dualPadic_p2_complete_bhatt_scholze_prism
    ¬ P.deltaRing.IdealMem P.xi (P.deltaRing.phi P.xi) ∧ P.deltaRing.phi P.xi ≠ P.xi :=
  (dualPadic_p2_complete_bhatt_scholze_prism.unique_limits_and_leg_non_invariant isPrime_two_witness).2

end RuliadShtuka
