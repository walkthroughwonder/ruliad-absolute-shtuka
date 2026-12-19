/-
  RuliadShtuka/Ostrowski.lean
  Layer (O4) Upgrade — Zero-Dependency Formalization of Ostrowski's Theorem on Q:

  Over ANY Archimedean linearly ordered field `K` (such as `R` or `Q`, with concrete
  non-vacuous witness `ratArchOrderedField` constructed below!), let `v : Int -> K` be
  ANY nontrivial multiplicative absolute value obeying the triangle inequality (extending
  uniquely to `Q` via `v(a/b) = v(a)/v(b)`). We prove from scratch:
    - Theorem 9A (`AbsValOnInt.ostrowski_dichotomy`):
      Every nontrivial absolute value `v` on `Z` (hence `Q`) falls into EXACTLY ONE of two classes:
        1. **Non-Archimedean (`p`-adic):** `v` obeys the strong ultrametric inequality
           `v(x + y) ≤ max (v x) (v y)`, and there exists a UNIQUE prime `p` (`IsPrime p`) with
           `0 < v p < 1` such that `∀ n > 0, v n = (v p)^(padicVal p n)` (and `v n = 1` for `p ∤ n`).
        2. **Archimedean:** `∀ n ≥ 2, 1 < v n`, `1 < v 2 ≤ 2`, `∀ n ≥ 1, v n ≤ n`, and for ALL
           `m, n ≥ 2` and `a, b : Nat`:
             `m^b ≤ n^a → (v m)^b ≤ (v n)^a`  and  `m^b < n^a → (v m)^b < (v n)^a`,
           uniquely fixing the Dedekind-cut exponent `α = log_2(v 2) ∈ (0, 1]` of `|·|_∞^α`.
    - Theorem 9B (`AbsValOnInt.ostrowski_archimedean_unique_standard`):
      In the Archimedean branch, normalizing at a single prime (`v 2 = 2`, as forced by Haar
      measure / Product Formula) forces UNIQUELY `∀ x : Int, v x = |x|` (`x.natAbs • 1`)!
    - Concrete witness `ratArchOrderedField` proves `ArchOrderedField` is non-vacuously inhabited,
      and `standardRatAbsVal` instantiates `AbsValOnInt` concretely.
-/
import RuliadShtuka.PrimeArith
import RuliadShtuka.UniversalWittTorsion

namespace RuliadShtuka

/-- Triangular number `triNum k = k * (k - 1) / 2` defined recursively (zero division needed!). -/
def triNum : Nat → Nat
  | 0 => 0
  | n + 1 => triNum n + n

theorem triNum_two_mul_add_two (M : Nat) :
    (M + 1) * (M + 1) ≤ triNum (2 * M + 2) := by
  have hformula : ∀ n : Nat, 2 * triNum n = n * (n - 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [triNum]
      have h1 : 2 * (triNum n + n) = 2 * triNum n + 2 * n := by omega
      rw [h1, ih]
      cases n with
      | zero => rfl
      | succ k =>
        have h2 : (k + 1 + 1) - 1 = k + 1 := by omega
        have h3 : (k + 1) - 1 = k := by omega
        rw [h2, h3]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
  have h2 := hformula (2 * M + 2)
  have hsub : (2 * M + 2) - 1 = 2 * M + 1 := by omega
  rw [hsub] at h2
  have hprod : (2 * M + 2) * (2 * M + 1) = 2 * ((M + 1) * (2 * M + 1)) := by
    rw [show 2 * M + 2 = 2 * (M + 1) by omega, Nat.mul_assoc]
  have htri : triNum (2 * M + 2) = (M + 1) * (2 * M + 1) := by omega
  rw [htri]
  exact Nat.mul_le_mul_left (M + 1) (by omega)

/-- An Archimedean linearly ordered field `K` (e.g., `Q` or `R`), axiomatized with zero external deps. -/
structure ArchOrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  archimedean : ∀ x : K, ∃ n : Nat, le x (ringNsmul zero add n one)

namespace ArchOrderedField

variable {K : Type} (F : ArchOrderedField K)

def lt (a b : K) : Prop := F.le a b ∧ a ≠ b
def sub (a b : K) : K := F.add a (F.neg b)
def nsmul (n : Nat) (x : K) : K := ringNsmul F.zero F.add n x
def natCast (n : Nat) : K := F.nsmul n F.one
def rpow (x : K) (n : Nat) : K := ringRpow F.one F.mul x n
def sumK : Nat → (Nat → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (sumK n f) (f n)

theorem nsmul_zero (x : K) : F.nsmul 0 x = F.zero := rfl
theorem nsmul_succ (n : Nat) (x : K) : F.nsmul (n + 1) x = F.add (F.nsmul n x) x := rfl
theorem rpow_zero (x : K) : F.rpow x 0 = F.one := rfl
theorem rpow_succ (x : K) (n : Nat) : F.rpow x (n + 1) = F.mul (F.rpow x n) x := rfl

theorem add_zero (a : K) : F.add a F.zero = a := by rw [F.add_comm, F.zero_add]
theorem add_right_neg (a : K) : F.add a (F.neg a) = F.zero := by rw [F.add_comm, F.add_left_neg]
theorem mul_one (a : K) : F.mul a F.one = a := by rw [F.mul_comm, F.one_mul]
theorem add_mul (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  apply F.add_left_cancel (a := F.mul a F.zero)
  rw [← F.mul_add, F.zero_add, F.add_zero]

theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by rw [F.mul_comm, F.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : F.add a b = F.zero) : b = F.neg a := by
  apply F.add_left_cancel (a := a); rw [h, F.add_right_neg]

theorem neg_zero : F.neg F.zero = F.zero := (F.neg_eq_of_add_eq_zero (F.zero_add F.zero)).symm

theorem neg_neg (a : K) : F.neg (F.neg a) = a :=
  (F.neg_eq_of_add_eq_zero (F.add_left_neg a)).symm

theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.neg_eq_of_add_eq_zero; rw [← F.mul_add, F.add_right_neg, F.mul_zero]

theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : K) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [F.neg_mul, F.mul_neg, F.neg_neg]

theorem sub_add_cancel (a b : K) : F.add (F.sub a b) b = a := by
  unfold sub; rw [F.add_assoc, F.add_left_neg, F.add_zero]

theorem add_le_add_right {a b : K} (h : F.le a b) (c : K) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]; exact F.add_le_add_left h c

theorem add_le_add {a b c d : K} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans (F.add_le_add_right h1 c) (F.add_le_add_left h2 b)

theorem add_lt_add_left {a b : K} (h : F.lt a b) (c : K) : F.lt (F.add c a) (F.add c b) :=
  ⟨F.add_le_add_left h.1 c, fun heq => h.2 (F.add_left_cancel heq)⟩

theorem add_lt_add_right {a b : K} (h : F.lt a b) (c : K) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]; exact F.add_lt_add_left h c

theorem lt_of_lt_of_le {a b c : K} (h1 : F.lt a b) (h2 : F.le b c) : F.lt a c :=
  ⟨F.le_trans h1.1 h2, fun heq => h1.2 (F.le_antisymm h1.1 (heq ▸ h2))⟩

theorem lt_of_le_of_lt {a b c : K} (h1 : F.le a b) (h2 : F.lt b c) : F.lt a c :=
  ⟨F.le_trans h1 h2.1, fun heq => h2.2 (F.le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_trans {a b c : K} (h1 : F.lt a b) (h2 : F.lt b c) : F.lt a c :=
  F.lt_of_lt_of_le h1 h2.1

theorem not_le_of_lt {a b : K} (h : F.lt a b) : ¬ F.le b a :=
  fun hba => h.2 (F.le_antisymm h.1 hba)

theorem lt_of_not_le {a b : K} (h : ¬ F.le a b) : F.lt b a := by
  rcases F.le_total a b with hab | hba
  · exact absurd hab h
  · exact ⟨hba, fun heq => h (heq ▸ F.le_refl a)⟩

theorem sub_nonneg_of_le {a b : K} (h : F.le a b) : F.le F.zero (F.sub b a) := by
  have h1 := F.add_le_add_right h (F.neg a)
  rw [F.add_right_neg] at h1
  exact h1

theorem sub_pos_of_lt {a b : K} (h : F.lt a b) : F.lt F.zero (F.sub b a) := by
  have h1 := F.add_lt_add_right h (F.neg a)
  rw [F.add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : F.le F.zero (F.sub b a)) : F.le a b := by
  have h1 := F.add_le_add_right h a
  rw [F.zero_add, F.sub_add_cancel] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : K} (h : F.le a F.zero) : F.le F.zero (F.neg a) := by
  have h1 := F.add_le_add_left h (F.neg a)
  rw [F.add_left_neg, F.add_zero] at h1
  exact h1

theorem zero_le_one : F.le F.zero F.one := by
  rcases F.le_total F.zero F.one with h | h
  · exact h
  · have hneg : F.le F.zero (F.neg F.one) := F.neg_nonneg_of_nonpos h
    have hsq := F.mul_nonneg hneg hneg
    rw [F.neg_mul_neg, F.one_mul] at hsq
    exact hsq

theorem zero_lt_one : F.lt F.zero F.one := ⟨F.zero_le_one, F.zero_ne_one⟩

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  apply F.le_of_sub_nonneg
  have heq : F.sub (F.mul c b) (F.mul c a) = F.mul c (F.sub b a) := by
    unfold sub; rw [F.mul_add, F.mul_neg]
  rw [heq]
  exact F.mul_nonneg hc (F.sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]; exact F.mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : K} (hab : F.le a b) (hcd : F.le c d)
    (ha : F.le F.zero a) (hd : F.le F.zero d) : F.le (F.mul a c) (F.mul b d) :=
  F.le_trans (F.mul_le_mul_of_nonneg_left hcd ha) (F.mul_le_mul_of_nonneg_right hab hd)

theorem mul_pos {a b : K} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.mul a b) := by
  refine ⟨F.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have h1 := congrArg (fun z => F.mul (F.inv a) z) h0
  rw [F.mul_zero, ← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha.2.symm, F.one_mul] at h1
  exact hb.2 h1

theorem mul_lt_mul_of_pos_left {a b c : K} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul c a) (F.mul c b) := by
  refine ⟨F.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 ?_⟩
  have h1 := congrArg (fun z => F.mul (F.inv c) z) heq
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv c) c, F.mul_inv_cancel c hc.2.symm, F.one_mul, F.one_mul] at h1
  exact h1

theorem mul_lt_mul_of_pos_right {a b c : K} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]; exact F.mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : K} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  rcases F.le_total F.zero (F.inv a) with h | h
  · refine ⟨h, fun h0 => ?_⟩
    have h1 := F.mul_inv_cancel a ha.2.symm
    rw [← h0, F.mul_zero] at h1
    exact F.zero_ne_one h1
  · exfalso
    have hneg := F.neg_nonneg_of_nonpos h
    have hm := F.mul_nonneg ha.1 hneg
    rw [F.mul_neg, F.mul_inv_cancel a ha.2.symm] at hm
    have h1 := F.add_le_add_right hm F.one
    rw [F.zero_add, F.add_left_neg] at h1
    exact F.not_le_of_lt F.zero_lt_one h1

theorem le_of_mul_le_mul_right {a b c : K} (h : F.le (F.mul a c) (F.mul b c)) (hc : F.lt F.zero c) :
    F.le a b := by
  have h1 := F.mul_le_mul_of_nonneg_right h (F.inv_pos hc).1
  rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel c hc.2.symm, F.mul_one, F.mul_one] at h1
  exact h1

theorem lt_of_mul_lt_mul_right {a b c : K} (h : F.lt (F.mul a c) (F.mul b c)) (hc : F.lt F.zero c) :
    F.lt a b := by
  have h1 := F.mul_lt_mul_of_pos_right h (F.inv_pos hc)
  rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel c hc.2.symm, F.mul_one, F.mul_one] at h1
  exact h1

theorem nsmul_add (m n : Nat) (x : K) : F.nsmul (m + n) x = F.add (F.nsmul m x) (F.nsmul n x) := by
  induction n with
  | zero => rw [Nat.add_zero, F.nsmul_zero, F.add_zero]
  | succ n ih =>
    have heq : m + (n + 1) = (m + n) + 1 := by omega
    rw [heq, F.nsmul_succ, F.nsmul_succ, ih, F.add_assoc]

theorem nsmul_mul (m n : Nat) (x : K) : F.nsmul (m * n) x = F.nsmul m (F.nsmul n x) := by
  induction m with
  | zero => rw [Nat.zero_mul, F.nsmul_zero, F.nsmul_zero]
  | succ m ih => rw [Nat.succ_mul, F.nsmul_add, ih, F.nsmul_succ]

theorem nsmul_mul_left (n : Nat) (x y : K) : F.mul (F.nsmul n x) y = F.nsmul n (F.mul x y) := by
  induction n with
  | zero => rw [F.nsmul_zero, F.nsmul_zero, F.zero_mul]
  | succ n ih => rw [F.nsmul_succ, F.nsmul_succ, F.add_mul, ih]

theorem nsmul_eq_natCast_mul (n : Nat) (x : K) : F.nsmul n x = F.mul (F.natCast n) x := by
  unfold natCast; rw [F.nsmul_mul_left, F.one_mul]

theorem natCast_add (m n : Nat) : F.natCast (m + n) = F.add (F.natCast m) (F.natCast n) :=
  F.nsmul_add m n F.one

theorem natCast_mul (m n : Nat) : F.natCast (m * n) = F.mul (F.natCast m) (F.natCast n) := by
  unfold natCast; rw [F.nsmul_mul, F.nsmul_mul_left, F.one_mul]

theorem natCast_pow (m n : Nat) : F.natCast (m ^ n) = F.rpow (F.natCast m) n := by
  induction n with
  | zero =>
    rw [Nat.pow_zero, F.rpow_zero]
    unfold natCast; rw [F.nsmul_succ, F.nsmul_zero, F.zero_add]
  | succ n ih => rw [Nat.pow_succ, F.natCast_mul, ih, F.rpow_succ]

theorem nsmul_nonneg (n : Nat) {x : K} (hx : F.le F.zero x) : F.le F.zero (F.nsmul n x) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    rw [F.nsmul_succ]
    have := F.add_le_add ih hx
    rw [F.zero_add] at this
    exact this

theorem nsmul_mono {m n : Nat} (h : m ≤ n) {x : K} (hx : F.le F.zero x) :
    F.le (F.nsmul m x) (F.nsmul n x) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [F.nsmul_add]
  have := F.add_le_add_left (F.nsmul_nonneg d hx) (F.nsmul m x)
  rw [F.add_zero] at this
  exact this

theorem natCast_mono {m n : Nat} (h : m ≤ n) : F.le (F.natCast m) (F.natCast n) :=
  F.nsmul_mono h F.zero_le_one

theorem natCast_strict_mono {m n : Nat} (h : m < n) : F.lt (F.natCast m) (F.natCast n) := by
  obtain ⟨d, hd⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  rw [hd, F.natCast_add]
  have hpos : F.lt F.zero (F.natCast (d + 1)) := by
    unfold natCast; rw [F.nsmul_succ]
    have h1 := F.add_lt_add_left F.zero_lt_one (F.nsmul d F.one)
    rw [F.add_zero] at h1
    exact F.lt_of_le_of_lt (F.nsmul_nonneg d F.zero_le_one) h1
  have := F.add_lt_add_left hpos (F.natCast m)
  rw [F.add_zero] at this
  exact this

theorem rpow_add (x : K) (m : Nat) : ∀ n : Nat, F.rpow x (m + n) = F.mul (F.rpow x m) (F.rpow x n) := by
  intro n; induction n with
  | zero => rw [Nat.add_zero, F.rpow_zero, F.mul_one]
  | succ n ih =>
    have heq : m + (n + 1) = (m + n) + 1 := by omega
    rw [heq, F.rpow_succ, F.rpow_succ, ih, F.mul_assoc]

theorem rpow_mul (x : K) (m : Nat) : ∀ k : Nat, F.rpow (F.rpow x m) k = F.rpow x (m * k) := by
  intro k; induction k with
  | zero => rw [Nat.mul_zero, F.rpow_zero, F.rpow_zero]
  | succ k ih => rw [F.rpow_succ, ih, Nat.mul_succ, F.rpow_add]

theorem mul_rpow (x y : K) : ∀ k : Nat, F.rpow (F.mul x y) k = F.mul (F.rpow x k) (F.rpow y k) := by
  intro k; induction k with
  | zero => rw [F.rpow_zero, F.rpow_zero, F.rpow_zero, F.one_mul]
  | succ k ih =>
    rw [F.rpow_succ, F.rpow_succ, F.rpow_succ, ih]
    calc
      F.mul (F.mul (F.rpow x k) (F.rpow y k)) (F.mul x y)
          = F.mul (F.rpow x k) (F.mul (F.rpow y k) (F.mul x y)) := F.mul_assoc _ _ _
      _ = F.mul (F.rpow x k) (F.mul x (F.mul (F.rpow y k) y)) := by
            congr 1; rw [← F.mul_assoc, F.mul_comm (F.rpow y k) x, F.mul_assoc]
      _ = F.mul (F.mul (F.rpow x k) x) (F.mul (F.rpow y k) y) := (F.mul_assoc _ _ _).symm

theorem rpow_nonneg {x : K} (hx : F.le F.zero x) : ∀ n : Nat, F.le F.zero (F.rpow x n) := by
  intro n; induction n with
  | zero => exact F.zero_le_one
  | succ n ih => rw [F.rpow_succ]; exact F.mul_nonneg ih hx

theorem rpow_pos {x : K} (hx : F.lt F.zero x) : ∀ n : Nat, F.lt F.zero (F.rpow x n) := by
  intro n; induction n with
  | zero => exact F.zero_lt_one
  | succ n ih => rw [F.rpow_succ]; exact F.mul_pos ih hx

theorem rpow_le_rpow {x y : K} (hx : F.le F.zero x) (hxy : F.le x y) :
    ∀ n : Nat, F.le (F.rpow x n) (F.rpow y n) := by
  intro n; induction n with
  | zero => exact F.le_refl F.one
  | succ n ih =>
    rw [F.rpow_succ, F.rpow_succ]
    exact F.mul_le_mul ih hxy (F.rpow_nonneg hx n) (F.le_trans hx hxy)

theorem rpow_lt_rpow {x y : K} (hx : F.le F.zero x) (hxy : F.lt x y) :
    ∀ {n : Nat}, 1 ≤ n → F.lt (F.rpow x n) (F.rpow y n) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simpa [rpow_succ, rpow_zero, F.one_mul] using hxy
  | succ m ih =>
    have hy : F.lt F.zero y := F.lt_of_le_of_lt hx hxy
    have hstep1 : F.lt (F.mul (F.rpow x (m + 1)) x) (F.mul (F.rpow y (m + 1)) y) := by
      have ha : F.le (F.mul (F.rpow x (m + 1)) x) (F.mul (F.rpow x (m + 1)) y) :=
        F.mul_le_mul_of_nonneg_left hxy.1 (F.rpow_nonneg hx (m + 1))
      have hb : F.lt (F.mul (F.rpow x (m + 1)) y) (F.mul (F.rpow y (m + 1)) y) :=
        F.mul_lt_mul_of_pos_right (ih (by omega)) hy
      exact F.lt_of_le_of_lt ha hb
    simpa [rpow_succ] using hstep1

theorem rpow_one_le {x : K} (hx : F.le F.one x) : ∀ n : Nat, F.le F.one (F.rpow x n) := by
  intro n; induction n with
  | zero => exact F.le_refl F.one
  | succ n ih =>
    rw [F.rpow_succ]
    have := F.mul_le_mul ih hx F.zero_le_one (F.le_trans F.zero_le_one hx)
    rw [F.one_mul] at this
    exact this

theorem rpow_one_base : ∀ n : Nat, F.rpow F.one n = F.one := by
  intro n; induction n with | zero => rfl | succ n ih => rw [F.rpow_succ, ih, F.one_mul]

/-- Quadratic Bernoulli inequality in ANY `ArchOrderedField K`:
    for `0 ≤ ε`, `1 + k • ε + triNum k • ε^2 ≤ (1 + ε)^k`. -/
theorem bernoulli_quad {eps : K} (heps : F.le F.zero eps) :
    ∀ k : Nat, F.le (F.add (F.add F.one (F.nsmul k eps)) (F.nsmul (triNum k) (F.mul eps eps)))
                    (F.rpow (F.add F.one eps) k) := by
  intro k
  induction k with
  | zero =>
    rw [F.rpow_zero, F.nsmul_zero, triNum, F.nsmul_zero, F.add_zero, F.add_zero]
    exact F.le_refl F.one
  | succ k ih =>
    rw [F.rpow_succ]
    have h1pe : F.le F.zero (F.add F.one eps) := by
      have := F.add_le_add F.zero_le_one heps; rw [F.zero_add] at this; exact this
    have hmul := F.mul_le_mul_of_nonneg_right ih h1pe
    have he2_nn : F.le F.zero (F.mul eps eps) := F.mul_nonneg heps heps
    have hcube_nn : F.le F.zero (F.mul (F.nsmul (triNum k) (F.mul eps eps)) eps) :=
      F.mul_nonneg (F.nsmul_nonneg _ he2_nn) heps
    -- Expand LHS * (1 + eps) = 1 + (k+1)•eps + (triNum k + k)•eps^2 + triNum k • eps^3
    have hexp :
        F.mul (F.add (F.add F.one (F.nsmul k eps)) (F.nsmul (triNum k) (F.mul eps eps))) (F.add F.one eps)
        = F.add (F.add (F.add F.one (F.nsmul (k + 1) eps)) (F.nsmul (triNum (k + 1)) (F.mul eps eps)))
                (F.mul (F.nsmul (triNum k) (F.mul eps eps)) eps) := by
      simp only [triNum]
      rw [F.mul_add, F.mul_one, F.add_mul, F.add_mul, F.one_mul, F.nsmul_mul_left, F.nsmul_succ, F.nsmul_add]
      -- Abelian rearrangement of 6 summands
      have hre : ∀ A1 A2 A3 A4 A5 : K,
          F.add (F.add (F.add A1 A2) A3) (F.add (F.add A4 A5) (F.mul (F.nsmul (triNum k) (F.mul eps eps)) eps))
          = F.add (F.add (F.add A1 (F.add A2 A4)) (F.add A3 A5)) (F.mul (F.nsmul (triNum k) (F.mul eps eps)) eps) := by
        intro A1 A2 A3 A4 A5
        rw [← F.add_assoc (F.add (F.add A1 A2) A3)]
        congr 1
        calc
          F.add (F.add (F.add A1 A2) A3) (F.add A4 A5)
              = F.add (F.add A1 A2) (F.add A3 (F.add A4 A5)) := F.add_assoc _ _ _
          _ = F.add (F.add A1 A2) (F.add A4 (F.add A3 A5)) := by
                congr 1; rw [← F.add_assoc, F.add_comm A3 A4, F.add_assoc]
          _ = F.add (F.add (F.add A1 A2) A4) (F.add A3 A5) := (F.add_assoc _ _ _).symm
          _ = F.add (F.add A1 (F.add A2 A4)) (F.add A3 A5) := by rw [F.add_assoc A1 A2 A4]
      exact hre _ _ _ _ _
    rw [hexp] at hmul
    have hdrop :
        F.le (F.add (F.add F.one (F.nsmul (k + 1) eps)) (F.nsmul (triNum (k + 1)) (F.mul eps eps)))
             (F.add (F.add (F.add F.one (F.nsmul (k + 1) eps)) (F.nsmul (triNum (k + 1)) (F.mul eps eps)))
                    (F.mul (F.nsmul (triNum k) (F.mul eps eps)) eps)) := by
      have := F.add_le_add_left hcube_nn (F.add (F.add F.one (F.nsmul (k + 1) eps)) (F.nsmul (triNum (k + 1)) (F.mul eps eps)))
      rw [F.add_zero] at this
      exact this
    exact F.le_trans hdrop hmul

/-- Key Analytic Engine (Zero Real Numbers Needed!):
    In ANY `ArchOrderedField K`, if `1 < R`, then for ANY `A, B ≥ 0`, there exists `k ≥ 1`
    with `A + k • B < R ^ k`. -/
theorem arch_pow_beats_linear {R A B : K} (hR : F.lt F.one R)
    (hA : F.le F.zero A) (hB : F.le F.zero B) :
    ∃ k : Nat, 1 ≤ k ∧ F.lt (F.add A (F.nsmul k B)) (F.rpow R k) := by
  let eps := F.sub R F.one
  have heps : F.lt F.zero eps := F.sub_pos_of_lt hR
  have he2 : F.lt F.zero (F.mul eps eps) := F.mul_pos heps heps
  have hinv_e2 : F.lt F.zero (F.inv (F.mul eps eps)) := F.inv_pos he2
  -- Choose `M : Nat` exceeding `(A + B + B + 1) / eps^2` via Archimedean property!
  let target := F.mul (F.add (F.add A (F.add B B)) F.one) (F.inv (F.mul eps eps))
  rcases F.archimedean target with ⟨M, hM⟩
  have hM_mul : F.le (F.add (F.add A (F.add B B)) F.one) (F.nsmul M (F.mul eps eps)) := by
    have h1 := F.mul_le_mul_of_nonneg_right hM he2.1
    change F.le (F.mul (F.mul (F.add (F.add A (F.add B B)) F.one) (F.inv (F.mul eps eps))) (F.mul eps eps))
                (F.mul (F.nsmul M F.one) (F.mul eps eps)) at h1
    rw [F.mul_assoc, F.mul_comm (F.inv (F.mul eps eps)) (F.mul eps eps),
        F.mul_inv_cancel _ he2.2.symm, F.mul_one, F.nsmul_mul_left, F.one_mul] at h1
    exact h1
  have hA_lt : F.lt A (F.nsmul M (F.mul eps eps)) := by
    have h2B : F.le F.zero (F.add B B) := by
      have := F.add_le_add hB hB; rw [F.zero_add] at this; exact this
    have h1 : F.le A (F.add A (F.add B B)) := by
      have := F.add_le_add_left h2B A; rw [F.add_zero] at this; exact this
    have h2 : F.lt (F.add A (F.add B B)) (F.add (F.add A (F.add B B)) F.one) := by
      have := F.add_lt_add_left F.zero_lt_one (F.add A (F.add B B)); rw [F.add_zero] at this; exact this
    exact F.lt_of_lt_of_le (F.lt_of_le_of_lt h1 h2) hM_mul
  have h2B_le : F.le (F.add B B) (F.nsmul M (F.mul eps eps)) := by
    have h1 : F.le (F.add B B) (F.add A (F.add B B)) := by
      have := F.add_le_add_right hA (F.add B B); rw [F.zero_add] at this; exact this
    have h2 : F.le (F.add A (F.add B B)) (F.add (F.add A (F.add B B)) F.one) := by
      have := F.add_le_add_left F.zero_le_one (F.add A (F.add B B)); rw [F.add_zero] at this; exact this
    exact F.le_trans (F.le_trans h1 h2) hM_mul
  let k := 2 * M + 2
  refine ⟨k, by omega, ?_⟩
  -- Bound `A + (2*M + 2) • B < ((M+1)*(M+1)) • eps^2 ≤ (triNum k) • eps^2 ≤ (1 + eps)^k = R^k`!
  have hA_lt' : F.lt A (F.nsmul (M + 1) (F.mul eps eps)) :=
    F.lt_of_lt_of_le hA_lt (F.nsmul_mono (by omega) he2.1)
  have hkB_le : F.le (F.nsmul k B) (F.nsmul ((M + 1) * M) (F.mul eps eps)) := by
    have hk_eq : k = (M + 1) * 2 := by omega
    rw [hk_eq, F.nsmul_mul, F.nsmul_mul]
    have h2B_eq : F.nsmul 2 B = F.add B B := by
      rw [F.nsmul_succ, F.nsmul_succ, F.nsmul_zero, F.zero_add]
    rw [h2B_eq]
    have hmono : ∀ (n : Nat) {x y : K}, F.le x y → F.le (F.nsmul n x) (F.nsmul n y) := by
      intro n x y hxy; induction n with
      | zero => exact F.le_refl F.zero
      | succ n ih => rw [F.nsmul_succ, F.nsmul_succ]; exact F.add_le_add ih hxy
    exact hmono (M + 1) h2B_le
  have hsum_lt : F.lt (F.add A (F.nsmul k B)) (F.nsmul ((M + 1) * (M + 1)) (F.mul eps eps)) := by
    have h1 := F.lt_of_lt_of_le (F.add_lt_add_right hA_lt' (F.nsmul k B))
                                (F.add_le_add_left hkB_le (F.nsmul (M + 1) (F.mul eps eps)))
    have h2 : (M + 1) + (M + 1) * M = (M + 1) * (M + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [← F.nsmul_add, h2] at h1
    exact h1
  have htri_le : F.le (F.nsmul ((M + 1) * (M + 1)) (F.mul eps eps)) (F.nsmul (triNum k) (F.mul eps eps)) :=
    F.nsmul_mono (triNum_two_mul_add_two M) he2.1
  have hbern := F.bernoulli_quad heps.1 k
  have h1pe_eq : F.add F.one eps = R := by
    rw [F.add_comm]; exact F.sub_add_cancel R F.one
  rw [h1pe_eq] at hbern
  have hdrop : F.le (F.nsmul (triNum k) (F.mul eps eps))
                    (F.add (F.add F.one (F.nsmul k eps)) (F.nsmul (triNum k) (F.mul eps eps))) := by
    have hpos_pre : F.le F.zero (F.add F.one (F.nsmul k eps)) := by
      have := F.add_le_add F.zero_le_one (F.nsmul_nonneg k heps.1); rw [F.zero_add] at this; exact this
    have := F.add_le_add_right hpos_pre (F.nsmul (triNum k) (F.mul eps eps))
    rw [F.zero_add] at this
    exact this
  exact F.lt_of_lt_of_le hsum_lt (F.le_trans htri_le (F.le_trans hdrop hbern))

end ArchOrderedField

/-! ### Part B: Absolute Values on `Z` (Extending Uniquely to `Q`) and Ostrowski's Theorem -/

/-- A nontrivial multiplicative absolute value `v : Int -> K` taking values in an Archimedean
    ordered field `K` (extending uniquely to `Q` via `v(a/b) = v(a)/v(b)`). -/
structure AbsValOnInt {K : Type} (F : ArchOrderedField K) where
  val : Int → K
  nonneg : ∀ x, F.le F.zero (val x)
  eq_zero_iff : ∀ x, val x = F.zero ↔ x = 0
  mul : ∀ x y, val (x * y) = F.mul (val x) (val y)
  triangle : ∀ x y, F.le (val (x + y)) (F.add (val x) (val y))
  nontrivial : ∃ x : Int, x ≠ 0 ∧ val x ≠ F.one

namespace AbsValOnInt

variable {K : Type} {F : ArchOrderedField K} (V : AbsValOnInt F)

theorem val_zero : V.val 0 = F.zero := (V.eq_zero_iff 0).mpr rfl

theorem val_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : F.lt F.zero (V.val x) :=
  ⟨V.nonneg x, fun h0 => hx ((V.eq_zero_iff x).mp h0.symm)⟩

theorem val_one : V.val 1 = F.one := by
  have h1 : V.val (1 * 1) = F.mul (V.val 1) (V.val 1) := V.mul 1 1
  rw [Int.one_mul] at h1
  have hpos := V.val_pos_of_ne_zero (by omega : (1 : Int) ≠ 0)
  have h2 := congrArg (fun z => F.mul z (F.inv (V.val 1))) h1
  rw [F.mul_assoc, F.mul_inv_cancel _ hpos.2.symm, F.mul_one] at h2
  exact h2.symm

theorem val_neg_one : V.val (-1) = F.one := by
  have hsq : F.mul (V.val (-1)) (V.val (-1)) = F.one := by
    rw [← V.mul, show (-1 : Int) * (-1) = 1 by omega, V.val_one]
  rcases F.le_total (V.val (-1)) F.one with hle | hge
  · rcases F.le_total F.one (V.val (-1)) with hge' | hlt'
    · exact F.le_antisymm hle hge'
    · by_cases heq : V.val (-1) = F.one
      · exact heq
      · exfalso
        have hlt : F.lt (V.val (-1)) F.one := ⟨hle, heq⟩
        have hsq_lt : F.lt (F.mul (V.val (-1)) (V.val (-1))) (F.mul F.one F.one) := by
          have h1 := F.mul_le_mul_of_nonneg_left hlt.1 (V.nonneg (-1))
          have h2 := F.mul_lt_mul_of_pos_right hlt F.zero_lt_one
          exact F.lt_of_le_of_lt h1 h2
        rw [hsq, F.one_mul] at hsq_lt
        exact hsq_lt.2 rfl
  · by_cases heq : V.val (-1) = F.one
    · exact heq
    · exfalso
      have hlt : F.lt F.one (V.val (-1)) := ⟨hge, fun h => heq h.symm⟩
      have hsq_lt : F.lt (F.mul F.one F.one) (F.mul (V.val (-1)) (V.val (-1))) := by
        have h1 := F.mul_lt_mul_of_pos_left hlt F.zero_lt_one
        have h2 := F.mul_le_mul_of_nonneg_right hlt.1 (V.nonneg (-1))
        exact F.lt_of_lt_of_le h1 h2
      rw [hsq, F.one_mul] at hsq_lt
      exact hsq_lt.2 rfl

theorem val_neg (x : Int) : V.val (-x) = V.val x := by
  have heq : -x = (-1 : Int) * x := by omega
  rw [heq, V.mul, V.val_neg_one, F.one_mul]

theorem val_pow (x : Int) : ∀ n : Nat, V.val (x ^ n) = F.rpow (V.val x) n := by
  intro n; induction n with
  | zero => rw [Int.pow_zero, F.rpow_zero, V.val_one]
  | succ n ih => rw [Int.pow_succ, V.mul, ih, F.rpow_succ]

theorem val_nat_le_natCast : ∀ n : Nat, F.le (V.val (n : Int)) (F.natCast n) := by
  intro n; induction n with
  | zero => rw [Int.natCast_zero, V.val_zero]; exact F.le_refl F.zero
  | succ n ih =>
    rw [Int.natCast_succ]
    have h1 := V.triangle (n : Int) 1
    rw [V.val_one] at h1
    exact F.le_trans h1 (F.add_le_add_right ih F.one)

theorem val_sumInt_le : ∀ (n : Nat) (f : Nat → Int),
    F.le (V.val (sumInt n f)) (F.sumK n (fun i => V.val (f i))) := by
  intro n f; induction n with
  | zero => simp [sumInt, ArchOrderedField.sumK, V.val_zero, F.le_refl]
  | succ n ih =>
    simp only [sumInt, ArchOrderedField.sumK]
    exact F.le_trans (V.triangle _ _) (F.add_le_add_right ih _)

theorem sumK_le_nsmul {n : Nat} {f : Nat → K} {M : K} (h : ∀ i, i < n → F.le (f i) M) :
    F.le (F.sumK n f) (F.nsmul n M) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    simp only [ArchOrderedField.sumK]
    rw [F.nsmul_succ]
    exact F.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- Half 1A: Bounded on `Nat` implies the strong ultrametric inequality `v(x + y) ≤ max (v x) (v y)`. -/
theorem ultrametric_of_nat_bounded (hbdd : ∀ n : Nat, F.le (V.val (n : Int)) F.one) (x y : Int) :
    F.le (V.val (x + y)) (V.val x) ∨ F.le (V.val (x + y)) (V.val y) := by
  -- Let `M` be `max (v x) (v y)` via `le_total`
  suffices hM : ∀ M : K, F.le (V.val x) M → F.le (V.val y) M → F.le (V.val (x + y)) M by
    rcases F.le_total (V.val x) (V.val y) with hxy | hyx
    · right; exact hM (V.val y) hxy (F.le_refl _)
    · left; exact hM (V.val x) (F.le_refl _) hyx
  intro M hxM hyM
  rcases F.le_total (V.val (x + y)) M with hle | hge
  · exact hle
  · by_cases heq : V.val (x + y) = M
    · rw [heq]; exact F.le_refl M
    · exfalso
      have hlt : F.lt M (V.val (x + y)) := ⟨hge, fun h => heq h.symm⟩
      -- If `M = 0`, then `v x = 0` and `v y = 0`, so `x = 0 ∧ y = 0`, impossible!
      have hM_pos : F.lt F.zero M := by
        have hM_nn : F.le F.zero M := F.le_trans (V.nonneg x) hxM
        refine ⟨hM_nn, fun hM0 => ?_⟩
        have hx0 : V.val x = F.zero := F.le_antisymm (hM0 ▸ hxM) (V.nonneg x)
        have hy0 : V.val y = F.zero := F.le_antisymm (hM0 ▸ hyM) (V.nonneg y)
        have hx : x = 0 := (V.eq_zero_iff x).mp hx0
        have hy : y = 0 := (V.eq_zero_iff y).mp hy0
        subst hx; subst hy
        rw [Int.add_zero, V.val_zero] at hlt
        exact hlt.2 hM0.symm
      -- Let `R = v(x + y) / M > 1`, so `R^k ≤ (k + 1) • 1` for all `k` via binomial expansion!
      let R := F.mul (V.val (x + y)) (F.inv M)
      have hR_gt1 : F.lt F.one R := by
        have h1 := F.mul_lt_mul_of_pos_right hlt (F.inv_pos hM_pos)
        rw [F.mul_inv_cancel M hM_pos.2.symm] at h1
        exact h1
      rcases F.arch_pow_beats_linear hR_gt1 F.zero_le_one F.zero_le_one with ⟨k, _, hk⟩
      -- Upper bound: `v(x + y)^k = v((x + y)^k) ≤ (k + 1) • M^k`
      have hpow_le : F.le (F.rpow (V.val (x + y)) k) (F.nsmul (k + 1) (F.rpow M k)) := by
        rw [← V.val_pow, int_add_pow x y k]
        apply F.le_trans (V.val_sumInt_le (k + 1) _)
        apply sumK_le_nsmul
        intro j hj
        rw [V.mul, V.mul, V.val_pow, V.val_pow]
        have hc : F.le (V.val (choose k j : Int)) F.one := hbdd (choose k j)
        have hxj : F.le (F.rpow (V.val x) j) (F.rpow M j) := F.rpow_le_rpow (V.nonneg x) hxM j
        have hykj : F.le (F.rpow (V.val y) (k - j)) (F.rpow M (k - j)) := F.rpow_le_rpow (V.nonneg y) hyM (k - j)
        have h1 : F.le (F.mul (V.val (choose k j : Int)) (F.rpow (V.val x) j)) (F.rpow M j) := by
          have := F.mul_le_mul hc hxj (V.nonneg _) (F.rpow_nonneg hM_pos.1 j)
          rw [F.one_mul] at this; exact this
        have h2 := F.mul_le_mul h1 hykj (F.mul_nonneg (V.nonneg _) (F.rpow_nonneg (V.nonneg x) j))
                                        (F.rpow_nonneg hM_pos.1 (k - j))
        rw [← F.rpow_add M j (k - j), show j + (k - j) = k by omega] at h2
        exact h2
      -- Divide by `M^k > 0`: `R^k ≤ (k + 1) • 1 = 1 + k • 1`, contradicting `hk`!
      have hMk_pos : F.lt F.zero (F.rpow M k) := F.rpow_pos hM_pos k
      have hR_le : F.le (F.rpow R k) (F.add F.one (F.nsmul k F.one)) := by
        have hdiv := F.mul_le_mul_of_nonneg_right hpow_le (F.inv_pos hMk_pos).1
        have hRk : F.mul (F.rpow (V.val (x + y)) k) (F.inv (F.rpow M k)) = F.rpow R k := by
          have hinv_pow : F.rpow (F.inv M) k = F.inv (F.rpow M k) := by
            have h1 : F.mul (F.rpow M k) (F.rpow (F.inv M) k) = F.one := by
              rw [← F.mul_rpow, F.mul_inv_cancel M hM_pos.2.symm, F.rpow_one_base]
            have h2 := congrArg (fun z => F.mul (F.inv (F.rpow M k)) z) h1
            rw [← F.mul_assoc, F.mul_comm (F.inv (F.rpow M k)) (F.rpow M k),
                F.mul_inv_cancel _ hMk_pos.2.symm, F.one_mul, F.mul_one] at h2
            exact h2
          rw [← hinv_pow, ← F.mul_rpow]
        rw [hRk, F.nsmul_mul_left, F.mul_inv_cancel _ hMk_pos.2.symm, F.nsmul_succ, F.add_comm] at hdiv
        exact hdiv
      exact F.not_le_of_lt hk hR_le

/-- Half 1B: Full Non-Archimedean Classification (`p`-adic prime selection and valuation formula). -/
theorem ostrowski_nonarchimedean (hbdd : ∀ n : Nat, F.le (V.val (n : Int)) F.one) :
    (∀ x y : Int, F.le (V.val (x + y)) (V.val x) ∨ F.le (V.val (x + y)) (V.val y)) ∧
    ∃ p : Nat, IsPrime p ∧ F.lt F.zero (V.val (p : Int)) ∧ F.lt (V.val (p : Int)) F.one ∧
      (∀ n : Nat, 0 < n → V.val (n : Int) = F.rpow (V.val (p : Int)) (padicVal p n)) ∧
      (∀ q : Nat, IsPrime q → F.lt (V.val (q : Int)) F.one → q = p) := by
  have hultra := V.ultrametric_of_nat_bounded hbdd
  -- Extract a positive integer `n ≥ 2` with `v n < 1` from `V.nontrivial`
  have hex : ∃ n : Nat, 2 ≤ n ∧ F.lt (V.val (n : Int)) F.one := by
    rcases V.nontrivial with ⟨x, hxz, hx1⟩
    let n := x.natAbs
    have hn_val : V.val (n : Int) = V.val x := by
      rcases Int.natAbs_eq x with hpos | hneg
      · rw [← hpos]
      · have : ((x.natAbs : Nat) : Int) = -x := by omega
        rw [this, V.val_neg]
    have hn_ge2 : 2 ≤ n := by
      by_cases h0 : n = 0
      · exfalso; exact hxz (Int.natAbs_eq_zero.mp h0)
      · by_cases h1 : n = 1
        · exfalso; rw [h1, Int.natCast_one, V.val_one] at hn_val; exact hx1 hn_val.symm
        · omega
    exact ⟨n, hn_ge2, ⟨hbdd n, by rw [hn_val]; exact hx1⟩⟩
  -- Pick the LEAST `p ≥ 2` with `v p < 1` via strong induction!
  have hleast : ∃ p : Nat, 2 ≤ p ∧ F.lt (V.val (p : Int)) F.one ∧
      ∀ m : Nat, 1 ≤ m → m < p → V.val (m : Int) = F.one := by
    rcases hex with ⟨n0, hn0_ge2, hn0_lt⟩
    induction n0 using Nat.strongRecOn with
    | ind n ih =>
      by_cases hsmaller : ∃ m : Nat, 2 ≤ m ∧ m < n ∧ F.lt (V.val (m : Int)) F.one
      · rcases hsmaller with ⟨m, hm2, hmlt, hmlt1⟩
        exact ih m hmlt hm2 hmlt1
      · refine ⟨n, hn0_ge2, hn0_lt, fun m hm1 hmlt => ?_⟩
        by_cases hm_eq1 : m = 1
        · subst hm_eq1; exact V.val_one
        · have hm2 : 2 ≤ m := by omega
          by_cases hveq : V.val (m : Int) = F.one
          · exact hveq
          · exfalso; exact hsmaller ⟨m, hm2, hmlt, ⟨hbdd m, hveq⟩⟩
  rcases hleast with ⟨p, hp2, hvp_lt1, hmin⟩
  have hp_prime : IsPrime p := by
    refine ⟨hp2, fun d hd => ?_⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
    by_cases hd1 : d = 1
    · left; exact hd1
    · by_cases hdp : d = p
      · right; exact hdp
      · exfalso
        rcases hd with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          cases q with | zero => simp at hq; omega | succ _ => omega
        have hq_lt : q < p := by
          have : 2 * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
          omega
        have hvd : V.val (d : Int) = F.one := hmin d (by omega) (by omega)
        have hvq : V.val (q : Int) = F.one := hmin q (by omega) hq_lt
        have hvp1 : V.val (p : Int) = F.one := by
          rw [hq, Int.natCast_mul, V.mul, hvd, hvq, F.one_mul]
        exact hvp_lt1.2 hvp1
  -- Show `¬ (p ∣ u) → V.val u = 1` via Euclidean remainder `u = p * q + r` (`0 < r < p`) + ultrametricity!
  have hnot_dvd_one : ∀ u : Nat, ¬ (p ∣ u) → V.val (u : Int) = F.one := by
    intro u hnu
    let r := u % p
    let q := u / p
    have hr_pos : 0 < r := by
      by_cases hr0 : r = 0
      · exfalso; exact hnu (Nat.dvd_of_mod_eq_zero hr0)
      · omega
    have hr_lt : r < p := Nat.mod_lt u (by omega)
    have hvr1 : V.val (r : Int) = F.one := hmin r (by omega) hr_lt
    have hdm : p * q + r = u := Nat.div_add_mod u p
    have hr_eq : (r : Int) = (u : Int) + (-((p * q : Nat) : Int)) := by
      have : ((p * q + r : Nat) : Int) = (u : Int) := congrArg Nat.cast hdm
      rw [Int.natCast_add] at this; omega
    have hvpq_lt1 : F.lt (V.val (-((p * q : Nat) : Int))) F.one := by
      rw [V.val_neg, Int.natCast_mul, V.mul]
      have h1 := F.mul_le_mul_of_nonneg_left (hbdd q) (V.nonneg (p : Int))
      rw [F.mul_one] at h1
      exact F.lt_of_le_of_lt h1 hvp_lt1
    rcases hultra (u : Int) (-((p * q : Nat) : Int)) with hle_u | hle_pq
    · rw [← hr_eq, hvr1] at hle_u
      exact F.le_antisymm (hbdd u) hle_u
    · rw [← hr_eq, hvr1] at hle_pq
      exact absurd hle_pq (F.not_le_of_lt hvpq_lt1)
  -- Full `p`-adic valuation formula for ALL `n > 0`!
  have hformula : ∀ n : Nat, 0 < n → V.val (n : Int) = F.rpow (V.val (p : Int)) (padicVal p n) := by
    intro n hn
    rcases pow_padicVal_dvd p n hn with ⟨u, hu⟩
    have hnu : ¬ (p ∣ u) := by
      intro ⟨w, hw⟩
      apply not_pow_succ_padicVal_dvd hp2 hn
      refine ⟨w, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, ← hw]
      exact hu
    conv => lhs; rw [hu]
    rw [Int.natCast_mul, Int.natCast_pow, V.mul, V.val_pow, hnot_dvd_one u hnu, F.mul_one]
  -- Uniqueness of `p`
  have huniq : ∀ q : Nat, IsPrime q → F.lt (V.val (q : Int)) F.one → q = p := by
    intro q hq hvq
    by_cases hqp : q = p
    · exact hqp
    · exfalso
      have hnpq : ¬ (p ∣ q) := by
        intro hd
        rcases hq.2 p hd with hp1 | hpq
        · omega
        · exact hqp hpq.symm
      rw [hnot_dvd_one q hnpq] at hvq
      exact hvq.2 rfl
  exact ⟨hultra, p, hp_prime, V.val_pos_of_ne_zero (by omega), hvp_lt1, hformula, huniq⟩

/-- Half 2A: Base-`n` expansion bound (8-line induction on `r`, zero digit lists!):
    for `n ≥ 2`, `M ≥ 1`, `v n ≤ M`, and `N < n^(r + 1)`:
      `v N ≤ ((r + 1) * n) • M^r`. -/
theorem base_n_expansion_bound {n : Nat} (hn : 2 ≤ n) {M : K}
    (hM1 : F.le F.one M) (hvnM : F.le (V.val (n : Int)) M) :
    ∀ (r N : Nat), N < n ^ (r + 1) → F.le (V.val (N : Int)) (F.nsmul ((r + 1) * n) (F.rpow M r)) := by
  intro r
  induction r with
  | zero =>
    intro N hN
    rw [Nat.pow_one] at hN
    rw [F.rpow_zero, Nat.one_mul]
    exact F.le_trans (V.val_nat_le_natCast N) (F.natCast_mono (by omega))
  | succ r ih =>
    intro N hN
    have hM_nn : F.le F.zero M := F.le_trans F.zero_le_one hM1
    have hq_lt : N / n < n ^ (r + 1) := by
      have hdm := Nat.div_add_mod N n
      rw [Nat.pow_succ] at hN
      by_cases hge : n ^ (r + 1) ≤ N / n
      · exfalso
        have := Nat.mul_le_mul_left n hge
        have : n ^ (r + 1) * n = n * n ^ (r + 1) := Nat.mul_comm _ _
        omega
      · omega
    have hr_lt : N % n < n := Nat.mod_lt N (by omega)
    have hdm_int : (N : Int) = ((N / n : Nat) : Int) * (n : Int) + ((N % n : Nat) : Int) := by
      have hdm : n * (N / n) + N % n = N := Nat.div_add_mod N n
      have hc : ((n * (N / n) + N % n : Nat) : Int) = (N : Int) := congrArg Nat.cast hdm
      rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm] at hc
      omega
    have hstep1 : F.le (V.val (N : Int)) (F.add (F.mul (V.val ((N / n : Nat) : Int)) (V.val (n : Int)))
                                                (V.val ((N % n : Nat) : Int))) := by
      rw [hdm_int]
      have htri := V.triangle (((N / n : Nat) : Int) * (n : Int)) ((N % n : Nat) : Int)
      rw [V.mul] at htri
      exact htri
    have hq_bd := ih (N / n) hq_lt
    have hterm1 : F.le (F.mul (V.val ((N / n : Nat) : Int)) (V.val (n : Int)))
                       (F.nsmul ((r + 1) * n) (F.rpow M (r + 1))) := by
      have h1 := F.mul_le_mul hq_bd hvnM (V.nonneg _) hM_nn
      rw [F.nsmul_mul_left, ← F.rpow_succ] at h1
      exact h1
    have hterm2 : F.le (V.val ((N % n : Nat) : Int)) (F.nsmul n (F.rpow M (r + 1))) := by
      have h1 : F.le (V.val ((N % n : Nat) : Int)) (F.nsmul n F.one) :=
        F.le_trans (V.val_nat_le_natCast (N % n)) (F.natCast_mono (by omega))
      have hMpow : F.le F.one (F.rpow M (r + 1)) := F.rpow_one_le hM1 (r + 1)
      have hmono : ∀ (t : Nat), F.le (F.nsmul t F.one) (F.nsmul t (F.rpow M (r + 1))) := by
        intro t; induction t with
        | zero => exact F.le_refl F.zero
        | succ t iht => rw [F.nsmul_succ, F.nsmul_succ]; exact F.add_le_add iht hMpow
      exact F.le_trans h1 (hmono n)
    have hcomb := F.add_le_add hterm1 hterm2
    rw [← F.nsmul_add] at hcomb
    have hexp : (r + 1) * n + n = (r + 1 + 1) * n := (Nat.succ_mul (r + 1) n).symm
    rw [hexp] at hcomb
    exact F.le_trans hstep1 hcomb

/-- Helper: `m < n ^ m` for every `n ≥ 2` and `m ≥ 1`. -/
theorem nat_lt_pow_of_ge_two {n : Nat} (hn : 2 ≤ n) : ∀ m : Nat, m < n ^ m := by
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ n ^ m := Nat.one_le_pow m n (by omega)
    have h2 : n ^ m * 2 ≤ n ^ m * n := Nat.mul_le_mul_left (n ^ m) hn
    omega

/-- Half 2B: Full Archimedean Classification (exact Ostrowski power-comparison theorem!). -/
theorem ostrowski_archimedean (hunbdd : ¬ (∀ n : Nat, F.le (V.val (n : Int)) F.one)) :
    (∀ n : Nat, 2 ≤ n → F.lt F.one (V.val (n : Int))) ∧
    F.lt F.one (V.val 2) ∧ F.le (V.val 2) (F.natCast 2) ∧
    (∀ n : Nat, F.le (V.val (n : Int)) (F.natCast n)) ∧
    (∀ m n a b : Nat, 2 ≤ m → 2 ≤ n → m ^ b ≤ n ^ a →
      F.le (F.rpow (V.val (m : Int)) b) (F.rpow (V.val (n : Int)) a)) ∧
    (∀ m n a b : Nat, 2 ≤ m → 2 ≤ n → m ^ b < n ^ a →
      F.lt (F.rpow (V.val (m : Int)) b) (F.rpow (V.val (n : Int)) a)) := by
  -- Extract `n0 ≥ 2` with `1 < v n0`
  have hex0 : ∃ n0 : Nat, 2 ≤ n0 ∧ F.lt F.one (V.val (n0 : Int)) := by
    by_cases h : ∃ n0 : Nat, 2 ≤ n0 ∧ F.lt F.one (V.val (n0 : Int))
    · exact h
    · exfalso; apply hunbdd; intro n
      by_cases h0 : n = 0
      · subst h0; rw [Int.natCast_zero, V.val_zero]; exact F.zero_le_one
      · by_cases h1 : n = 1
        · subst h1; rw [Int.natCast_one, V.val_one]; exact F.le_refl F.one
        · rcases F.le_total (V.val (n : Int)) F.one with hle | hge
          · exact hle
          · by_cases heq : V.val (n : Int) = F.one
            · rw [heq]; exact F.le_refl F.one
            · exact absurd ⟨n, by omega, ⟨hge, fun he => heq he.symm⟩⟩ h
  rcases hex0 with ⟨n0, hn0_ge2, hvn0_gt1⟩
  -- Step 1: `∀ n ≥ 2, 1 < v n`!
  have hall_gt1 : ∀ n : Nat, 2 ≤ n → F.lt F.one (V.val (n : Int)) := by
    intro n hn2
    rcases F.le_total (V.val (n : Int)) F.one with hle | hge
    · exfalso
      rcases F.arch_pow_beats_linear hvn0_gt1 (F.nsmul_nonneg n F.zero_le_one)
                                     (F.nsmul_nonneg (n0 * n) F.zero_le_one) with ⟨k, _, hk⟩
      have hlt_pow : n0 ^ k < n ^ (k * n0 + 1) := by
        have h1 : n0 < n ^ n0 := nat_lt_pow_of_ge_two hn2 n0
        have h2 : n0 ^ k ≤ (n ^ n0) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt h1) k
        rw [← Nat.pow_mul, Nat.mul_comm n0 k] at h2
        have h3 : n ^ (k * n0) < n ^ (k * n0 + 1) := by
          rw [Nat.pow_succ]
          have hp : 1 ≤ n ^ (k * n0) := Nat.one_le_pow _ n (by omega)
          have hm : n ^ (k * n0) * 2 ≤ n ^ (k * n0) * n := Nat.mul_le_mul_left _ hn2
          omega
        omega
      have hbd := V.base_n_expansion_bound hn2 (F.le_refl F.one) hle (k * n0) (n0 ^ k) hlt_pow
      rw [Int.natCast_pow, V.val_pow, F.rpow_one_base] at hbd
      have hrhs : F.nsmul ((k * n0 + 1) * n) F.one
          = F.add (F.nsmul n F.one) (F.nsmul k (F.nsmul (n0 * n) F.one)) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, F.nsmul_add, F.add_comm, F.nsmul_mul]
      rw [hrhs] at hbd
      exact F.not_le_of_lt hk hbd
    · by_cases heq : V.val (n : Int) = F.one
      · exfalso
        have hle : F.le (V.val (n : Int)) F.one := heq ▸ F.le_refl F.one
        rcases F.arch_pow_beats_linear hvn0_gt1 (F.nsmul_nonneg n F.zero_le_one)
                                       (F.nsmul_nonneg (n0 * n) F.zero_le_one) with ⟨k, _, hk⟩
        have hlt_pow : n0 ^ k < n ^ (k * n0 + 1) := by
          have h1 : n0 < n ^ n0 := nat_lt_pow_of_ge_two hn2 n0
          have h2 : n0 ^ k ≤ (n ^ n0) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt h1) k
          rw [← Nat.pow_mul, Nat.mul_comm n0 k] at h2
          have h3 : n ^ (k * n0) < n ^ (k * n0 + 1) := by
            rw [Nat.pow_succ]
            have hp : 1 ≤ n ^ (k * n0) := Nat.one_le_pow _ n (by omega)
            have hm : n ^ (k * n0) * 2 ≤ n ^ (k * n0) * n := Nat.mul_le_mul_left _ hn2
            omega
          omega
        have hbd := V.base_n_expansion_bound hn2 (F.le_refl F.one) hle (k * n0) (n0 ^ k) hlt_pow
        rw [Int.natCast_pow, V.val_pow, F.rpow_one_base] at hbd
        have hrhs : F.nsmul ((k * n0 + 1) * n) F.one
            = F.add (F.nsmul n F.one) (F.nsmul k (F.nsmul (n0 * n) F.one)) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, F.nsmul_add, F.add_comm, F.nsmul_mul]
        rw [hrhs] at hbd
        exact F.not_le_of_lt hk hbd
      · exact ⟨hge, fun h => heq h.symm⟩
  -- Step 2: General power comparison for ANY `X ≥ 1, n ≥ 2`: `X ≤ n^a → v X ≤ (v n)^a`!
  have hcomp_gen : ∀ (X n a : Nat), 2 ≤ n → X ≤ n ^ a →
      F.le (V.val (X : Int)) (F.rpow (V.val (n : Int)) a) := by
    intro X n a hn2 hle_nat
    have hvn_gt1 := hall_gt1 n hn2
    have hvn_pos : F.lt F.zero (V.val (n : Int)) := F.lt_trans F.zero_lt_one hvn_gt1
    have hvna_pos : F.lt F.zero (F.rpow (V.val (n : Int)) a) := F.rpow_pos hvn_pos a
    rcases F.le_total (V.val (X : Int)) (F.rpow (V.val (n : Int)) a) with hok | hgt
    · exact hok
    · by_cases heq : V.val (X : Int) = F.rpow (V.val (n : Int)) a
      · rw [heq]; exact F.le_refl _
      · exfalso
        have hlt : F.lt (F.rpow (V.val (n : Int)) a) (V.val (X : Int)) := ⟨hgt, fun h => heq h.symm⟩
        let R := F.mul (V.val (X : Int)) (F.inv (F.rpow (V.val (n : Int)) a))
        have hR_gt1 : F.lt F.one R := by
          have h1 := F.mul_lt_mul_of_pos_right hlt (F.inv_pos hvna_pos)
          rw [F.mul_inv_cancel _ hvna_pos.2.symm] at h1
          exact h1
        rcases F.arch_pow_beats_linear hR_gt1 (F.nsmul_nonneg n F.zero_le_one)
                                       (F.nsmul_nonneg (a * n) F.zero_le_one) with ⟨k, _, hk⟩
        have hXk_lt : X ^ k < n ^ (a * k + 1) := by
          have h1 : X ^ k ≤ (n ^ a) ^ k := Nat.pow_le_pow_left hle_nat k
          rw [← Nat.pow_mul] at h1
          have h2 : n ^ (a * k) < n ^ (a * k + 1) := by
            rw [Nat.pow_succ]
            have hp : 1 ≤ n ^ (a * k) := Nat.one_le_pow _ n (by omega)
            have hm : n ^ (a * k) * 2 ≤ n ^ (a * k) * n := Nat.mul_le_mul_left _ hn2
            omega
          omega
        have hbd := V.base_n_expansion_bound hn2 hvn_gt1.1 (F.le_refl _) (a * k) (X ^ k) hXk_lt
        rw [Int.natCast_pow, V.val_pow, ← F.rpow_mul] at hbd
        -- Divide by `((v n)^a)^k > 0`!
        have hvnak_pos : F.lt F.zero (F.rpow (F.rpow (V.val (n : Int)) a) k) := F.rpow_pos hvna_pos k
        have hdiv := F.mul_le_mul_of_nonneg_right hbd (F.inv_pos hvnak_pos).1
        have hRk : F.mul (F.rpow (V.val (X : Int)) k) (F.inv (F.rpow (F.rpow (V.val (n : Int)) a) k))
            = F.rpow R k := by
          have hinv_pow : F.rpow (F.inv (F.rpow (V.val (n : Int)) a)) k
              = F.inv (F.rpow (F.rpow (V.val (n : Int)) a) k) := by
            have h1 : F.mul (F.rpow (F.rpow (V.val (n : Int)) a) k) (F.rpow (F.inv (F.rpow (V.val (n : Int)) a)) k) = F.one := by
              rw [← F.mul_rpow, F.mul_inv_cancel _ hvna_pos.2.symm, F.rpow_one_base]
            have h2 := congrArg (fun z => F.mul (F.inv (F.rpow (F.rpow (V.val (n : Int)) a) k)) z) h1
            rw [← F.mul_assoc, F.mul_comm (F.inv _) (F.rpow _ k),
                F.mul_inv_cancel _ hvnak_pos.2.symm, F.one_mul, F.mul_one] at h2
            exact h2
          rw [← hinv_pow, ← F.mul_rpow]
        rw [hRk, F.nsmul_mul_left, F.mul_inv_cancel _ hvnak_pos.2.symm] at hdiv
        have hrhs : F.nsmul ((a * k + 1) * n) F.one
            = F.add (F.nsmul n F.one) (F.nsmul k (F.nsmul (a * n) F.one)) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a k, Nat.mul_assoc, F.nsmul_add, F.add_comm, F.nsmul_mul]
        rw [hrhs] at hdiv
        exact F.not_le_of_lt hk hdiv
  -- Step 3: Weak comparison `m^b ≤ n^a → v(m)^b ≤ v(n)^a`
  have hcomp_le : ∀ m n a b : Nat, 2 ≤ m → 2 ≤ n → m ^ b ≤ n ^ a →
      F.le (F.rpow (V.val (m : Int)) b) (F.rpow (V.val (n : Int)) a) := by
    intro m n a b _ hn2 hle
    have h := hcomp_gen (m ^ b) n a hn2 hle
    rw [Int.natCast_pow, V.val_pow] at h
    exact h
  -- Step 4: Strict comparison `m^b < n^a → v(m)^b < v(n)^a` via `2 * (m^b)^t ≤ (n^a)^t`!
  have hcomp_lt : ∀ m n a b : Nat, 2 ≤ m → 2 ≤ n → m ^ b < n ^ a →
      F.lt (F.rpow (V.val (m : Int)) b) (F.rpow (V.val (n : Int)) a) := by
    intro m n a b hm2 hn2 hlt
    have hmb_pos : 1 ≤ m ^ b := Nat.one_le_pow b m (by omega)
    -- Elementary Nat Bernoulli: `(x + 1)^x ≥ 2 * x^x` for `x ≥ 1`!
    have hnat_bern : ∀ (x t : Nat), x ^ t + t * x ^ (t - 1) ≤ (x + 1) ^ t := by
      intro x t; induction t with
      | zero => simp
      | succ t ih =>
        cases t with
        | zero => simp
        | succ k =>
          have hsub1 : (k + 1 + 1) - 1 = k + 1 := by omega
          have hsub0 : (k + 1) - 1 = k := by omega
          rw [hsub1]
          rw [hsub0] at ih
          rw [Nat.pow_succ (x + 1) (k + 1), Nat.mul_add, Nat.mul_one]
          have hmul_x := Nat.mul_le_mul_right x ih
          rw [Nat.add_mul, ← Nat.pow_succ x (k + 1), Nat.mul_assoc, ← Nat.pow_succ x k] at hmul_x
          have hge_pow : x ^ (k + 1) ≤ (x + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
          have hadd := Nat.add_le_add hmul_x hge_pow
          have hr : x ^ (k + 1 + 1) + (k + 1 + 1) * x ^ (k + 1)
              = x ^ (k + 1 + 1) + (k + 1) * x ^ (k + 1) + x ^ (k + 1) := by
            rw [Nat.succ_mul]; omega
          rw [hr]
          exact hadd
    let t := m ^ b
    have h2_le : 2 * (m ^ b) ^ t ≤ (n ^ a) ^ t := by
      have h1 := hnat_bern t t
      have hsub : t * t ^ (t - 1) = t ^ t := by
        obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        have hsu : t - 1 = u := by omega
        rw [hsu, hu, Nat.pow_succ, Nat.mul_comm]
      rw [hsub] at h1
      have h2 : (t + 1) ^ t ≤ (n ^ a) ^ t := Nat.pow_le_pow_left (by omega) t
      change 2 * t ^ t ≤ (n ^ a) ^ t
      omega
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h2_le
    have hbd := hcomp_gen (2 * m ^ (b * t)) n (a * t) hn2 h2_le
    rw [Int.natCast_mul, Int.natCast_pow, V.mul, V.val_pow, ← F.rpow_mul, ← F.rpow_mul] at hbd
    have hv2_gt1 := hall_gt1 2 (by omega)
    have hvm_pos : F.lt F.zero (F.rpow (F.rpow (V.val (m : Int)) b) t) :=
      F.rpow_pos (F.rpow_pos (V.val_pos_of_ne_zero (by omega)) b) t
    have hstrict_pow : F.lt (F.rpow (F.rpow (V.val (m : Int)) b) t) (F.rpow (F.rpow (V.val (n : Int)) a) t) := by
      have h1 := F.mul_lt_mul_of_pos_right hv2_gt1 hvm_pos
      rw [F.one_mul] at h1
      exact F.lt_of_lt_of_le h1 hbd
    -- Extract `v(m)^b < v(n)^a` from `(v(m)^b)^t < (v(n)^a)^t` (`t ≥ 1`)!
    rcases F.le_total (F.rpow (V.val (n : Int)) a) (F.rpow (V.val (m : Int)) b) with hge | hle
    · exfalso
      have h1 := F.rpow_le_rpow (F.rpow_nonneg (V.nonneg _) a) hge t
      exact F.not_le_of_lt hstrict_pow h1
    · refine ⟨hle, fun heq => ?_⟩
      rw [heq] at hstrict_pow
      exact hstrict_pow.2 rfl
  exact ⟨hall_gt1, hall_gt1 2 (by omega), V.val_nat_le_natCast 2, V.val_nat_le_natCast, hcomp_le, hcomp_lt⟩

/-- Theorem 9A (Ostrowski's Theorem on `Z` / `Q` over ANY Archimedean Ordered Field `K`):
    Every nontrivial absolute value `v` on `Z` (extending uniquely to `Q`) is EITHER
    non-Archimedean (`p`-adic for a unique prime `p`, obeying ultrametricity and `v(n) = v(p)^{v_p(n)}`)
    OR Archimedean (obeying the exact Ostrowski Dedekind-cut power comparisons with `1 < v(2) ≤ 2`). -/
theorem ostrowski_dichotomy :
    -- Branch 1: Non-Archimedean (`p`-adic for a unique prime `p`)
    ((∀ x y : Int, F.le (V.val (x + y)) (V.val x) ∨ F.le (V.val (x + y)) (V.val y)) ∧
     ∃ p : Nat, IsPrime p ∧ F.lt F.zero (V.val (p : Int)) ∧ F.lt (V.val (p : Int)) F.one ∧
       (∀ n : Nat, 0 < n → V.val (n : Int) = F.rpow (V.val (p : Int)) (padicVal p n)) ∧
       (∀ q : Nat, IsPrime q → F.lt (V.val (q : Int)) F.one → q = p))
    ∨
    -- Branch 2: Archimedean (`|·|_∞^α` with `0 < α ≤ 1`)
    ((∀ n : Nat, 2 ≤ n → F.lt F.one (V.val (n : Int))) ∧
     F.lt F.one (V.val 2) ∧ F.le (V.val 2) (F.natCast 2) ∧
     (∀ n : Nat, F.le (V.val (n : Int)) (F.natCast n)) ∧
     (∀ m n a b : Nat, 2 ≤ m → 2 ≤ n → m ^ b ≤ n ^ a →
       F.le (F.rpow (V.val (m : Int)) b) (F.rpow (V.val (n : Int)) a)) ∧
     (∀ m n a b : Nat, 2 ≤ m → 2 ≤ n → m ^ b < n ^ a →
       F.lt (F.rpow (V.val (m : Int)) b) (F.rpow (V.val (n : Int)) a))) := by
  by_cases hbdd : ∀ n : Nat, F.le (V.val (n : Int)) F.one
  · left; exact V.ostrowski_nonarchimedean hbdd
  · right; exact V.ostrowski_archimedean hbdd

/-- Helper: for any `M ≥ 1`, there exists `a : Nat` with `2^a ≤ M < 2^(a + 1)`. -/
theorem exists_pow2_bracket : ∀ M : Nat, 1 ≤ M → ∃ a : Nat, 2 ^ a ≤ M ∧ M < 2 ^ (a + 1) := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM1
    by_cases hlt2 : M < 2
    · exact ⟨0, by omega, by simp; omega⟩
    · have hdiv_pos : 1 ≤ M / 2 := by omega
      have hdiv_lt : M / 2 < M := by omega
      rcases ih (M / 2) hdiv_lt hdiv_pos with ⟨a, ha1, ha2⟩
      refine ⟨a + 1, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

/-- Theorem 9B (Unique Standard Archimedean Norm under `v(2) = 2`):
    If `v` is normalized at a single prime by `v(2) = 2` (selecting `α = 1`, as forced by Haar
    measure / Product Formula), then `v` MUST be Archimedean and equals the standard absolute
    value `v(x) = |x|` (`x.natAbs • 1`) on ALL of `Z` (hence `v(a/b) = |a|/|b|` on `Q`)! -/
theorem ostrowski_archimedean_unique_standard (hv2 : V.val 2 = F.natCast 2) :
    ∀ x : Int, V.val x = F.natCast x.natAbs := by
  -- First show `1 < 2 • 1`, so `v` is NOT bounded by `1` (hence Archimedean!)
  have h1_lt_2 : F.lt F.one (F.natCast 2) := by
    have h := F.natCast_strict_mono (by omega : 1 < 2)
    have h1 : F.natCast 1 = F.one := by unfold ArchOrderedField.natCast; rw [F.nsmul_succ, F.nsmul_zero, F.zero_add]
    rw [h1] at h; exact h
  have hv2_nat : V.val ((2 : Nat) : Int) = F.natCast 2 := hv2
  have hunbdd : ¬ (∀ n : Nat, F.le (V.val (n : Int)) F.one) := by
    intro hbdd
    have hle := hbdd 2
    rw [hv2_nat] at hle
    exact F.not_le_of_lt h1_lt_2 hle
  rcases V.ostrowski_archimedean hunbdd with ⟨hall_gt1, _, _, _, hcomp_le, _⟩
  have hnat : ∀ n : Nat, V.val (n : Int) = F.natCast n := by
    intro n
    by_cases h0 : n = 0
    · subst h0; exact V.val_zero
    · by_cases h1 : n = 1
      · subst h1
        rw [Int.natCast_one, V.val_one]
        unfold ArchOrderedField.natCast; rw [F.nsmul_succ, F.nsmul_zero, F.zero_add]
      · have hn2 : 2 ≤ n := by omega
        have hvn_pos : F.lt F.zero (V.val (n : Int)) := V.val_pos_of_ne_zero (by omega)
        have hnc_pos : F.lt F.zero (F.natCast n) := by
          have := F.natCast_strict_mono (by omega : 0 < n); exact this
        rcases F.le_total (V.val (n : Int)) (F.natCast n) with hle | hge
        · by_cases heq : V.val (n : Int) = F.natCast n
          · exact heq
          · exfalso
            -- `v n < n`: let `R = n / v n > 1`, pick `b ≥ 1` with `2 < R^b`, i.e., `2 * v(n)^b < n^b`
            have hlt : F.lt (V.val (n : Int)) (F.natCast n) := ⟨hle, heq⟩
            let R := F.mul (F.natCast n) (F.inv (V.val (n : Int)))
            have hR_gt1 : F.lt F.one R := by
              have := F.mul_lt_mul_of_pos_right hlt (F.inv_pos hvn_pos)
              rw [F.mul_inv_cancel _ hvn_pos.2.symm] at this; exact this
            rcases F.arch_pow_beats_linear hR_gt1 (F.natCast_mono (by omega : 0 ≤ 2)) F.zero_le_one with ⟨b, hb1, hb⟩
            have h2_lt_Rb : F.lt (F.natCast 2) (F.rpow R b) := by
              have hdrop : F.le (F.natCast 2) (F.add (F.natCast 2) (F.nsmul b F.one)) := by
                have := F.add_le_add_left (F.nsmul_nonneg b F.zero_le_one) (F.natCast 2)
                rw [F.add_zero] at this; exact this
              exact F.lt_of_le_of_lt hdrop hb
            have hvn_b_pos : F.lt F.zero (F.rpow (V.val (n : Int)) b) := F.rpow_pos hvn_pos b
            have h2_vnb_lt_nb : F.lt (F.mul (F.natCast 2) (F.rpow (V.val (n : Int)) b)) (F.natCast (n ^ b)) := by
              have h1 := F.mul_lt_mul_of_pos_right h2_lt_Rb hvn_b_pos
              have hRb_mul : F.mul (F.rpow R b) (F.rpow (V.val (n : Int)) b) = F.natCast (n ^ b) := by
                rw [← F.mul_rpow, F.mul_assoc, F.mul_comm (F.inv _) (V.val (n : Int)),
                    F.mul_inv_cancel _ hvn_pos.2.symm, F.mul_one, ← F.natCast_pow]
              rw [hRb_mul] at h1
              exact h1
            -- Bracket `2^a ≤ n^b < 2^(a + 1)`!
            have hnb_ge1 : 1 ≤ n ^ b := Nat.one_le_pow b n (by omega)
            rcases exists_pow2_bracket (n ^ b) hnb_ge1 with ⟨a, ha_le, ha_lt⟩
            have hv_le : F.le (F.natCast (2 ^ a)) (F.rpow (V.val (n : Int)) b) := by
              have hc := hcomp_le 2 n b a (by omega) hn2 ha_le
              rw [hv2_nat, ← F.natCast_pow] at hc
              exact hc
            have h2_le : F.le (F.natCast (2 ^ (a + 1))) (F.mul (F.natCast 2) (F.rpow (V.val (n : Int)) b)) := by
              have h1 := F.mul_le_mul_of_nonneg_left hv_le (F.natCast_mono (by omega : 0 ≤ 2))
              rw [← F.natCast_mul, Nat.mul_comm 2 (2 ^ a), ← Nat.pow_succ] at h1
              exact h1
            have hnb_lt_2a1 : F.lt (F.natCast (n ^ b)) (F.natCast (2 ^ (a + 1))) :=
              F.natCast_strict_mono ha_lt
            exact F.not_le_of_lt (F.lt_trans h2_vnb_lt_nb hnb_lt_2a1) h2_le
        · by_cases heq : V.val (n : Int) = F.natCast n
          · exact heq
          · exfalso
            -- `n < v n`: let `R = v n / n > 1`, pick `b ≥ 1` with `2 * n^b < v(n)^b`
            have hlt : F.lt (F.natCast n) (V.val (n : Int)) := ⟨hge, fun h => heq h.symm⟩
            let R := F.mul (V.val (n : Int)) (F.inv (F.natCast n))
            have hR_gt1 : F.lt F.one R := by
              have := F.mul_lt_mul_of_pos_right hlt (F.inv_pos hnc_pos)
              rw [F.mul_inv_cancel _ hnc_pos.2.symm] at this; exact this
            rcases F.arch_pow_beats_linear hR_gt1 (F.natCast_mono (by omega : 0 ≤ 2)) F.zero_le_one with ⟨b, hb1, hb⟩
            have h2_lt_Rb : F.lt (F.natCast 2) (F.rpow R b) := by
              have hdrop : F.le (F.natCast 2) (F.add (F.natCast 2) (F.nsmul b F.one)) := by
                have := F.add_le_add_left (F.nsmul_nonneg b F.zero_le_one) (F.natCast 2)
                rw [F.add_zero] at this; exact this
              exact F.lt_of_le_of_lt hdrop hb
            have hnb_pos : F.lt F.zero (F.rpow (F.natCast n) b) := F.rpow_pos hnc_pos b
            have h2nb_lt_vnb : F.lt (F.natCast (2 * n ^ b)) (F.rpow (V.val (n : Int)) b) := by
              have h1 := F.mul_lt_mul_of_pos_right h2_lt_Rb hnb_pos
              have hRb_mul : F.mul (F.rpow R b) (F.rpow (F.natCast n) b) = F.rpow (V.val (n : Int)) b := by
                rw [← F.mul_rpow, F.mul_assoc, F.mul_comm (F.inv _) (F.natCast n),
                    F.mul_inv_cancel _ hnc_pos.2.symm, F.mul_one]
              rw [hRb_mul, ← F.natCast_pow, ← F.natCast_mul] at h1
              exact h1
            -- Bracket `2^a ≤ n^b < 2^(a + 1)`, so `n^b ≤ 2^(a + 1)` and `2^(a + 1) ≤ 2 * n^b`!
            have hnb_ge1 : 1 ≤ n ^ b := Nat.one_le_pow b n (by omega)
            rcases exists_pow2_bracket (n ^ b) hnb_ge1 with ⟨a, ha_le, ha_lt⟩
            have hv_le : F.le (F.rpow (V.val (n : Int)) b) (F.natCast (2 ^ (a + 1))) := by
              have hc := hcomp_le n 2 (a + 1) b hn2 (by omega) (Nat.le_of_lt ha_lt)
              rw [hv2_nat, ← F.natCast_pow] at hc
              exact hc
            have h2a1_le_2nb : 2 ^ (a + 1) ≤ 2 * n ^ b := by
              rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 ha_le
            have h2a1_le : F.le (F.natCast (2 ^ (a + 1))) (F.natCast (2 * n ^ b)) :=
              F.natCast_mono h2a1_le_2nb
            exact F.not_le_of_lt h2nb_lt_vnb (F.le_trans hv_le h2a1_le)
  intro x
  rcases Int.natAbs_eq x with hpos | hneg
  · conv => lhs; rw [hpos]
    exact hnat x.natAbs
  · have hx : x = -((x.natAbs : Nat) : Int) := by omega
    conv => lhs; rw [hx, V.val_neg]
    exact hnat x.natAbs

end AbsValOnInt

/-! ### Part C: Concrete Non-Vacuous Witness `Q` (`RatQ`) as an `ArchOrderedField` + Standard `|·|_∞` -/

/-- Exact rational numbers `Q` as a quotient of pairs `(num : Int, den : Nat)` with `0 < den`. -/
structure RatPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatPair.equiv (x y : RatPair) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

theorem RatPair.equiv_refl (x : RatPair) : x.equiv x := rfl
theorem RatPair.equiv_symm {x y : RatPair} (h : x.equiv y) : y.equiv x := h.symm
theorem RatPair.equiv_trans {x y z : RatPair} (h1 : x.equiv y) (h2 : y.equiv z) : x.equiv z := by
  unfold RatPair.equiv at h1 h2 ⊢
  have hyd : (y.den : Int) ≠ 0 := by have := y.den_pos; omega
  apply Int.eq_of_mul_eq_mul_right hyd
  calc
    x.num * (z.den : Int) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (z.den : Int) (y.den : Int), ← Int.mul_assoc]
    _ = (y.num * (x.den : Int)) * (z.den : Int) := by rw [h1]
    _ = (y.num * (z.den : Int)) * (x.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    _ = (z.num * (y.den : Int)) * (x.den : Int) := by rw [h2]
    _ = z.num * (x.den : Int) * (y.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]

instance ratPairSetoid : Setoid RatPair where
  r := RatPair.equiv
  iseqv := ⟨RatPair.equiv_refl, RatPair.equiv_symm, RatPair.equiv_trans⟩

def RatQ : Type := Quotient ratPairSetoid

def RatQ.mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk ratPairSetoid ⟨n, d, hd⟩
def RatQ.zero : RatQ := RatQ.mk 0 1 (by omega)
def RatQ.one : RatQ := RatQ.mk 1 1 (by omega)

def RatQ.add : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun x y => RatQ.mk (x.num * (y.den : Int) + y.num * (x.den : Int)) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos))
    (by
      intro a b c d hac hbd
      apply Quotient.sound
      change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((c.den * d.den : Nat) : Int)
           = (c.num * (d.den : Int) + d.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int)
      change a.num * (c.den : Int) = c.num * (a.den : Int) at hac
      change b.num * (d.den : Int) = d.num * (b.den : Int) at hbd
      simp only [Int.natCast_mul, Int.add_mul]
      have h1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
              = c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
        calc
          a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
              = (a.num * (c.den : Int)) * ((b.den : Int) * (d.den : Int)) := by
                simp only [Int.mul_assoc]
                congr 1
                rw [← Int.mul_assoc (b.den : Int), Int.mul_comm (b.den : Int) (c.den : Int), Int.mul_assoc]
          _ = (c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) := by rw [hac]
          _ = c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
                simp only [Int.mul_assoc]
                congr 1
                rw [Int.mul_comm (b.den : Int) (d.den : Int), ← Int.mul_assoc (a.den : Int),
                    Int.mul_comm (a.den : Int) (d.den : Int), Int.mul_assoc]
      have h2 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int))
              = d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
        calc
          b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int))
              = (b.num * (d.den : Int)) * ((a.den : Int) * (c.den : Int)) := by
                simp only [Int.mul_assoc]
                congr 1
                rw [Int.mul_comm (c.den : Int) (d.den : Int), ← Int.mul_assoc (a.den : Int),
                    Int.mul_comm (a.den : Int) (d.den : Int), Int.mul_assoc]
          _ = (d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) := by rw [hbd]
          _ = d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
                simp only [Int.mul_assoc]
                congr 1
                rw [Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc (b.den : Int),
                    Int.mul_comm (b.den : Int) (c.den : Int), Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
      rw [h1, h2])

def RatQ.neg : RatQ → RatQ :=
  Quotient.lift (fun x => RatQ.mk (-x.num) x.den x.den_pos)
    (by
      intro a b hab
      apply Quotient.sound
      change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
      change a.num * (b.den : Int) = b.num * (a.den : Int) at hab
      rw [Int.neg_mul, Int.neg_mul, hab])

def RatQ.mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun x y => RatQ.mk (x.num * y.num) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos))
    (by
      intro a b c d hac hbd
      apply Quotient.sound
      change a.num * b.num * ((c.den * d.den : Nat) : Int) = c.num * d.num * ((a.den * b.den : Nat) : Int)
      change a.num * (c.den : Int) = c.num * (a.den : Int) at hac
      change b.num * (d.den : Int) = d.num * (b.den : Int) at hbd
      simp only [Int.natCast_mul]
      calc
        a.num * b.num * ((c.den : Int) * (d.den : Int))
            = (a.num * (c.den : Int)) * (b.num * (d.den : Int)) := by
              simp only [Int.mul_assoc]
              congr 1
              rw [← Int.mul_assoc b.num, Int.mul_comm b.num (c.den : Int), Int.mul_assoc]
        _ = (c.num * (a.den : Int)) * (d.num * (b.den : Int)) := by rw [hac, hbd]
        _ = c.num * d.num * ((a.den : Int) * (b.den : Int)) := by
              simp only [Int.mul_assoc]
              congr 1
              rw [← Int.mul_assoc (a.den : Int), Int.mul_comm (a.den : Int) d.num, Int.mul_assoc])

def RatQ.inv : RatQ → RatQ :=
  Quotient.lift
    (fun x =>
      if h : x.num = 0 then RatQ.zero
      else if hpos : 0 < x.num then RatQ.mk (x.den : Int) x.num.natAbs (by omega)
      else RatQ.mk (-(x.den : Int)) x.num.natAbs (by omega))
    (by
      intro a b hab
      change a.num * (b.den : Int) = b.num * (a.den : Int) at hab
      have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
      have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
      by_cases ha0 : a.num = 0
      · have hb0 : b.num = 0 := by
          rw [ha0, Int.zero_mul] at hab
          by_cases h : b.num = 0
          · exact h
          · exfalso
            have := Int.mul_ne_zero h (by omega : (a.den : Int) ≠ 0)
            exact this hab.symm
        simp [ha0, hb0]
      · have hb0 : b.num ≠ 0 := by
          intro hb
          rw [hb, Int.zero_mul] at hab
          exact Int.mul_ne_zero ha0 (by omega : (b.den : Int) ≠ 0) hab
        by_cases hapos : 0 < a.num
        · have hbpos : 0 < b.num := by
            have hprod : 0 < a.num * (b.den : Int) := Int.mul_pos hapos hbd
            rw [hab] at hprod
            by_cases h : 0 < b.num
            · exact h
            · exfalso
              have hle : b.num * (a.den : Int) ≤ 0 := by
                have := Int.mul_nonneg (show 0 ≤ -b.num by omega) (by omega : (0 : Int) ≤ (a.den : Int))
                rw [Int.neg_mul] at this; omega
              omega
          simp only [ha0, hb0, hapos, hbpos, ↓reduceDIte]
          apply Quotient.sound
          change (a.den : Int) * (b.num.natAbs : Int) = (b.den : Int) * (a.num.natAbs : Int)
          have haabs : ((a.num.natAbs : Nat) : Int) = a.num := by omega
          have hbabs : ((b.num.natAbs : Nat) : Int) = b.num := by omega
          rw [haabs, hbabs, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), hab]
        · have hbneg : ¬ (0 < b.num) := by
            intro hbpos
            have hprod : 0 < b.num * (a.den : Int) := Int.mul_pos hbpos had
            rw [← hab] at hprod
            have hle : a.num * (b.den : Int) ≤ 0 := by
              have := Int.mul_nonneg (show 0 ≤ -a.num by omega) (by omega : (0 : Int) ≤ (b.den : Int))
              rw [Int.neg_mul] at this; omega
            omega
          simp only [ha0, hb0, hapos, hbneg, ↓reduceDIte]
          apply Quotient.sound
          change (-(a.den : Int)) * (b.num.natAbs : Int) = (-(b.den : Int)) * (a.num.natAbs : Int)
          have haabs : ((a.num.natAbs : Nat) : Int) = -a.num := by omega
          have hbabs : ((b.num.natAbs : Nat) : Int) = -b.num := by omega
          rw [haabs, hbabs, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), hab])

def RatQ.le : RatQ → RatQ → Prop :=
  Quotient.lift₂ (fun x y => x.num * (y.den : Int) ≤ y.num * (x.den : Int))
    (by
      intro a b c d hac hbd
      change a.num * (c.den : Int) = c.num * (a.den : Int) at hac
      change b.num * (d.den : Int) = d.num * (b.den : Int) at hbd
      have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
      have hbd' : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
      have hcd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
      have hdd : (0 : Int) < (d.den : Int) := by have := d.den_pos; omega
      have hiff : a.num * (b.den : Int) ≤ b.num * (a.den : Int) ↔ c.num * (d.den : Int) ≤ d.num * (c.den : Int) := by
        have hpos_cd : 0 < (c.den : Int) * (d.den : Int) := Int.mul_pos hcd hdd
        have hpos_ab : 0 < (a.den : Int) * (b.den : Int) := Int.mul_pos had hbd'
        have hL : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
                = c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
          calc
            a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
                = (a.num * (c.den : Int)) * ((b.den : Int) * (d.den : Int)) := by
                  simp only [Int.mul_assoc]; congr 1
                  rw [← Int.mul_assoc (b.den : Int), Int.mul_comm (b.den : Int) (c.den : Int), Int.mul_assoc]
            _ = (c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) := by rw [hac]
            _ = c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
                  simp only [Int.mul_assoc]; congr 1
                  rw [Int.mul_comm (b.den : Int) (d.den : Int), ← Int.mul_assoc (a.den : Int),
                      Int.mul_comm (a.den : Int) (d.den : Int), Int.mul_assoc]
        have hR : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int))
                = d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
          calc
            b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int))
                = (b.num * (d.den : Int)) * ((a.den : Int) * (c.den : Int)) := by
                  simp only [Int.mul_assoc]; congr 1
                  rw [Int.mul_comm (c.den : Int) (d.den : Int), ← Int.mul_assoc (a.den : Int),
                      Int.mul_comm (a.den : Int) (d.den : Int), Int.mul_assoc]
            _ = (d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) := by rw [hbd]
            _ = d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
                  simp only [Int.mul_assoc]; congr 1
                  rw [Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc (b.den : Int),
                      Int.mul_comm (b.den : Int) (c.den : Int), Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
        constructor
        · intro h
          have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ (c.den : Int) * (d.den : Int))
          rw [hL, hR] at h1
          exact Int.le_of_mul_le_mul_right h1 hpos_ab
        · intro h
          have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ (a.den : Int) * (b.den : Int))
          rw [← hL, ← hR] at h1
          exact Int.le_of_mul_le_mul_right h1 hpos_cd
      exact propext hiff)

/-- Concrete non-vacuous witness: `Q` (`RatQ`) is an `ArchOrderedField`! -/
def ratArchOrderedField : ArchOrderedField RatQ where
  zero := RatQ.zero
  one := RatQ.one
  add := RatQ.add
  neg := RatQ.neg
  mul := RatQ.mul
  inv := RatQ.inv
  le := RatQ.le
  zero_ne_one := by
    intro h
    have heq := Quotient.exact h
    change (0 : Int) * 1 = (1 : Int) * 1 at heq
    omega
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change ((x.num * (y.den : Int) + y.num * (x.den : Int)) * (z.den : Int) + z.num * ((x.den * y.den : Nat) : Int))
             * ((x.den * (y.den * z.den) : Nat) : Int)
         = (x.num * ((y.den * z.den : Nat) : Int) + (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int))
             * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
    have h1 : (y.den : Int) * ((z.den : Int) * (x.den : Int)) = (x.den : Int) * ((y.den : Int) * (z.den : Int)) := by
      rw [Int.mul_comm (z.den : Int) (x.den : Int), ← Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), Int.mul_assoc]
    have h2 : (z.den : Int) * ((x.den : Int) * (y.den : Int)) = (x.den : Int) * ((y.den : Int) * (z.den : Int)) := by
      rw [Int.mul_comm (z.den : Int), Int.mul_assoc]
    have h3 : (x.den : Int) * ((y.den : Int) * (z.den : Int)) = (x.den : Int) * ((y.den : Int) * (z.den : Int)) := rfl
    have heqL :
        x.num * ((y.den : Int) * (z.den : Int)) + y.num * ((x.den : Int) * (z.den : Int)) + z.num * ((x.den : Int) * (y.den : Int))
        = x.num * ((y.den : Int) * (z.den : Int)) + (y.num * ((z.den : Int) * (x.den : Int)) + z.num * ((y.den : Int) * (x.den : Int))) := by
      rw [Int.mul_comm (z.den : Int) (x.den : Int), Int.mul_comm (y.den : Int) (x.den : Int), Int.add_assoc]
    have := congrArg (fun u => u * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) heqL
    simpa [Int.add_mul, Int.mul_assoc] using this
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((y.den * x.den : Nat) : Int)
         = (y.num * (x.den : Int) + x.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int)
    rw [Int.add_comm (x.num * (y.den : Int)), Nat.mul_comm y.den x.den]
  zero_add := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (0 * (x.den : Int) + x.num * (1 : Int)) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp
  add_left_neg := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change ((-x.num) * (x.den : Int) + x.num * (x.den : Int)) * (1 : Int) = 0 * ((x.den * x.den : Nat) : Int)
    rw [Int.neg_mul]; omega
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change x.num * y.num * z.num * ((x.den * (y.den * z.den) : Nat) : Int)
         = x.num * (y.num * z.num) * (((x.den * y.den) * z.den : Nat) : Int)
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change x.num * y.num * ((y.den * x.den : Nat) : Int) = y.num * x.num * ((x.den * y.den : Nat) : Int)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]
  one_mul := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (1 * x.num) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp
  mul_add := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change x.num * (y.num * (z.den : Int) + z.num * (y.den : Int)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int)
         = (x.num * y.num * ((x.den * z.den : Nat) : Int) + x.num * z.num * ((x.den * y.den : Nat) : Int))
             * ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have h1 :
        x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      simp only [Int.mul_assoc]; congr 1; congr 1
      calc
        (z.den : Int) * ((x.den : Int) * ((y.den : Int) * ((x.den : Int) * (z.den : Int))))
            = (z.den : Int) * ((x.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
              congr 1; congr 1
              rw [← Int.mul_assoc (y.den : Int), Int.mul_comm (y.den : Int) (x.den : Int), Int.mul_assoc]
        _ = (x.den : Int) * ((z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
              rw [← Int.mul_assoc (z.den : Int), Int.mul_comm (z.den : Int) (x.den : Int), Int.mul_assoc]
    have h2 :
        x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      simp only [Int.mul_assoc]; congr 1; congr 1
      calc
        (y.den : Int) * ((x.den : Int) * ((y.den : Int) * ((x.den : Int) * (z.den : Int))))
            = (y.den : Int) * ((x.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
              congr 1; congr 1
              rw [← Int.mul_assoc (y.den : Int), Int.mul_comm (y.den : Int) (x.den : Int), Int.mul_assoc]
        _ = (x.den : Int) * ((y.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
              rw [← Int.mul_assoc (y.den : Int), Int.mul_comm (y.den : Int) (x.den : Int), Int.mul_assoc]
    rw [h1, h2]
  mul_inv_cancel := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hx0 : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      change x.num * 1 = 0 * (x.den : Int)
      rw [h0]; simp
    by_cases hpos : 0 < x.num
    · have hinv : RatQ.inv (Quotient.mk ratPairSetoid x) = RatQ.mk (x.den : Int) x.num.natAbs (by omega) := by
        change (if h : x.num = 0 then _ else if hpos : 0 < x.num then _ else _) = _
        simp [hx0, hpos]
      rw [hinv]
      apply Quotient.sound
      change x.num * (x.den : Int) * 1 = 1 * ((x.den * x.num.natAbs : Nat) : Int)
      have haabs : ((x.num.natAbs : Nat) : Int) = x.num := by omega
      simp [Int.natCast_mul, haabs, Int.mul_comm]
    · have hinv : RatQ.inv (Quotient.mk ratPairSetoid x) = RatQ.mk (-(x.den : Int)) x.num.natAbs (by omega) := by
        change (if h : x.num = 0 then _ else if hpos : 0 < x.num then _ else _) = _
        simp [hx0, hpos]
      rw [hinv]
      apply Quotient.sound
      change x.num * (-(x.den : Int)) * 1 = 1 * ((x.den * x.num.natAbs : Nat) : Int)
      have haabs : ((x.num.natAbs : Nat) : Int) = -x.num := by omega
      rw [Int.natCast_mul, haabs, Int.mul_neg, Int.mul_neg, Int.one_mul, Int.mul_one, Int.mul_comm]
  le_refl := by
    intro a; refine Quotient.inductionOn a (fun x => Int.le_refl _)
  le_trans := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_)
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h1
    change y.num * (z.den : Int) ≤ z.num * (y.den : Int) at h2
    change x.num * (z.den : Int) ≤ z.num * (x.den : Int)
    have hxd : (0 : Int) < (x.den : Int) := by have := x.den_pos; omega
    have hyd : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
    have hzd : (0 : Int) < (z.den : Int) := by have := z.den_pos; omega
    have m1 := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ (z.den : Int))
    have m2 := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ (x.den : Int))
    have hmid : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    rw [hmid] at m1
    have h3 := Int.le_trans m1 m2
    have hL : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (z.den : Int), ← Int.mul_assoc]
    have hR : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    rw [hL, hR] at h3
    exact Int.le_of_mul_le_mul_right h3 hyd
  le_antisymm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y h1 h2 => ?_)
    apply Quotient.sound
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h1
    change y.num * (x.den : Int) ≤ x.num * (y.den : Int) at h2
    change x.num * (y.den : Int) = y.num * (x.den : Int)
    omega
  le_total := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) ∨ y.num * (x.den : Int) ≤ x.num * (y.den : Int)
    omega
  add_le_add_left := by
    intro a b hab c
    refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) hab
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h
    change (z.num * (x.den : Int) + x.num * (z.den : Int)) * ((z.den * y.den : Nat) : Int)
         ≤ (z.num * (y.den : Int) + y.num * (z.den : Int)) * ((z.den * x.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul]
    have hzd : (0 : Int) ≤ (z.den : Int) * (z.den : Int) :=
      Int.mul_nonneg (by have := z.den_pos; omega) (by have := z.den_pos; omega)
    have h1 := Int.mul_le_mul_of_nonneg_right h hzd
    have hcancel : z.num * (x.den : Int) * ((z.den : Int) * (y.den : Int))
                 = z.num * (y.den : Int) * ((z.den : Int) * (x.den : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm (z.den : Int) (y.den : Int), ← Int.mul_assoc (x.den : Int),
          Int.mul_comm (x.den : Int) (y.den : Int), Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int)]
    have hL : x.num * (z.den : Int) * ((z.den : Int) * (y.den : Int))
            = x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm (z.den : Int) (y.den : Int), ← Int.mul_assoc (z.den : Int),
          Int.mul_comm (z.den : Int) (y.den : Int), Int.mul_assoc]
    have hR : y.num * (z.den : Int) * ((z.den : Int) * (x.den : Int))
            = y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm (z.den : Int) (x.den : Int), ← Int.mul_assoc (z.den : Int),
          Int.mul_comm (z.den : Int) (x.den : Int), Int.mul_assoc]
    rw [hcancel, hL, hR]
    omega
  mul_nonneg := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_)
    change 0 * (x.den : Int) ≤ x.num * 1 at hx
    change 0 * (y.den : Int) ≤ y.num * 1 at hy
    change 0 * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * 1
    simp only [Int.zero_mul, Int.mul_one] at hx hy ⊢
    exact Int.mul_nonneg hx hy
  archimedean := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    have hns : ∀ n : Nat, ringNsmul RatQ.zero RatQ.add n RatQ.one = RatQ.mk (n : Int) 1 (by omega) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        simp only [ringNsmul, ih]
        apply Quotient.sound
        change ((n : Int) * 1 + 1 * 1) * 1 = ((n + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        omega
    refine ⟨x.num.natAbs, ?_⟩
    rw [hns]
    change x.num * 1 ≤ (x.num.natAbs : Int) * (x.den : Int)
    have hx_le : x.num ≤ (x.num.natAbs : Int) := by omega
    have hden1 : (1 : Int) ≤ (x.den : Int) := by have := x.den_pos; omega
    have h1 : (x.num.natAbs : Int) * 1 ≤ (x.num.natAbs : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_left hden1 (by omega)
    omega

/-- Concrete non-vacuous witness: the standard absolute value `|x|_∞` on `Z` valued in `RatQ`. -/
def standardRatAbsVal : AbsValOnInt ratArchOrderedField where
  val := fun x => RatQ.mk (x.natAbs : Int) 1 (by omega)
  nonneg := fun x => by
    change (0 : Int) * 1 ≤ (x.natAbs : Int) * 1; omega
  eq_zero_iff := fun x => by
    constructor
    · intro h
      have heq := Quotient.exact h
      change (x.natAbs : Int) * 1 = 0 * 1 at heq
      exact Int.natAbs_eq_zero.mp (by omega)
    · intro hx; subst hx; rfl
  mul := fun x y => by
    apply Quotient.sound
    change ((x * y).natAbs : Int) * ((1 * 1 : Nat) : Int) = (x.natAbs : Int) * (y.natAbs : Int) * 1
    rw [Int.natAbs_mul, Int.natCast_mul]; simp
  triangle := fun x y => by
    change ((x + y).natAbs : Int) * ((1 * 1 : Nat) : Int)
         ≤ ((x.natAbs : Int) * 1 + (y.natAbs : Int) * 1) * 1
    have htri : (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le x y
    omega
  nontrivial := ⟨2, by omega, fun h => by
    have heq := Quotient.exact h
    change (2 : Int) * 1 = 1 * 1 at heq
    omega⟩

/-- Concrete witness exercising `ratArchOrderedField`, `standardRatAbsVal`, and Theorem 9B together. -/
theorem standardRatAbsVal_unique_witness (x : Int) :
    standardRatAbsVal.val x = ratArchOrderedField.natCast x.natAbs :=
  standardRatAbsVal.ostrowski_archimedean_unique_standard (by
    apply Quotient.sound
    change (2 : Int) * ((1 * 1 : Nat) : Int) = ((0 * 1 + 1 * 1) * 1 + 1 * ((1 * 1 : Nat) : Int)) * 1
    omega) x

end RuliadShtuka
