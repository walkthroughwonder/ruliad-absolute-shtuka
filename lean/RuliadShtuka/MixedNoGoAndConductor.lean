/-
  RuliadShtuka/MixedNoGoAndConductor.lean
  Deepening Gate (O5) & Elliptic-Curve Arithmetic Geometry (v1.2.0):

  Part A — Theorem 13A (Mixed-Iterate & Rational-Ratio Gate (O5) No-Go):
    Generalizes Theorem 10A (`linear_combo_wronskian_violates_gate_O5`) to:
      1. `mixed_iterate_linear_combo_violates_gate_O5`:
         ANY finite signed Z-linear combination
           `L(a, b) = ∑ c_{p,m} * η_{p,m}(a, b) + c_2 * η_2^{(2)}(a, b)`
         mixing the `Frob_2`-pullback `η_2^{(2)} = (a^2 - b^2) / 2` with arbitrary odd-prime
         higher Frobenius iterates `η_{p,m} = (a^(p^m - 1) - b^(p^m - 1)) / p` (`m ≥ 1`),
         provided its cleared-denominator top-degree rational coefficient `leadCoeffNum` is
         nonzero (which cleanly separates genuine cancellation like `2 η_2^{(2)} - 3 η_{3,1} ≡ 0`
         at degree `2` from non-degenerate combinations like `η_2^{(2)} - η_{3,1}`),
         unconditionally violates Gate (O5) for ALL `K ∈ Nat` and ALL `r / q < 1` (`1 ≤ q, r < q`)!
      2. `rational_ratio_wronskian_violates_gate_O5`:
         ANY rational ratio `R(a, b) = L_num(a, b) / L_den(a, b)` of two mixed-iterate
         Frobenius Wronskian linear combinations with nonzero top-degree rational coefficients
         and `deg(L_num) ≥ deg(L_den) + 1` (sharp: equal-degree ratios like `η_2^{(2)} / η_3 = 3/2`
         are constant and fail local `(KS-1)`) produces a well-defined nonzero denominator
         `L_den(a, b) ≠ 0` and unconditionally violates rational Gate (O5)
         (`|L_num|^q ≤ K^q * c^r * |L_den|^q`) for ALL `K ∈ Nat` and ALL `r / q < 1`!

  Part B — Theorem 13B (Exact Frey–Hellegouarch Minimal Weierstrass Model & p = 2 Conductor Bridge):
    Formalizes Silverman's exact integral Weierstrass model `IntWeierstrassModel` and its
    exact invariants `(b_2, b_4, b_6, b_8, c_4, c_6, Δ)` on the minimal Frey–Hellegouarch curve
      `E_{a,b}^{min} : Y^2 + X Y = X^3 + ((b - a - 1)/4) X^2 - (ab / 16) X`
    for coprime positive triples `a + b = c` with `16 ∣ b` and `a ≡ 3 (mod 4)`:
      1. `freyMinimal_invariants_and_global_minimality`:
         Proves directly from Silverman's polynomial formulas:
           • `E.c4 = a^2 + a*b + b^2 = freyC4 a b`,
           • `2^8 * E.disc = (a * b * c)^2 = freyDisc a b c` and `E.disc = (a * (b / 16) * c)^2 > 0`,
           • `E.c4^3 - E.c6^2 = 1728 * E.disc` (exact Weierstrass discriminant syzygy),
           • `Nat.gcd E.c4.natAbs E.disc.natAbs = 1` at ALL primes including `p = 2`
             (establishing global minimality and everywhere semistable reduction, so the exact
             conductor of `E_{a,b}^{min}` is `N(E) = rad(Δ_min)`!).
      2. `freyMinimal_p2_conductor_shift`:
         Proves the EXACT `p = 2` conductor dichotomy:
           • If `32 ∣ b` (multiplicative reduction at `p = 2`): `rad(Δ_min) = rad(a*b*c)`.
           • If `16 ∥ b` (good reduction at `p = 2`, `2 ∤ Δ_min`): `2 * rad(Δ_min) = rad(a*b*c)`.
      3. `gate_O5_on_frey_locus_iff_minimal_conductor_szpiro` &
         `gate_O5_universal_iff_bounded_p2_conductor_szpiro`:
         Proves strict logical equivalence (`↔`) between Gate (O5) and Modified Effective Szpiro
         stated in terms of the EXACT minimal Weierstrass invariant `c_4(E)` and exact semistable
         conductor `N(E) = rad(Δ_min)` over the semistable Frey–Hellegouarch locus (and over ALL
         coprime triples for any conductor assignment in the Tate `p = 2` band
         `rad(abc) ≤ 2 N ≤ 32 rad(abc)`).
         Note: general Modified Szpiro over arbitrary non-Frey elliptic curves `E / Q` remains
         distinct (requiring `abc` applied to `c_4^3 - c_6^2 = 1728 Δ`).
-/
import RuliadShtuka.GateO5Deepening

namespace RuliadShtuka

/-! ### Part A: Mixed-Iterate Linear-Combination & Rational-Ratio Gate (O5) No-Go -/

/-- A single term in a mixed-iterate Frobenius log-Wronskian linear combination:
    • `(p = 2, m = 1, coeff)`: `coeff * η_2^{(2)}(a, b)` where `η_2^{(2)}(a, b) = (a^2 - b^2) / 2` (degree `2`).
    • `(p odd prime, m ≥ 1, coeff)`: `coeff * η_{p,m}(a, b)` where `η_{p,m}(a, b) = (a^(p^m - 1) - b^(p^m - 1)) / p`
      (degree `p^m - 1`). -/
structure MixedFrobTerm where
  p : Nat
  m : Nat
  coeff : Int

def MixedFrobTerm.valid (t : MixedFrobTerm) : Prop :=
  t.coeff ≠ 0 ∧ ((t.p = 2 ∧ t.m = 1) ∨ (IsPrime t.p ∧ t.p % 2 = 1 ∧ 1 ≤ t.m))

def MixedFrobTerm.deg (t : MixedFrobTerm) : Nat :=
  if t.p = 2 then 2 else t.p ^ t.m - 1

def MixedFrobTerm.evalUnit (t : MixedFrobTerm) (a b : Nat) : Int :=
  if t.p = 2 then ((a : Int) ^ 2 - (b : Int) ^ 2) / 2 else iteratedFrobWronskian t.p t.m a b

def mixedComboWronskian : List MixedFrobTerm → Nat → Nat → Int
  | [], _, _ => 0
  | t :: rest, a, b => t.coeff * t.evalUnit a b + mixedComboWronskian rest a b

def maxDegList : List MixedFrobTerm → Nat
  | [] => 0
  | t :: rest => max t.deg (maxDegList rest)

/-- Product of all denominators `t.p` in a term list. -/
def denomProd (terms : List MixedFrobTerm) : Nat :=
  listProd (terms.map MixedFrobTerm.p)

/-- Cleared-denominator integer coefficient at degree `d` relative to a common multiple `Q`:
      `leadCoeffNum Q terms d = ∑_{t ∈ terms, t.deg = d} t.coeff * (Q / t.p)`. -/
def leadCoeffNum (Q : Nat) : List MixedFrobTerm → Nat → Int
  | [], _ => 0
  | t :: rest, d =>
    (if t.deg = d then t.coeff * ((Q / t.p : Nat) : Int) else 0) + leadCoeffNum Q rest d

/-- Cleared-denominator lower-tail absolute coefficient sum relative to `Q`:
      `tailCoeffAbsSum Q terms d = ∑_{t ∈ terms, t.deg < d} |t.coeff| * (Q / t.p)`. -/
def tailCoeffAbsSum (Q : Nat) : List MixedFrobTerm → Nat → Nat
  | [], _ => 0
  | t :: rest, d =>
    (if t.deg < d then t.coeff.natAbs * (Q / t.p) else 0) + tailCoeffAbsSum Q rest d

/-- Cleared-denominator total absolute coefficient sum relative to `Q`:
      `totalCoeffAbsSum Q terms = ∑_{t ∈ terms} |t.coeff| * (Q / t.p)`. -/
def totalCoeffAbsSum (Q : Nat) : List MixedFrobTerm → Nat
  | [] => 0
  | t :: rest => t.coeff.natAbs * (Q / t.p) + totalCoeffAbsSum Q rest

/-- Every valid `MixedFrobTerm` has prime `t.p ≥ 2` and even degree `t.deg ≥ 2`. -/
theorem MixedFrobTerm.valid_props {t : MixedFrobTerm} (hv : t.valid) :
    IsPrime t.p ∧ 2 ≤ t.p ∧ 2 ≤ t.deg ∧ t.deg % 2 = 0 := by
  rcases hv.2 with ⟨hp2, _⟩ | ⟨hp, hodd, hm⟩
  · have hpr2 : IsPrime 2 := by
      refine ⟨by omega, fun d hd => ?_⟩
      have hle := Nat.le_of_dvd (by omega) hd
      have hpos : 0 < d := by
        by_cases h0 : d = 0
        · rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk
        · omega
      omega
    unfold MixedFrobTerm.deg
    rw [hp2]; simp [hpr2]
  · have hne2 : t.p ≠ 2 := by omega
    have ⟨hpm_odd, hpm_ge3⟩ := odd_prime_pow_odd_ge_three hp hodd hm
    unfold MixedFrobTerm.deg
    simp only [hne2, ↓reduceIte]
    exact ⟨hp, hp.1, by omega, by omega⟩

theorem maxDegList_ge_mem : ∀ (terms : List MixedFrobTerm) (t : MixedFrobTerm),
    t ∈ terms → t.deg ≤ maxDegList terms := by
  intro terms t ht
  induction terms with
  | nil => cases ht
  | cons hd tl ih =>
    simp only [maxDegList]
    cases ht with
    | head => exact Nat.le_max_left _ _
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

theorem maxDegList_even_ge_two {terms : List MixedFrobTerm}
    (hne : terms ≠ []) (hval : ∀ t ∈ terms, t.valid) :
    2 ≤ maxDegList terms ∧ maxDegList terms % 2 = 0 := by
  induction terms with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    have ⟨_, _, hdeg2, hdege⟩ := MixedFrobTerm.valid_props (hval hd (List.mem_cons_self ..))
    cases tl with
    | nil =>
      simp only [maxDegList]
      have hmax : max hd.deg 0 = hd.deg := by omega
      rw [hmax]; exact ⟨hdeg2, hdege⟩
    | cons hd2 tl2 =>
      have ⟨h2, he⟩ := ih (by intro h; cases h) (fun t ht => hval t (List.mem_cons_of_mem hd ht))
      change 2 ≤ max hd.deg (maxDegList (hd2 :: tl2)) ∧ max hd.deg (maxDegList (hd2 :: tl2)) % 2 = 0
      by_cases hle : hd.deg ≤ maxDegList (hd2 :: tl2)
      · have hmax : max hd.deg (maxDegList (hd2 :: tl2)) = maxDegList (hd2 :: tl2) := by omega
        rw [hmax]; exact ⟨h2, he⟩
      · have hmax : max hd.deg (maxDegList (hd2 :: tl2)) = hd.deg := by omega
        rw [hmax]; exact ⟨hdeg2, hdege⟩

theorem denomProd_pos {terms : List MixedFrobTerm} (hval : ∀ t ∈ terms, t.valid) :
    0 < denomProd terms :=
  listProd_pos (fun p hp => by
    rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
    exact (MixedFrobTerm.valid_props (hval t ht)).1.pos)

theorem mem_p_dvd_denomProd {terms : List MixedFrobTerm} {t : MixedFrobTerm} (ht : t ∈ terms) :
    t.p ∣ denomProd terms :=
  mem_dvd_listProd (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- Exact integrality and numerator identity for a single valid `MixedFrobTerm` on `(a, b)`
    when `a = 1` and `t.p ∣ (b - 1)` (i.e., `b % t.p = 1`). -/
theorem MixedFrobTerm.exact_on_one_mod_p {t : MixedFrobTerm} (hv : t.valid) {b : Nat}
    (hb_mod : b % t.p = 1) :
    (t.p : Int) ∣ ((1 : Int) ^ t.deg - (b : Int) ^ t.deg) ∧
    (t.p : Int) * t.evalUnit 1 b = (1 : Int) ^ t.deg - (b : Int) ^ t.deg := by
  rcases hv.2 with ⟨hp2, _⟩ | ⟨hp, hodd, hm⟩
  · unfold MixedFrobTerm.deg MixedFrobTerm.evalUnit
    rw [hp2]; simp only [↓reduceIte]
    have hb_odd : b % 2 = 1 := by rw [← hp2]; exact hb_mod
    have h2dvd : (2 : Int) ∣ ((1 : Int) ^ 2 - (b : Int) ^ 2) := by
      have hfac : (1 : Int) ^ 2 - (b : Int) ^ 2 = (1 - (b : Int)) * (1 + (b : Int)) := by
        rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_add, Int.mul_add]
        omega
      rw [hfac]
      have hd : (2 : Int) ∣ (1 - (b : Int)) := by
        refine ⟨-(((b / 2 : Nat) : Int)), ?_⟩
        have := Nat.div_add_mod b 2
        omega
      exact Int.dvd_mul_of_dvd_left hd
    exact ⟨h2dvd, Int.mul_ediv_cancel' h2dvd⟩
  · have hne2 : t.p ≠ 2 := by omega
    unfold MixedFrobTerm.deg MixedFrobTerm.evalUnit
    simp only [hne2, ↓reduceIte]
    have hp2 := hp.1
    have hna : ¬ (t.p ∣ 1) := by
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hnb : ¬ (t.p ∣ b) := by
      intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
    exact iterated_frob_wronskian_exact hp hm hna hnb

/-- Cleared-denominator polynomial expansion of `Q * mixedComboWronskian terms 1 b`
    into exact leading degree `d` + lower-degree tail for even `d` and `1 ≤ b`! -/
theorem cleared_mixedCombo_bounds {Q d : Nat} (hd_even : d % 2 = 0) {b : Nat} (hb1 : 1 ≤ b) :
    ∀ (terms : List MixedFrobTerm),
      (∀ t ∈ terms, t.valid ∧ t.p ∣ Q ∧ t.deg ≤ d ∧ b % t.p = 1) →
      ∃ tail : Int,
        (Q : Int) * mixedComboWronskian terms 1 b
          = leadCoeffNum Q terms d * ((1 : Int) - (b : Int) ^ d) + tail ∧
        tail.natAbs ≤ tailCoeffAbsSum Q terms d * b ^ (d - 2) ∧
        ((Q : Int) * mixedComboWronskian terms 1 b).natAbs
          ≤ totalCoeffAbsSum Q terms * b ^ d := by
  intro terms
  induction terms with
  | nil =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [mixedComboWronskian, leadCoeffNum]
    · simp [tailCoeffAbsSum]
    · simp [mixedComboWronskian, totalCoeffAbsSum]
  | cons t rest ih =>
    intro hall
    have ⟨ht_val, ht_dvdQ, ht_deg_le, hb_mod⟩ := hall t (List.mem_cons_self ..)
    have ⟨_, _, ht_deg2, ht_dege⟩ := MixedFrobTerm.valid_props ht_val
    have ⟨_, ht_exact⟩ := MixedFrobTerm.exact_on_one_mod_p ht_val hb_mod
    rcases ih (fun u hu => hall u (List.mem_cons_of_mem t hu)) with ⟨tailR, hEqR, hTailR, hTotR⟩
    have hQeq : t.p * (Q / t.p) = Q := by
      have := Nat.div_add_mod Q t.p
      have hmod := Nat.mod_eq_zero_of_dvd ht_dvdQ
      omega
    have hterm_cleared :
        (Q : Int) * (t.coeff * t.evalUnit 1 b)
        = t.coeff * ((Q / t.p : Nat) : Int) * ((1 : Int) - (b : Int) ^ t.deg) := by
      have h1 : (Q : Int) = ((Q / t.p : Nat) : Int) * (t.p : Int) := by
        rw [← Int.natCast_mul, Nat.mul_comm, hQeq]
      calc
        (Q : Int) * (t.coeff * t.evalUnit 1 b)
            = t.coeff * ((Q / t.p : Nat) : Int) * ((t.p : Int) * t.evalUnit 1 b) := by
              rw [h1]
              calc
                (((Q / t.p : Nat) : Int) * (t.p : Int)) * (t.coeff * t.evalUnit 1 b)
                    = ((Q / t.p : Nat) : Int) * ((t.p : Int) * (t.coeff * t.evalUnit 1 b)) := Int.mul_assoc _ _ _
                _ = ((Q / t.p : Nat) : Int) * (t.coeff * ((t.p : Int) * t.evalUnit 1 b)) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm (t.p : Int) t.coeff, Int.mul_assoc]
                _ = (((Q / t.p : Nat) : Int) * t.coeff) * ((t.p : Int) * t.evalUnit 1 b) := (Int.mul_assoc _ _ _).symm
                _ = t.coeff * ((Q / t.p : Nat) : Int) * ((t.p : Int) * t.evalUnit 1 b) := by
                      rw [Int.mul_comm ((Q / t.p : Nat) : Int) t.coeff]
        _ = t.coeff * ((Q / t.p : Nat) : Int) * ((1 : Int) ^ t.deg - (b : Int) ^ t.deg) := by rw [ht_exact]
        _ = t.coeff * ((Q / t.p : Nat) : Int) * ((1 : Int) - (b : Int) ^ t.deg) := by simp [Int.one_pow]
    have hdiff_le : ∀ e : Nat, ((1 : Int) - (b : Int) ^ e).natAbs ≤ b ^ e := by
      intro e
      have h1 : ((1 : Int) - (b : Int) ^ e).natAbs = ((b : Int) ^ e - (1 : Int) ^ e).natAbs := by
        have hneg : (1 : Int) - (b : Int) ^ e = -((b : Int) ^ e - (1 : Int) ^ e) := by rw [Int.one_pow]; omega
        rw [hneg, Int.natAbs_neg]
      rw [h1, show (1 : Int) = ((1 : Nat) : Int) from rfl, int_pow_sub_natAbs_of_ge hb1, Nat.one_pow]
      omega
    have htot_step : ((Q : Int) * mixedComboWronskian (t :: rest) 1 b).natAbs
        ≤ totalCoeffAbsSum Q (t :: rest) * b ^ d := by
      simp only [mixedComboWronskian, totalCoeffAbsSum]
      rw [Int.mul_add, hterm_cleared]
      have htri := Int.natAbs_add_le
        (t.coeff * ((Q / t.p : Nat) : Int) * ((1 : Int) - (b : Int) ^ t.deg))
        ((Q : Int) * mixedComboWronskian rest 1 b)
      have hcur : (t.coeff * ((Q / t.p : Nat) : Int) * ((1 : Int) - (b : Int) ^ t.deg)).natAbs
          ≤ t.coeff.natAbs * (Q / t.p) * b ^ d := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ (Nat.le_trans (hdiff_le t.deg) (Nat.pow_le_pow_right hb1 ht_deg_le))
      rw [Nat.add_mul]; omega
    by_cases hdeq : t.deg = d
    · refine ⟨tailR, ?_, ?_, htot_step⟩
      · simp only [mixedComboWronskian, leadCoeffNum, hdeq, ↓reduceIte]
        rw [Int.mul_add, hterm_cleared, hdeq, hEqR, Int.add_mul]; omega
      · simp only [tailCoeffAbsSum]
        have hnotlt : ¬ (t.deg < d) := by omega
        simp only [hnotlt, ↓reduceIte, Nat.zero_add]
        exact hTailR
    · have hlt : t.deg < d := by omega
      have hle_d2 : t.deg ≤ d - 2 := by omega
      let curTerm := t.coeff * ((Q / t.p : Nat) : Int) * ((1 : Int) - (b : Int) ^ t.deg)
      refine ⟨curTerm + tailR, ?_, ?_, htot_step⟩
      · simp only [mixedComboWronskian, leadCoeffNum, hdeq, ↓reduceIte, Int.zero_add]
        rw [Int.mul_add, hterm_cleared, hEqR]; omega
      · simp only [tailCoeffAbsSum, hlt, ↓reduceIte]
        have htri := Int.natAbs_add_le curTerm tailR
        have hcur : curTerm.natAbs ≤ t.coeff.natAbs * (Q / t.p) * b ^ (d - 2) := by
          dsimp only [curTerm]
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ (Nat.le_trans (hdiff_le t.deg) (Nat.pow_le_pow_right hb1 hle_d2))
        rw [Nat.add_mul]; omega

/-- Core asymptotic sandwich for ANY non-degenerate mixed-iterate linear combination `terms`
    with `leadCoeffNum (denomProd terms) terms d ≠ 0` (`d = maxDegList terms`):
    for EVERY `b ≥ 2 * tailCoeffAbsSum + 4` with `∀ t ∈ terms, b % t.p = 1`:
      `b^d ≤ 2 * Q * |mixedComboWronskian terms 1 b|`  AND
      `Q * |mixedComboWronskian terms 1 b| ≤ totalCoeffAbsSum Q terms * b^d`! -/
theorem mixedCombo_asymptotic_sandwich {terms : List MixedFrobTerm}
    (hne : terms ≠ [])
    (hval : ∀ t ∈ terms, t.valid)
    (hlead : leadCoeffNum (denomProd terms) terms (maxDegList terms) ≠ 0)
    {b : Nat}
    (hb_ge : 2 * tailCoeffAbsSum (denomProd terms) terms (maxDegList terms) + 4 ≤ b)
    (hb_mod : ∀ t ∈ terms, b % t.p = 1) :
    let Q := denomProd terms
    let d := maxDegList terms
    b ^ d ≤ 2 * Q * (mixedComboWronskian terms 1 b).natAbs ∧
    Q * (mixedComboWronskian terms 1 b).natAbs ≤ totalCoeffAbsSum Q terms * b ^ d := by
  let Q := denomProd terms
  let d := maxDegList terms
  have ⟨hd2, hd_even⟩ := maxDegList_even_ge_two hne hval
  have hb1 : 1 ≤ b := by omega
  rcases cleared_mixedCombo_bounds (Q := Q) (d := d) hd_even hb1 terms
      (fun t ht => ⟨hval t ht, mem_p_dvd_denomProd ht, maxDegList_ge_mem terms t ht, hb_mod t ht⟩)
    with ⟨tail, hdecomp, htail_le, htot_le⟩
  have hQ_abs : ((Q : Int) * mixedComboWronskian terms 1 b).natAbs = Q * (mixedComboWronskian terms 1 b).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [hQ_abs] at htot_le
  refine ⟨?_, htot_le⟩
  have hlead_ge1 : 1 ≤ (leadCoeffNum Q terms d).natAbs := by
    by_cases h0 : (leadCoeffNum Q terms d).natAbs = 0
    · exfalso; exact hlead (Int.natAbs_eq_zero.mp h0)
    · omega
  have hrev : (leadCoeffNum Q terms d * ((1 : Int) - (b : Int) ^ d)).natAbs
      ≤ Q * (mixedComboWronskian terms 1 b).natAbs + tail.natAbs := by
    have h1 : leadCoeffNum Q terms d * ((1 : Int) - (b : Int) ^ d)
        = (Q : Int) * mixedComboWronskian terms 1 b + (-tail) := by omega
    have h2 := Int.natAbs_add_le ((Q : Int) * mixedComboWronskian terms 1 b) (-tail)
    rw [← h1, hQ_abs, Int.natAbs_neg] at h2
    exact h2
  have hlead_abs : (leadCoeffNum Q terms d * ((1 : Int) - (b : Int) ^ d)).natAbs ≥ b ^ d - 1 := by
    rw [Int.natAbs_mul]
    have hdiff : ((1 : Int) - (b : Int) ^ d).natAbs = b ^ d - 1 := by
      have h1 : ((1 : Int) - (b : Int) ^ d).natAbs = ((b : Int) ^ d - (1 : Int) ^ d).natAbs := by
        have hneg : (1 : Int) - (b : Int) ^ d = -((b : Int) ^ d - (1 : Int) ^ d) := by rw [Int.one_pow]; omega
        rw [hneg, Int.natAbs_neg]
      rw [h1, show (1 : Int) = ((1 : Nat) : Int) from rfl, int_pow_sub_natAbs_of_ge hb1, Nat.one_pow]
    rw [hdiff]
    have := Nat.mul_le_mul_right (b ^ d - 1) hlead_ge1
    omega
  -- Show `2 * tail.natAbs + 2 ≤ b^d`!
  -- Since `d = (d - 2) + 2`, `b^d = b^(d-2) * b^2`, and `b ≥ 2 * S + 4` gives `2 * S + 2 ≤ b^2`!
  let S := tailCoeffAbsSum Q terms d
  have hb_ge' : 2 * S + 4 ≤ b := hb_ge
  have htail_le' : tail.natAbs ≤ S * b ^ (d - 2) := htail_le
  have hb2_ge : 2 * S + 2 ≤ b ^ 2 := by
    have h1 : (2 * S + 4) * 1 ≤ b * b := Nat.mul_le_mul hb_ge' hb1
    have hb2 : b ^ 2 = b * b := by rw [Nat.pow_succ, Nat.pow_one]
    omega
  have htail2_le : 2 * S * b ^ (d - 2) + 2 ≤ b ^ d := by
    have hmul : (2 * S + 2) * b ^ (d - 2) ≤ b ^ 2 * b ^ (d - 2) := Nat.mul_le_mul_right _ hb2_ge
    have hexp : 2 + (d - 2) = d := by dsimp only [d]; omega
    rw [Nat.add_mul, ← Nat.pow_add, hexp] at hmul
    have hge1 : 1 ≤ b ^ (d - 2) := Nat.one_le_pow _ b hb1
    omega
  have h2tail : 2 * tail.natAbs ≤ 2 * S * b ^ (d - 2) := by
    have := Nat.mul_le_mul_left 2 htail_le'
    rw [← Nat.mul_assoc] at this
    exact this
  have h2rev : 2 * (b ^ d - 1) ≤ 2 * (Q * (mixedComboWronskian terms 1 b).natAbs) + 2 * tail.natAbs := by
    omega
  have hbd_ge1 : 1 ≤ b ^ d := Nat.one_le_pow d b hb1
  have hassoc : 2 * (Q * (mixedComboWronskian terms 1 b).natAbs) = 2 * Q * (mixedComboWronskian terms 1 b).natAbs :=
    (Nat.mul_assoc 2 Q _).symm
  change b ^ d ≤ 2 * Q * (mixedComboWronskian terms 1 b).natAbs
  omega

/-- Theorem 13A.1 (Unconditional Mixed-Iterate Frobenius Linear-Combination Gate (O5) No-Go):
    For ANY non-empty finite list `terms` mixing `Frob_2`-pullback `η_2^{(2)}` and arbitrary
    odd-prime iterated Frobenius log-Wronskians `η_{p,m}` (`m ≥ 1`) whose cleared-denominator
    top-degree rational coefficient `leadCoeffNum (denomProd terms) terms (maxDegList terms)`
    is nonzero, EVERY `K ∈ Nat`, and EVERY sub-linear exponent `r / q < 1` (`1 ≤ q, r < q`),
    there exists a coprime positive triple `a + b = c` (`a ≠ b`) on which EVERY constituent
    Wronskian is an exact integer, yet `L(a, b) = mixedComboWronskian terms a b` STRICTLY
    VIOLATES Gate (O5): `¬ (|L(a, b)|^q ≤ K^q * c^r)`. -/
theorem mixed_iterate_linear_combo_violates_gate_O5 {terms : List MixedFrobTerm}
    (hne : terms ≠ [])
    (hval : ∀ t ∈ terms, t.valid)
    (hlead : leadCoeffNum (denomProd terms) terms (maxDegList terms) ≠ 0)
    {K q r : Nat} (hq : 1 ≤ q) (hrq : r < q) :
    ∃ a b c : Nat,
      0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = c ∧
      Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 ∧
      (∀ t ∈ terms, (t.p : Int) ∣ ((a : Int) ^ t.deg - (b : Int) ^ t.deg)) ∧
      ¬ ((mixedComboWronskian terms a b).natAbs ^ q ≤ K ^ q * c ^ r) := by
  let Q := denomProd terms
  let d := maxDegList terms
  have hQ_pos : 0 < Q := denomProd_pos hval
  have ⟨hd2, _⟩ := maxDegList_even_ge_two hne hval
  have hQ_ge2 : 2 ≤ Q := by
    cases terms with
    | nil => exact absurd rfl hne
    | cons t0 _ =>
      have hdvd : t0.p ∣ Q := mem_p_dvd_denomProd (List.mem_cons_self ..)
      have hle := Nat.le_of_dvd hQ_pos hdvd
      have := (MixedFrobTerm.valid_props (hval t0 (List.mem_cons_self ..))).2.1
      omega
  let B := 4 * Q * K
  let S := tailCoeffAbsSum Q terms d
  let M := B ^ q + 2 * S + 4
  let a := 1
  let b := Q * M + 1
  let c := b + 1
  have hb_ge_M : M ≤ b := by
    have : 2 * M ≤ Q * M := Nat.mul_le_mul_right M hQ_ge2
    omega
  have hb_mod : ∀ t ∈ terms, b % t.p = 1 := by
    intro t ht
    rcases mem_p_dvd_denomProd ht with ⟨u, hu⟩
    have hp2 := (MixedFrobTerm.valid_props (hval t ht)).2.1
    change (denomProd terms * M + 1) % t.p = 1
    rw [hu, Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]
  have hall_dvd : ∀ t ∈ terms, (t.p : Int) ∣ ((a : Int) ^ t.deg - (b : Int) ^ t.deg) :=
    fun t ht => (MixedFrobTerm.exact_on_one_mod_p (hval t ht) (hb_mod t ht)).1
  have hgcd_bc : Nat.gcd b c = 1 := by
    have : Nat.gcd b (b + 1) = Nat.gcd b 1 := by simp [Nat.add_comm]
    rw [this, Nat.gcd_one_right]
  refine ⟨a, b, c, by omega, by omega, by omega, by omega,
          Nat.gcd_one_left b, Nat.gcd_one_left c, hgcd_bc, hall_dvd, ?_⟩
  intro hle
  have hb_ge_S : 2 * tailCoeffAbsSum (denomProd terms) terms (maxDegList terms) + 4 ≤ b := by
    change 2 * S + 4 ≤ b; omega
  have ⟨hlow, _⟩ := mixedCombo_asymptotic_sandwich hne hval hlead (b := b) hb_ge_S hb_mod
  have hlow' : b ^ d ≤ 2 * Q * (mixedComboWronskian terms 1 b).natAbs := hlow
  -- Since `d ≥ 2`, `c = b + 1 ≤ 2 * b ≤ 2 * b^d ≤ 4 * Q * |L|`!
  have hb_le_bd : b ≤ b ^ d := by
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by dsimp only [d]; omega⟩
    rw [hd', Nat.pow_succ]
    have h1 : 1 ≤ b ^ d' := Nat.one_le_pow d' b (by omega)
    have h2 : 1 * b ≤ b ^ d' * b := Nat.mul_le_mul_right b h1
    omega
  have hc_le_4QL : c ≤ 4 * Q * (mixedComboWronskian terms 1 b).natAbs := by
    have h2bd : 2 * b ^ d ≤ 2 * (2 * Q * (mixedComboWronskian terms 1 b).natAbs) :=
      Nat.mul_le_mul_left 2 hlow'
    have h4 : 2 * (2 * Q * (mixedComboWronskian terms 1 b).natAbs) = 4 * Q * (mixedComboWronskian terms 1 b).natAbs := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  have hcq_le : c ^ q ≤ B ^ q * c ^ r := by
    calc
      c ^ q ≤ (4 * Q * (mixedComboWronskian terms 1 b).natAbs) ^ q := Nat.pow_le_pow_left hc_le_4QL q
      _ = (4 * Q) ^ q * (mixedComboWronskian terms 1 b).natAbs ^ q := Nat.mul_pow _ _ _
      _ ≤ (4 * Q) ^ q * (K ^ q * c ^ r) := Nat.mul_le_mul_left _ hle
      _ = ((4 * Q) ^ q * K ^ q) * c ^ r := (Nat.mul_assoc _ _ _).symm
      _ = B ^ q * c ^ r := by rw [← Nat.mul_pow]
  have hc_le_Bq : c ≤ B ^ q := nat_le_of_pow_le_mul_pow (by omega) hq hrq hcq_le
  omega

/-- Theorem 13A.2 (Unconditional Rational-Ratio Gate (O5) No-Go):
    For ANY two non-empty finite mixed-iterate Frobenius Wronskian linear combinations
    `num` and `den` whose cleared-denominator top-degree rational coefficients are nonzero
    and whose top degrees satisfy `maxDegList num ≥ maxDegList den + 1`, EVERY `K ∈ Nat`,
    and EVERY sub-linear exponent `r / q < 1` (`1 ≤ q, r < q`), there exists a coprime positive
    triple `a + b = c` (`a ≠ b`) on which EVERY constituent Wronskian in both `num` and `den`
    is an exact integer, the denominator is strictly nonzero (`mixedComboWronskian den a b ≠ 0`),
    AND the rational ratio `L_num(a, b) / L_den(a, b)` STRICTLY VIOLATES rational Gate (O5):
      `¬ (|L_num(a, b)|^q ≤ K^q * c^r * |L_den(a, b)|^q)`! -/
theorem rational_ratio_wronskian_violates_gate_O5 {num den : List MixedFrobTerm}
    (hne_num : num ≠ []) (hne_den : den ≠ [])
    (hval_num : ∀ t ∈ num, t.valid) (hval_den : ∀ t ∈ den, t.valid)
    (hlead_num : leadCoeffNum (denomProd num) num (maxDegList num) ≠ 0)
    (hlead_den : leadCoeffNum (denomProd den) den (maxDegList den) ≠ 0)
    (hdeg_gt : maxDegList den + 1 ≤ maxDegList num)
    {K q r : Nat} (hq : 1 ≤ q) (hrq : r < q) :
    ∃ a b c : Nat,
      0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = c ∧
      Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 ∧
      (∀ t ∈ num, (t.p : Int) ∣ ((a : Int) ^ t.deg - (b : Int) ^ t.deg)) ∧
      (∀ t ∈ den, (t.p : Int) ∣ ((a : Int) ^ t.deg - (b : Int) ^ t.deg)) ∧
      mixedComboWronskian den a b ≠ 0 ∧
      ¬ ((mixedComboWronskian num a b).natAbs ^ q
          ≤ K ^ q * c ^ r * (mixedComboWronskian den a b).natAbs ^ q) := by
  let Qn := denomProd num
  let Qd := denomProd den
  let dn := maxDegList num
  let dd := maxDegList den
  have hQn_pos : 0 < Qn := denomProd_pos hval_num
  have hQd_pos : 0 < Qd := denomProd_pos hval_den
  have hQn_ge2 : 2 ≤ Qn := by
    cases num with
    | nil => exact absurd rfl hne_num
    | cons t0 _ =>
      have := Nat.le_of_dvd hQn_pos (mem_p_dvd_denomProd (List.mem_cons_self ..))
      have := (MixedFrobTerm.valid_props (hval_num t0 (List.mem_cons_self ..))).2.1
      omega
  have hP_pos : 0 < Qn * Qd := Nat.mul_pos hQn_pos hQd_pos
  have hP_ge2 : 2 ≤ Qn * Qd := by
    have := Nat.mul_le_mul hQn_ge2 (show 1 ≤ Qd by omega)
    omega
  let Cd := totalCoeffAbsSum Qd den
  let A := 4 * Qn * Cd
  let B := A * K
  let Sn := tailCoeffAbsSum Qn num dn
  let Sd := tailCoeffAbsSum Qd den dd
  let M := B ^ q + 2 * Sn + 2 * Sd + 4
  let a := 1
  let b := Qn * Qd * M + 1
  let c := b + 1
  have hb_ge_M : M ≤ b := by
    have : 2 * M ≤ Qn * Qd * M := Nat.mul_le_mul_right M hP_ge2
    omega
  have hb_mod_num : ∀ t ∈ num, b % t.p = 1 := by
    intro t ht
    rcases mem_p_dvd_denomProd ht with ⟨u, hu⟩
    have hp2 := (MixedFrobTerm.valid_props (hval_num t ht)).2.1
    change (denomProd num * Qd * M + 1) % t.p = 1
    rw [hu, Nat.mul_assoc, Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]
  have hb_mod_den : ∀ t ∈ den, b % t.p = 1 := by
    intro t ht
    rcases mem_p_dvd_denomProd ht with ⟨u, hu⟩
    have hp2 := (MixedFrobTerm.valid_props (hval_den t ht)).2.1
    change (Qn * denomProd den * M + 1) % t.p = 1
    have hrearr : Qn * denomProd den * M = t.p * (Qn * u * M) := by
      rw [hu]; rw [Nat.mul_comm t.p u, ← Nat.mul_assoc Qn u t.p, Nat.mul_comm (Qn * u) t.p, Nat.mul_assoc]
    rw [hrearr, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]
  have hdvd_num : ∀ t ∈ num, (t.p : Int) ∣ ((a : Int) ^ t.deg - (b : Int) ^ t.deg) :=
    fun t ht => (MixedFrobTerm.exact_on_one_mod_p (hval_num t ht) (hb_mod_num t ht)).1
  have hdvd_den : ∀ t ∈ den, (t.p : Int) ∣ ((a : Int) ^ t.deg - (b : Int) ^ t.deg) :=
    fun t ht => (MixedFrobTerm.exact_on_one_mod_p (hval_den t ht) (hb_mod_den t ht)).1
  have hb_ge_Sn : 2 * tailCoeffAbsSum (denomProd num) num (maxDegList num) + 4 ≤ b := by
    change 2 * Sn + 4 ≤ b; omega
  have hb_ge_Sd : 2 * tailCoeffAbsSum (denomProd den) den (maxDegList den) + 4 ≤ b := by
    change 2 * Sd + 4 ≤ b; omega
  have ⟨hnum_low_raw, _⟩ := mixedCombo_asymptotic_sandwich hne_num hval_num hlead_num (b := b) hb_ge_Sn hb_mod_num
  have ⟨hden_low_raw, hden_up_raw⟩ := mixedCombo_asymptotic_sandwich hne_den hval_den hlead_den (b := b) hb_ge_Sd hb_mod_den
  have hnum_low : b ^ dn ≤ 2 * Qn * (mixedComboWronskian num 1 b).natAbs := hnum_low_raw
  have hden_low : b ^ dd ≤ 2 * Qd * (mixedComboWronskian den 1 b).natAbs := hden_low_raw
  have hden_up : Qd * (mixedComboWronskian den 1 b).natAbs ≤ Cd * b ^ dd := hden_up_raw
  have hden_abs_pos : 0 < (mixedComboWronskian den 1 b).natAbs := by
    by_cases h0 : (mixedComboWronskian den 1 b).natAbs = 0
    · rw [h0, Nat.mul_zero] at hden_low
      have : 1 ≤ b ^ dd := Nat.one_le_pow dd b (by omega)
      omega
    · omega
  have hden_nz : mixedComboWronskian den 1 b ≠ 0 := by
    intro h0; rw [h0] at hden_abs_pos; simp at hden_abs_pos
  have hgcd_bc : Nat.gcd b c = 1 := by
    have : Nat.gcd b (b + 1) = Nat.gcd b 1 := by simp [Nat.add_comm]
    rw [this, Nat.gcd_one_right]
  refine ⟨a, b, c, by omega, by omega, by omega, by omega,
          Nat.gcd_one_left b, Nat.gcd_one_left c, hgcd_bc, hdvd_num, hdvd_den, hden_nz, ?_⟩
  intro hle
  -- Prove `c * |L_den| ≤ A * |L_num|` where `A = 4 * Qn * Cd`!
  have hden_le_Cd : (mixedComboWronskian den 1 b).natAbs ≤ Cd * b ^ dd := by
    have h1 : 1 * (mixedComboWronskian den 1 b).natAbs ≤ Qd * (mixedComboWronskian den 1 b).natAbs :=
      Nat.mul_le_mul_right _ hQd_pos
    omega
  have hdeg_gt' : dd + 1 ≤ dn := hdeg_gt
  have hb_le_diff : b ≤ b ^ (dn - dd) := by
    obtain ⟨k, hk⟩ : ∃ k, dn - dd = k + 1 := ⟨dn - dd - 1, by omega⟩
    rw [hk, Nat.pow_succ]
    have h1 : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
    have h2 : 1 * b ≤ b ^ k * b := Nat.mul_le_mul_right b h1
    omega
  have hc_den_le : c * (mixedComboWronskian den 1 b).natAbs ≤ A * (mixedComboWronskian num 1 b).natAbs := by
    calc
      c * (mixedComboWronskian den 1 b).natAbs
          ≤ (2 * b) * (mixedComboWronskian den 1 b).natAbs := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * b ^ (dn - dd)) * (Cd * b ^ dd) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb_le_diff) hden_le_Cd
      _ = (2 * Cd) * (b ^ (dn - dd) * b ^ dd) := by
            calc
              2 * b ^ (dn - dd) * (Cd * b ^ dd)
                  = 2 * (b ^ (dn - dd) * (Cd * b ^ dd)) := Nat.mul_assoc _ _ _
              _ = 2 * (Cd * (b ^ (dn - dd) * b ^ dd)) := by
                    congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (b ^ (dn - dd)) Cd, Nat.mul_assoc]
              _ = (2 * Cd) * (b ^ (dn - dd) * b ^ dd) := (Nat.mul_assoc _ _ _).symm
      _ = (2 * Cd) * b ^ dn := by rw [← Nat.pow_add, show dn - dd + dd = dn by omega]
      _ ≤ (2 * Cd) * (2 * Qn * (mixedComboWronskian num 1 b).natAbs) := Nat.mul_le_mul_left _ hnum_low
      _ = A * (mixedComboWronskian num 1 b).natAbs := by
            dsimp only [A]
            calc
              2 * Cd * (2 * Qn * (mixedComboWronskian num 1 b).natAbs)
                  = (2 * Cd * (2 * Qn)) * (mixedComboWronskian num 1 b).natAbs := (Nat.mul_assoc _ _ _).symm
              _ = (4 * Qn * Cd) * (mixedComboWronskian num 1 b).natAbs := by
                    congr 1
                    calc
                      2 * Cd * (2 * Qn) = 2 * (Cd * (2 * Qn)) := Nat.mul_assoc _ _ _
                      _ = 2 * (2 * Qn * Cd) := by rw [Nat.mul_comm Cd (2 * Qn)]
                      _ = 2 * (2 * (Qn * Cd)) := by rw [Nat.mul_assoc 2 Qn Cd]
                      _ = (2 * 2) * (Qn * Cd) := (Nat.mul_assoc 2 2 _).symm
                      _ = 4 * Qn * Cd := by rw [show 2 * 2 = 4 from rfl, ← Nat.mul_assoc]
  -- Raise to `q`-th power and cancel `|L_den|^q > 0`!
  have hpow_den : c ^ q * (mixedComboWronskian den 1 b).natAbs ^ q
      ≤ (B ^ q * c ^ r) * (mixedComboWronskian den 1 b).natAbs ^ q := by
    calc
      c ^ q * (mixedComboWronskian den 1 b).natAbs ^ q
          = (c * (mixedComboWronskian den 1 b).natAbs) ^ q := (Nat.mul_pow _ _ _).symm
      _ ≤ (A * (mixedComboWronskian num 1 b).natAbs) ^ q := Nat.pow_le_pow_left hc_den_le q
      _ = A ^ q * (mixedComboWronskian num 1 b).natAbs ^ q := Nat.mul_pow _ _ _
      _ ≤ A ^ q * (K ^ q * c ^ r * (mixedComboWronskian den 1 b).natAbs ^ q) := Nat.mul_le_mul_left _ hle
      _ = (A ^ q * K ^ q * c ^ r) * (mixedComboWronskian den 1 b).natAbs ^ q := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ = (B ^ q * c ^ r) * (mixedComboWronskian den 1 b).natAbs ^ q := by
            rw [← Nat.mul_pow]
  have hdenq_pos : 0 < (mixedComboWronskian den 1 b).natAbs ^ q := Nat.pow_pos hden_abs_pos
  have hcq_le : c ^ q ≤ B ^ q * c ^ r := Nat.le_of_mul_le_mul_right hpow_den hdenq_pos
  have hc_le_Bq : c ≤ B ^ q := nat_le_of_pow_le_mul_pow (by omega) hq hrq hcq_le
  omega

/-! ### Part B: Exact Silverman Minimal Weierstrass Model & p = 2 Conductor Bridge -/

/-- An integral Weierstrass model `Y^2 + a1 X Y + a3 Y = X^3 + a2 X^2 + a4 X + a6` over `Z`. -/
structure IntWeierstrassModel where
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a6 : Int

/-- Silverman's standard Weierstrass invariants `b2, b4, b6, b8, c4, c6, Δ` (AEC III.1). -/
def IntWeierstrassModel.b2 (E : IntWeierstrassModel) : Int := E.a1 ^ 2 + 4 * E.a2
def IntWeierstrassModel.b4 (E : IntWeierstrassModel) : Int := 2 * E.a4 + E.a1 * E.a3
def IntWeierstrassModel.b6 (E : IntWeierstrassModel) : Int := E.a3 ^ 2 + 4 * E.a6
def IntWeierstrassModel.b8 (E : IntWeierstrassModel) : Int :=
  E.a1 ^ 2 * E.a6 + 4 * E.a2 * E.a6 - E.a1 * E.a3 * E.a4 + E.a2 * E.a3 ^ 2 - E.a4 ^ 2
def IntWeierstrassModel.c4 (E : IntWeierstrassModel) : Int := E.b2 ^ 2 - 24 * E.b4
def IntWeierstrassModel.c6 (E : IntWeierstrassModel) : Int :=
  -E.b2 ^ 3 + 36 * E.b2 * E.b4 - 216 * E.b6
def IntWeierstrassModel.disc (E : IntWeierstrassModel) : Int :=
  -E.b2 ^ 2 * E.b8 - 8 * E.b4 ^ 3 - 27 * E.b6 ^ 2 + 9 * E.b2 * E.b4 * E.b6

/-- The minimal integral Frey–Hellegouarch Weierstrass model obtained from
    `y^2 = x(x - a)(x + b)` via `(x, y) = (4 X, 8 Y + 4 X)` when `16 ∣ b` and `a ≡ 3 (mod 4)`:
      `Y^2 + X Y = X^3 + ((b - a - 1) / 4) X^2 - (a * b / 16) X`. -/
def freyMinimalModel (a b : Nat) : IntWeierstrassModel where
  a1 := 1
  a2 := ((b : Int) - (a : Int) - 1) / 4
  a3 := 0
  a4 := -(((a * b / 16 : Nat) : Int))
  a6 := 0

/-- Helper: `x = y` for positive naturals with identical `p`-adic valuations at all primes. -/
theorem eq_of_padicVal_eq {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ p, IsPrime p → padicVal p x = padicVal p y) : x = y := by
  have hxy : x ∣ y := by
    apply dvd_of_prime_pow_dvd x hx y
    intro p hp; rw [h p hp]; exact pow_padicVal_dvd p y hy
  have hyx : y ∣ x := by
    apply dvd_of_prime_pow_dvd y hy x
    intro p hp; rw [← h p hp]; exact pow_padicVal_dvd p x hx
  exact Nat.dvd_antisymm hxy hyx

/-- Two positive integers with identical prime divisors have identical radicals. -/
theorem radical_eq_of_prime_dvd_iff {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : ∀ p, IsPrime p → (p ∣ x ↔ p ∣ y)) : radical x = radical y := by
  apply eq_of_padicVal_eq (radical_pos x) (radical_pos y)
  intro p hp
  rw [padicVal_radical hp hx, padicVal_radical hp hy]
  by_cases hpx : p ∣ x
  · have hpy : p ∣ y := (h p hp).mp hpx
    simp [hpx, hpy]
  · have hnpy : ¬ (p ∣ y) := fun hpy => hpx ((h p hp).mpr hpy)
    simp [hpx, hnpy]

/-- If `2 ∤ x`, `2 ∣ y`, and `x, y` share all odd prime divisors, then `2 * rad(x) = rad(y)`. -/
theorem two_mul_radical_eq_of_prime_dvd_iff {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h2x : ¬ (2 ∣ x)) (h2y : 2 ∣ y)
    (hodd : ∀ p, IsPrime p → p ≠ 2 → (p ∣ x ↔ p ∣ y)) :
    2 * radical x = radical y := by
  apply eq_of_padicVal_eq (Nat.mul_pos (by omega) (radical_pos x)) (radical_pos y)
  intro p hp
  rw [padicVal_mul hp (by omega) (radical_pos x), padicVal_radical hp hx, padicVal_radical hp hy]
  by_cases hp2 : p = 2
  · subst hp2
    have hv2 : padicVal 2 2 = 1 := by simpa using padicVal_prime_pow (p := 2) (k := 1) (by omega)
    simp [hv2, h2x, h2y]
  · have hv2 : padicVal p 2 = 0 := by
      apply padicVal_eq_zero_of_not_dvd
      intro hd; have hle := Nat.le_of_dvd (by omega) hd; have := hp.1; omega
    rw [hv2, Nat.zero_add]
    by_cases hpx : p ∣ x
    · have hpy : p ∣ y := (hodd p hp hp2).mp hpx
      simp [hpx, hpy]
    · have hnpy : ¬ (p ∣ y) := fun hpy => hpx ((hodd p hp hp2).mpr hpy)
      simp [hpx, hnpy]

/-- Helper: `Int` polynomial arithmetic identity for Silverman's `c4^3 - c6^2 = 1728 * disc`
    when `a3 = 0, a6 = 0` (i.e., `b6 = 0, b8 = -a4^2`, `2 * a4 = b4`, so `4 * b8 = -b4^2`). -/
theorem weierstrass_syzygy_of_b6_zero {b2 b4 b8 : Int} (h4b8 : 4 * b8 = -(b4 ^ 2)) :
    (b2 ^ 2 - 24 * b4) ^ 3 - (-b2 ^ 3 + 36 * b2 * b4) ^ 2 = 1728 * (-b2 ^ 2 * b8 - 8 * b4 ^ 3) := by
  -- Expand `(u - 24 v)^3 - (-u^3 + 36 u v)^2` with `u = b2, v = b4`!
  -- `(u^2 - 24 v)^3 = u^6 - 72 u^4 v + 1728 u^2 v^2 - 13824 v^3`
  -- `(-u^3 + 36 u v)^2 = u^6 - 72 u^4 v + 1296 u^2 v^2`
  -- Difference = `432 u^2 v^2 - 13824 v^3 = 1728 * (u^2 v^2 / 4 - 8 v^3) = 1728 * (-u^2 b8 - 8 v^3)`!
  have hsq : ∀ x : Int, x ^ 2 = x * x := fun x => by rw [Int.pow_succ, Int.pow_one]
  have hcu : ∀ x : Int, x ^ 3 = x * x * x := fun x => by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
  have hL1 : (b2 ^ 2 - 24 * b4) ^ 3
      = b2 ^ 2 * b2 ^ 2 * b2 ^ 2 - 72 * (b2 ^ 2 * b2 ^ 2 * b4)
        + 1728 * (b2 ^ 2 * b4 ^ 2) - 13824 * b4 ^ 3 := by
    rw [hcu (b2 ^ 2 - 24 * b4), hsq b4, hcu b4]
    simp only [Int.sub_mul, Int.mul_sub]
    have c1 : ∀ x y : Int, x * (24 * y) = 24 * (x * y) := fun x y => by
      rw [← Int.mul_assoc, Int.mul_comm x 24, Int.mul_assoc]
    have c2 : ∀ x y : Int, (24 * x) * y = 24 * (x * y) := fun x y => Int.mul_assoc 24 x y
    have c3 : b2 ^ 2 * b4 = b4 * b2 ^ 2 := Int.mul_comm _ _
    have t1 : b2 ^ 2 * (24 * b4) * b2 ^ 2 = 24 * (b2 ^ 2 * b2 ^ 2 * b4) := by
      rw [c1, c2]; congr 1; rw [Int.mul_assoc, Int.mul_comm b4 (b2 ^ 2), ← Int.mul_assoc]
    have t2 : 24 * b4 * b2 ^ 2 * b2 ^ 2 = 24 * (b2 ^ 2 * b2 ^ 2 * b4) := by
      rw [c2, c2]; congr 1; rw [Int.mul_comm b4 (b2 ^ 2), Int.mul_assoc, Int.mul_comm b4 (b2 ^ 2), ← Int.mul_assoc]
    have t3 : b2 ^ 2 * b2 ^ 2 * (24 * b4) = 24 * (b2 ^ 2 * b2 ^ 2 * b4) := c1 _ _
    have t4 : b2 ^ 2 * (24 * b4) * (24 * b4) = 576 * (b2 ^ 2 * (b4 * b4)) := by
      rw [c1, c1, c2, ← Int.mul_assoc]; congr 1; rw [Int.mul_assoc]
    have t5 : 24 * b4 * b2 ^ 2 * (24 * b4) = 576 * (b2 ^ 2 * (b4 * b4)) := by
      rw [c2, c1, c2, ← Int.mul_assoc]; congr 1; rw [Int.mul_comm b4 (b2 ^ 2), Int.mul_assoc]
    have t6 : 24 * b4 * (24 * b4) * b2 ^ 2 = 576 * (b2 ^ 2 * (b4 * b4)) := by
      rw [c1, c2, c2, c2, ← Int.mul_assoc]; congr 1; rw [Int.mul_comm (b4 * b4) (b2 ^ 2)]
    have t7 : 24 * b4 * (24 * b4) * (24 * b4) = 13824 * (b4 * b4 * b4) := by
      rw [c1, c2, c1, c2, c2, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
    rw [t1, t2, t3, t4, t5, t6, t7]
    omega
  have hL2 : (-b2 ^ 3 + 36 * b2 * b4) ^ 2
      = b2 ^ 2 * b2 ^ 2 * b2 ^ 2 - 72 * (b2 ^ 2 * b2 ^ 2 * b4) + 1296 * (b2 ^ 2 * b4 ^ 2) := by
    rw [hsq (-b2 ^ 3 + 36 * b2 * b4)]
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    have s1 : b2 ^ 3 * b2 ^ 3 = b2 ^ 2 * b2 ^ 2 * b2 ^ 2 := by
      rw [hcu b2, hsq b2]
      calc
        b2 * b2 * b2 * (b2 * b2 * b2)
            = b2 * b2 * (b2 * (b2 * b2 * b2)) := Int.mul_assoc _ _ _
        _ = b2 * b2 * (b2 * b2 * (b2 * b2)) := by
              congr 1; rw [← Int.mul_assoc b2 (b2 * b2) b2, ← Int.mul_assoc b2 b2 b2, Int.mul_assoc (b2 * b2) b2 b2]
        _ = b2 * b2 * (b2 * b2) * (b2 * b2) := (Int.mul_assoc _ _ _).symm
    have s2 : b2 ^ 3 * (36 * b2 * b4) = 36 * (b2 ^ 2 * b2 ^ 2 * b4) := by
      rw [hcu b2, hsq b2]
      calc
        b2 * b2 * b2 * (36 * b2 * b4)
            = (b2 * b2 * b2 * (36 * b2)) * b4 := (Int.mul_assoc _ _ _).symm
        _ = (36 * (b2 * b2 * (b2 * b2))) * b4 := by
              congr 1
              rw [← Int.mul_assoc, Int.mul_comm (b2 * b2 * b2) 36, Int.mul_assoc 36, Int.mul_assoc (b2 * b2) b2 b2]
        _ = 36 * (b2 * b2 * (b2 * b2) * b4) := Int.mul_assoc _ _ _
    have s3 : 36 * b2 * b4 * b2 ^ 3 = 36 * (b2 ^ 2 * b2 ^ 2 * b4) := by
      rw [Int.mul_comm (36 * b2 * b4) (b2 ^ 3), s2]
    have s4 : 36 * b2 * b4 * (36 * b2 * b4) = 1296 * (b2 ^ 2 * b4 ^ 2) := by
      rw [hsq b2, hsq b4]
      calc
        36 * b2 * b4 * (36 * b2 * b4)
            = (36 * b2 * b4 * (36 * b2)) * b4 := (Int.mul_assoc _ _ _).symm
        _ = (36 * (36 * (b2 * b2 * b4))) * b4 := by
              congr 1
              calc
                36 * b2 * b4 * (36 * b2)
                    = 36 * (b2 * b4 * (36 * b2)) := by rw [Int.mul_assoc 36 b2 b4, Int.mul_assoc 36]
                _ = 36 * (36 * b2 * (b2 * b4)) := by rw [Int.mul_comm (b2 * b4) (36 * b2)]
                _ = 36 * (36 * (b2 * (b2 * b4))) := by rw [Int.mul_assoc 36 b2 (b2 * b4)]
                _ = 36 * (36 * (b2 * b2 * b4)) := by rw [Int.mul_assoc b2 b2 b4]
        _ = (36 * 36) * (b2 * b2 * b4 * b4) := by
              rw [← Int.mul_assoc 36 36, Int.mul_assoc (36 * 36)]
        _ = 1296 * (b2 * b2 * (b4 * b4)) := by rw [Int.mul_assoc (b2 * b2) b4 b4]; rfl
    rw [s1, s2, s3, s4]
    omega
  have hR : 1728 * (-b2 ^ 2 * b8 - 8 * b4 ^ 3) = 432 * (b2 ^ 2 * b4 ^ 2) - 13824 * b4 ^ 3 := by
    rw [Int.mul_sub]
    have hr1 : 1728 * (-b2 ^ 2 * b8) = 432 * (b2 ^ 2 * b4 ^ 2) := by
      have : 1728 * (-b2 ^ 2 * b8) = 432 * (-(b2 ^ 2 * (4 * b8))) := by
        calc
          1728 * (-b2 ^ 2 * b8) = (432 * 4) * (-(b2 ^ 2 * b8)) := by rw [Int.neg_mul]; rfl
          _ = 432 * (4 * (-(b2 ^ 2 * b8))) := Int.mul_assoc _ _ _
          _ = 432 * (-(b2 ^ 2 * (4 * b8))) := by
                congr 1; rw [Int.mul_neg]; congr 1
                rw [← Int.mul_assoc, Int.mul_comm 4 (b2 ^ 2), Int.mul_assoc]
      rw [this, h4b8]; simp only [Int.mul_neg, Int.neg_neg]
    have hr2 : 1728 * (8 * b4 ^ 3) = 13824 * b4 ^ 3 := by rw [← Int.mul_assoc]; rfl
    rw [hr1, hr2]
  rw [hL1, hL2, hR]
  omega

/-- Theorem 13B.1 (Exact Silverman Minimal Weierstrass Invariants & Global Minimality of `freyMinimalModel`):
    For EVERY coprime positive triple `a + b = c` on the semistable Frey–Hellegouarch locus
    (`16 ∣ b`, `a % 4 = 3`), the integral Weierstrass model `E = freyMinimalModel a b` satisfies:
      (1) `E.c4 = (freyC4 a b : Int) = a^2 + a*b + b^2`,
      (2) `256 * E.disc = (freyDisc a b c : Int) = (a * b * c)^2` and
          `E.disc = ((a * (b / 16) * c)^2 : Int)` with `0 < E.disc`,
      (3) `E.c4 ^ 3 - E.c6 ^ 2 = 1728 * E.disc` (exact Weierstrass syzygy),
      (4) `Nat.gcd E.c4.natAbs E.disc.natAbs = 1` (globally minimal and everywhere semistable
          at ALL primes including `p = 2`, so its exact conductor is `N(E) = rad(Δ_min)`!). -/
theorem freyMinimal_invariants_and_global_minimality {a b c : Nat}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hcop : Nat.gcd a b = 1)
    (h16 : 16 ∣ b) (ha3 : a % 4 = 3) :
    let E := freyMinimalModel a b
    E.c4 = (freyC4 a b : Int) ∧
    256 * E.disc = (freyDisc a b c : Int) ∧
    E.disc = (((a * (b / 16) * c) ^ 2 : Nat) : Int) ∧
    0 < E.disc ∧
    E.c4 ^ 3 - E.c6 ^ 2 = 1728 * E.disc ∧
    Nat.gcd E.c4.natAbs E.disc.natAbs = 1 := by
  let E := freyMinimalModel a b
  have h16_eq : 16 * (b / 16) = b := by
    have := Nat.div_add_mod b 16; have hmod := Nat.mod_eq_zero_of_dvd h16; omega
  have ha4_dvd : (4 : Int) ∣ ((b : Int) - (a : Int) - 1) := by
    refine ⟨((b / 4 : Nat) : Int) - ((a / 4 : Nat) : Int) - 1, ?_⟩
    have hb4 : 4 * (b / 4) = b := by
      have h4 : 4 ∣ b := Nat.dvd_trans (by decide : 4 ∣ 16) h16
      have := Nat.div_add_mod b 4; have := Nat.mod_eq_zero_of_dvd h4; omega
    have ha4 := Nat.div_add_mod a 4
    omega
  have hb2_eq : E.b2 = (b : Int) - (a : Int) := by
    unfold E IntWeierstrassModel.b2 freyMinimalModel
    dsimp only
    rw [Int.mul_ediv_cancel' ha4_dvd]
    have h1 : (1 : Int) ^ 2 = 1 := rfl
    omega
  have h16_a4 : 16 * E.a4 = -((a : Int) * (b : Int)) := by
    unfold E freyMinimalModel; dsimp only
    have hab16 : a * b / 16 = a * (b / 16) := by
      have hmul : a * b = 16 * (a * (b / 16)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 16 a, Nat.mul_assoc, h16_eq]
      rw [hmul, Nat.mul_div_right _ (by omega)]
    rw [hab16, Int.mul_neg, ← Int.natCast_mul]
    congr 1
    change ((16 : Nat) : Int) * ((a * (b / 16) : Nat) : Int) = ((a * b : Nat) : Int)
    rw [← Int.natCast_mul, ← Nat.mul_assoc, Nat.mul_comm 16 a, Nat.mul_assoc, h16_eq]
  have h8_b4 : 8 * E.b4 = -((a : Int) * (b : Int)) := by
    unfold E IntWeierstrassModel.b4 freyMinimalModel; dsimp only
    rw [Int.mul_zero, Int.add_zero, ← Int.mul_assoc]
    simpa [E, freyMinimalModel] using h16_a4
  have hb6_eq : E.b6 = 0 := rfl
  have hb8_eq : E.b8 = -(E.a4 ^ 2) := by
    unfold E IntWeierstrassModel.b8 freyMinimalModel; dsimp only; simp
  have h256_b8 : 256 * E.b8 = -(((a : Int) * (b : Int)) ^ 2) := by
    rw [hb8_eq, Int.mul_neg]
    congr 1
    have hsq : ∀ x : Int, x ^ 2 = x * x := fun x => by rw [Int.pow_succ, Int.pow_one]
    rw [hsq, hsq]
    calc
      256 * (E.a4 * E.a4) = (16 * E.a4) * (16 * E.a4) := by
        calc
          256 * (E.a4 * E.a4) = (16 * 16) * (E.a4 * E.a4) := rfl
          _ = 16 * (16 * (E.a4 * E.a4)) := Int.mul_assoc _ _ _
          _ = 16 * (E.a4 * (16 * E.a4)) := by
                congr 1; rw [← Int.mul_assoc, Int.mul_comm 16 E.a4, Int.mul_assoc, Int.mul_comm E.a4 16]
          _ = (16 * E.a4) * (16 * E.a4) := (Int.mul_assoc _ _ _).symm
      _ = (-((a : Int) * (b : Int))) * (-((a : Int) * (b : Int))) := by rw [h16_a4]
      _ = (a : Int) * (b : Int) * ((a : Int) * (b : Int)) := Int.neg_mul_neg _ _
  -- (1) Exact `c4 = a^2 + a*b + b^2`
  have hc4_eq : E.c4 = (freyC4 a b : Int) := by
    unfold IntWeierstrassModel.c4 freyC4
    have h24 : 24 * E.b4 = 3 * (8 * E.b4) := by rw [← Int.mul_assoc]; rfl
    rw [hb2_eq, h24, h8_b4]
    have hsq : ∀ x : Int, x ^ 2 = x * x := fun x => by rw [Int.pow_succ, Int.pow_one]
    rw [hsq ((b : Int) - (a : Int)), Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b : Int) (a : Int)]
    simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_mul, hsq]
    omega
  -- (2) Exact `256 * E.disc = (a * b * c)^2` and `E.disc = (a * (b/16) * c)^2`
  have h256_disc : 256 * E.disc = (freyDisc a b c : Int) := by
    unfold IntWeierstrassModel.disc freyDisc
    rw [hb6_eq]
    have hclean : -E.b2 ^ 2 * E.b8 - 8 * E.b4 ^ 3 - 27 * (0 : Int) ^ 2 + 9 * E.b2 * E.b4 * 0
        = -E.b2 ^ 2 * E.b8 - 8 * E.b4 ^ 3 := by simp
    rw [hclean, Int.mul_sub]
    have ht1 : 256 * (-E.b2 ^ 2 * E.b8) = E.b2 ^ 2 * ((a : Int) * (b : Int)) ^ 2 := by
      calc
        256 * (-E.b2 ^ 2 * E.b8) = -(E.b2 ^ 2 * (256 * E.b8)) := by
          rw [Int.neg_mul, Int.mul_neg]; congr 1
          rw [← Int.mul_assoc, Int.mul_comm 256 (E.b2 ^ 2), Int.mul_assoc]
        _ = -(E.b2 ^ 2 * -(((a : Int) * (b : Int)) ^ 2)) := by rw [h256_b8]
        _ = E.b2 ^ 2 * ((a : Int) * (b : Int)) ^ 2 := by rw [Int.mul_neg, Int.neg_neg]
    have ht2 : 256 * (8 * E.b4 ^ 3) = -(4 * ((a : Int) * (b : Int)) * ((a : Int) * (b : Int)) ^ 2) := by
      have hcu : ∀ x : Int, x ^ 3 = x * x * x := fun x => by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
      have hsq : ∀ x : Int, x ^ 2 = x * x := fun x => by rw [Int.pow_succ, Int.pow_one]
      have h8cu : (8 * E.b4) ^ 3 = 512 * E.b4 ^ 3 := by
        rw [hcu, hcu]
        calc
          8 * E.b4 * (8 * E.b4) * (8 * E.b4)
              = 8 * (E.b4 * (8 * E.b4)) * (8 * E.b4) := by rw [Int.mul_assoc 8 E.b4]
          _ = 8 * (8 * (E.b4 * E.b4)) * (8 * E.b4) := by
                congr 2; rw [← Int.mul_assoc, Int.mul_comm E.b4 8, Int.mul_assoc]
          _ = (8 * 8) * (E.b4 * E.b4) * (8 * E.b4) := by rw [Int.mul_assoc 8 8]
          _ = 64 * ((E.b4 * E.b4) * (8 * E.b4)) := Int.mul_assoc 64 _ _
          _ = 64 * (8 * (E.b4 * E.b4 * E.b4)) := by
                congr 1; rw [← Int.mul_assoc, Int.mul_comm (E.b4 * E.b4) 8, Int.mul_assoc]
          _ = 512 * (E.b4 * E.b4 * E.b4) := (Int.mul_assoc 64 8 _).symm
      have h2048 : 256 * (8 * E.b4 ^ 3) = 4 * (8 * E.b4) ^ 3 := by
        rw [h8cu, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
      rw [h2048, h8_b4, hcu, hsq]
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [Int.mul_assoc 4, Int.mul_assoc ((a : Int) * (b : Int))]
    rw [ht1, ht2, hb2_eq]
    have hsq : ∀ x : Int, x ^ 2 = x * x := fun x => by rw [Int.pow_succ, Int.pow_one]
    have hsum_int : (a : Int) + (b : Int) = (c : Int) := by omega
    have hdiff_plus4 : ((b : Int) - (a : Int)) ^ 2 + 4 * ((a : Int) * (b : Int)) = (c : Int) ^ 2 := by
      rw [← hsum_int, hsq, hsq, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (b : Int) (a : Int)]
      omega
    have hfactor :
        ((b : Int) - (a : Int)) ^ 2 * ((a : Int) * (b : Int)) ^ 2
        - -(4 * ((a : Int) * (b : Int)) * ((a : Int) * (b : Int)) ^ 2)
        = (((b : Int) - (a : Int)) ^ 2 + 4 * ((a : Int) * (b : Int))) * ((a : Int) * (b : Int)) ^ 2 := by
      rw [Int.add_mul]; omega
    rw [hfactor, hdiff_plus4]
    simp only [Int.natCast_pow, Int.natCast_mul, hsq]
    calc
      (c : Int) * (c : Int) * ((a : Int) * (b : Int) * ((a : Int) * (b : Int)))
          = ((a : Int) * (b : Int) * ((a : Int) * (b : Int))) * ((c : Int) * (c : Int)) := Int.mul_comm _ _
      _ = (a : Int) * (b : Int) * (c : Int) * ((a : Int) * (b : Int) * (c : Int)) := by
            calc
              (a : Int) * (b : Int) * ((a : Int) * (b : Int)) * ((c : Int) * (c : Int))
                  = (a : Int) * (b : Int) * ((a : Int) * (b : Int) * (c : Int) * (c : Int)) := by
                      rw [Int.mul_assoc ((a : Int) * (b : Int)), ← Int.mul_assoc ((a : Int) * (b : Int)) (c : Int)]
              _ = (a : Int) * (b : Int) * ((c : Int) * ((a : Int) * (b : Int) * (c : Int))) := by
                    congr 1; rw [Int.mul_comm _ (c : Int)]
              _ = (a : Int) * (b : Int) * (c : Int) * ((a : Int) * (b : Int) * (c : Int)) :=
                    (Int.mul_assoc _ _ _).symm
  have hdisc_exact : E.disc = (((a * (b / 16) * c) ^ 2 : Nat) : Int) := by
    have habc_eq : a * b * c = 16 * (a * (b / 16) * c) := by
      symm
      calc
        16 * (a * (b / 16) * c)
            = (16 * (a * (b / 16))) * c := (Nat.mul_assoc _ _ _).symm
        _ = (a * (16 * (b / 16))) * c := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm 16 a, Nat.mul_assoc]
        _ = a * b * c := by rw [h16_eq]
    have h256_nat : freyDisc a b c = 256 * (a * (b / 16) * c) ^ 2 := by
      unfold freyDisc; rw [habc_eq, Nat.mul_pow]
    rw [h256_nat, Int.natCast_mul] at h256_disc
    exact Int.eq_of_mul_eq_mul_left (by omega : (256 : Int) ≠ 0) h256_disc
  have hb16_pos : 0 < b / 16 := by omega
  have hdisc_pos : 0 < E.disc := by
    rw [hdisc_exact]
    have hpos : 0 < (a * (b / 16) * c) ^ 2 := Nat.pow_pos (Nat.mul_pos (Nat.mul_pos ha hb16_pos) (by omega))
    omega
  -- (3) Exact Weierstrass syzygy `c4^3 - c6^2 = 1728 * disc`
  have hsyz : E.c4 ^ 3 - E.c6 ^ 2 = 1728 * E.disc := by
    have h4b8 : 4 * E.b8 = -(E.b4 ^ 2) := by
      rw [hb8_eq, Int.mul_neg]
      congr 1
      have hb4_a4 : E.b4 = 2 * E.a4 := by
        unfold E IntWeierstrassModel.b4 freyMinimalModel; dsimp only; simp
      rw [hb4_a4, Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
      calc
        4 * (E.a4 * E.a4) = (2 * 2) * (E.a4 * E.a4) := rfl
        _ = 2 * (2 * (E.a4 * E.a4)) := Int.mul_assoc _ _ _
        _ = 2 * (E.a4 * (2 * E.a4)) := by
              congr 1; rw [← Int.mul_assoc, Int.mul_comm 2 E.a4, Int.mul_assoc, Int.mul_comm E.a4 2]
        _ = 2 * E.a4 * (2 * E.a4) := (Int.mul_assoc _ _ _).symm
    have h1 := weierstrass_syzygy_of_b6_zero (b2 := E.b2) (b4 := E.b4) (b8 := E.b8) h4b8
    unfold IntWeierstrassModel.c4 IntWeierstrassModel.c6 IntWeierstrassModel.disc
    rw [hb6_eq]
    simpa using h1
  -- (4) Exact global minimality & semistability: `gcd(c4, Δ_min) = 1` at ALL primes incl. `p = 2`!
  have hgcd_one : Nat.gcd E.c4.natAbs E.disc.natAbs = 1 := by
    rw [hc4_eq, hdisc_exact, Int.natAbs_natCast, Int.natAbs_natCast]
    by_cases h1 : Nat.gcd (freyC4 a b) ((a * (b / 16) * c) ^ 2) = 1
    · exact h1
    · exfalso
      have hpos_g : 0 < Nat.gcd (freyC4 a b) ((a * (b / 16) * c) ^ 2) := by
        apply Nat.gcd_pos_of_pos_left
        unfold freyC4; have := Nat.pow_pos ha (n := 2); omega
      rcases exists_prime_dvd (Nat.gcd (freyC4 a b) ((a * (b / 16) * c) ^ 2)) (by omega) with ⟨p, hp, hpg⟩
      have hpc4 : p ∣ freyC4 a b := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpdisc : p ∣ (a * (b / 16) * c) ^ 2 := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hpabc : p ∣ a * (b / 16) * c := by
        rw [Nat.pow_succ, Nat.pow_one] at hpdisc
        rcases hp.dvd_mul hpdisc with h | h <;> exact h
      have hnot_both : ∀ (hpa : p ∣ a) (hpb : p ∣ b), False := by
        intro hpa hpb
        have hg := Nat.dvd_gcd hpa hpb
        rw [hcop] at hg
        have := Nat.le_of_dvd (by omega) hg; have := hp.1; omega
      have hpa_imp_pb : p ∣ a → p ∣ b := by
        intro hpa
        have hpa2 : p ∣ a ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_right_of_dvd hpa a
        have hpab : p ∣ a * b := Nat.dvd_mul_right_of_dvd hpa b
        have hpb2 : p ∣ b ^ 2 := by
          unfold freyC4 at hpc4
          have h1 := Nat.dvd_add hpa2 hpab
          exact (Nat.dvd_add_right h1).mp hpc4
        rw [Nat.pow_succ, Nat.pow_one] at hpb2
        rcases hp.dvd_mul hpb2 with h | h <;> exact h
      have hpb_imp_pa : p ∣ b → p ∣ a := by
        intro hpb
        have hpb2 : p ∣ b ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_right_of_dvd hpb b
        have hpab : p ∣ a * b := Nat.dvd_mul_left_of_dvd hpb a
        have hpa2 : p ∣ a ^ 2 := by
          unfold freyC4 at hpc4
          have h1 := Nat.dvd_add hpab hpb2
          have hrearr : a ^ 2 + a * b + b ^ 2 = a ^ 2 + (a * b + b ^ 2) := Nat.add_assoc _ _ _
          rw [hrearr] at hpc4
          exact (Nat.dvd_add_left h1).mp hpc4
        rw [Nat.pow_succ, Nat.pow_one] at hpa2
        rcases hp.dvd_mul hpa2 with h | h <;> exact h
      rcases hp.dvd_mul hpabc with hpab16 | hpc
      · rcases hp.dvd_mul hpab16 with hpa | hpb16
        · exact hnot_both hpa (hpa_imp_pb hpa)
        · have hpb : p ∣ b := by rw [← h16_eq]; exact Nat.dvd_mul_left_of_dvd hpb16 16
          exact hnot_both (hpb_imp_pa hpb) hpb
      · -- `p ∣ c`: note `c^2 = freyC4 a b + a*b`, so `p ∣ a*b`!
        have hc2 : c ^ 2 = freyC4 a b + a * b := by
          unfold freyC4
          rw [← hsum, Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h1 : a * a = a ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
          have h2 : b * b = b ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
          have h3 : b * a = a * b := Nat.mul_comm b a
          omega
        have hpc2 : p ∣ c ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_right_of_dvd hpc c
        rw [hc2] at hpc2
        have hpab : p ∣ a * b := (Nat.dvd_add_right hpc4).mp hpc2
        rcases hp.dvd_mul hpab with hpa | hpb
        · exact hnot_both hpa (hpa_imp_pb hpa)
        · exact hnot_both (hpb_imp_pa hpb) hpb
  exact ⟨hc4_eq, h256_disc, hdisc_exact, hdisc_pos, hsyz, hgcd_one⟩

/-- Theorem 13B.2 (Exact `p = 2` Conductor Shift on the Semistable Frey–Hellegouarch Locus):
    For EVERY coprime positive `a + b = c` with `16 ∣ b` and `a % 4 = 3`, let
    `N_min = radical (freyMinimalModel a b).disc.natAbs` be the exact semistable conductor:
      • If `32 ∣ b` (multiplicative reduction at `p = 2`): `N_min = radical (a * b * c)`.
      • If `¬ (32 ∣ b)` (`16 ∥ b`, good reduction at `p = 2`, `2 ∤ Δ_min`):
        `2 * N_min = radical (a * b * c)`!
    In BOTH cases: `N_min ≤ radical (a * b * c) ≤ 2 * N_min`. -/
theorem freyMinimal_p2_conductor_shift {a b c : Nat}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hcop : Nat.gcd a b = 1)
    (h16 : 16 ∣ b) (ha3 : a % 4 = 3) :
    let Nmin := radical (freyMinimalModel a b).disc.natAbs
    (32 ∣ b → Nmin = radical (a * b * c)) ∧
    (¬ (32 ∣ b) → 2 * Nmin = radical (a * b * c)) ∧
    Nmin ≤ radical (a * b * c) ∧
    radical (a * b * c) ≤ 2 * Nmin := by
  have ⟨_, _, hdisc_eq, _, _, _⟩ := freyMinimal_invariants_and_global_minimality ha hb hsum hcop h16 ha3
  have hdisc_nat : (freyMinimalModel a b).disc.natAbs = (a * (b / 16) * c) ^ 2 := by
    rw [hdisc_eq, Int.natAbs_natCast]
  have h16_eq : 16 * (b / 16) = b := by
    have := Nat.div_add_mod b 16; have := Nat.mod_eq_zero_of_dvd h16; omega
  have hb16_pos : 0 < b / 16 := by omega
  have hx_pos : 1 ≤ (a * (b / 16) * c) ^ 2 := Nat.one_le_pow 2 _ (Nat.mul_pos (Nat.mul_pos ha hb16_pos) (by omega))
  have hy_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) (by omega)
  have hodd_iff : ∀ p, IsPrime p → p ≠ 2 → (p ∣ (a * (b / 16) * c) ^ 2 ↔ p ∣ a * b * c) := by
    intro p hp hpne2
    have hsq_iff : p ∣ (a * (b / 16) * c) ^ 2 ↔ p ∣ a * (b / 16) * c := by
      rw [Nat.pow_succ, Nat.pow_one]
      constructor
      · intro h; rcases hp.dvd_mul h with h1 | h1 <;> exact h1
      · intro h; exact Nat.dvd_mul_right_of_dvd h _
    rw [hsq_iff]
    have hnot_p_16 : ¬ (p ∣ 16) := by
      intro hd
      have h16_2 : 16 = 2 * (2 * (2 * 2)) := rfl
      rw [h16_2] at hd
      have hp2 : p ∣ 2 := by
        rcases hp.dvd_mul hd with h | h
        · exact h
        · rcases hp.dvd_mul h with h | h
          · exact h
          · rcases hp.dvd_mul h with h | h <;> exact h
      have hle := Nat.le_of_dvd (by omega) hp2
      have := hp.1
      omega
    have hpb_iff : p ∣ b / 16 ↔ p ∣ b := by
      constructor
      · intro h; rw [← h16_eq]; exact Nat.dvd_mul_left_of_dvd h 16
      · intro h; rw [← h16_eq] at h
        exact (hp.dvd_mul h).resolve_left hnot_p_16
    constructor
    · intro h
      rcases hp.dvd_mul h with hab | hpc
      · rcases hp.dvd_mul hab with hpa | hpb16
        · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd hpa b) c
        · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (hpb_iff.mp hpb16) a) c
      · exact Nat.dvd_mul_left_of_dvd hpc (a * b)
    · intro h
      rcases hp.dvd_mul h with hab | hpc
      · rcases hp.dvd_mul hab with hpa | hpb
        · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd hpa (b / 16)) c
        · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (hpb_iff.mpr hpb) a) c
      · exact Nat.dvd_mul_left_of_dvd hpc (a * (b / 16))
  have h2_abc : 2 ∣ a * b * c :=
    Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 16) h16) a) c
  have hcase32 : 32 ∣ b → radical (freyMinimalModel a b).disc.natAbs = radical (a * b * c) := by
    intro h32
    rw [hdisc_nat]
    apply radical_eq_of_prime_dvd_iff hx_pos hy_pos
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      have h2_b16 : 2 ∣ b / 16 := by
        rcases h32 with ⟨k, hk⟩
        refine ⟨k, ?_⟩; omega
      have h2_x : 2 ∣ (a * (b / 16) * c) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one]
        exact Nat.dvd_mul_right_of_dvd
          (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd h2_b16 a) c) _
      exact ⟨fun _ => h2_abc, fun _ => h2_x⟩
    · exact hodd_iff p hp hp2
  have hcase16 : ¬ (32 ∣ b) → 2 * radical (freyMinimalModel a b).disc.natAbs = radical (a * b * c) := by
    intro hn32
    rw [hdisc_nat]
    have hpr2 : IsPrime 2 := by
      refine ⟨by omega, fun d hd => ?_⟩
      have hle := Nat.le_of_dvd (by omega) hd
      have hpos : 0 < d := by
        by_cases h0 : d = 0
        · rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk
        · omega
      omega
    have hn2_b16 : ¬ (2 ∣ b / 16) := by
      intro ⟨k, hk⟩; apply hn32; exact ⟨k, by omega⟩
    have hn2_a : ¬ (2 ∣ a) := by intro ⟨k, hk⟩; omega
    have hn2_c : ¬ (2 ∣ c) := by intro ⟨k, hk⟩; omega
    have hn2_x : ¬ (2 ∣ (a * (b / 16) * c) ^ 2) := by
      intro hd
      rw [Nat.pow_succ, Nat.pow_one] at hd
      have hd1 : 2 ∣ a * (b / 16) * c := by rcases hpr2.dvd_mul hd with h | h <;> exact h
      rcases hpr2.dvd_mul hd1 with hab | hc
      · rcases hpr2.dvd_mul hab with ha' | hb'
        · exact hn2_a ha'
        · exact hn2_b16 hb'
      · exact hn2_c hc
    exact two_mul_radical_eq_of_prime_dvd_iff hx_pos hy_pos hn2_x h2_abc hodd_iff
  refine ⟨hcase32, hcase16, ?_, ?_⟩
  · by_cases h32 : 32 ∣ b
    · rw [hcase32 h32]; exact Nat.le_refl _
    · have := hcase16 h32; omega
  · by_cases h32 : 32 ∣ b
    · rw [hcase32 h32]; omega
    · have := hcase16 h32; omega

/-- Theorem 13B.3 (Gate O5 ⟺ Minimal-Invariant / Semistable-Conductor Modified Effective Szpiro
    on the Frey–Hellegouarch Locus):
    For ANY fixed rational distortion `r / q < 1` (`1 ≤ q, r < q`), uniform Gate (O5) over the
    semistable Frey–Hellegouarch locus (`16 ∣ b`, `a ≡ 3 (mod 4)`) is STRICTLY LOGICALLY
    EQUIVALENT (`↔`) to uniform Modified Effective Szpiro stated in terms of the EXACT
    Silverman minimal invariant `c_4(E_{a,b}^{min})` and EXACT semistable conductor
    `N(E_{a,b}^{min}) = rad(Δ_min)` (explicit constants `K_S = 2 * K` forward and `K = 2 * K_S`
    backward, capturing the exact factor-of-2 shift when `16 ∥ b`)! -/
theorem gate_O5_on_frey_locus_iff_minimal_conductor_szpiro {q r : Nat}
    (hq : 1 ≤ q) (hrq : r < q) :
    (∃ K : Nat, 1 ≤ K ∧
      ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
        16 ∣ b → a % 4 = 3 →
        ∃ (N : Int) (D : Nat), N ≠ 0 ∧ 0 < D ∧ GluedKS1 a b c N D ∧
          N.natAbs ^ q ≤ K ^ q * c ^ r * D ^ q)
    ↔
    (∃ Ks : Nat, 1 ≤ Ks ∧
      ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
        16 ∣ b → a % 4 = 3 →
        let E := freyMinimalModel a b
        E.c4.natAbs ^ (3 * (q - r)) ≤ Ks ^ (6 * q) * (radical E.disc.natAbs) ^ (6 * q)) := by
  constructor
  · rintro ⟨K, hK, hgate⟩
    refine ⟨2 * K, by omega, fun a b c ha hb hsum hcop h16 ha3 => ?_⟩
    have ⟨hc4_eq, _, _, _, _, _⟩ := freyMinimal_invariants_and_global_minimality ha hb hsum hcop h16 ha3
    have ⟨_, _, _, hrad_le_2N⟩ := freyMinimal_p2_conductor_shift ha hb hsum hcop h16 ha3
    have hsz := (gate_O5_implies_effective_szpiro ha hb hsum hcop hK hq hrq
                  (hgate a b c ha hb hsum hcop h16 ha3)).2
    dsimp only
    rw [hc4_eq, Int.natAbs_natCast]
    have hpow : (radical (a * b * c)) ^ (6 * q) ≤ (2 * radical (freyMinimalModel a b).disc.natAbs) ^ (6 * q) :=
      Nat.pow_le_pow_left hrad_le_2N (6 * q)
    rw [Nat.mul_pow] at hpow
    have h1 := Nat.le_trans hsz (Nat.mul_le_mul_left (K ^ (6 * q)) hpow)
    have hrearr : K ^ (6 * q) * (2 ^ (6 * q) * (radical (freyMinimalModel a b).disc.natAbs) ^ (6 * q))
        = (2 * K) ^ (6 * q) * (radical (freyMinimalModel a b).disc.natAbs) ^ (6 * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (K ^ (6 * q)) (2 ^ (6 * q)), ← Nat.mul_pow]
    rw [hrearr] at h1
    exact h1
  · rintro ⟨Ks, hKs, hsz⟩
    refine ⟨2 * Ks, by omega, fun a b c ha hb hsum hcop h16 ha3 => ?_⟩
    apply (gate_O5_iff_effective_abc ha hb hsum hcop (by omega) hq hrq).mpr
    have ⟨hc4_eq, _, _, _, _, _⟩ := freyMinimal_invariants_and_global_minimality ha hb hsum hcop h16 ha3
    have ⟨_, _, hN_le_rad, _⟩ := freyMinimal_p2_conductor_shift ha hb hsum hcop h16 ha3
    have hsz_t := hsz a b c ha hb hsum hcop h16 ha3
    dsimp only at hsz_t
    rw [hc4_eq, Int.natAbs_natCast] at hsz_t
    have hNpow : (radical (freyMinimalModel a b).disc.natAbs) ^ (6 * q) ≤ (radical (a * b * c)) ^ (6 * q) :=
      Nat.pow_le_pow_left hN_le_rad (6 * q)
    have hsz_rad : (freyC4 a b) ^ (3 * (q - r)) ≤ Ks ^ (6 * q) * (radical (a * b * c)) ^ (6 * q) :=
      Nat.le_trans hsz_t (Nat.mul_le_mul_left _ hNpow)
    have ⟨_, _, hcube, _⟩ := frey_c4_sandwich hsum
    have h1 : (c ^ 6) ^ (q - r) ≤ (2 ^ 6 * (freyC4 a b) ^ 3) ^ (q - r) :=
      Nat.pow_le_pow_left hcube (q - r)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1
    have h2pow : 2 ^ (6 * (q - r)) ≤ 2 ^ (6 * q) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (6 * (q - r)) * (freyC4 a b) ^ (3 * (q - r))
        ≤ 2 ^ (6 * q) * (Ks ^ (6 * q) * (radical (a * b * c)) ^ (6 * q)) :=
      Nat.mul_le_mul h2pow hsz_rad
    have h3 := Nat.le_trans h1 h2
    have hL : c ^ (6 * (q - r)) = (c ^ (q - r)) ^ 6 := by
      rw [← Nat.pow_mul, Nat.mul_comm (q - r) 6]
    have hR : 2 ^ (6 * q) * (Ks ^ (6 * q) * (radical (a * b * c)) ^ (6 * q))
        = ((2 * Ks) ^ q * (radical (a * b * c)) ^ q) ^ 6 := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm q 6, ← Nat.mul_assoc]
    rw [hL, hR] at h3
    exact nat_le_of_pow6_le h3

/-- Theorem 13B.4 (Universal Gate O5 ⟺ Bounded `p = 2` Tate-Conductor Modified Effective Szpiro):
    Over ALL coprime positive triples `a + b = c`, for ANY conductor assignment `N(a, b, c)`
    lying inside the Tate `p = 2` conductor band (`rad(abc) ≤ 2 * N` and `N ≤ 16 * rad(abc)` —
    which holds for every Frey–Hellegouarch elliptic curve `y^2 = x(x - a)(x + b)` by Tate's
    algorithm at `p = 2`), uniform Gate (O5) is STRICTLY LOGICALLY EQUIVALENT (`↔`) to uniform
    Modified Effective Szpiro on `(freyC4 a b, N(a, b, c))`!
    (General Modified Szpiro for arbitrary non-Frey elliptic curves `E / Q` remains distinct.) -/
theorem gate_O5_universal_iff_bounded_p2_conductor_szpiro {q r : Nat}
    (hq : 1 ≤ q) (hrq : r < q)
    (N : Nat → Nat → Nat → Nat)
    (hband : ∀ a b c, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
      radical (a * b * c) ≤ 2 * N a b c ∧ N a b c ≤ 16 * radical (a * b * c)) :
    (∃ K : Nat, 1 ≤ K ∧
      ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
        ∃ (Num : Int) (Den : Nat), Num ≠ 0 ∧ 0 < Den ∧ GluedKS1 a b c Num Den ∧
          Num.natAbs ^ q ≤ K ^ q * c ^ r * Den ^ q)
    ↔
    (∃ Ks : Nat, 1 ≤ Ks ∧
      ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
        (freyC4 a b) ^ (3 * (q - r)) ≤ Ks ^ (6 * q) * (N a b c) ^ (6 * q)) := by
  rw [gate_O5_universal_iff_modified_effective_szpiro hq hrq]
  constructor
  · rintro ⟨Ks, hKs, hsz⟩
    refine ⟨2 * Ks, by omega, fun a b c ha hb hsum hcop => ?_⟩
    have h1 := hsz a b c ha hb hsum hcop
    have hrad_le := (hband a b c ha hb hsum hcop).1
    have hpow : (radical (a * b * c)) ^ (6 * q) ≤ (2 * N a b c) ^ (6 * q) :=
      Nat.pow_le_pow_left hrad_le (6 * q)
    rw [Nat.mul_pow] at hpow
    have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left (Ks ^ (6 * q)) hpow)
    have hrearr : Ks ^ (6 * q) * (2 ^ (6 * q) * (N a b c) ^ (6 * q))
        = (2 * Ks) ^ (6 * q) * (N a b c) ^ (6 * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (Ks ^ (6 * q)) (2 ^ (6 * q)), ← Nat.mul_pow]
    rw [hrearr] at h2
    exact h2
  · rintro ⟨Ks, hKs, hsz⟩
    refine ⟨16 * Ks, by omega, fun a b c ha hb hsum hcop => ?_⟩
    have h1 := hsz a b c ha hb hsum hcop
    have hN_le := (hband a b c ha hb hsum hcop).2
    have hpow : (N a b c) ^ (6 * q) ≤ (16 * radical (a * b * c)) ^ (6 * q) :=
      Nat.pow_le_pow_left hN_le (6 * q)
    rw [Nat.mul_pow] at hpow
    have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left (Ks ^ (6 * q)) hpow)
    have hrearr : Ks ^ (6 * q) * (16 ^ (6 * q) * (radical (a * b * c)) ^ (6 * q))
        = (16 * Ks) ^ (6 * q) * (radical (a * b * c)) ^ (6 * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (Ks ^ (6 * q)) (16 ^ (6 * q)), ← Nat.mul_pow]
    rw [hrearr] at h2
    exact h2

end RuliadShtuka
