/-
  RuliadShtuka/FrobeniusUniqueness.lean
  Theorem 1 (Axiom O1 => Unique Prime Frobenius):
  Formalizes finite-resolution modular causal invariance in the arithmetic ruliad
  and proves that:
    1. A monomial branching degree d >= 1 commutes with addition mod p
       iff d = p^k for some k : Nat.
    2. The unique minimal nontrivial generator (d > 1) is d = p (Frob_p).
    3. Any polynomial rewrite rule P(T) = sum c_i T^i over F_p satisfying the
       coefficient identities of P(xy) = P(x)P(y), P(x+y) = P(x)+P(y), P(1) = 1
       in F_p[x, y] is uniquely a Frobenius power P(T) = T^{p^k} for a UNIQUE k.
    4. Over Z[x, y] (characteristic 0), BOTH monomial and full polynomial
       causal invariance force uniquely P(T) = T (degree d = 1, identity only).
-/
import RuliadShtuka.PrimeArith

namespace RuliadShtuka

/-- Helper: for `p ≥ 2`, `k ↦ p ^ k` is strictly monotone, hence injective. -/
theorem pow_strict_mono {p : Nat} (hp : 2 ≤ p) : ∀ {a b : Nat}, a < b → p ^ a < p ^ b := by
  intro a b h
  obtain ⟨d, hd⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  rw [hd, Nat.pow_add]
  have h1 : p ^ a < p ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < p ^ a := Nat.pow_pos (by omega)
    have h2 : p ^ a * 2 ≤ p ^ a * p := Nat.mul_le_mul_left (p ^ a) hp
    omega
  have h2 : 1 ≤ p ^ d := Nat.pow_pos (by omega)
  have h3 : p ^ (a + 1) ≤ p ^ (a + 1) * p ^ d := Nat.le_mul_of_pos_right _ h2
  omega

theorem pow_injective {p a b : Nat} (hp : 2 ≤ p) (h : p ^ a = p ^ b) : a = b := by
  by_cases hlt : a < b
  · have := pow_strict_mono hp hlt; omega
  · by_cases hgt : b < a
    · have := pow_strict_mono hp hgt; omega
    · omega

/-- Axiom (O1) for monomial branching degree `d`:
    `(x + y)^d = x^d + y^d` in `F_p[x, y]`, i.e., `d ≥ 1` and `p ∣ C(d, j)` for `1 ≤ j < d`. -/
def IsCausalInvariantModP (p d : Nat) : Prop :=
  1 ≤ d ∧ ∀ j : Nat, 1 ≤ j → j < d → p ∣ choose d j

/-- Forward direction: every Frobenius iterate `d = p^k` is causally invariant mod `p`. -/
theorem prime_pow_isCausalInvariantModP {p : Nat} (hp : IsPrime p) (k : Nat) :
    IsCausalInvariantModP p (p ^ k) := by
  refine ⟨Nat.pow_pos hp.pos, fun j hj1 hjlt => ?_⟩
  have habs : j * choose (p ^ k) j = p ^ k * choose (p ^ k - 1) (j - 1) := by
    have h1 := succ_mul_choose_succ (p ^ k - 1) (j - 1)
    have he1 : j - 1 + 1 = j := by omega
    have hpk_pos : 1 ≤ p ^ k := Nat.pow_pos hp.pos
    have he2 : p ^ k - 1 + 1 = p ^ k := by omega
    rw [he1, he2] at h1
    exact h1
  have hch_pos : 0 < choose (p ^ k) j := choose_pos (by omega)
  have hch2_pos : 0 < choose (p ^ k - 1) (j - 1) := choose_pos (by omega)
  have hv := congrArg (padicVal p) habs
  rw [padicVal_mul hp (by omega) hch_pos,
      padicVal_mul hp (Nat.pow_pos hp.pos) hch2_pos,
      padicVal_prime_pow hp.1] at hv
  have hvj_lt_k : padicVal p j < k := by
    by_cases hlt : padicVal p j < k
    · exact hlt
    · exfalso
      have hge : k ≤ padicVal p j := by omega
      have hpow_le : p ^ k ≤ p ^ padicVal p j := Nat.pow_le_pow_right hp.pos hge
      have hdv_le : p ^ padicVal p j ≤ j := Nat.le_of_dvd (by omega) (pow_padicVal_dvd p j (by omega))
      omega
  have hvch_pos : 1 ≤ padicVal p (choose (p ^ k) j) := by omega
  have hdv : p ^ 1 ∣ choose (p ^ k) j :=
    (pow_dvd_iff_le_padicVal hp.1 hch_pos).mpr hvch_pos
  simpa using hdv

/-- Theorem 1A (Exact Classification of Causal Invariance mod `p`):
    A degree `d` satisfies `(x + y)^d ≡ x^d + y^d (mod p)` iff `d = p^k`. -/
theorem causalInvariantModP_iff_prime_pow {p d : Nat} (hp : IsPrime p) :
    IsCausalInvariantModP p d ↔ ∃ k : Nat, d = p ^ k := by
  constructor
  · intro ⟨hd1, hdiv⟩
    have hd_pos : 0 < d := by omega
    have hpk_dvd := pow_padicVal_dvd p d hd_pos
    have hnot_succ := not_pow_succ_padicVal_dvd (n := d) hp.1 hd_pos
    generalize padicVal p d = a at hpk_dvd hnot_succ
    rcases hpk_dvd with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      cases m with
      | zero => rw [Nat.mul_zero] at hm; omega
      | succ _ => omega
    have hp_nd_m : ¬ (p ∣ m) := by
      intro h
      rcases h with ⟨r, hr⟩
      apply hnot_succ
      refine ⟨r, ?_⟩
      rw [hm, hr, Nat.pow_succ, Nat.mul_assoc]
    by_cases hm1 : m = 1
    · refine ⟨a, ?_⟩
      rw [hm, hm1, Nat.mul_one]
    · exfalso
      have hm2 : 2 ≤ m := by omega
      have hpa_pos : 1 ≤ p ^ a := Nat.pow_pos hp.pos
      have hpa_lt : p ^ a < d := by
        have h2 : p ^ a * 2 ≤ p ^ a * m := Nat.mul_le_mul_left (p ^ a) hm2
        omega
      have hbad : p ∣ choose d (p ^ a) := hdiv (p ^ a) hpa_pos hpa_lt
      rw [hm] at hbad
      exact not_prime_dvd_choose_pow_mul hp hm_pos hp_nd_m hbad
  · rintro ⟨k, rfl⟩
    exact prime_pow_isCausalInvariantModP hp k

/-- Theorem 1B (Uniqueness of Frobenius as the Minimal Nontrivial Generator):
    Among all degrees `d > 1` satisfying modular causal invariance mod `p`,
    `d = p` (Frobenius) is the UNIQUE minimum. -/
theorem frobenius_unique_minimal_generator {p : Nat} (hp : IsPrime p) :
    (1 < p ∧ IsCausalInvariantModP p p) ∧
    (∀ d : Nat, 1 < d → IsCausalInvariantModP p d → p ≤ d) ∧
    (∀ d : Nat, (1 < d ∧ IsCausalInvariantModP p d ∧
        (∀ d' : Nat, 1 < d' → IsCausalInvariantModP p d' → d ≤ d')) → d = p) := by
  have hp_ci : IsCausalInvariantModP p p := by
    simpa [Nat.pow_one] using prime_pow_isCausalInvariantModP hp 1
  have hmin : ∀ d : Nat, 1 < d → IsCausalInvariantModP p d → p ≤ d := by
    intro d hd1 hci
    rcases (causalInvariantModP_iff_prime_pow hp).mp hci with ⟨k, rfl⟩
    cases k with
    | zero => simp at hd1
    | succ k' =>
      have : p ^ 1 ≤ p ^ (k' + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      simpa using this
  refine ⟨⟨by have := hp.1; omega, hp_ci⟩, hmin, ?_⟩
  intro d ⟨hd1, hci, hleast⟩
  have h1 : p ≤ d := hmin d hd1 hci
  have h2 : d ≤ p := hleast p (by have := hp.1; omega) hp_ci
  omega

/-- Strong Polynomial Form of Axiom (O1) over `F_p[T]`:
    Coefficient-comparison formulation of a formal power/polynomial rule `P(T) = ∑ c_i T^i`
    (`0 ≤ c_i < p`) satisfying `P(xy) = P(x)P(y)`, `P(x+y) = P(x)+P(y)`, `P(1) = 1`
    in `F_p[x, y]` (no degree bound required!). -/
structure CausalPolyRuleModP (p : Nat) where
  coeff : Nat → Nat
  coeff_lt : ∀ i, coeff i < p
  /-- `P(xy) = P(x)P(y)` off-diagonal monomials `x^i y^j` (`i ≠ j`) vanish mod `p`. -/
  mul_offdiag : ∀ i j, i ≠ j → p ∣ coeff i * coeff j
  /-- `P(xy) = P(x)P(y)` diagonal monomials `x^i y^i` satisfy `c_i^2 ≡ c_i (mod p)`. -/
  mul_diag : ∀ i, p ∣ coeff i * coeff i - coeff i
  /-- `P(1) = 1` in `F_p` implies at least one coefficient is nonzero. -/
  exists_nonzero : ∃ d, coeff d ≠ 0
  /-- `P(0) = 0` from `P(0 + 0) = P(0) + P(0)`. -/
  const_zero : coeff 0 = 0
  /-- `P(x + y) = P(x) + P(y)` forces every cross term `c_d * C(d, j)` (`1 ≤ j < d`) to vanish mod `p`. -/
  add_cross : ∀ d j, 1 ≤ j → j < d → p ∣ coeff d * choose d j

/-- Theorem 1C (Full Polynomial Uniqueness with Explicit `∃! k`):
    Every rule `P(T)` satisfying `CausalPolyRuleModP p` is UNIQUELY `P(T) = T^{p^k}`
    for a UNIQUE exponent `k : Nat`. -/
theorem poly_causal_invariant_mod_p_unique {p : Nat} (hp : IsPrime p) (P : CausalPolyRuleModP p) :
    ∃ k : Nat,
      P.coeff (p ^ k) = 1 ∧
      (∀ i : Nat, i ≠ p ^ k → P.coeff i = 0) ∧
      (∀ k' : Nat, P.coeff (p ^ k') = 1 → k' = k) := by
  rcases P.exists_nonzero with ⟨d, hd_nz⟩
  have hzero_other : ∀ i : Nat, i ≠ d → P.coeff i = 0 := by
    intro i hne
    have hdv : p ∣ P.coeff i * P.coeff d := P.mul_offdiag i d hne
    rcases hp.dvd_mul hdv with hi | hd'
    · have hlt := P.coeff_lt i
      by_cases hi0 : P.coeff i = 0
      · exact hi0
      · have := Nat.le_of_dvd (by omega) hi
        omega
    · have hlt := P.coeff_lt d
      have := Nat.le_of_dvd (by omega) hd'
      omega
  have hcd_one : P.coeff d = 1 := by
    have hlt := P.coeff_lt d
    have hdv : p ∣ P.coeff d * P.coeff d - P.coeff d := P.mul_diag d
    have hfac : P.coeff d * P.coeff d - P.coeff d = P.coeff d * (P.coeff d - 1) := by
      have : P.coeff d * (P.coeff d - 1) + P.coeff d = P.coeff d * P.coeff d := by
        calc
          P.coeff d * (P.coeff d - 1) + P.coeff d
              = P.coeff d * (P.coeff d - 1) + P.coeff d * 1 := by rw [Nat.mul_one]
          _ = P.coeff d * (P.coeff d - 1 + 1) := by rw [← Nat.mul_add]
          _ = P.coeff d * P.coeff d := by
              have : P.coeff d - 1 + 1 = P.coeff d := by omega
              rw [this]
      omega
    rw [hfac] at hdv
    rcases hp.dvd_mul hdv with hd' | hsub
    · have := Nat.le_of_dvd (by omega) hd'
      omega
    · by_cases h1 : P.coeff d = 1
      · exact h1
      · have hpos : 0 < P.coeff d - 1 := by omega
        have := Nat.le_of_dvd hpos hsub
        omega
  have hd_ge1 : 1 ≤ d := by
    by_cases h0 : d = 0
    · subst h0; rw [P.const_zero] at hcd_one; omega
    · omega
  have hci : IsCausalInvariantModP p d := by
    refine ⟨hd_ge1, fun j hj1 hjd => ?_⟩
    have h := P.add_cross d j hj1 hjd
    rw [hcd_one, Nat.one_mul] at h
    exact h
  rcases (causalInvariantModP_iff_prime_pow hp).mp hci with ⟨k, rfl⟩
  refine ⟨k, hcd_one, hzero_other, ?_⟩
  intro k' hk'
  by_cases heq : p ^ k' = p ^ k
  · exact pow_injective hp.1 heq
  · exfalso
    have hz := hzero_other (p ^ k') heq
    omega

/-- Theorem 1D.1 (Characteristic-0 Monomial Triviality):
    Over `Z[x, y]`, `(x + y)^d = x^d + y^d` (all middle binomial coefficients vanish)
    forces `d = 1`. -/
theorem char_zero_causal_invariant_unique_id {d : Nat} (hd1 : 1 ≤ d)
    (hvanish : ∀ j : Nat, 1 ≤ j → j < d → choose d j = 0) : d = 1 := by
  by_cases h1 : d = 1
  · exact h1
  · exfalso
    have h := hvanish 1 (by omega) (by omega)
    rw [choose_one_right] at h
    omega

/-- Full Polynomial Form of Axiom (O1) over `Z[T]` (Characteristic 0):
    Coefficient-comparison formulation of `P(T) = ∑ c_i T^i ∈ Z[T]` satisfying
    `P(xy) = P(x)P(y)`, `P(x+y) = P(x)+P(y)`, `P(1) = 1` in `Z[x, y]`. -/
structure CausalPolyRuleCharZero where
  coeff : Nat → Int
  mul_offdiag : ∀ i j, i ≠ j → coeff i * coeff j = 0
  mul_diag : ∀ i, coeff i * coeff i = coeff i
  exists_nonzero : ∃ d, coeff d ≠ 0
  const_zero : coeff 0 = 0
  add_cross : ∀ d j, 1 ≤ j → j < d → coeff d * (choose d j : Int) = 0

/-- Theorem 1D.2 (Full Characteristic-0 Polynomial Uniqueness):
    Every polynomial rule `P(T) ∈ Z[T]` satisfying universal multiplicative and
    additive causal invariance in `Z[x, y]` is UNIQUELY the identity `P(T) = T`
    (`coeff 1 = 1` and `coeff i = 0` for all `i ≠ 1`). -/
theorem poly_causal_invariant_char_zero_unique (P : CausalPolyRuleCharZero) :
    P.coeff 1 = 1 ∧ ∀ i : Nat, i ≠ 1 → P.coeff i = 0 := by
  rcases P.exists_nonzero with ⟨d, hd_nz⟩
  have hzero_other : ∀ i : Nat, i ≠ d → P.coeff i = 0 := by
    intro i hne
    have h := P.mul_offdiag i d hne
    rcases Int.mul_eq_zero.mp h with hi | hd'
    · exact hi
    · exact False.elim (hd_nz hd')
  have hcd_one : P.coeff d = 1 := by
    have h := P.mul_diag d
    have h0 : P.coeff d * (P.coeff d - 1) = 0 := by
      rw [Int.mul_sub, Int.mul_one, h, Int.sub_self]
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · exact False.elim (hd_nz h1)
    · omega
  have hd_ge1 : 1 ≤ d := by
    by_cases h0 : d = 0
    · subst h0; rw [P.const_zero] at hcd_one; omega
    · omega
  have hd_eq1 : d = 1 := by
    apply char_zero_causal_invariant_unique_id hd_ge1
    intro j hj1 hjd
    have h := P.add_cross d j hj1 hjd
    rw [hcd_one, Int.one_mul] at h
    omega
  subst hd_eq1
  exact ⟨hcd_one, hzero_other⟩

end RuliadShtuka
