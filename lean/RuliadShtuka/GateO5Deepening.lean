/-
  RuliadShtuka/GateO5Deepening.lean
  Deepening Gate (O5):
    - Theorem 10A (`linear_combo_wronskian_violates_gate_O5`):
      Rules out UNCONDITIONALLY any fixed signed Z-linear combination
        `L(a, b) = ∑_{(p, c_p) ∈ terms} c_p * η_p(a, b)`
      of `m = 1` local odd-prime log-Wronskians `η_p` over ANY non-empty finite set of distinct
      odd primes `p` with nonzero integer coefficients `c_p ∈ Z \ {0}`: even allowing arbitrary
      signed cancellation across finitely many local Frobenius fibers, the largest prime `p_max`
      dominates asymptotically (`c ≤ p_max * |L(1, b)|`) and strictly violates Gate (O5) for
      EVERY `K ∈ Nat` and EVERY rational exponent `r / q < 1` (`1 ≤ q, r < q`)!
    - Theorem 10B (`frey_c4_sandwich`, `gate_O5_implies_effective_szpiro`,
                   `gate_O5_universal_iff_modified_effective_szpiro`):
      Connects Gate (O5) directly to the Frey–Hellegouarch elliptic curve
      `E_{a,b} : y^2 = x(x - a)(x + b)` via its normalized algebraic Weierstrass invariants
      `freyC4 a b = a^2 + a*b + b^2` (`c_4(E_{a,b})/16`), `freyDisc a b c = (a*b*c)^2`
      (`Δ(E_{a,b})/16`), and `rad(abc)`:
        1. Proves the exact sandwich `3 * c^2 ≤ 4 * freyC4 a b ≤ 4 * c^2` and `freyDisc ≤ c^6`,
        2. Proves Gate (O5) implies BOTH Frey–Hellegouarch Effective Szpiro and Frey–Hellegouarch
           Modified Effective Szpiro (for `(freyC4, freyDisc, rad(abc))`),
        3. Proves uniform Gate (O5) is STRICTLY LOGICALLY EQUIVALENT (⟺) to uniform
           Frey–Hellegouarch Modified Effective Szpiro (explicit constant factor `2` via
           `c^6 ≤ 2^6 * freyC4^3`; distinct from general minimal-discriminant/conductor Szpiro
           over all elliptic curves `E / Q`).
-/
import RuliadShtuka.GateO5NoGo

namespace RuliadShtuka

/-! ### Part A: Unconditional Signed Finite-Prime Linear-Combination Gate (O5) No-Go -/

/-- Fixed signed `Z`-linear combination `∑_{(p, c_p) ∈ terms} c_p * η_p(a, b)` of local
    odd-prime Frobenius log-Wronskians `η_p(a, b) = (a^(p - 1) - b^(p - 1)) / p`. -/
def linearComboWronskian : List (Nat × Int) → Nat → Nat → Int
  | [], _, _ => 0
  | (p, cp) :: rest, a, b => cp * iteratedFrobWronskian p 1 a b + linearComboWronskian rest a b

/-- Sum of absolute values of integer coefficients `∑ |c_p|`. -/
def coeffAbsSum : List (Nat × Int) → Nat
  | [] => 0
  | (_, cp) :: rest => cp.natAbs + coeffAbsSum rest

/-- Pairwise distinct first coordinates (`primes`) in a term list. -/
def PairwiseDistinctPrimes : List (Nat × Int) → Prop
  | [] => True
  | (p, _) :: rest => (∀ t ∈ rest, p ≠ t.1) ∧ PairwiseDistinctPrimes rest

/-- Extract the strictly largest prime `(pMax, cMax)` from any non-empty term list with
    pairwise-distinct primes, preserving `linearComboWronskian` identically! -/
theorem extract_max_prime_clean :
    ∀ (terms : List (Nat × Int)),
      terms ≠ [] →
      (∀ t ∈ terms, IsPrime t.1 ∧ t.1 % 2 = 1 ∧ t.2 ≠ 0) →
      PairwiseDistinctPrimes terms →
      ∃ (pMax : Nat) (cMax : Int) (lower : List (Nat × Int)),
        IsPrime pMax ∧ pMax % 2 = 1 ∧ cMax ≠ 0 ∧
        (pMax, cMax) ∈ terms ∧
        (∀ t ∈ terms, t.1 ≤ pMax) ∧
        (∀ t ∈ lower, t ∈ terms ∧ IsPrime t.1 ∧ t.1 % 2 = 1 ∧ t.1 < pMax) ∧
        (∀ a b : Nat, linearComboWronskian terms a b
          = cMax * iteratedFrobWronskian pMax 1 a b + linearComboWronskian lower a b) := by
  intro terms
  induction terms with
  | nil => intro h; exact absurd rfl h
  | cons hd tl ih =>
    rcases hd with ⟨p, cp⟩
    intro _ hall hpair
    have ⟨hp_prime, hp_odd, hcp_nz⟩ := hall (p, cp) (List.mem_cons_self ..)
    cases tl with
    | nil =>
      refine ⟨p, cp, [], hp_prime, hp_odd, hcp_nz, List.mem_cons_self .., ?_, ?_, ?_⟩
      · intro t ht; cases ht with | head => exact Nat.le_refl p | tail _ h => cases h
      · intro t ht; cases ht
      · intro a b; simp [linearComboWronskian]
    | cons hd2 tl2 =>
      have htl_ne : (hd2 :: tl2) ≠ [] := by intro h; cases h
      have htl_all : ∀ t ∈ (hd2 :: tl2), IsPrime t.1 ∧ t.1 % 2 = 1 ∧ t.2 ≠ 0 :=
        fun t ht => hall t (List.mem_cons_of_mem (p, cp) ht)
      rcases hpair with ⟨hdist_p, hpair_tl⟩
      rcases ih htl_ne htl_all hpair_tl with ⟨pM, cM, low, hpM, hpM_odd, hcM_nz, hmemM, hleM, hlow, heq_tl⟩
      have hp_ne_pM : p ≠ pM := hdist_p (pM, cM) hmemM
      by_cases hgt : pM < p
      · refine ⟨p, cp, hd2 :: tl2, hp_prime, hp_odd, hcp_nz, List.mem_cons_self .., ?_, ?_, ?_⟩
        · intro t ht
          cases ht with
          | head => exact Nat.le_refl p
          | tail _ hmem => have := hleM t hmem; omega
        · intro t ht
          have ⟨ht_pr, ht_odd, _⟩ := htl_all t ht
          have := hleM t ht
          exact ⟨List.mem_cons_of_mem (p, cp) ht, ht_pr, ht_odd, by omega⟩
        · intro a b; rfl
      · have hp_lt_pM : p < pM := by omega
        refine ⟨pM, cM, (p, cp) :: low, hpM, hpM_odd, hcM_nz, List.mem_cons_of_mem (p, cp) hmemM, ?_, ?_, ?_⟩
        · intro t ht
          cases ht with
          | head => omega
          | tail _ hmem => exact hleM t hmem
        · intro t ht
          cases ht with
          | head => exact ⟨List.mem_cons_self .., hp_prime, hp_odd, hp_lt_pM⟩
          | tail _ hmem_low =>
            have ⟨h1, h2, h3, h4⟩ := hlow t hmem_low
            exact ⟨List.mem_cons_of_mem (p, cp) h1, h2, h3, h4⟩
        · intro a b
          change cp * iteratedFrobWronskian p 1 a b + linearComboWronskian (hd2 :: tl2) a b
               = cM * iteratedFrobWronskian pM 1 a b + (cp * iteratedFrobWronskian p 1 a b + linearComboWronskian low a b)
          rw [heq_tl a b]
          omega

/-- Theorem 10A (Unconditional Signed Finite-Prime Linear-Combination Gate (O5) No-Go):
    For ANY non-empty finite list `terms` of `(p, c_p)` with pairwise-distinct odd primes `p`
    and nonzero integer coefficients `c_p ∈ Z \ {0}`, EVERY `K ∈ Nat`, and EVERY sub-linear
    exponent `r / q < 1` (`1 ≤ q, r < q`), there exists a coprime positive triple `a + b = c`
    (`a ≠ b`) on which EVERY local `η_p(a, b) ∈ Z` is an exact integer, yet the signed linear
    combination `L(a, b) = ∑ c_p * η_p(a, b)` STRICTLY VIOLATES Gate (O5):
      `¬ (|L(a, b)|^q ≤ K^q * c^r)`. -/
theorem linear_combo_wronskian_violates_gate_O5 {terms : List (Nat × Int)}
    (hne_terms : terms ≠ [])
    (hall_terms : ∀ t ∈ terms, IsPrime t.1 ∧ t.1 % 2 = 1 ∧ t.2 ≠ 0)
    (hdistinct : PairwiseDistinctPrimes terms)
    {K q r : Nat} (hq : 1 ≤ q) (hrq : r < q) :
    ∃ a b c : Nat,
      0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = c ∧
      Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 ∧
      (∀ t ∈ terms, (t.1 : Int) ∣ ((a : Int) ^ (t.1 - 1) - (b : Int) ^ (t.1 - 1))) ∧
      ¬ ((linearComboWronskian terms a b).natAbs ^ q ≤ K ^ q * c ^ r) := by
  rcases extract_max_prime_clean terms hne_terms hall_terms hdistinct with
    ⟨pMax, cMax, lower, hpMax, hpMax_odd, hcMax_nz, hmemMax, _, hlow, hdecomp⟩
  let ps := terms.map Prod.fst
  let P := listProd ps
  have hP_pos : 0 < P :=
    listProd_pos (fun p hp => by
      rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
      exact (hall_terms t ht).1.pos)
  have hP_ge3 : 3 ≤ P := by
    have hpMax_mem : pMax ∈ ps := List.mem_map.mpr ⟨(pMax, cMax), hmemMax, rfl⟩
    have hdvd : pMax ∣ P := mem_dvd_listProd hpMax_mem
    have hle := Nat.le_of_dvd hP_pos hdvd
    have := hpMax.1
    omega
  let B := pMax * K
  let S := coeffAbsSum lower
  let M := B ^ q + pMax * S + 4
  let a := 1
  let b := P * M + 1
  let c := b + 1
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hne : a ≠ b := by
    have : 3 * 4 ≤ P * M := Nat.mul_le_mul hP_ge3 (by omega)
    omega
  have hsum : a + b = c := by omega
  have hgcd_ab : Nat.gcd a b = 1 := Nat.gcd_one_left b
  have hgcd_ac : Nat.gcd a c = 1 := Nat.gcd_one_left c
  have hgcd_bc : Nat.gcd b c = 1 := by
    have : Nat.gcd b (b + 1) = Nat.gcd b 1 := by simp [Nat.add_comm]
    rw [this, Nat.gcd_one_right]
  have hall_dvd : ∀ t ∈ terms, (t.1 : Int) ∣ ((a : Int) ^ (t.1 - 1) - (b : Int) ^ (t.1 - 1)) := by
    intro t ht
    have ⟨ht_pr, _, _⟩ := hall_terms t ht
    have ht2 := ht_pr.1
    have hna : ¬ (t.1 ∣ a) := by
      intro ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k =>
        have := Nat.mul_le_mul ht2 (show 1 ≤ k + 1 by omega)
        omega
    have hnb : ¬ (t.1 ∣ b) := by
      have ht_mem : t.1 ∈ ps := List.mem_map.mpr ⟨t, ht, rfl⟩
      rcases mem_dvd_listProd ht_mem with ⟨u, hu⟩
      intro ⟨k, hk⟩
      have hmod0 : b % t.1 = 0 := by rw [hk, Nat.mul_mod_right]
      have hmod1 : b % t.1 = 1 := by
        change (listProd ps * M + 1) % t.1 = 1
        rw [hu, Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht2]
      omega
    have h1 := (iterated_frob_wronskian_exact ht_pr (m := 1) (by omega) hna hnb).1
    simpa [Nat.pow_one] using h1
  refine ⟨a, b, c, ha, hb, hne, hsum, hgcd_ab, hgcd_ac, hgcd_bc, hall_dvd, ?_⟩
  intro hle
  -- Bound the lower tail `L_low` by `S * b^(pMax - 3)`
  have hlow_bd : (linearComboWronskian lower 1 b).natAbs ≤ S * b ^ (pMax - 3) := by
    -- Inline clean proof using `hpMax_odd`!
    have hlow_aux : ∀ (l : List (Nat × Int)),
        (∀ t ∈ l, IsPrime t.1 ∧ t.1 % 2 = 1 ∧ t.1 < pMax) →
        (∀ t ∈ l, (t.1 : Int) ∣ ((1 : Int) ^ (t.1 - 1) - (b : Int) ^ (t.1 - 1))) →
        (linearComboWronskian l 1 b).natAbs ≤ coeffAbsSum l * b ^ (pMax - 3) := by
      intro l
      induction l with
      | nil => intro _ _; simp [linearComboWronskian, coeffAbsSum]
      | cons hd tl ih =>
        rcases hd with ⟨p, cp⟩
        intro hl hdl
        have ⟨hp_pr, hp_odd, hp_lt⟩ := hl (p, cp) (List.mem_cons_self ..)
        have htl_b := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
                         (fun t ht => hdl t (List.mem_cons_of_mem _ ht))
        have hp_dvd := hdl (p, cp) (List.mem_cons_self ..)
        have hexact : (p : Int) * iteratedFrobWronskian p 1 1 b = (1 : Int) ^ (p - 1) - (b : Int) ^ (p - 1) := by
          unfold iteratedFrobWronskian; simp only [Nat.pow_one]
          exact Int.mul_ediv_cancel' hp_dvd
        have hnat_eta : p * (iteratedFrobWronskian p 1 1 b).natAbs = b ^ (p - 1) - 1 := by
          have h1 : ((1 : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs = b ^ (p - 1) - 1 := by
            rw [show (1 : Int) = ((1 : Nat) : Int) from rfl,
                int_pow_sub_natAbs_comm, int_pow_sub_natAbs_of_ge (by omega : 1 ≤ b), Nat.one_pow]
          have h2 := congrArg Int.natAbs hexact
          rw [Int.natAbs_mul, Int.natAbs_natCast, h1] at h2
          exact h2
        have heta_le_bp : (iteratedFrobWronskian p 1 1 b).natAbs ≤ b ^ (p - 1) := by
          have hp1 : 1 ≤ p := by have := hp_pr.1; omega
          have := Nat.mul_le_mul_right (iteratedFrobWronskian p 1 1 b).natAbs hp1
          omega
        have hexp_le : p - 1 ≤ pMax - 3 := by omega
        have hbp_le : b ^ (p - 1) ≤ b ^ (pMax - 3) := Nat.pow_le_pow_right (by omega) hexp_le
        have hterm_le : (cp * iteratedFrobWronskian p 1 1 b).natAbs ≤ cp.natAbs * b ^ (pMax - 3) := by
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul_left cp.natAbs (Nat.le_trans heta_le_bp hbp_le)
        simp only [linearComboWronskian, coeffAbsSum]
        have htri := Int.natAbs_add_le (cp * iteratedFrobWronskian p 1 1 b) (linearComboWronskian tl 1 b)
        rw [Nat.add_mul]
        omega
    exact hlow_aux lower (fun t ht => let ⟨_, h1, h2, h3⟩ := hlow t ht; ⟨h1, h2, h3⟩)
                         (fun t ht => hall_dvd t (hlow t ht).1)
  -- Leading term magnitude: `pMax * |cMax * η_{pMax}(1, b)| ≥ b^(pMax - 1) - 1`
  have hpMax_dvd := hall_dvd (pMax, cMax) hmemMax
  have hexact_max : (pMax : Int) * iteratedFrobWronskian pMax 1 1 b
      = (1 : Int) ^ (pMax - 1) - (b : Int) ^ (pMax - 1) := by
    unfold iteratedFrobWronskian; simp only [Nat.pow_one]
    exact Int.mul_ediv_cancel' hpMax_dvd
  have hlead_nat : pMax * (iteratedFrobWronskian pMax 1 1 b).natAbs = b ^ (pMax - 1) - 1 := by
    have h1 : ((1 : Int) ^ (pMax - 1) - (b : Int) ^ (pMax - 1)).natAbs = b ^ (pMax - 1) - 1 := by
      rw [show (1 : Int) = ((1 : Nat) : Int) from rfl,
          int_pow_sub_natAbs_comm, int_pow_sub_natAbs_of_ge (by omega : 1 ≤ b), Nat.one_pow]
    have h2 := congrArg Int.natAbs hexact_max
    rw [Int.natAbs_mul, Int.natAbs_natCast, h1] at h2
    exact h2
  have hcMax_ge1 : 1 ≤ cMax.natAbs := by
    by_cases h0 : cMax.natAbs = 0
    · exfalso; exact hcMax_nz (Int.natAbs_eq_zero.mp h0)
    · omega
  have hlead_ge : b ^ (pMax - 1) - 1 ≤ pMax * (cMax * iteratedFrobWronskian pMax 1 1 b).natAbs := by
    rw [Int.natAbs_mul, ← Nat.mul_assoc, Nat.mul_comm pMax cMax.natAbs, Nat.mul_assoc, hlead_nat]
    have := Nat.mul_le_mul_right (b ^ (pMax - 1) - 1) hcMax_ge1
    omega
  -- Reverse triangle inequality: `|lead| ≤ |lead + low| + |low|`!
  have hrev_tri : (cMax * iteratedFrobWronskian pMax 1 1 b).natAbs
      ≤ (linearComboWronskian terms 1 b).natAbs + (linearComboWronskian lower 1 b).natAbs := by
    have h1 : cMax * iteratedFrobWronskian pMax 1 1 b
        = linearComboWronskian terms 1 b + -(linearComboWronskian lower 1 b) := by
      rw [hdecomp 1 b]; omega
    have h2 := Int.natAbs_add_le (linearComboWronskian terms 1 b) (-(linearComboWronskian lower 1 b))
    rw [← h1, Int.natAbs_neg] at h2
    exact h2
  have hpMax_L_ge : b ^ (pMax - 1) - 1 ≤ pMax * (linearComboWronskian terms 1 b).natAbs + pMax * (S * b ^ (pMax - 3)) := by
    have h1 := Nat.mul_le_mul_left pMax hrev_tri
    rw [Nat.mul_add] at h1
    have h2 := Nat.mul_le_mul_left pMax hlow_bd
    omega
  -- Show `b^(pMax - 1) - 1 ≥ c + pMax * S * b^(pMax - 3)`!
  have hpMax3 : 3 ≤ pMax := by have := hpMax.1; omega
  have hexp_split : pMax - 1 = (pMax - 3) + 2 := by omega
  have hbp3_ge1 : 1 ≤ b ^ (pMax - 3) := Nat.one_le_pow _ b hb
  have hb_ge_M : M ≤ b := by
    have : 3 * M ≤ P * M := Nat.mul_le_mul_right M hP_ge3
    omega
  have hb2_ge : pMax * S + c + 1 ≤ b ^ 2 := by
    have h1 : (pMax * S + 4) * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    rw [Nat.add_mul] at h1
    have h2 : pMax * S * 1 ≤ pMax * S * b := Nat.mul_le_mul_left (pMax * S) hb
    have hb2_eq : b ^ 2 = b * b := by rw [Nat.pow_succ, Nat.pow_one]
    omega
  have hmul_bp3 : (pMax * S + c + 1) * b ^ (pMax - 3) ≤ b ^ (pMax - 1) := by
    rw [hexp_split, Nat.pow_add, Nat.mul_comm (b ^ (pMax - 3)) (b ^ 2)]
    exact Nat.mul_le_mul_right _ hb2_ge
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hmul_bp3
  have hc_le_cb : c * 1 ≤ c * b ^ (pMax - 3) := Nat.mul_le_mul_left c hbp3_ge1
  have hmul_assoc : pMax * (S * b ^ (pMax - 3)) = pMax * S * b ^ (pMax - 3) := (Nat.mul_assoc _ _ _).symm
  have hc_le_pL : c ≤ pMax * (linearComboWronskian terms 1 b).natAbs := by
    omega
  -- Derive `c ≤ B^q`, contradicting `c = P * (B^q + pMax * S + 4) + 2 > B^q`!
  have hcq_le : c ^ q ≤ B ^ q * c ^ r := by
    calc
      c ^ q ≤ (pMax * (linearComboWronskian terms 1 b).natAbs) ^ q := Nat.pow_le_pow_left hc_le_pL q
      _ = pMax ^ q * (linearComboWronskian terms 1 b).natAbs ^ q := Nat.mul_pow _ _ _
      _ ≤ pMax ^ q * (K ^ q * c ^ r) := Nat.mul_le_mul_left _ hle
      _ = (pMax ^ q * K ^ q) * c ^ r := (Nat.mul_assoc _ _ _).symm
      _ = B ^ q * c ^ r := by rw [← Nat.mul_pow]
  have hc_le_Bq : c ≤ B ^ q := nat_le_of_pow_le_mul_pow (by omega) hq hrq hcq_le
  omega

/-! ### Part B: Frey–Hellegouarch Elliptic Curve & Gate (O5) ⟺ Modified Effective Szpiro -/

/-- Normalized Frey–Hellegouarch Weierstrass invariant `c_4(E_{a,b}) / 16 = a^2 + a*b + b^2`. -/
def freyC4 (a b : Nat) : Nat := a ^ 2 + a * b + b ^ 2

/-- Normalized Frey–Hellegouarch discriminant `Δ(E_{a,b}) / 16 = (a * b * c)^2`. -/
def freyDisc (a b c : Nat) : Nat := (a * b * c) ^ 2

/-- Exact Frey–Hellegouarch invariant sandwich for EVERY `a + b = c`:
      `3 * c^2 ≤ 4 * freyC4 a b ≤ 4 * c^2`,  `c^6 ≤ 2^6 * (freyC4 a b)^3`,
      and `freyDisc a b c ≤ c^6`. -/
theorem frey_c4_sandwich {a b c : Nat} (hsum : a + b = c) :
    3 * c ^ 2 ≤ 4 * freyC4 a b ∧
    freyC4 a b ≤ c ^ 2 ∧
    c ^ 6 ≤ 2 ^ 6 * (freyC4 a b) ^ 3 ∧
    freyDisc a b c ≤ c ^ 6 := by
  have hc2 : c ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by
    rw [← hsum, Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : a * a = a ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    have h2 : b * b = b ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    have h3 : b * a = a * b := Nat.mul_comm b a
    omega
  have hlower : 3 * c ^ 2 ≤ 4 * freyC4 a b := by
    unfold freyC4
    have hsq_nn : (0 : Int) ≤ ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) := by
      by_cases h : (a : Int) - (b : Int) ≥ 0
      · exact Int.mul_nonneg h h
      · have hneg : 0 ≤ -((a : Int) - (b : Int)) := by omega
        have := Int.mul_nonneg hneg hneg
        rw [Int.neg_mul_neg] at this; exact this
    have hexp : ((a : Int) - (b : Int)) * ((a : Int) - (b : Int))
        = (a : Int) ^ 2 - 2 * ((a : Int) * (b : Int)) + (b : Int) ^ 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b : Int) (a : Int)]
      have h1 : (a : Int) * (a : Int) = (a : Int) ^ 2 := by rw [Int.pow_succ, Int.pow_one]
      have h2 : (b : Int) * (b : Int) = (b : Int) ^ 2 := by rw [Int.pow_succ, Int.pow_one]
      omega
    have hcast : ((a ^ 2 : Nat) : Int) + ((b ^ 2 : Nat) : Int) ≥ 2 * ((a * b : Nat) : Int) := by
      simp only [Int.natCast_pow, Int.natCast_mul]
      omega
    omega
  have hupper : freyC4 a b ≤ c ^ 2 := by unfold freyC4; omega
  have hcube : c ^ 6 ≤ 2 ^ 6 * (freyC4 a b) ^ 3 := by
    have h3 : (3 * c ^ 2) ^ 3 ≤ (4 * freyC4 a b) ^ 3 := Nat.pow_le_pow_left hlower 3
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at h3
    have h27 : 3 ^ 3 = 27 := rfl
    have h64 : 4 ^ 3 = 2 ^ 6 := rfl
    have h6 : 2 * 3 = 6 := rfl
    rw [h27, h64, h6] at h3
    omega
  have hdisc : freyDisc a b c ≤ c ^ 6 := by
    unfold freyDisc
    have habc : a * b * c ≤ c ^ 3 := by
      have ha : a ≤ c := by omega
      have hb : b ≤ c := by omega
      have h1 : a * b ≤ c * c := Nat.mul_le_mul ha hb
      have h2 : a * b * c ≤ c * c * c := Nat.mul_le_mul_right c h1
      have hc3 : c ^ 3 = c * c * c := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      omega
    have hsq := Nat.pow_le_pow_left habc 2
    rw [← Nat.pow_mul] at hsq
    exact hsq
  exact ⟨hlower, hupper, hcube, hdisc⟩

/-- Helper: `x^6 ≤ y^6 → x ≤ y` on `Nat`. -/
theorem nat_le_of_pow6_le {x y : Nat} (h : x ^ 6 ≤ y ^ 6) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have hlt : y + 1 ≤ x := by omega
    have hpow : (y + 1) ^ 6 ≤ x ^ 6 := Nat.pow_le_pow_left hlt 6
    have hgt : y ^ 6 < (y + 1) ^ 6 := by
      have hstep : ∀ k : Nat, y ^ (k + 1) < (y + 1) ^ (k + 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.pow_succ y (k + 1), Nat.pow_succ (y + 1) (k + 1)]
          have h1 : y ^ (k + 1) * y ≤ (y + 1) ^ (k + 1) * y := Nat.mul_le_mul_right y (Nat.le_of_lt ih)
          have h2 : (y + 1) ^ (k + 1) * (y + 1) = (y + 1) ^ (k + 1) * y + (y + 1) ^ (k + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          have hpos : 1 ≤ (y + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
          omega
      exact hstep 5
    omega

/-- Theorem 10B.1 (Gate O5 Implies Frey–Hellegouarch Effective Szpiro & Modified Effective Szpiro):
    On ANY coprime positive triple `a + b = c`, if Gate (O5) holds with parameters `(K, q, r)`
    (`1 ≤ K, 1 ≤ q, r < q`), then BOTH normalized Frey–Hellegouarch Szpiro inequalities hold:
      1. Frey–Hellegouarch Effective Szpiro: `(freyDisc a b c)^(q - r) ≤ K^(6*q) * (rad(abc))^(6*q)`,
      2. Frey–Hellegouarch Modified Effective Szpiro: `(freyC4 a b)^(3*(q - r)) ≤ K^(6*q) * (rad(abc))^(6*q)`. -/
theorem gate_O5_implies_effective_szpiro {a b c K q r : Nat}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hcop : Nat.gcd a b = 1) (hK : 1 ≤ K) (hq : 1 ≤ q) (hrq : r < q)
    (hgate : ∃ (N : Int) (D : Nat), N ≠ 0 ∧ 0 < D ∧ GluedKS1 a b c N D ∧
      N.natAbs ^ q ≤ K ^ q * c ^ r * D ^ q) :
    (freyDisc a b c) ^ (q - r) ≤ K ^ (6 * q) * (radical (a * b * c)) ^ (6 * q) ∧
    (freyC4 a b) ^ (3 * (q - r)) ≤ K ^ (6 * q) * (radical (a * b * c)) ^ (6 * q) := by
  have habc : c ^ (q - r) ≤ K ^ q * (radical (a * b * c)) ^ q :=
    (gate_O5_iff_effective_abc ha hb hsum hcop hK hq hrq).mp hgate
  have ⟨_, hupper, _, hdisc⟩ := frey_c4_sandwich hsum
  have hpow6 : (c ^ (q - r)) ^ 6 ≤ (K ^ q * (radical (a * b * c)) ^ q) ^ 6 :=
    Nat.pow_le_pow_left habc 6
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm q 6] at hpow6
  refine ⟨?_, ?_⟩
  · have h1 : (freyDisc a b c) ^ (q - r) ≤ (c ^ 6) ^ (q - r) := Nat.pow_le_pow_left hdisc (q - r)
    rw [← Nat.pow_mul, Nat.mul_comm 6 (q - r)] at h1
    exact Nat.le_trans h1 hpow6
  · have h1 : (freyC4 a b) ^ (3 * (q - r)) ≤ (c ^ 2) ^ (3 * (q - r)) :=
      Nat.pow_le_pow_left hupper (3 * (q - r))
    rw [← Nat.pow_mul] at h1
    have hexp : 2 * (3 * (q - r)) = (q - r) * 6 := by omega
    rw [hexp] at h1
    exact Nat.le_trans h1 hpow6

/-- Theorem 10B.2 (Universal Gate O5 ⟺ Uniform Frey–Hellegouarch Modified Effective Szpiro):
    For ANY fixed rational distortion `r / q < 1` (`1 ≤ q, r < q`), uniform Gate (O5) over all
    coprime positive triples `a + b = c` is STRICTLY LOGICALLY EQUIVALENT to uniform
    Frey–Hellegouarch Modified Effective Szpiro on `(freyC4 a b = a^2 + a*b + b^2, rad(abc))`
    (explicit constant conversion `K_S = K` forward and `K = 2 * K_S` backward; distinct from
    general minimal-discriminant/conductor Modified Szpiro over all elliptic curves `E / Q`)! -/
theorem gate_O5_universal_iff_modified_effective_szpiro {q r : Nat}
    (hq : 1 ≤ q) (hrq : r < q) :
    (∃ K : Nat, 1 ≤ K ∧
      ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
        ∃ (N : Int) (D : Nat), N ≠ 0 ∧ 0 < D ∧ GluedKS1 a b c N D ∧
          N.natAbs ^ q ≤ K ^ q * c ^ r * D ^ q)
    ↔
    (∃ Ks : Nat, 1 ≤ Ks ∧
      ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
        (freyC4 a b) ^ (3 * (q - r)) ≤ Ks ^ (6 * q) * (radical (a * b * c)) ^ (6 * q)) := by
  constructor
  · rintro ⟨K, hK, hgate⟩
    exact ⟨K, hK, fun a b c ha hb hsum hcop =>
      (gate_O5_implies_effective_szpiro ha hb hsum hcop hK hq hrq (hgate a b c ha hb hsum hcop)).2⟩
  · rintro ⟨Ks, hKs, hsz⟩
    refine ⟨2 * Ks, by omega, fun a b c ha hb hsum hcop => ?_⟩
    apply (gate_O5_iff_effective_abc ha hb hsum hcop (by omega) hq hrq).mpr
    have hsz_t := hsz a b c ha hb hsum hcop
    have ⟨_, _, hcube, _⟩ := frey_c4_sandwich hsum
    have h1 : (c ^ 6) ^ (q - r) ≤ (2 ^ 6 * (freyC4 a b) ^ 3) ^ (q - r) :=
      Nat.pow_le_pow_left hcube (q - r)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1
    have h2pow : 2 ^ (6 * (q - r)) ≤ 2 ^ (6 * q) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (6 * (q - r)) * (freyC4 a b) ^ (3 * (q - r))
        ≤ 2 ^ (6 * q) * (Ks ^ (6 * q) * (radical (a * b * c)) ^ (6 * q)) :=
      Nat.mul_le_mul h2pow hsz_t
    have h3 := Nat.le_trans h1 h2
    have hL : c ^ (6 * (q - r)) = (c ^ (q - r)) ^ 6 := by
      rw [← Nat.pow_mul, Nat.mul_comm (q - r) 6]
    have hR : 2 ^ (6 * q) * (Ks ^ (6 * q) * (radical (a * b * c)) ^ (6 * q))
        = ((2 * Ks) ^ q * (radical (a * b * c)) ^ q) ^ 6 := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm q 6, ← Nat.mul_assoc]
    rw [hL, hR] at h3
    exact nat_le_of_pow6_le h3

end RuliadShtuka
