/-
  RuliadShtuka/ObstructionsAndGateO5.lean
  The Four Sharp Obstructions over Spec(Z) and the Rational-Divisor
  Characterization at Gate (O5):
    - Obstruction I   (Riemann-Hurwitz Arithmetic Contradiction): Formalizes the
                       final arithmetic inequality 2g - 2 ≠ p(2g - 2) + R (g ≥ 2, p ≥ 2);
                       geometric reduction via flatness + char-0 generic-fiber separability
                       (which fails for purely inseparable Frob_p in char p) is documented
                       in MONOGRAPH.md.
    - Obstruction II  (Diagonal Collapse vs. Witt Separation): Every ring endomorphism
                       of Z equals id, whereas W(Z) = Dwork(Z) separates sigma_p ≠ id
                       for EVERY prime p.
    - Obstruction III (Profinite / Finite-Prime Blindness): Any finite modulus M of
                       local p-adic congruence constraints admits coprime a + b = c
                       solutions of arbitrarily large Archimedean height c > B.
    - Obstruction IV  (Buium-Frobenius Wronskian — Odd-p Miracle, Explicit p = 2 Failure
                       & Frob_2-Pullback Resolution, plus Exponential Carry Blowup):
                       * Odd prime p: W_p(a, b) = (a^p b - a b^p)/p matches exact (KS-1)
                         local divisors at p.
                       * p = 2: naive eta_2(a, b) = (a - b)/2 FAILS (KS-1) whenever 4 ∣ c
                         (proved in arithWronskian_p2_fails_KS1), while the Frob_2-pulled-back
                         Wronskian eta_2^{(2)}(a, b) = W_2(a^2, b^2)/(a^2 b^2) = (a^2 - b^2)/2
                         restores exact (KS-1) at p = 2 (proved in frob2_pullback_wronskian_matches_KS1).
                       * Carry lower bound: C_p(a, b) ≥ ∑_{j=1}^{p-1} a^j b^{p-j}.
    - Theorem 5A      (Rational-Divisor Uniqueness of Minimal Gluing up to Z^x = {±1}).
    - Theorem 5B      (Exact Rational-Divisor Equivalence at Gate O5 — single-triple and
                       universal family form for K ≥ 1).
    (Note: Real polynomial Mason-Stothers over any field k and F_p[t] is formalized
     independently in RuliadShtuka/FunctionFieldMason.lean.)
-/
import RuliadShtuka.LocalShtukaAndArchimedean

namespace RuliadShtuka

/-! ### Obstruction I: Riemann-Hurwitz Arithmetic Contradiction -/

/-- Obstruction I (Arithmetic Core of the Riemann-Hurwitz Curve Obstruction):
    For any genus `g ≥ 2`, degree `p ≥ 2`, and nonnegative ramification degree `R ≥ 0`,
    `2g - 2 ≠ p(2g - 2) + R`.
    (Geometric context: for a smooth projective curve X / Z_p of genus g ≥ 2, flatness
     transfers deg(Frob_p) = p to the generic fiber X_K, and characteristic-0 separability
     makes Riemann-Hurwitz apply to Phi_K — unlike characteristic p, where Frob_p is purely
     inseparable so Riemann-Hurwitz does not obstruct it.) -/
theorem obstruction_I_riemann_hurwitz_curve {g p R : Nat} (hg : 2 ≤ g) (hp : 2 ≤ p) :
    2 * g - 2 ≠ p * (2 * g - 2) + R := by
  have hpos : 2 ≤ 2 * g - 2 := by omega
  have hmul : 2 * (2 * g - 2) ≤ p * (2 * g - 2) := Nat.mul_le_mul_right (2 * g - 2) hp
  omega

/-! ### Obstruction II: Diagonal Collapse on Z vs. Separation on W(Z) = Dwork(Z) -/

/-- Obstruction II (Diagonal Collapse on Z vs. Frobenius Separation on W(Z)):
    (1) On `Z`, every ring endomorphism equals `id`, collapsing `Gamma_{psi^p}` onto the diagonal.
    (2) On `W(Z) = Dwork(Z)`, for EVERY prime `p`, `sigma_p ≠ id` (explicitly witnessed by
        the Witt vector with `a_p = 1` and `a_d = 0` for `d ≠ p`, which has `w_1 = 0` and
        `(sigma_p w)_1 = w_p = p ≠ 0`). -/
theorem obstruction_II_diagonal_collapse_vs_witt_separation :
    (∀ ψ : Int → Int, ψ 0 = 0 → ψ 1 = 1 → (∀ x y, ψ (x + y) = ψ x + ψ y) → ∀ x, ψ x = x) ∧
    (∀ p : Nat, IsPrime p →
      ∃ w : Nat → Int, DworkFilter w ∧ sigmaShift p w 1 ≠ w 1) := by
  refine ⟨fun ψ h0 h1 hadd => int_ring_end_unique_id ψ h0 h1 hadd, ?_⟩
  intro p hp
  let a : Nat → Int := fun d => if d = p then 1 else 0
  refine ⟨ghostMap a, ghostMap_mem_dworkFilter a, ?_⟩
  unfold sigmaShift
  rw [Nat.mul_one]
  -- Compute `ghostMap a 1 = 0`
  have hw1 : ghostMap a 1 = 0 := by
    rw [ghostMap_split a (by omega)]
    have ha1 : a 1 = 0 := by
      simp only [a]
      have hne : 1 ≠ p := by have := hp.1; omega
      simp [hne]
    have hprop1 : ghostProperSum a 1 = 0 := by
      unfold ghostProperSum
      simp [sumInt]
    rw [hprop1, ha1]
    simp
  -- Compute `ghostMap a p = p`
  have hwp : ghostMap a p = (p : Int) := by
    rw [ghostMap_split a hp.pos]
    have hap : a p = 1 := by simp [a]
    have hprop_p : ghostProperSum a p = 0 := by
      unfold ghostProperSum
      have hzero : ∀ M : Nat, M ≤ p →
          sumInt M (fun d => if 1 ≤ d ∧ d ∣ p then (d : Int) * (a d) ^ (p / d) else 0) = 0 := by
        intro M
        induction M with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          simp only [sumInt, ihm (by omega), Int.zero_add]
          by_cases hc : 1 ≤ m ∧ m ∣ p
          · have hne : m ≠ p := by omega
            have ham : a m = 0 := by simp [a, hne]
            have hdiv_pos : 1 ≤ p / m := Nat.div_pos (Nat.le_of_dvd hp.pos hc.2) (by omega)
            obtain ⟨t, ht⟩ : ∃ t, p / m = t + 1 := ⟨p / m - 1, by omega⟩
            simp only [hc.1, hc.2, and_self, ↓reduceIte, ham, ht, Int.pow_succ, Int.mul_zero]
          · simp [hc]
      exact hzero p (Nat.le_refl p)
    rw [hprop_p, hap]
    omega
  rw [hw1, hwp]
  have := hp.1
  omega

/-! ### Obstruction III: Profinite / Finite-Prime Blindness -/

/-- Obstruction III (Profinite / Finite-Prime Blindness):
    For ANY coprime positive triple `a0 + b0 = c0`, ANY finite modulus `M ≥ 1`
    (encoding arbitrarily high finite-prime congruence/shtuka resolution at finitely many primes),
    and ANY height bound `B : Nat`, there exist coprime positive `a + b = c` agreeing with
    `(a0, b0, c0)` modulo `M` and having Archimedean height `c > B`.
    Therefore NO purely finite-prime / profinite coarse-graining can bound Diophantine height. -/
theorem obstruction_III_profinite_blindness
    {a0 b0 c0 M B : Nat} (ha0 : 0 < a0) (hb0 : 0 < b0) (hsum : a0 + b0 = c0)
    (hcop : Nat.gcd a0 b0 = 1) (hM : 1 ≤ M) :
    ∃ a b c : Nat,
      0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.gcd a b = 1 ∧
      a % M = a0 % M ∧ b % M = b0 % M ∧ c % M = c0 % M ∧ B < c := by
  let k := B + 1
  refine ⟨a0, b0 + k * (M * a0), c0 + k * (M * a0), ha0, by omega, by omega, ?_, rfl, ?_, ?_, ?_⟩
  · -- `gcd(a0, b0 + k * (M * a0)) = gcd(a0, b0) = 1`
    have hmul : k * (M * a0) = a0 * (k * M) := by
      calc
        k * (M * a0) = (k * M) * a0 := by rw [Nat.mul_assoc]
        _ = a0 * (k * M) := Nat.mul_comm _ _
    rw [hmul, Nat.gcd_add_mul_left_right]
    exact hcop
  · -- `(b0 + k * (M * a0)) % M = b0 % M`
    have hmul : k * (M * a0) = M * (k * a0) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k M, Nat.mul_assoc]
    rw [hmul, Nat.add_mul_mod_self_left]
  · -- `(c0 + k * (M * a0)) % M = c0 % M`
    have hmul : k * (M * a0) = M * (k * a0) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k M, Nat.mul_assoc]
    rw [hmul, Nat.add_mul_mod_self_left]
  · -- `B < c0 + (B + 1) * (M * a0)`
    have hMa : 1 ≤ M * a0 := Nat.mul_pos (by omega) ha0
    have hkMa : k ≤ k * (M * a0) := Nat.le_mul_of_pos_right k hMa
    omega

/-! ### Obstruction IV: Buium-Frobenius Arithmetic Wronskian (Local Miracle + Carry Blowup) -/

/-- The prime-`p` Buium-Frobenius arithmetic Wronskian induced by the unique `delta_p` on `Z`:
    `W_p(a, b) = a^p * delta_p(b) - b^p * delta_p(a) = (a^p b - a b^p) / p`. -/
def arithWronskian (p : Nat) (a b : Int) : Int :=
  a ^ p * deltaP p b - b ^ p * deltaP p a

theorem arithWronskian_mul_prime {p : Nat} (hp : IsPrime p) (a b : Int) :
    (p : Int) * arithWronskian p a b = a ^ p * b - a * b ^ p := by
  unfold arithWronskian
  rw [Int.mul_sub]
  have h1 : (p : Int) * (a ^ p * deltaP p b) = a ^ p * ((p : Int) * deltaP p b) := by
    rw [← Int.mul_assoc, Int.mul_comm (p : Int) (a ^ p), Int.mul_assoc]
  have h2 : (p : Int) * (b ^ p * deltaP p a) = b ^ p * ((p : Int) * deltaP p a) := by
    rw [← Int.mul_assoc, Int.mul_comm (p : Int) (b ^ p), Int.mul_assoc]
  rw [h1, h2, deltaP_spec hp b, deltaP_spec hp a, Int.mul_sub, Int.mul_sub]
  have hcomm : b ^ p * a ^ p = a ^ p * b ^ p := Int.mul_comm _ _
  have hcomm2 : b ^ p * a = a * b ^ p := Int.mul_comm _ _
  rw [hcomm, hcomm2]
  omega

theorem arithWronskian_factored {p : Nat} (hp : IsPrime p) (a b : Int) :
    (p : Int) * arithWronskian p a b = a * b * (a ^ (p - 1) - b ^ (p - 1)) := by
  rw [arithWronskian_mul_prime hp a b]
  have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
  have ha : a ^ p = a * a ^ (p - 1) := by
    conv => lhs; rw [← hp1, Int.pow_succ, Int.mul_comm]
  have hb : b ^ p = b * b ^ (p - 1) := by
    conv => lhs; rw [← hp1, Int.pow_succ, Int.mul_comm]
  rw [Int.mul_sub, ha, hb]
  have t1 : a * b * a ^ (p - 1) = a * a ^ (p - 1) * b := by
    rw [Int.mul_assoc, Int.mul_comm b (a ^ (p - 1)), ← Int.mul_assoc]
  have t2 : a * b * b ^ (p - 1) = a * (b * b ^ (p - 1)) := by rw [Int.mul_assoc]
  rw [t1, t2]

/-- Non-vanishing of `W_p(a, b)`, `eta_p(a, b)`, and `eta_2^{(2)}(a, b)` for all non-degenerate
    coprime positive pairs (`a ≠ b`), plus characterization of the sole degenerate coprime
    exception `a = b = 1` (`1 + 1 = 2`, where `W_p = 0`). -/
theorem arithWronskian_ne_zero_of_ne {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    (a ≠ b →
      ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1) ≠ 0) ∧
      (arithWronskian p a b ≠ 0) ∧
      ((a : Int) ^ 2 - (b : Int) ^ 2 ≠ 0)) ∧
    (Nat.gcd a b = 1 → (a = b ↔ a = 1 ∧ b = 1)) := by
  have hpow_strict : ∀ {x y k : Nat}, x < y → 1 ≤ k → x ^ k < y ^ k := by
    intro x y k hxy hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hxy
      | succ k' =>
        have h1 := ih (by omega)
        have hpos_y : 0 < y := by omega
        have h2 : x ^ (k' + 1) * x ≤ x ^ (k' + 1) * y := Nat.mul_le_mul_left _ (by omega)
        have h3 : x ^ (k' + 1) * y < y ^ (k' + 1) * y := Nat.mul_lt_mul_of_pos_right h1 hpos_y
        rw [Nat.pow_succ x (k' + 1), Nat.pow_succ y (k' + 1)]
        exact Nat.lt_of_le_of_lt h2 h3
  have hdiff_ne : ∀ {k : Nat}, 1 ≤ k → a ≠ b → (a : Int) ^ k - (b : Int) ^ k ≠ 0 := by
    intro k hk hne heq
    have hnat : a ^ k = b ^ k := by
      have ha_c : ((a ^ k : Nat) : Int) = (a : Int) ^ k := Int.natCast_pow a k
      have hb_c : ((b ^ k : Nat) : Int) = (b : Int) ^ k := Int.natCast_pow b k
      omega
    by_cases hlt : a < b
    · have := hpow_strict hlt hk; omega
    · have hgt : b < a := by omega
      have := hpow_strict hgt hk; omega
  constructor
  · intro hne
    have hp1 : 1 ≤ p - 1 := by have := hp.1; omega
    have hd1 : (a : Int) ^ (p - 1) - (b : Int) ^ (p - 1) ≠ 0 := hdiff_ne hp1 hne
    have hd2 : (a : Int) ^ 2 - (b : Int) ^ 2 ≠ 0 := hdiff_ne (by omega) hne
    refine ⟨hd1, ?_, hd2⟩
    intro hw0
    have hfac := arithWronskian_factored hp (a : Int) (b : Int)
    rw [hw0, Int.mul_zero] at hfac
    rcases Int.mul_eq_zero.mp hfac.symm with hab0 | hdiff0
    · rcases Int.mul_eq_zero.mp hab0 with ha0 | hb0 <;> omega
    · exact hd1 hdiff0
  · intro hcop
    constructor
    · intro rfl
      rw [Nat.gcd_self] at hcop
      exact ⟨hcop, hcop⟩
    · rintro ⟨rfl, rfl⟩; rfl

/-- Exact divisibility of `a^(p-1) - b^(p-1)` by `c = a + b` for every odd prime `p`. -/
theorem sum_dvd_even_pow_sub {q : Nat} (a b : Int) :
    (a + b) ∣ (a ^ (2 * q) - b ^ (2 * q)) := by
  have hbase : (a + b) ∣ (a - (-b)) := ⟨1, by omega⟩
  have hpow : ∀ (m x y : Int) (k : Nat), m ∣ (x - y) → m ∣ (x ^ k - y ^ k) := by
    intro m x y k hxy
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.pow_succ, Int.pow_succ]
      have he : x ^ k * x - y ^ k * y = (x ^ k - y ^ k) * x + y ^ k * (x - y) := by
        rw [Int.sub_mul, Int.mul_sub]; omega
      rw [he]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih) (Int.dvd_mul_of_dvd_right hxy)
  have h := hpow (a + b) a (-b) (2 * q) hbase
  rw [int_neg_pow_even] at h
  exact h

/-- Helper: `p ∣ a^(p-1) - b^(p-1)` when `p ∤ a` and `p ∤ b`. -/
theorem prime_dvd_fermat_diff {p : Nat} (hp : IsPrime p) {a b : Int}
    (ha : ¬ ((p : Int) ∣ a)) (hb : ¬ ((p : Int) ∣ b)) :
    (p : Int) ∣ (a ^ (p - 1) - b ^ (p - 1)) := by
  have hp1 : (p - 1) + 1 = p := by have := hp.1; omega
  have hfa := fermat_int hp a
  have hfb := fermat_int hp b
  have hpa : a ^ p - a = a * (a ^ (p - 1) - 1) := by
    have ha' : a ^ p = a * a ^ (p - 1) := by
      conv => lhs; rw [← hp1, Int.pow_succ, Int.mul_comm]
    rw [ha', Int.mul_sub, Int.mul_one]
  have hpb : b ^ p - b = b * (b ^ (p - 1) - 1) := by
    have hb' : b ^ p = b * b ^ (p - 1) := by
      conv => lhs; rw [← hp1, Int.pow_succ, Int.mul_comm]
    rw [hb', Int.mul_sub, Int.mul_one]
  rw [hpa] at hfa
  rw [hpb] at hfb
  have cancel_p : ∀ x y : Int, ¬ ((p : Int) ∣ x) → (p : Int) ∣ x * y → (p : Int) ∣ y := by
    intro x y hnx hxy
    rw [int_coe_dvd_iff, Int.natAbs_mul] at hxy
    rw [int_coe_dvd_iff] at hnx ⊢
    rcases hp.dvd_mul hxy with hx | hy
    · exact False.elim (hnx hx)
    · exact hy
  have ha1 : (p : Int) ∣ (a ^ (p - 1) - 1) := cancel_p a _ ha hfa
  have hb1 : (p : Int) ∣ (b ^ (p - 1) - 1) := cancel_p b _ hb hfb
  have hsub := Int.dvd_sub ha1 hb1
  have heq : (a ^ (p - 1) - 1) - (b ^ (p - 1) - 1) = a ^ (p - 1) - b ^ (p - 1) := by omega
  rw [heq] at hsub
  exact hsub

/-- Obstruction IV.A (The Local Miracle of `W_p(a, b)`):
    For any odd prime `p` and coprime positive triple `a + b = c`, the arithmetic Wronskian
    `W_p(a, b) = (a^p b - a b^p) / p` matches the EXACT Mason-Stothers local divisor at `p`:
      (1) If `p ∣ a`, then `v_p(W_p) = v_p(a) - 1` (exact pole `-1` for `eta_p = W_p / ab`),
      (2) If `p ∣ b`, then `v_p(W_p) = v_p(b) - 1` (exact pole `-1` for `eta_p = W_p / ab`),
      (3) If `p ∣ c`, then `p^(v_p(c) - 1) ∣ W_p` (exact zero `≥ v_p(c) - 1` for `eta_p`),
      (4) If `p ∤ a*b*c`, then `p ∣ (a^(p-1) - b^(p-1))` (so `eta_p` is `p`-integral!). -/
theorem arithWronskian_local_miracle {p a b c : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = c) (hcop : Nat.gcd a b = 1) :
    -- (1) Exact order drop at `p ∣ a`
    (p ∣ a →
      ((p : Int) ^ (padicVal p a - 1) ∣ arithWronskian p a b) ∧
      ¬ ((p : Int) ^ (padicVal p a) ∣ arithWronskian p a b)) ∧
    -- (2) Exact order drop at `p ∣ b`
    (p ∣ b →
      ((p : Int) ^ (padicVal p b - 1) ∣ arithWronskian p a b) ∧
      ¬ ((p : Int) ^ (padicVal p b) ∣ arithWronskian p a b)) ∧
    -- (3) Exact Mason-Stothers zero at `p ∣ c` (in fact `c ∣ a^(p-1) - b^(p-1)` globally!)
    (p ∣ c →
      (p : Int) ^ (padicVal p c - 1) ∣ arithWronskian p a b) ∧
    -- (4) Integrality at `p ∤ a * b`
    (¬ (p ∣ a) → ¬ (p ∣ b) →
      (p : Int) ∣ ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))) := by
  have hp0 : (p : Int) ≠ 0 := by have := hp.1; omega
  have hcop_not_both : ∀ x y : Nat, Nat.gcd x y = 1 → p ∣ x → ¬ (p ∣ y) := by
    intro x y hg hx hy
    have h1 : p ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
    rw [hg] at h1
    have := Nat.le_of_dvd (by omega) h1
    have := hp.1; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `p ∣ a`
    intro hpa
    have hnb : ¬ (p ∣ b) := hcop_not_both a b hcop hpa
    have hka : 1 ≤ padicVal p a := (pow_dvd_iff_le_padicVal hp.1 ha).mp (by simpa using hpa)
    have hfac := arithWronskian_factored hp (a : Int) (b : Int)
    have hpk_a : (p : Int) ^ padicVal p a ∣ (a : Int) := by
      rw [← Int.natCast_pow, int_coe_dvd_iff]; simpa using pow_padicVal_dvd p a ha
    have hprod_dvd : (p : Int) ^ padicVal p a ∣ (p : Int) * arithWronskian p a b := by
      rw [hfac]
      exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hpk_a)
    constructor
    · rcases hprod_dvd with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      apply int_mul_left_cancel hp0
      have hk1 : padicVal p a = (padicVal p a - 1) + 1 := by omega
      have hpow : (p : Int) ^ padicVal p a = (p : Int) * (p : Int) ^ (padicVal p a - 1) := by
        conv => lhs; rw [hk1, Int.pow_succ, Int.mul_comm]
      rw [hu, hpow, Int.mul_assoc]
    · intro hbad
      have hbig : (p : Int) ^ (padicVal p a + 1) ∣ (p : Int) * arithWronskian p a b := by
        rcases hbad with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rw [hu, Int.pow_succ, Int.mul_comm ((p : Int) ^ padicVal p a) (p : Int), Int.mul_assoc]
      rw [hfac] at hbig
      -- Check `p ∤ b * (a^(p-1) - b^(p-1))` because `p ∣ a`, `p ∤ b`!
      have hnd_diff : ¬ ((p : Int) ∣ ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))) := by
        intro hdv
        have hp1_pos : 1 ≤ p - 1 := by have := hp.1; omega
        have hpa_i : (p : Int) ∣ (a : Int) := by rw [int_coe_dvd_iff]; simpa using hpa
        have hpa_pow : (p : Int) ∣ (a : Int) ^ (p - 1) := by
          obtain ⟨t, ht⟩ : ∃ t, p - 1 = t + 1 := ⟨p - 2, by omega⟩
          rw [ht, Int.pow_succ]
          exact Int.dvd_mul_of_dvd_right hpa_i
        have hpb_pow : (p : Int) ∣ (b : Int) ^ (p - 1) := by
          have hsub := Int.dvd_sub hpa_pow hdv
          have heq : (a : Int) ^ (p - 1) - ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)) = (b : Int) ^ (p - 1) := by omega
          rw [heq] at hsub; exact hsub
        rw [← Int.natCast_pow, int_coe_dvd_iff] at hpb_pow
        have hpb_n : p ∣ b ^ (p - 1) := by simpa using hpb_pow
        exact hnb (hp.dvd_pow hpb_n)
      -- Now compare `v_p` of `a * (b * (a^(p-1) - b^(p-1)))`
      have hrew : (a : Int) * (b : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))
          = (a : Int) * ((b : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))) := by
        rw [Int.mul_assoc]
      rw [hrew, ← Int.natCast_pow, int_coe_dvd_iff, Int.natAbs_mul] at hbig
      have ha_abs : (a : Int).natAbs = a := Int.natAbs_natCast a
      rw [ha_abs] at hbig
      -- Factor `a = p^(v_p a) * qa` with `p ∤ qa`, cancel `p^(v_p a)`!
      have hvk := pow_padicVal_dvd p a ha
      have hnot_s := not_pow_succ_padicVal_dvd (n := a) hp.1 ha
      generalize padicVal p a = va at hvk hnot_s hbig
      rcases hvk with ⟨qa, hqa⟩
      have hna : ¬ (p ∣ qa) := by
        intro h; rcases h with ⟨r, hr⟩
        apply hnot_s; refine ⟨r, ?_⟩; rw [hqa, hr, Nat.pow_succ, Nat.mul_assoc]
      have hbig' : p ^ va * p ∣ p ^ va * qa * ((b : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))).natAbs := by
        rw [← Nat.pow_succ, ← hqa]; exact hbig
      rcases hbig' with ⟨u, hu⟩
      have hcancel : qa * ((b : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))).natAbs = p * u := by
        have h1 : p ^ va * (qa * ((b : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))).natAbs)
            = p ^ va * (p * u) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc (p ^ va) p u]
          exact hu
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h1
      have hpdvd : p ∣ qa * ((b : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))).natAbs :=
        ⟨u, hcancel⟩
      rcases hp.dvd_mul hpdvd with h1 | h2
      · exact hna h1
      · rw [Int.natAbs_mul] at h2
        rcases hp.dvd_mul h2 with hb' | hdiff'
        · exact hnb (by simpa using hb')
        · exact hnd_diff (by rw [int_coe_dvd_iff]; exact hdiff')
  · -- (2) `p ∣ b` (symmetric via `W_p(a, b) = -W_p(b, a)`)
    intro hpb
    have hna : ¬ (p ∣ a) := hcop_not_both b a (by rw [Nat.gcd_comm]; exact hcop) hpb
    have hkb : 1 ≤ padicVal p b := (pow_dvd_iff_le_padicVal hp.1 hb).mp (by simpa using hpb)
    have hfac := arithWronskian_factored hp (a : Int) (b : Int)
    have hpk_b : (p : Int) ^ padicVal p b ∣ (b : Int) := by
      rw [← Int.natCast_pow, int_coe_dvd_iff]; simpa using pow_padicVal_dvd p b hb
    have hprod_dvd : (p : Int) ^ padicVal p b ∣ (p : Int) * arithWronskian p a b := by
      rw [hfac]
      exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hpk_b)
    constructor
    · rcases hprod_dvd with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      apply int_mul_left_cancel hp0
      have hk1 : padicVal p b = (padicVal p b - 1) + 1 := by omega
      have hpow : (p : Int) ^ padicVal p b = (p : Int) * (p : Int) ^ (padicVal p b - 1) := by
        conv => lhs; rw [hk1, Int.pow_succ, Int.mul_comm]
      rw [hu, hpow, Int.mul_assoc]
    · intro hbad
      have hbig : (p : Int) ^ (padicVal p b + 1) ∣ (p : Int) * arithWronskian p a b := by
        rcases hbad with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rw [hu, Int.pow_succ, Int.mul_comm ((p : Int) ^ padicVal p b) (p : Int), Int.mul_assoc]
      rw [hfac] at hbig
      have hnd_diff : ¬ ((p : Int) ∣ ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))) := by
        intro hdv
        have hpb_i : (p : Int) ∣ (b : Int) := by rw [int_coe_dvd_iff]; simpa using hpb
        have hpb_pow : (p : Int) ∣ (b : Int) ^ (p - 1) := by
          obtain ⟨t, ht⟩ : ∃ t, p - 1 = t + 1 := ⟨p - 2, by have := hp.1; omega⟩
          rw [ht, Int.pow_succ]
          exact Int.dvd_mul_of_dvd_right hpb_i
        have hpa_pow : (p : Int) ∣ (a : Int) ^ (p - 1) := by
          have hadd := Int.dvd_add hdv hpb_pow
          have heq : ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)) + (b : Int) ^ (p - 1) = (a : Int) ^ (p - 1) := by omega
          rw [heq] at hadd; exact hadd
        rw [← Int.natCast_pow, int_coe_dvd_iff] at hpa_pow
        exact hna (hp.dvd_pow (by simpa using hpa_pow))
      have hrew : (a : Int) * (b : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))
          = (b : Int) * ((a : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))) := by
        rw [Int.mul_comm (a : Int) (b : Int), Int.mul_assoc]
      rw [hrew, ← Int.natCast_pow, int_coe_dvd_iff, Int.natAbs_mul] at hbig
      have hb_abs : (b : Int).natAbs = b := Int.natAbs_natCast b
      rw [hb_abs] at hbig
      have hvk := pow_padicVal_dvd p b hb
      have hnot_s := not_pow_succ_padicVal_dvd (n := b) hp.1 hb
      generalize padicVal p b = vb at hvk hnot_s hbig
      rcases hvk with ⟨qb, hqb⟩
      have hnb' : ¬ (p ∣ qb) := by
        intro h; rcases h with ⟨r, hr⟩
        apply hnot_s; refine ⟨r, ?_⟩; rw [hqb, hr, Nat.pow_succ, Nat.mul_assoc]
      have hbig' : p ^ vb * p ∣ p ^ vb * qb * ((a : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))).natAbs := by
        rw [← Nat.pow_succ, ← hqb]; exact hbig
      rcases hbig' with ⟨u, hu⟩
      have hcancel : qb * ((a : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))).natAbs = p * u := by
        have h1 : p ^ vb * (qb * ((a : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))).natAbs)
            = p ^ vb * (p * u) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc (p ^ vb) p u]
          exact hu
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h1
      have hpdvd : p ∣ qb * ((a : Int) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))).natAbs :=
        ⟨u, hcancel⟩
      rcases hp.dvd_mul hpdvd with h1 | h2
      · exact hnb' h1
      · rw [Int.natAbs_mul] at h2
        rcases hp.dvd_mul h2 with ha' | hdiff'
        · exact hna (by simpa using ha')
        · exact hnd_diff (by rw [int_coe_dvd_iff]; exact hdiff')
  · -- (3) `p ∣ c`
    intro hpc
    have hc_pos : 0 < c := by omega
    have hkc : 1 ≤ padicVal p c := (pow_dvd_iff_le_padicVal hp.1 hc_pos).mp (by simpa using hpc)
    obtain ⟨q, hq⟩ : ∃ q, p - 1 = 2 * q := ⟨(p - 1) / 2, by omega⟩
    have hc_dvd_diff : (c : Int) ∣ ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)) := by
      have hcast : (c : Int) = (a : Int) + (b : Int) := by omega
      rw [hcast, hq]
      exact sum_dvd_even_pow_sub (a : Int) (b : Int)
    have hpk_c : (p : Int) ^ padicVal p c ∣ (c : Int) := by
      rw [← Int.natCast_pow, int_coe_dvd_iff]; simpa using pow_padicVal_dvd p c hc_pos
    have hpk_prod : (p : Int) ^ padicVal p c ∣ (p : Int) * arithWronskian p a b := by
      rw [arithWronskian_factored hp (a : Int) (b : Int)]
      exact Int.dvd_mul_of_dvd_right (Int.dvd_trans hpk_c hc_dvd_diff)
    rcases hpk_prod with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    apply int_mul_left_cancel hp0
    have hk1 : padicVal p c = (padicVal p c - 1) + 1 := by omega
    have hpow : (p : Int) ^ padicVal p c = (p : Int) * (p : Int) ^ (padicVal p c - 1) := by
      conv => lhs; rw [hk1, Int.pow_succ, Int.mul_comm]
    rw [hu, hpow, Int.mul_assoc]
  · -- (4) `p ∤ a`, `p ∤ b`
    intro hna hnb
    apply prime_dvd_fermat_diff hp
    · rw [int_coe_dvd_iff]; simpa using hna
    · rw [int_coe_dvd_iff]; simpa using hnb

/-- Obstruction IV.B (Exact Additive Carry Lower Bound — Exponential Blowup in `p`):
    For every prime `p` and `a, b ≥ 1`, the additive carry defect
    `C_p(a, b) = delta_p(a) + delta_p(b) - delta_p(a + b)` satisfies:
      `C_p(a, b) ≥ ∑_{j=1}^{p-1} a^j * b^{p-j}`,
    which forces exponential Archimedean growth in `p` (unlike linear `d/dt` where carry = 0!). -/
theorem carryP_lower_bound {p : Nat} (hp : IsPrime p) {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sumInt (p - 1) (fun j => a ^ (j + 1) * b ^ (p - (j + 1))) ≤ carryP p a b := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hmul_le :
      (p : Int) * sumInt (p - 1) (fun j => a ^ (j + 1) * b ^ (p - (j + 1)))
      ≤ (p : Int) * carryP p a b := by
    rw [carryP_spec hp a b, int_add_pow_sub_endpoints a b hp.1, ← sumInt_mul_left]
    apply sumInt_le_sumInt
    intro j hj
    have hch_ge : (p : Int) ≤ (choose p (j + 1) : Int) := by
      have hp2 := hp.1
      have := prime_le_choose (p := p) (k := j + 1) hp (by omega) (by omega)
      omega
    have hpow_nonneg : ∀ (x : Int) (k : Nat), 0 ≤ x → 0 ≤ x ^ k := by
      intro x k hx
      induction k with
      | zero => simp
      | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hx
    have hprod_nn : 0 ≤ a ^ (j + 1) * b ^ (p - (j + 1)) :=
      Int.mul_nonneg (hpow_nonneg a _ (by omega)) (hpow_nonneg b _ (by omega))
    rw [Int.mul_assoc (choose p (j + 1) : Int)]
    exact Int.mul_le_mul_of_nonneg_right hch_ge hprod_nn
  -- Cancel `(p : Int) > 0`
  by_cases h : sumInt (p - 1) (fun j => a ^ (j + 1) * b ^ (p - (j + 1))) ≤ carryP p a b
  · exact h
  · exfalso
    have hlt : carryP p a b < sumInt (p - 1) (fun j => a ^ (j + 1) * b ^ (p - (j + 1))) := by omega
    have hdiff_pos : 0 < (p : Int) * (sumInt (p - 1) (fun j => a ^ (j + 1) * b ^ (p - (j + 1))) - carryP p a b) :=
      Int.mul_pos hp_pos (by omega)
    rw [Int.mul_sub] at hdiff_pos
    omega

/-! ### Theorem 5: Master Shtuka Gluing Uniqueness & Exact Equivalence at Gate (O5) -/

/-- Radical `rad(n) = ∏_{p ≤ n, p prime, p ∣ n} p`. -/
def radicalUpTo (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    radicalUpTo n k * (if isPrimeBool (k + 1) && (n % (k + 1) == 0) then (k + 1) else 1)

def radical (n : Nat) : Nat := radicalUpTo n n

theorem radicalUpTo_pos (n k : Nat) : 0 < radicalUpTo n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [radicalUpTo]
    split
    · exact Nat.mul_pos ih (Nat.succ_pos k)
    · simpa using ih

theorem radical_pos (n : Nat) : 0 < radical n := radicalUpTo_pos n n

theorem padicVal_radicalUpTo {p n : Nat} (hp : IsPrime p) (_hn : 1 ≤ n) :
    ∀ k : Nat, padicVal p (radicalUpTo n k) = if p ≤ k ∧ p ∣ n then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    have hnot : ¬ (p ≤ 0 ∧ p ∣ n) := fun h => by have := hp.1; omega
    simp only [radicalUpTo, hnot, ↓reduceIte]
    apply padicVal_eq_zero_of_not_dvd
    intro hd; have := Nat.le_of_dvd (by omega) hd; have := hp.1; omega
  | succ k ih =>
    simp only [radicalUpTo]
    have hpos1 : 0 < radicalUpTo n k := radicalUpTo_pos n k
    by_cases hcond : isPrimeBool (k + 1) = true ∧ n % (k + 1) = 0
    · have hbool : (isPrimeBool (k + 1) && (n % (k + 1) == 0)) = true := by
        simp [hcond.1, hcond.2]
      simp only [hbool, ↓reduceIte]
      rw [padicVal_mul hp hpos1 (Nat.succ_pos k), ih]
      have hkpr : IsPrime (k + 1) := (isPrimeBool_true_iff (k + 1)).mp hcond.1
      have hkdvd : (k + 1) ∣ n := Nat.dvd_of_mod_eq_zero hcond.2
      by_cases hpk : p = k + 1
      · subst hpk
        have hnot_le : ¬ (k + 1 ≤ k ∧ (k + 1) ∣ n) := fun h => by omega
        have hle_yes : k + 1 ≤ k + 1 ∧ (k + 1) ∣ n := ⟨Nat.le_refl _, hkdvd⟩
        have hvp : padicVal (k + 1) (k + 1) = 1 := by
          simpa using padicVal_prime_pow (p := k + 1) (k := 1) hp.1
        simp [hle_yes, hvp]
      · have hvp0 : padicVal p (k + 1) = 0 := by
          apply padicVal_eq_zero_of_not_dvd
          intro hd
          rcases hkpr.2 p hd with h1 | h2
          · exact hp.ne_one h1
          · exact hpk h2
        rw [hvp0, Nat.add_zero]
        by_cases hple : p ≤ k
        · have hple2 : p ≤ k + 1 := by omega
          by_cases hpn : p ∣ n
          · simp [hple, hple2, hpn]
          · simp [hple, hple2, hpn]
        · have hnot1 : ¬ (p ≤ k ∧ p ∣ n) := fun h => hple h.1
          have hnot2 : ¬ (p ≤ k + 1 ∧ p ∣ n) := fun h => hpk (by omega)
          simp [hnot1, hnot2]
    · have hbool : (isPrimeBool (k + 1) && (n % (k + 1) == 0)) = false := by
        cases h1 : isPrimeBool (k + 1) with
        | false => rfl
        | true =>
          cases h2 : (n % (k + 1) == 0) with
          | false => rfl
          | true =>
            exfalso; apply hcond
            exact ⟨h1, beq_iff_eq.mp h2⟩
      rw [hbool]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, ih]
      by_cases hpk : p = k + 1
      · subst hpk
        have hnot_n : ¬ ((k + 1) ∣ n) := by
          intro hdv
          apply hcond
          exact ⟨(isPrimeBool_true_iff (k + 1)).mpr hp, Nat.mod_eq_zero_of_dvd hdv⟩
        simp [hnot_n]
      · by_cases hple : p ≤ k
        · have hple2 : p ≤ k + 1 := by omega
          by_cases hpn : p ∣ n
          · simp [hple, hple2, hpn]
          · simp [hple, hple2, hpn]
        · have hnot1 : ¬ (p ≤ k ∧ p ∣ n) := fun h => hple h.1
          have hnot2 : ¬ (p ≤ k + 1 ∧ p ∣ n) := fun h => hpk (by omega)
          simp [hnot1, hnot2]

theorem padicVal_radical {p n : Nat} (hp : IsPrime p) (hn : 1 ≤ n) :
    padicVal p (radical n) = if p ∣ n then 1 else 0 := by
  unfold radical
  rw [padicVal_radicalUpTo hp hn n]
  by_cases hpn : p ∣ n
  · have hle : p ≤ n := Nat.le_of_dvd (by omega) hpn
    simp [hpn, hle]
  · simp [hpn]

/-- Obstruction IV.C (Explicit `p = 2` Discrepancy of Naive `eta_2`):
    For ANY coprime positive triple `a + b = c` with `4 ∣ c` (so `v_2(c) ≥ 2` and `a, b` odd),
    the naive `p = 2` arithmetic log-Wronskian `eta_2(a, b) = (a - b) / 2` satisfies:
      `2 ∣ (a - b)` AND `¬ (4 ∣ (a - b))`,
    so `v_2(eta_2(a, b)) = 0 < 1 ≤ v_2(c) - 1`: naive `eta_2` FAILS `(KS-1)` at `p = 2`! -/
theorem arithWronskian_p2_fails_KS1 {a b c : Nat} (hsum : a + b = c)
    (hcop : Nat.gcd a b = 1) (h4c : 4 ∣ c) :
    ((2 : Int) ∣ ((a : Int) - (b : Int))) ∧ ¬ ((4 : Int) ∣ ((a : Int) - (b : Int))) ∧
    ¬ ((2 : Int) ∣ (((a : Int) - (b : Int)) / 2)) := by
  have h2c : 2 ∣ c := Nat.dvd_trans (by decide : 2 ∣ 4) h4c
  have ha_odd : a % 2 = 1 := by
    by_cases h2a : a % 2 = 0
    · exfalso
      have h2b : b % 2 = 0 := by omega
      have hdv : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2a) (Nat.dvd_of_mod_eq_zero h2b)
      rw [hcop] at hdv
      have := Nat.le_of_dvd (by omega) hdv
      omega
    · omega
  have hb_odd : b % 2 = 1 := by omega
  have hdiv2 : (2 : Int) ∣ ((a : Int) - (b : Int)) := by
    refine ⟨((a : Int) - (b : Int)) / 2, ?_⟩; omega
  have hndiv4 : ¬ ((4 : Int) ∣ ((a : Int) - (b : Int))) := by
    intro ⟨q, hq⟩
    rcases h4c with ⟨m, hm⟩
    -- `(a + b) + (a - b) = 2 * a = 4 * (m + q)`, contradicting `a % 2 = 1`!
    have : 2 * (a : Int) = 4 * ((m : Int) + q) := by omega
    omega
  refine ⟨hdiv2, hndiv4, ?_⟩
  intro ⟨q, hq⟩
  apply hndiv4
  refine ⟨q, ?_⟩
  omega

/-- Obstruction IV.D (Resolution at `p = 2` via `Frob_2`-Pulled-Back Wronskian):
    Replacing `(a, b)` by `(Frob_2(a), Frob_2(b)) = (a^2, b^2)` yields
      `W_2(a^2, b^2) = a^2 * b^2 * ((a^2 - b^2) / 2)`,
    i.e., `eta_2^{(2)}(a, b) := W_2(a^2, b^2) / (a^2 * b^2) = (a^2 - b^2) / 2`.
    For EVERY coprime positive triple `a + b = c`:
      (1) `2 ∣ a * b * c` always holds,
      (2) If `2 ∣ a * b`, then `¬ (2 ∣ (a^2 - b^2))` — exact pole `v_2(eta_2^{(2)}) = -1`,
      (3) If `2 ∣ c`, then `2^(v_2(c) + 1) ∣ (a^2 - b^2)` — so `v_2(eta_2^{(2)}) ≥ v_2(c) > v_2(c) - 1`,
          restoring `(KS-1)` at `p = 2`! -/
theorem frob2_pullback_wronskian_matches_KS1 {a b c : Nat} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = c) (hcop : Nat.gcd a b = 1) :
    -- (0) Exact Wronskian pullback identity: `2 * W_2(a^2, b^2) = a^2 * b^2 * (a^2 - b^2)`
    ((2 : Int) * arithWronskian 2 ((a : Int) ^ 2) ((b : Int) ^ 2)
      = (a : Int) ^ 2 * (b : Int) ^ 2 * ((a : Int) ^ 2 - (b : Int) ^ 2)) ∧
    -- (1) `2` always divides `a * b * c`
    (2 ∣ a * b * c) ∧
    -- (2) If `2 ∣ a * b`, then `2 ∤ (a^2 - b^2)` (exact simple pole `v_2(eta_2^{(2)}) = -1`)
    (2 ∣ a * b → ¬ ((2 : Int) ∣ ((a : Int) ^ 2 - (b : Int) ^ 2))) ∧
    -- (3) If `2 ∣ c`, then `2^(v_2(c) + 1) ∣ (a^2 - b^2)` (hence `v_2((a^2 - b^2)/2) ≥ v_2(c) > v_2(c) - 1`)
    (2 ∣ c → (2 : Int) ^ (padicVal 2 c + 1) ∣ ((a : Int) ^ 2 - (b : Int) ^ 2)) := by
  have hp2 : IsPrime 2 := (isPrimeBool_true_iff 2).mp (by decide)
  have hcop2 : ∀ x y : Nat, Nat.gcd x y = 1 → 2 ∣ x → ¬ (2 ∣ y) := by
    intro x y hg hx hy
    have h1 : 2 ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
    rw [hg] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (0) Pullback identity directly from `arithWronskian_factored` at `p = 2`
    simpa [Int.pow_one] using arithWronskian_factored hp2 ((a : Int) ^ 2) ((b : Int) ^ 2)
  · -- (1) `2 ∣ a * b * c`
    by_cases h2a : 2 ∣ a
    · exact Nat.dvd_trans h2a (Nat.dvd_trans (Nat.dvd_mul_right a b) (Nat.dvd_mul_right (a * b) c))
    · by_cases h2b : 2 ∣ b
      · exact Nat.dvd_trans h2b (Nat.dvd_trans (Nat.dvd_mul_left b a) (Nat.dvd_mul_right (a * b) c))
      · have h2c : 2 ∣ c := by
          have ha1 : a % 2 = 1 := by
            by_cases h0 : a % 2 = 0
            · exact False.elim (h2a (Nat.dvd_of_mod_eq_zero h0))
            · omega
          have hb1 : b % 2 = 1 := by
            by_cases h0 : b % 2 = 0
            · exact False.elim (h2b (Nat.dvd_of_mod_eq_zero h0))
            · omega
          exact Nat.dvd_of_mod_eq_zero (by omega)
        exact Nat.dvd_trans h2c (Nat.dvd_mul_left c (a * b))
  · -- (2) `2 ∣ a * b → ¬ (2 ∣ (a^2 - b^2))`
    intro h2ab hbad
    have h2_iff : ∀ n : Nat, ((2 : Int) ∣ (n : Int)) ↔ 2 ∣ n := fun n => by
      simpa using int_coe_dvd_iff 2 (n : Int)
    rcases hp2.dvd_mul h2ab with h2a | h2b
    · have hnb : ¬ (2 ∣ b) := hcop2 a b hcop h2a
      have h2a2 : (2 : Int) ∣ (a : Int) ^ 2 := by
        rw [Int.pow_succ]
        exact Int.dvd_mul_of_dvd_right ((h2_iff a).mpr h2a)
      have h2b2 : (2 : Int) ∣ (b : Int) ^ 2 := by
        have hsub := Int.dvd_sub h2a2 hbad
        have heq : (a : Int) ^ 2 - ((a : Int) ^ 2 - (b : Int) ^ 2) = (b : Int) ^ 2 := by omega
        rw [heq] at hsub; exact hsub
      rw [← Int.natCast_pow] at h2b2
      exact hnb (hp2.dvd_pow ((h2_iff (b ^ 2)).mp h2b2))
    · have hna : ¬ (2 ∣ a) := hcop2 b a (by rw [Nat.gcd_comm]; exact hcop) h2b
      have h2b2 : (2 : Int) ∣ (b : Int) ^ 2 := by
        rw [Int.pow_succ]
        exact Int.dvd_mul_of_dvd_right ((h2_iff b).mpr h2b)
      have h2a2 : (2 : Int) ∣ (a : Int) ^ 2 := by
        have hadd := Int.dvd_add hbad h2b2
        have heq : ((a : Int) ^ 2 - (b : Int) ^ 2) + (b : Int) ^ 2 = (a : Int) ^ 2 := by omega
        rw [heq] at hadd; exact hadd
      rw [← Int.natCast_pow] at h2a2
      exact hna (hp2.dvd_pow ((h2_iff (a ^ 2)).mp h2a2))
  · -- (3) `2 ∣ c → 2^(v_2(c) + 1) ∣ (a^2 - b^2)` since `a^2 - b^2 = c * (a - b)` and `a, b` are odd!
    intro h2c
    have hc_pos : 0 < c := by omega
    have hfac : (a : Int) ^ 2 - (b : Int) ^ 2 = (c : Int) * ((a : Int) - (b : Int)) := by
      have hcast : (c : Int) = (a : Int) + (b : Int) := by omega
      rw [hcast]
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_sub]
      have hcomm : (b : Int) * (a : Int) = (a : Int) * (b : Int) := Int.mul_comm _ _
      rw [hcomm]
      omega
    have ha_odd : a % 2 = 1 := by
      by_cases h2a : a % 2 = 0
      · exfalso
        have h2b : b % 2 = 0 := by have := Nat.mod_eq_zero_of_dvd h2c; omega
        have hdv : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2a) (Nat.dvd_of_mod_eq_zero h2b)
        rw [hcop] at hdv
        have := Nat.le_of_dvd (by omega) hdv
        omega
      · omega
    have hb_odd : b % 2 = 1 := by have := Nat.mod_eq_zero_of_dvd h2c; omega
    have h2_sub : (2 : Int) ∣ ((a : Int) - (b : Int)) := ⟨((a : Int) - (b : Int)) / 2, by omega⟩
    have hpk_c : (2 : Int) ^ padicVal 2 c ∣ (c : Int) := by
      have hcast2 : ((2 ^ padicVal 2 c : Nat) : Int) = (2 : Int) ^ padicVal 2 c :=
        Int.natCast_pow 2 (padicVal 2 c)
      rw [← hcast2, int_coe_dvd_iff]; simpa using pow_padicVal_dvd 2 c hc_pos
    rw [hfac, Int.pow_succ]
    rcases hpk_c with ⟨u1, hu1⟩
    rcases h2_sub with ⟨u2, hu2⟩
    refine ⟨u1 * u2, ?_⟩
    rw [hu1, hu2]
    calc
      (2 : Int) ^ padicVal 2 c * u1 * (2 * u2)
          = (2 : Int) ^ padicVal 2 c * (u1 * (2 * u2)) := by rw [Int.mul_assoc]
      _ = (2 : Int) ^ padicVal 2 c * (2 * (u1 * u2)) := by
            congr 1; rw [← Int.mul_assoc, Int.mul_comm u1 2, Int.mul_assoc]
      _ = (2 : Int) ^ padicVal 2 c * 2 * (u1 * u2) := by rw [← Int.mul_assoc]

/-- Gate (KS-1): Rational-divisor gluing condition across ALL primes `p` simultaneously
    (matching the local divisors of `eta_p` for odd primes `p` and `eta_2^{(2)}` for `p = 2`),
    for a nonzero rational `eta = N / D` (`N ≠ 0`, `D > 0`):
      - `p ∣ a * b`: `v_p(eta) ≥ -1`
      - `p ∣ c`:     `v_p(eta) ≥ v_p(c) - 1`
      - `p ∤ a*b*c`: `v_p(eta) ≥ 0` -/
def GluedKS1 (a b c : Nat) (N : Int) (D : Nat) : Prop :=
  ∀ p : Nat, IsPrime p →
    (p ∣ a * b → padicVal p D ≤ padicVal p N.natAbs + 1) ∧
    (p ∣ c → padicVal p D + padicVal p c ≤ padicVal p N.natAbs + 1) ∧
    (¬ (p ∣ a * b * c) → padicVal p D ≤ padicVal p N.natAbs)

/-- Helper: for coprime `a + b = c`, no prime divides both `a * b` and `c`. -/
theorem coprime_ab_c {a b c p : Nat} (hp : IsPrime p) (hsum : a + b = c)
    (hcop : Nat.gcd a b = 1) (hpab : p ∣ a * b) (hpc : p ∣ c) : False := by
  rcases hp.dvd_mul hpab with hpa | hpb
  · have hpb : p ∣ b := by
      have : p ∣ a + b := hsum ▸ hpc
      exact (Nat.dvd_add_right hpa).mp this
    have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hcop] at h1
    have := Nat.le_of_dvd (by omega) h1
    have := hp.1; omega
  · have hpa : p ∣ a := by
      have : p ∣ a + b := hsum ▸ hpc
      exact (Nat.dvd_add_left hpb).mp this
    have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hcop] at h1
    have := Nat.le_of_dvd (by omega) h1
    have := hp.1; omega

/-- Theorem 5A (Uniqueness of Minimal Glued Shtuka Log-Differential up to `Z^x = {±1}`):
    For any coprime positive triple `a + b = c`, ANY nonzero rational `eta = N / D`
    satisfying the glued local Frobenius-defect divisor condition (KS-1) factors as:
      `N * rad(a*b*c) = u * c * D`
    for a nonzero integer `u ∈ Z \ {0}`!
    In particular:
      1. `c * D ≤ |N| * rad(a*b*c)`,
      2. Minimal norm `|N| * rad(a*b*c) = c * D` holds IFF `u = 1 ∨ u = -1`! -/
theorem shtuka_minimal_gluing_unique_up_to_units
    {a b c D : Nat} {N : Int} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (_hcop : Nat.gcd a b = 1) (hN : N ≠ 0) (hD : 0 < D) (hks : GluedKS1 a b c N D) :
    ∃ u : Int, u ≠ 0 ∧
      N * (radical (a * b * c) : Int) = u * (c : Int) * (D : Int) ∧
      c * D ≤ N.natAbs * radical (a * b * c) ∧
      (N.natAbs * radical (a * b * c) = c * D ↔ u = 1 ∨ u = -1) := by
  have hc : 0 < c := by omega
  have habc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hNpos : 0 < N.natAbs := Int.natAbs_pos.mpr hN
  have hrad_pos : 0 < radical (a * b * c) := radical_pos (a * b * c)
  -- Show `(c * D) ∣ (N.natAbs * radical (a * b * c))` prime by prime!
  have hdvd_nat : c * D ∣ N.natAbs * radical (a * b * c) := by
    apply dvd_of_prime_pow_dvd (c * D) (Nat.mul_pos hc hD) (N.natAbs * radical (a * b * c))
    intro p hp
    rw [pow_dvd_iff_le_padicVal hp.1 (Nat.mul_pos hNpos hrad_pos)]
    rw [padicVal_mul hp hc hD, padicVal_mul hp hNpos hrad_pos, padicVal_radical hp habc]
    rcases hks p hp with ⟨h_ab, h_c, h_none⟩
    by_cases hpc : p ∣ c
    · have hpabc : p ∣ a * b * c := Nat.dvd_mul_left c (a * b) |> Nat.dvd_trans hpc
      simp only [hpabc, ↓reduceIte]
      have := h_c hpc
      omega
    · have hvc0 : padicVal p c = 0 := padicVal_eq_zero_of_not_dvd hpc
      rw [hvc0, Nat.zero_add]
      by_cases hpab : p ∣ a * b
      · have hpabc : p ∣ a * b * c := Nat.dvd_mul_right (a * b) c |> Nat.dvd_trans hpab
        simp only [hpabc, ↓reduceIte]
        have := h_ab hpab
        omega
      · have hnabc : ¬ (p ∣ a * b * c) := by
          intro h
          rcases hp.dvd_mul h with h1 | h2
          · exact hpab h1
          · exact hpc h2
        simp only [hnabc, ↓reduceIte, Nat.add_zero]
        exact h_none hnabc
  -- Lift divisibility to `Int`
  have hdvd_int : ((c * D : Nat) : Int) ∣ (N * (radical (a * b * c) : Int)) := by
    rw [int_coe_dvd_iff, Int.natAbs_mul, Int.natAbs_natCast]
    exact hdvd_nat
  rcases hdvd_int with ⟨u, hu⟩
  have hu_eq : N * (radical (a * b * c) : Int) = u * (c : Int) * (D : Int) := by
    rw [hu, Int.natCast_mul, Int.mul_comm ((c : Int) * (D : Int)) u, Int.mul_assoc]
  have hu_nz : u ≠ 0 := by
    intro hu0
    rw [hu0, Int.zero_mul, Int.zero_mul] at hu_eq
    rcases Int.mul_eq_zero.mp hu_eq with h1 | h2
    · exact hN h1
    · omega
  have habs_eq : N.natAbs * radical (a * b * c) = u.natAbs * (c * D) := by
    have h := congrArg Int.natAbs hu_eq
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    rw [Nat.mul_assoc u.natAbs c D] at h
    exact h
  have hu_abs_ge1 : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu_nz
  have hle : c * D ≤ N.natAbs * radical (a * b * c) := by
    rw [habs_eq]
    have := Nat.mul_le_mul_right (c * D) hu_abs_ge1
    simpa using this
  refine ⟨u, hu_nz, hu_eq, hle, ?_⟩
  constructor
  · intro heq
    rw [habs_eq] at heq
    have h1 : u.natAbs * (c * D) = 1 * (c * D) := by simpa using heq
    have hu1 : u.natAbs = 1 := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hc hD) h1
    cases u with
    | ofNat m =>
      have hm1 : m = 1 := by simpa using hu1
      subst hm1; left; rfl
    | negSucc m =>
      have hm0 : m = 0 := by
        have : m + 1 = 1 := by simpa using hu1
        omega
      subst hm0; right; rfl
  · rintro (rfl | rfl)
    · rw [habs_eq]; simp
    · rw [habs_eq]; simp

/-- Helper: `x ≤ y → x^q ≤ y^q` on `Nat`. -/
theorem nat_pow_le_pow_left {x y : Nat} (h : x ≤ y) : ∀ q : Nat, x ^ q ≤ y ^ q := by
  intro q
  induction q with
  | zero => exact Nat.le_refl 1
  | succ q ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Helper: `(x * y)^q = x^q * y^q` on `Nat`. -/
theorem nat_mul_pow (x y : Nat) : ∀ q : Nat, (x * y) ^ q = x ^ q * y ^ q := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ]
    calc
      x ^ q * y ^ q * (x * y) = x ^ q * (y ^ q * (x * y)) := by rw [Nat.mul_assoc]
      _ = x ^ q * (x * (y ^ q * y)) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (y ^ q) x, Nat.mul_assoc]
      _ = x ^ q * x * (y ^ q * y) := by rw [← Nat.mul_assoc]

/-- Theorem 5B.1 (Rational-Divisor Equivalence at Gate O5, Single-Triple Form):
    For any coprime positive triple `a + b = c`, rational exponent `eps = r / q < 1`,
    and effective constant `K ≥ 1`:
      (Exists nonzero `eta = N/D ∈ Q^x` satisfying `GluedKS1` and `|eta|^q ≤ K^q * c^r`)
        <==>
      (Effective `abc` bound: `c^(q - r) ≤ K^q * rad(a*b*c)^q`).
    (Scope note: this is a rational-number divisor/divisibility equivalence;
     the geometric interpretation as gluing local fibers `{X_{FF,p}}` with `∞`
     is discussed as an open frontier in MONOGRAPH.md.) -/
theorem gate_O5_iff_effective_abc
    {a b c K q r : Nat} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hcop : Nat.gcd a b = 1) (_hK : 1 ≤ K) (_hq : 1 ≤ q) (hr : r < q) :
    (∃ (N : Int) (D : Nat), N ≠ 0 ∧ 0 < D ∧ GluedKS1 a b c N D ∧
        N.natAbs ^ q ≤ K ^ q * c ^ r * D ^ q)
    ↔
    c ^ (q - r) ≤ K ^ q * (radical (a * b * c)) ^ q := by
  have hc : 0 < c := by omega
  have habc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  constructor
  · rintro ⟨N, D, hN, hD, hks, hbound⟩
    rcases shtuka_minimal_gluing_unique_up_to_units ha hb hsum hcop hN hD hks with
      ⟨_, _, _, hle, _⟩
    have hpow : (c * D) ^ q ≤ (N.natAbs * radical (a * b * c)) ^ q :=
      nat_pow_le_pow_left hle q
    rw [nat_mul_pow, nat_mul_pow] at hpow
    have hstep2 : N.natAbs ^ q * radical (a * b * c) ^ q
        ≤ (K ^ q * c ^ r * D ^ q) * radical (a * b * c) ^ q :=
      Nat.mul_le_mul_right (radical (a * b * c) ^ q) hbound
    have hcomb : c ^ q * D ^ q ≤ (K ^ q * c ^ r * D ^ q) * radical (a * b * c) ^ q :=
      Nat.le_trans hpow hstep2
    have hq_split : q = (q - r) + r := by omega
    have hleft : c ^ q * D ^ q = c ^ (q - r) * (c ^ r * D ^ q) := by
      have hc_split : c ^ q = c ^ (q - r) * c ^ r := by
        conv => lhs; rw [hq_split, Nat.pow_add]
      rw [hc_split, Nat.mul_assoc]
    have hright : (K ^ q * c ^ r * D ^ q) * radical (a * b * c) ^ q
        = (K ^ q * radical (a * b * c) ^ q) * (c ^ r * D ^ q) := by
      calc
        K ^ q * c ^ r * D ^ q * radical (a * b * c) ^ q
            = K ^ q * (c ^ r * D ^ q) * radical (a * b * c) ^ q := by rw [Nat.mul_assoc (K ^ q)]
        _ = K ^ q * ((c ^ r * D ^ q) * radical (a * b * c) ^ q) := by rw [Nat.mul_assoc]
        _ = K ^ q * (radical (a * b * c) ^ q * (c ^ r * D ^ q)) := by
              congr 1; exact Nat.mul_comm _ _
        _ = (K ^ q * radical (a * b * c) ^ q) * (c ^ r * D ^ q) := by rw [← Nat.mul_assoc]
    rw [hleft, hright] at hcomb
    exact Nat.le_of_mul_le_mul_right hcomb (Nat.mul_pos (Nat.pow_pos hc) (Nat.pow_pos hD))
  · intro habc_bound
    refine ⟨(c : Int), radical (a * b * c), by omega, radical_pos (a * b * c), ?_, ?_⟩
    · intro p hp
      have hrad_v := padicVal_radical hp habc
      have hc_abs : (c : Int).natAbs = c := Int.natAbs_natCast c
      rw [hc_abs, hrad_v]
      refine ⟨?_, ?_, ?_⟩
      · intro hpab
        have hpabc : p ∣ a * b * c := Nat.dvd_trans hpab (Nat.dvd_mul_right (a * b) c)
        simp only [hpabc, ↓reduceIte]
        omega
      · intro hpc
        have hpabc : p ∣ a * b * c := Nat.dvd_trans hpc (Nat.dvd_mul_left c (a * b))
        simp only [hpabc, ↓reduceIte]
        omega
      · intro hnabc
        simp only [hnabc, ↓reduceIte]
        omega
    · have hc_abs : (c : Int).natAbs = c := Int.natAbs_natCast c
      rw [hc_abs]
      have hq_split : q = r + (q - r) := by omega
      conv => lhs; rw [hq_split, Nat.pow_add]
      have hmul := Nat.mul_le_mul_left (c ^ r) habc_bound
      have hrearr : c ^ r * (K ^ q * radical (a * b * c) ^ q)
          = K ^ q * c ^ r * radical (a * b * c) ^ q := by
        rw [← Nat.mul_assoc, Nat.mul_comm (c ^ r) (K ^ q)]
      rw [hrearr] at hmul
      exact hmul

/-- Theorem 5B.2 (Universal Family Form over ALL Coprime Positive Triples `a + b = c`):
    For fixed `K ≥ 1` and rational `r / q < 1`, uniform existence of a glued rational
    section `eta(a,b,c)` obeying `|eta|^q ≤ K^q * c^r` for ALL coprime triples `a + b = c`
    is logically equivalent to the uniform effective `abc` bound across all triples. -/
theorem gate_O5_universal_iff_effective_abc {K q r : Nat}
    (hK : 1 ≤ K) (hq : 1 ≤ q) (hr : r < q) :
    (∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
      ∃ (N : Int) (D : Nat), N ≠ 0 ∧ 0 < D ∧ GluedKS1 a b c N D ∧
        N.natAbs ^ q ≤ K ^ q * c ^ r * D ^ q)
    ↔
    (∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
      c ^ (q - r) ≤ K ^ q * (radical (a * b * c)) ^ q) := by
  constructor
  · intro h a b c ha hb hsum hcop
    exact (gate_O5_iff_effective_abc ha hb hsum hcop hK hq hr).mp (h a b c ha hb hsum hcop)
  · intro h a b c ha hb hsum hcop
    exact (gate_O5_iff_effective_abc ha hb hsum hcop hK hq hr).mpr (h a b c ha hb hsum hcop)

end RuliadShtuka
