/-
  RuliadShtuka/BigWittDwork.lean
  Theorem 2 (Axiom O2 => Unique Big Witt Comonad W(Z) = Dwork(Z) & Lambda-Ring Uniqueness):
    - Theorem 2A: Z admits a unique ring endomorphism (id), hence a unique
      causally-invariant Frobenius lift / Lambda-ring structure (psi^p = id_Z).
    - Theorem 2B: Exact delta_p-calculus on Z (integrality, multiplicative Leibniz-Witt law,
      additive carry defect C_p(a, b), and exact local order-drop v_p(delta_p(a)) = v_p(a) - 1).
    - Theorem 2C: Generalized Dwork Coarse-Graining Filter on unconstrained ruliad
      trajectories (Nat -> Int): exact bijection with Witt coordinates, subring closure,
      commuting Frobenius shifts sigma_p, and global Frobenius lift congruence
      sigma_p(w) = w^p (mod p * Dwork(Z)).
    - Theorem 2D: Full Categorical Universal Property (Right-Adjoint Uniqueness) of
      (Dwork(Z), sigma_p) among all causally-invariant Frobenius histories.
-/
import RuliadShtuka.PrimeArith

namespace RuliadShtuka

/-! ### Theorem 2A: Unique Lambda-Ring Structure on Z -/

/-- Every additive endomorphism of `Int` fixing `1` is the identity. -/
theorem int_ring_end_unique_id (ψ : Int → Int)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (hadd : ∀ x y : Int, ψ (x + y) = ψ x + ψ y) :
    ∀ x : Int, ψ x = x := by
  have hnat : ∀ n : Nat, ψ (n : Int) = (n : Int) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast, hadd, ih, h1]
  have hneg : ∀ x : Int, ψ (-x) = -(ψ x) := by
    intro x
    have h := hadd x (-x)
    rw [Int.add_right_neg, h0] at h
    omega
  intro x
  cases x with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hc : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [hc, hneg, hnat]

/-! ### Theorem 2B: Exact delta_p-Calculus and Local Order-Drop on Z -/

/-- The unique prime-`p` Fermat quotient / Joyal-Buium `delta_p` operator on `Z`. -/
def deltaP (p : Nat) (x : Int) : Int := (x - x ^ p) / (p : Int)

/-- The exact additive carry polynomial `C_p(a, b) = ((a + b)^p - a^p - b^p) / p`. -/
def carryP (p : Nat) (a b : Int) : Int := ((a + b) ^ p - a ^ p - b ^ p) / (p : Int)

theorem deltaP_spec {p : Nat} (hp : IsPrime p) (x : Int) :
    (p : Int) * deltaP p x = x - x ^ p := by
  unfold deltaP
  have hdv : (p : Int) ∣ (x - x ^ p) := by
    have hf := fermat_int hp x
    have : x - x ^ p = -(x ^ p - x) := by omega
    rw [this]
    exact Int.dvd_neg.mpr hf
  exact Int.mul_ediv_cancel' hdv

theorem carryP_spec {p : Nat} (hp : IsPrime p) (a b : Int) :
    (p : Int) * carryP p a b = (a + b) ^ p - a ^ p - b ^ p := by
  unfold carryP
  exact Int.mul_ediv_cancel' (prime_dvd_add_pow_sub hp a b)

theorem int_mul_left_cancel {c a b : Int} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h0 : c * (a - b) = 0 := by rw [Int.mul_sub, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with h1 | h2
  · exact False.elim (hc h1)
  · omega

/-- Exact multiplicative `delta_p`-ring law on `Z`. -/
theorem deltaP_mul {p : Nat} (hp : IsPrime p) (a b : Int) :
    deltaP p (a * b) = a ^ p * deltaP p b + b ^ p * deltaP p a + (p : Int) * deltaP p a * deltaP p b := by
  have hp0 : (p : Int) ≠ 0 := by have := hp.1; omega
  apply int_mul_left_cancel hp0
  rw [deltaP_spec hp (a * b)]
  have ha : a = a ^ p + (p : Int) * deltaP p a := by
    have := deltaP_spec hp a; omega
  have hb : b = b ^ p + (p : Int) * deltaP p b := by
    have := deltaP_spec hp b; omega
  have hprod : a * b = a ^ p * b ^ p
      + (p : Int) * (a ^ p * deltaP p b + b ^ p * deltaP p a + (p : Int) * deltaP p a * deltaP p b) := by
    conv => lhs; rw [ha, hb]
    have h1 : (a ^ p + (p : Int) * deltaP p a) * (b ^ p + (p : Int) * deltaP p b)
        = a ^ p * b ^ p + a ^ p * ((p : Int) * deltaP p b)
          + ((p : Int) * deltaP p a) * b ^ p
          + ((p : Int) * deltaP p a) * ((p : Int) * deltaP p b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    rw [h1]
    have t1 : a ^ p * ((p : Int) * deltaP p b) = (p : Int) * (a ^ p * deltaP p b) := by
      rw [← Int.mul_assoc, Int.mul_comm (a ^ p) (p : Int), Int.mul_assoc]
    have t2 : ((p : Int) * deltaP p a) * b ^ p = (p : Int) * (b ^ p * deltaP p a) := by
      rw [Int.mul_assoc, Int.mul_comm (deltaP p a) (b ^ p)]
    have t3 : ((p : Int) * deltaP p a) * ((p : Int) * deltaP p b)
        = (p : Int) * ((p : Int) * deltaP p a * deltaP p b) := by
      calc
        ((p : Int) * deltaP p a) * ((p : Int) * deltaP p b)
            = (p : Int) * (deltaP p a * ((p : Int) * deltaP p b)) := by rw [Int.mul_assoc]
        _ = (p : Int) * ((p : Int) * deltaP p a * deltaP p b) := by
              congr 1
              rw [← Int.mul_assoc, Int.mul_comm (deltaP p a) (p : Int)]
    rw [t1, t2, t3, Int.mul_add, Int.mul_add]
    omega
  rw [int_mul_pow]
  omega

/-- Exact additive carry law for `delta_p` on `Z`:
    `delta_p(a + b) = delta_p(a) + delta_p(b) - C_p(a, b)`. -/
theorem deltaP_add {p : Nat} (hp : IsPrime p) (a b : Int) :
    deltaP p (a + b) = deltaP p a + deltaP p b - carryP p a b := by
  have hp0 : (p : Int) ≠ 0 := by have := hp.1; omega
  apply int_mul_left_cancel hp0
  rw [deltaP_spec hp (a + b), Int.mul_sub, Int.mul_add,
      deltaP_spec hp a, deltaP_spec hp b, carryP_spec hp a b]
  omega

/-- Exact Local Order-Drop Identity (Mason-Stothers Parity at a Single Prime `p`):
    If `k ≥ 2`, `p^k ∣ a`, and `¬ (p^(k+1) ∣ a)`, then
    `p^(k-1) ∣ delta_p(a)` and `¬ (p^k ∣ delta_p(a))`. -/
theorem deltaP_order_drop {p k : Nat} (hp : IsPrime p) (hk : 2 ≤ k) {a : Int}
    (hdvd : (p : Int) ^ k ∣ a) (hndvd : ¬ ((p : Int) ^ (k + 1) ∣ a)) :
    ((p : Int) ^ (k - 1) ∣ deltaP p a) ∧ ¬ ((p : Int) ^ k ∣ deltaP p a) := by
  have hp0 : (p : Int) ≠ 0 := by have := hp.1; omega
  rcases hdvd with ⟨u, hu⟩
  have hap : (p : Int) ^ (k + 1) ∣ a ^ p := by
    rw [hu, int_mul_pow, int_pow_mul]
    have hle : k + 1 ≤ k * p := by
      have : k * 2 ≤ k * p := Nat.mul_le_mul_left k hp.1
      omega
    obtain ⟨d, hd⟩ : ∃ d, k * p = (k + 1) + d := ⟨k * p - (k + 1), by omega⟩
    rw [hd, Int.pow_add (a := (p : Int)) (m := k + 1) (n := d)]
    exact ⟨(p : Int) ^ d * u ^ p, by rw [Int.mul_assoc]⟩
  have hspec := deltaP_spec hp a
  have hsub_dvd : (p : Int) ^ k ∣ (p : Int) * deltaP p a := by
    rw [hspec]
    have hap_k : (p : Int) ^ k ∣ a ^ p :=
      Int.dvd_trans ⟨(p : Int), by rw [Int.pow_succ]⟩ hap
    exact Int.dvd_sub ⟨u, hu⟩ hap_k
  have hsub_ndvd : ¬ ((p : Int) ^ (k + 1) ∣ (p : Int) * deltaP p a) := by
    intro hbad
    rw [hspec] at hbad
    have hadd := Int.dvd_add hbad hap
    have heq : (a - a ^ p) + a ^ p = a := by omega
    rw [heq] at hadd
    exact hndvd hadd
  constructor
  · rcases hsub_dvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply int_mul_left_cancel hp0
    have hpow : (p : Int) ^ k = (p : Int) * (p : Int) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv => lhs; rw [hk1, Int.pow_succ, Int.mul_comm]
    rw [hc, hpow, Int.mul_assoc]
  · intro hbad
    apply hsub_ndvd
    rcases hbad with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc, Int.pow_succ, Int.mul_comm ((p : Int) ^ k) (p : Int), Int.mul_assoc]

/-! ### Theorem 2C: Generalized Dwork Coarse-Graining Filter = Big Witt Ring W(Z) -/

/-- Prime-scale shift operator `sigma_p(w)_n = w_{p * n}` on unconstrained ruliad trajectories. -/
def sigmaShift (p : Nat) (w : Nat → Int) : Nat → Int := fun n => w (p * n)

/-- Cross-prime confluence (causal invariance) of shifts on ruliad trajectories. -/
theorem sigmaShift_comm (p q : Nat) (w : Nat → Int) :
    sigmaShift p (sigmaShift q w) = sigmaShift q (sigmaShift p w) := by
  funext n
  unfold sigmaShift
  have : q * (p * n) = p * (q * n) := by
    rw [← Nat.mul_assoc, Nat.mul_comm q p, Nat.mul_assoc]
  rw [this]

/-- The Dwork Observer Coarse-Graining Filter inside unconstrained ruliad trajectories `Nat -> Int`:
    `p^{v_p(p * n)} ∣ (w_{p * n} - w_n)` for every prime `p` and scale `n ≥ 1`. -/
def DworkFilter (w : Nat → Int) : Prop :=
  ∀ p n : Nat, IsPrime p → 1 ≤ n → (p : Int) ^ padicVal p (p * n) ∣ (w (p * n) - w n)

/-- Proper divisor ghost sum `∑_{1 ≤ d < n, d ∣ n} d * a_d^{n/d}`. -/
def ghostProperSum (a : Nat → Int) (n : Nat) : Int :=
  sumInt n (fun d => if 1 ≤ d ∧ d ∣ n then (d : Int) * (a d) ^ (n / d) else 0)

/-- Full big-Witt ghost map `Φ(a)_n = ∑_{1 ≤ d ≤ n, d ∣ n} d * a_d^{n/d}`. -/
def ghostMap (a : Nat → Int) (n : Nat) : Int :=
  sumInt (n + 1) (fun d => if 1 ≤ d ∧ d ∣ n then (d : Int) * (a d) ^ (n / d) else 0)

theorem int_pow_dvd_pow (a : Int) {j k : Nat} (h : j ≤ k) : a ^ j ∣ a ^ k := by
  obtain ⟨d, hd⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  rw [hd, Int.pow_add]
  exact ⟨a ^ d, rfl⟩

theorem ghostMap_split (a : Nat → Int) {n : Nat} (hn : 1 ≤ n) :
    ghostMap a n = ghostProperSum a n + (n : Int) * a n := by
  unfold ghostMap ghostProperSum
  simp only [sumInt]
  have hcond : 1 ≤ n ∧ n ∣ n := ⟨hn, Nat.dvd_refl n⟩
  have hnn : n / n = 1 := Nat.div_self (by omega)
  simp [hcond, hnn, Int.pow_one]

/-- Iterated Fermat-LTE lifting: `p^(k + 1) ∣ (x^(p^(k+1)) - x^(p^k))`. -/
theorem int_pow_prime_pow_sub_dvd {p : Nat} (hp : IsPrime p) (x : Int) :
    ∀ k : Nat, (p : Int) ^ (k + 1) ∣ (x ^ (p ^ (k + 1)) - x ^ (p ^ k)) := by
  intro k
  induction k with
  | zero =>
    simpa [Int.pow_one] using fermat_int hp x
  | succ k ih =>
    have hstep := prime_pow_lift_congr hp (by omega) ih
    rw [int_pow_mul, int_pow_mul, ← Nat.pow_succ, ← Nat.pow_succ] at hstep
    exact hstep

/-- Auxiliary lemma: if `d ∣ p * n` and `¬ (d ∣ n)`, then `p^(v_p(p * n)) ∣ d`. -/
theorem prime_pow_dvd_of_dvd_mul_not_dvd {p d n : Nat} (hp : IsPrime p)
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hdpn : d ∣ p * n) (hnd : ¬ (d ∣ n)) :
    p ^ padicVal p (p * n) ∣ d := by
  have hvp_pn : padicVal p (p * n) = 1 + padicVal p n := padicVal_mul_prime hp.1 (by omega)
  by_cases hge : padicVal p (p * n) ≤ padicVal p d
  · exact (pow_dvd_iff_le_padicVal hp.1 (by omega)).mpr hge
  · exfalso
    have hvpd_le : padicVal p d ≤ padicVal p n := by omega
    apply hnd
    apply dvd_of_prime_pow_dvd d hd n
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      exact (pow_dvd_iff_le_padicVal hp.1 (by omega)).mpr hvpd_le
    · have hvpq : padicVal q p = 0 := by
        apply padicVal_eq_zero_of_not_dvd
        intro hdq
        rcases hp.2 q hdq with h1 | h2
        · exact hq.ne_one h1
        · exact hqp h2
      have hvq_le : padicVal q d ≤ padicVal q n := by
        have h1 : padicVal q d ≤ padicVal q (p * n) := by
          rcases hdpn with ⟨c, hc⟩
          have hc_pos : 0 < c := by
            cases c with
            | zero => rw [Nat.mul_zero] at hc; have := Nat.mul_pos hp.pos (by omega : 0 < n); omega
            | succ _ => omega
          rw [hc, padicVal_mul hq (by omega) hc_pos]
          omega
        rw [padicVal_mul hq hp.pos (by omega), hvpq, Nat.zero_add] at h1
        exact h1
      exact (pow_dvd_iff_le_padicVal hq.1 (by omega)).mpr hvq_le

/-- Core Dwork Termwise Congruence:
    For any Witt sequence `a`, prime `p`, `n ≥ 1`, and bound `K ≥ n + 1`,
    the partial ghost sum for `p * n` up to `K` agrees with `ghostMap a n` mod `p^{v_p(p*n)}`. -/
theorem ghost_partial_congr {p n : Nat} (hp : IsPrime p) (hn : 1 ≤ n) (a : Nat → Int)
    {K : Nat} (hK : n + 1 ≤ K) :
    (p : Int) ^ padicVal p (p * n) ∣
      (sumInt K (fun d => if 1 ≤ d ∧ d ∣ p * n then (d : Int) * (a d) ^ (p * n / d) else 0)
       - ghostMap a n) := by
  -- Extend `ghostMap a n` to `sumInt K` by noting terms with `d ≥ n + 1` vanish since `d ∤ n`.
  have hext : ghostMap a n =
      sumInt K (fun d => if 1 ≤ d ∧ d ∣ n then (d : Int) * (a d) ^ (n / d) else 0) := by
    unfold ghostMap
    obtain ⟨t, rfl⟩ : ∃ t, K = (n + 1) + t := ⟨K - (n + 1), by omega⟩
    induction t with
    | zero => rfl
    | succ t iht =>
      have hstep : sumInt (n + 1 + (t + 1)) (fun d => if 1 ≤ d ∧ d ∣ n then (d : Int) * (a d) ^ (n / d) else 0)
          = sumInt (n + 1 + t) (fun d => if 1 ≤ d ∧ d ∣ n then (d : Int) * (a d) ^ (n / d) else 0)
            + (if 1 ≤ n + 1 + t ∧ (n + 1 + t) ∣ n then ((n + 1 + t : Nat) : Int) * (a (n + 1 + t)) ^ (n / (n + 1 + t)) else 0) := rfl
      rw [hstep]
      have hnd : ¬ (1 ≤ n + 1 + t ∧ (n + 1 + t) ∣ n) := by
        intro ⟨_, hdv⟩
        have := Nat.le_of_dvd (by omega) hdv
        omega
      simp only [hnd, ↓reduceIte, Int.add_zero]
      exact iht (by omega)
  rw [hext]
  have hsub_sum : ∀ M : Nat,
      sumInt M (fun d => if 1 ≤ d ∧ d ∣ p * n then (d : Int) * (a d) ^ (p * n / d) else 0)
      - sumInt M (fun d => if 1 ≤ d ∧ d ∣ n then (d : Int) * (a d) ^ (n / d) else 0)
      = sumInt M (fun d =>
          (if 1 ≤ d ∧ d ∣ p * n then (d : Int) * (a d) ^ (p * n / d) else 0)
          - (if 1 ≤ d ∧ d ∣ n then (d : Int) * (a d) ^ (n / d) else 0)) := by
    intro M
    induction M with
    | zero => simp [sumInt]
    | succ k ihk =>
      simp only [sumInt]
      omega
  rw [hsub_sum K]
  apply sumInt_dvd
  intro d _
  by_cases hd1 : 1 ≤ d
  · by_cases hdn : d ∣ n
    · have hdpn : d ∣ p * n := Nat.dvd_trans hdn (Nat.dvd_mul_left n p)
      simp only [hd1, hdpn, hdn, and_self, ↓reduceIte]
      rw [← Int.mul_sub]
      rcases hdn with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        cases q with
        | zero => rw [Nat.mul_zero] at hq; omega
        | succ _ => omega
      have hdiv1 : n / d = q := by rw [hq, Nat.mul_div_right q (by omega)]
      have hdiv2 : p * n / d = p * q := by
        have : p * n = d * (p * q) := by
          rw [hq, ← Nat.mul_assoc, Nat.mul_comm p d, Nat.mul_assoc]
        rw [this, Nat.mul_div_right (p * q) (by omega)]
      rw [hdiv1, hdiv2]
      have hvk_q := pow_padicVal_dvd p q (by omega)
      have hv_pn : padicVal p (p * n) = padicVal p d + (padicVal p q + 1) := by
        rw [padicVal_mul_prime hp.1 (by omega), hq, padicVal_mul hp (by omega) (by omega)]
        omega
      generalize padicVal p q = k at hvk_q hv_pn
      rcases hvk_q with ⟨m, hm⟩
      rw [hv_pn, Int.pow_add]
      have hd_dvd : (p : Int) ^ padicVal p d ∣ (d : Int) := by
        rw [← Int.natCast_pow, int_coe_dvd_iff]
        simpa using pow_padicVal_dvd p d (by omega)
      have hpow_dvd : (p : Int) ^ (k + 1) ∣ ((a d) ^ (p * q) - (a d) ^ q) := by
        have h1 : (a d) ^ (p * q) = ((a d) ^ m) ^ (p ^ (k + 1)) := by
          rw [int_pow_mul, hm, Nat.pow_succ]
          have : m * (p ^ k * p) = p * (p ^ k * m) := by
            calc
              m * (p ^ k * p) = (p ^ k * p) * m := Nat.mul_comm _ _
              _ = (p * p ^ k) * m := by rw [Nat.mul_comm (p ^ k) p]
              _ = p * (p ^ k * m) := Nat.mul_assoc _ _ _
          rw [this]
        have h2 : (a d) ^ q = ((a d) ^ m) ^ (p ^ k) := by
          rw [int_pow_mul, hm, Nat.mul_comm]
        rw [h1, h2]
        exact int_pow_prime_pow_sub_dvd hp ((a d) ^ m) k
      rcases hd_dvd with ⟨u1, hu1⟩
      rcases hpow_dvd with ⟨u2, hu2⟩
      refine ⟨u1 * u2, ?_⟩
      rw [hu1, hu2]
      calc
        (p : Int) ^ padicVal p d * u1 * ((p : Int) ^ (k + 1) * u2)
            = (p : Int) ^ padicVal p d * (u1 * ((p : Int) ^ (k + 1) * u2)) := by
                rw [Int.mul_assoc]
        _ = (p : Int) ^ padicVal p d * ((p : Int) ^ (k + 1) * (u1 * u2)) := by
                congr 1
                rw [← Int.mul_assoc, Int.mul_comm u1 ((p : Int) ^ (k + 1)), Int.mul_assoc]
        _ = (p : Int) ^ padicVal p d * (p : Int) ^ (k + 1) * (u1 * u2) := by
                rw [← Int.mul_assoc]
    · by_cases hdpn : d ∣ p * n
      · simp only [hd1, hdpn, hdn, and_self, and_false, ↓reduceIte, Int.sub_zero]
        have hpr_d : p ^ padicVal p (p * n) ∣ d :=
          prime_pow_dvd_of_dvd_mul_not_dvd hp hd1 hn hdpn hdn
        have hd_int : (p : Int) ^ padicVal p (p * n) ∣ (d : Int) := by
          rw [← Int.natCast_pow, int_coe_dvd_iff]
          simpa using hpr_d
        exact Int.dvd_mul_of_dvd_left hd_int
      · simp only [hd1, hdpn, hdn, and_false, ↓reduceIte, Int.sub_self]
        exact Int.dvd_zero _
  · simp only [hd1, false_and, ↓reduceIte, Int.sub_self]
    exact Int.dvd_zero _

/-- Theorem 2C.1 (Soundness of Big Witt Ghost Map into Dwork Filter):
    Every big-Witt sequence `a : Nat -> Int` produces a ghost trajectory in `DworkFilter`. -/
theorem ghostMap_mem_dworkFilter (a : Nat → Int) : DworkFilter (ghostMap a) := by
  intro p n hp hn
  have hle : n + 1 ≤ p * n + 1 := by
    have : 1 * n ≤ p * n := Nat.mul_le_mul_right n (by have := hp.1; omega)
    omega
  exact ghost_partial_congr hp hn a hle

/-- Theorem 2C.2 (Injectivity of Big Witt Ghost Map):
    Two sequences with identical ghost trajectories agree at every `n ≥ 1`. -/
theorem ghostMap_injective {a b : Nat → Int} (h : ∀ n : Nat, 1 ≤ n → ghostMap a n = ghostMap b n) :
    ∀ n : Nat, 1 ≤ n → a n = b n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hgn := h n hn
    rw [ghostMap_split a hn, ghostMap_split b hn] at hgn
    have hprop : ghostProperSum a n = ghostProperSum b n := by
      unfold ghostProperSum
      apply sumInt_congr
      intro d hd
      by_cases hcond : 1 ≤ d ∧ d ∣ n
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        rw [ih d hd hcond.1]
      · simp only [hcond, ↓reduceIte]
    rw [hprop] at hgn
    have hmul : (n : Int) * a n = (n : Int) * b n := by omega
    exact int_mul_left_cancel (by omega) hmul

/-- Constructive Witt coordinate inversion from a Dwork-filtered ruliad trajectory `w`. -/
def wittCoord (w : Nat → Int) (n : Nat) : Int :=
  if _h : 1 ≤ n then
    (w n - sumInt n (fun d =>
      if _hd : 1 ≤ d ∧ d ∣ n ∧ d < n then
        (d : Int) * (wittCoord w d) ^ (n / d)
      else 0)) / (n : Int)
  else
    0
termination_by n
decreasing_by
  exact _hd.2.2

theorem ghostProperSum_wittCoord (w : Nat → Int) (n : Nat) :
    sumInt n (fun d => if _hd : 1 ≤ d ∧ d ∣ n ∧ d < n then
        (d : Int) * (wittCoord w d) ^ (n / d) else 0)
    = ghostProperSum (wittCoord w) n := by
  unfold ghostProperSum
  apply sumInt_congr
  intro d hd
  by_cases hc : 1 ≤ d ∧ d ∣ n
  · simp [hc.1, hc.2, hd]
  · have hneg : ¬ (1 ≤ d ∧ d ∣ n ∧ d < n) := fun h => hc ⟨h.1, h.2.1⟩
    simp [hneg, hc]

/-- Theorem 2C.3 (Completeness / Exact Surjectivity of Big Witt Ghost Map onto Dwork Filter):
    Every trajectory `w` passing the Dwork coarse-graining filter arises from a UNIQUE
    big-Witt coordinate sequence `a = wittCoord w`. -/
theorem dworkFilter_ghostMap_wittCoord {w : Nat → Int} (hw : DworkFilter w) :
    ∀ n : Nat, 1 ≤ n → ghostMap (wittCoord w) n = w n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    -- It suffices to prove `(n : Int) ∣ (w n - ghostProperSum (wittCoord w) n)`
    have hdiv_n : (n : Int) ∣ (w n - ghostProperSum (wittCoord w) n) := by
      apply int_dvd_of_prime_pow_dvd hn
      intro p hp
      by_cases hpn : p ∣ n
      · rcases hpn with ⟨m, hm⟩
        have hm_pos : 1 ≤ m := by
          cases m with
          | zero => rw [Nat.mul_zero] at hm; omega
          | succ _ => omega
        have hm_lt : m < n := by
          have hp2 := hp.1
          have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp2
          omega
        have hih_m : ghostMap (wittCoord w) m = w m := ih m hm_lt hm_pos
        have hpm_ge : m + 1 ≤ p * m := by
          have hp2 := hp.1
          have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp2
          omega
        have hcong1 : (p : Int) ^ padicVal p (p * m) ∣
            (ghostProperSum (wittCoord w) (p * m) - ghostMap (wittCoord w) m) := by
          exact ghost_partial_congr hp hm_pos (wittCoord w) hpm_ge
        have hcong2 : (p : Int) ^ padicVal p (p * m) ∣ (w (p * m) - w m) :=
          hw p m hp hm_pos
        rw [hih_m] at hcong1
        rw [hm]
        have hdiff := Int.dvd_sub hcong2 hcong1
        have heq : (w (p * m) - w m) - (ghostProperSum (wittCoord w) (p * m) - w m)
            = w (p * m) - ghostProperSum (wittCoord w) (p * m) := by omega
        rw [heq] at hdiff
        exact hdiff
      · rw [padicVal_eq_zero_of_not_dvd hpn, Int.pow_zero]
        exact Int.one_dvd _
    rw [ghostMap_split (wittCoord w) hn]
    have hdef : wittCoord w n = (w n - ghostProperSum (wittCoord w) n) / (n : Int) := by
      conv => lhs; unfold wittCoord
      split
      · rw [ghostProperSum_wittCoord]
      · rename_i hneg; exact False.elim (hneg hn)
    rw [hdef, Int.mul_ediv_cancel' hdiv_n]
    omega

/-- Theorem 2C.4 (Bijection): Every `w ∈ DworkFilter` has a UNIQUE Witt preimage on `n ≥ 1`. -/
theorem dworkFilter_unique_witt {w : Nat → Int} (hw : DworkFilter w) :
    (∀ n : Nat, 1 ≤ n → ghostMap (wittCoord w) n = w n) ∧
    (∀ a : Nat → Int, (∀ n : Nat, 1 ≤ n → ghostMap a n = w n) →
      ∀ n : Nat, 1 ≤ n → a n = wittCoord w n) := by
  refine ⟨dworkFilter_ghostMap_wittCoord hw, ?_⟩
  intro a ha
  apply ghostMap_injective
  intro n hn
  rw [ha n hn, dworkFilter_ghostMap_wittCoord hw n hn]

/-- Theorem 2C.5 (Subring & Commuting Frobenius Lift Structure on `DworkFilter = W(Z)`):
    `DworkFilter` is a subring of `Nat -> Int` closed under `sigmaShift p`, and every
    `sigmaShift p` lifts Frobenius `w -> w^p` modulo `p * DworkFilter`. -/
theorem dworkFilter_zero : DworkFilter (fun _ => 0) := by
  intro p n _ _; simp

theorem dworkFilter_one : DworkFilter (fun _ => 1) := by
  intro p n _ _; simp

theorem dworkFilter_add {u v : Nat → Int} (hu : DworkFilter u) (hv : DworkFilter v) :
    DworkFilter (fun n => u n + v n) := by
  intro p n hp hn
  have h1 := hu p n hp hn
  have h2 := hv p n hp hn
  have heq : (u (p * n) + v (p * n)) - (u n + v n) = (u (p * n) - u n) + (v (p * n) - v n) := by omega
  rw [heq]
  exact Int.dvd_add h1 h2

theorem dworkFilter_neg {u : Nat → Int} (hu : DworkFilter u) :
    DworkFilter (fun n => -u n) := by
  intro p n hp hn
  have h1 := hu p n hp hn
  have heq : -u (p * n) - -u n = -(u (p * n) - u n) := by omega
  rw [heq]
  exact Int.dvd_neg.mpr h1

theorem dworkFilter_mul {u v : Nat → Int} (hu : DworkFilter u) (hv : DworkFilter v) :
    DworkFilter (fun n => u n * v n) := by
  intro p n hp hn
  have h1 := hu p n hp hn
  have h2 := hv p n hp hn
  have heq : u (p * n) * v (p * n) - u n * v n
      = (u (p * n) - u n) * v (p * n) + u n * (v (p * n) - v n) := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  rw [heq]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left h1) (Int.dvd_mul_of_dvd_right h2)

theorem dworkFilter_sigmaShift {p : Nat} (hp : IsPrime p) {w : Nat → Int} (hw : DworkFilter w) :
    DworkFilter (sigmaShift p w) := by
  intro q n hq hn
  unfold sigmaShift
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos (by omega)
  have hcomm : p * (q * n) = q * (p * n) := by
    rw [← Nat.mul_assoc, Nat.mul_comm p q, Nat.mul_assoc]
  rw [hcomm]
  have h := hw q (p * n) hq hpn
  have hle : padicVal q (q * n) ≤ padicVal q (q * (p * n)) := by
    rw [padicVal_mul_prime hq.1 (by omega), padicVal_mul_prime hq.1 hpn,
        padicVal_mul hq hp.pos (by omega)]
    omega
  exact Int.dvd_trans (int_pow_dvd_pow (q : Int) hle) h

/-- Global Frobenius Lift Congruence on `W(Z) = Dwork(Z)`:
    For every prime `p` and `w ∈ DworkFilter`, there exists `u ∈ DworkFilter`
    such that `sigma_p(w)_n = (w_n)^p + p * u_n` for all `n ≥ 1`. -/
theorem dwork_sigma_lift_frobenius {p : Nat} (hp : IsPrime p) {w : Nat → Int} (hw : DworkFilter w) :
    ∃ u : Nat → Int, DworkFilter u ∧
      (∀ n : Nat, 1 ≤ n → sigmaShift p w n = (w n) ^ p + (p : Int) * u n) := by
  let u : Nat → Int := fun n => (w (p * n) - (w n) ^ p) / (p : Int)
  have hdiv_p : ∀ n : Nat, 1 ≤ n → (p : Int) ∣ (w (p * n) - (w n) ^ p) := by
    intro n hn
    have h1 := hw p n hp hn
    have hv_ge : 1 ≤ padicVal p (p * n) := by
      rw [padicVal_mul_prime hp.1 (by omega)]; omega
    have h1' : (p : Int) ∣ (w (p * n) - w n) := by
      have := Int.dvd_trans (int_pow_dvd_pow (p : Int) hv_ge) h1
      simpa [Int.pow_one] using this
    have h2 : (p : Int) ∣ (w n - (w n) ^ p) := by
      have hf := fermat_int hp (w n)
      have : w n - (w n) ^ p = -(w n ^ p - w n) := by omega
      rw [this]; exact Int.dvd_neg.mpr hf
    have hsum := Int.dvd_add h1' h2
    have heq : (w (p * n) - w n) + (w n - (w n) ^ p) = w (p * n) - (w n) ^ p := by omega
    rw [heq] at hsum
    exact hsum
  have hu_spec : ∀ n : Nat, 1 ≤ n → (p : Int) * u n = w (p * n) - (w n) ^ p := by
    intro n hn
    exact Int.mul_ediv_cancel' (hdiv_p n hn)
  refine ⟨u, ?_, ?_⟩
  · intro q n hq hn
    have hqn : 1 ≤ q * n := Nat.mul_pos hq.pos (by omega)
    by_cases hqp : q = p
    · subst q
      -- `q = p`: let `r = v_p(p * n) ≥ 1`, so `v_p(p * (p * n)) = r + 1`.
      -- Need `p^r ∣ (u (p*n) - u n)`, equiv to `p^(r+1) ∣ (p * u (p*n) - p * u n)`.
      have hr_ge : 1 ≤ padicVal p (p * n) := by
        rw [padicVal_mul_prime hp.1 (by omega)]; omega
      have h1 : (p : Int) ^ (padicVal p (p * n) + 1) ∣ (w (p * (p * n)) - w (p * n)) := by
        have hv : padicVal p (p * (p * n)) = padicVal p (p * n) + 1 := by
          rw [padicVal_mul_prime hp.1 hqn]; omega
        rw [← hv]
        exact hw p (p * n) hp hqn
      have h2 : (p : Int) ^ (padicVal p (p * n) + 1) ∣ ((w (p * n)) ^ p - (w n) ^ p) :=
        prime_pow_lift_congr hp hr_ge (hw p n hp hn)
      have hsub := Int.dvd_sub h1 h2
      have heq : (w (p * (p * n)) - w (p * n)) - ((w (p * n)) ^ p - (w n) ^ p)
          = (p : Int) * (u (p * n) - u n) := by
        rw [Int.mul_sub, hu_spec (p * n) hqn, hu_spec n hn]
        omega
      rw [heq] at hsub
      rcases hsub with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      apply int_mul_left_cancel (by have := hp.1; omega : (p : Int) ≠ 0)
      rw [hc, Int.pow_succ, Int.mul_comm ((p : Int) ^ padicVal p (p * n)) (p : Int), Int.mul_assoc]
    · -- `q ≠ p`: `gcd(p, q^s) = 1`, and `q^s ∣ p * (u (q*n) - u n)`.
      have h1 : (q : Int) ^ padicVal q (q * n) ∣ (w (p * (q * n)) - w (p * n)) := by
        have hcomm : p * (q * n) = q * (p * n) := by
          rw [← Nat.mul_assoc, Nat.mul_comm p q, Nat.mul_assoc]
        rw [hcomm]
        have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos (by omega)
        have hv : padicVal q (q * (p * n)) = padicVal q (q * n) := by
          rw [padicVal_mul_prime hq.1 hpn, padicVal_mul_prime hq.1 (by omega),
              padicVal_mul hq hp.pos (by omega)]
          have hvqp : padicVal q p = 0 := by
            apply padicVal_eq_zero_of_not_dvd
            intro hd
            rcases hp.2 q hd with h1 | h2
            · exact hq.ne_one h1
            · exact hqp h2
          omega
        rw [← hv]
        exact hw q (p * n) hq hpn
      have h2 : (q : Int) ^ padicVal q (q * n) ∣ ((w (q * n)) ^ p - (w n) ^ p) := by
        -- For any ring elements `x ≡ y (mod m)`, `x^p ≡ y^p (mod m)`
        have hpow_mod : ∀ (m x y : Int) (k : Nat), m ∣ (x - y) → m ∣ (x ^ k - y ^ k) := by
          intro m x y k hxy
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Int.pow_succ, Int.pow_succ]
            have he : x ^ k * x - y ^ k * y = (x ^ k - y ^ k) * x + y ^ k * (x - y) := by
              rw [Int.sub_mul, Int.mul_sub]; omega
            rw [he]
            exact Int.dvd_add (Int.dvd_mul_of_dvd_left ihk) (Int.dvd_mul_of_dvd_right hxy)
        exact hpow_mod _ _ _ p (hw q n hq hn)
      have hsub := Int.dvd_sub h1 h2
      have heq : (w (p * (q * n)) - w (p * n)) - ((w (q * n)) ^ p - (w n) ^ p)
          = (p : Int) * (u (q * n) - u n) := by
        rw [Int.mul_sub, hu_spec (q * n) hqn, hu_spec n hn]
        omega
      rw [heq] at hsub
      -- Cancel `p` from `q^s ∣ p * (u (q*n) - u n)` using `gcd(q^s, p) = 1`
      rw [← Int.natCast_pow, int_coe_dvd_iff, Int.natAbs_mul] at hsub
      have hq_nd_p : ¬ (q ∣ p) := by
        intro hd
        rcases hp.2 q hd with h1 | h2
        · exact hq.ne_one h1
        · exact hqp h2
      have hgcd1 : Nat.gcd (q ^ padicVal q (q * n)) p = 1 :=
        gcd_prime_pow_eq_one_of_not_dvd hq hq_nd_p
      have hdvd_nat : q ^ padicVal q (q * n) ∣ (u (q * n) - u n).natAbs := by
        have hpa : (p : Int).natAbs = p := Int.natAbs_natCast p
        rw [hpa] at hsub
        have hA : q ^ padicVal q (q * n) ∣ q ^ padicVal q (q * n) * (u (q * n) - u n).natAbs :=
          Nat.dvd_mul_right _ _
        have hB : q ^ padicVal q (q * n) ∣ p * (u (q * n) - u n).natAbs := hsub
        have hC := Nat.dvd_gcd hA hB
        rw [Nat.gcd_mul_right, hgcd1, Nat.one_mul] at hC
        exact hC
      rw [← Int.natCast_pow, int_coe_dvd_iff]
      exact hdvd_nat
  · intro n hn
    unfold sigmaShift
    have := hu_spec n hn
    omega

/-! ### Theorem 2D: Categorical Universal Property (Right-Adjoint Uniqueness of `W(Z)`) -/

/-- Commutative unital ring + commuting prime-Frobenius lifts (`CausalFrobHistory`),
    axiomatizing an arbitrary causally-invariant multiway arithmetic history in the ruliad. -/
structure CausalFrobHistory (B : Type) where
  zero : B
  one : B
  add : B → B → B
  neg : B → B
  mul : B → B → B
  /-- Full commutative unital ring axioms on `B`. -/
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  /-- Natural power `b ^ k` in `B`. -/
  pow : B → Nat → B
  pow_zero : ∀ b, pow b 0 = one
  pow_succ : ∀ b k, pow b (k + 1) = mul (pow b k) b
  /-- Scalar multiplication by `Nat` in `B` (for `p * y`). -/
  nsmul : Nat → B → B
  nsmul_zero : ∀ b, nsmul 0 b = zero
  nsmul_succ : ∀ n b, nsmul (n + 1) b = add (nsmul n b) b
  /-- Commuting prime Frobenius lifts `psi_p : B -> B`. -/
  psi : (p : Nat) → IsPrime p → B → B
  psi_zero : ∀ p hp, psi p hp zero = zero
  psi_one : ∀ p hp, psi p hp one = one
  psi_add : ∀ p hp x y, psi p hp (add x y) = add (psi p hp x) (psi p hp y)
  psi_neg : ∀ p hp x, psi p hp (neg x) = neg (psi p hp x)
  psi_mul : ∀ p hp x y, psi p hp (mul x y) = mul (psi p hp x) (psi p hp y)
  /-- Axiom (O2a): Modular Frobenius fidelity `psi_p(b) = b^p + p * y`. -/
  psi_lift : ∀ p hp b, ∃ y : B, psi p hp b = add (pow b p) (nsmul p y)
  /-- Axiom (O2b): Cross-prime causal invariance (confluence) `psi_p ∘ psi_q = psi_q ∘ psi_p`. -/
  psi_comm : ∀ p hp q hq b, psi p hp (psi q hq b) = psi q hq (psi p hp b)

/-- Ring homomorphism `f : B -> Int` (observation at scale `n = 1`). -/
structure ObsHom {B : Type} (H : CausalFrobHistory B) where
  toFun : B → Int
  map_zero : toFun H.zero = 0
  map_one : toFun H.one = 1
  map_add : ∀ x y, toFun (H.add x y) = toFun x + toFun y
  map_neg : ∀ x, toFun (H.neg x) = -(toFun x)
  map_mul : ∀ x y, toFun (H.mul x y) = toFun x * toFun y

theorem ObsHom.map_pow {B : Type} {H : CausalFrobHistory B} (f : ObsHom H) (b : B) :
    ∀ k : Nat, f.toFun (H.pow b k) = (f.toFun b) ^ k := by
  intro k
  induction k with
  | zero => rw [H.pow_zero, f.map_one, Int.pow_zero]
  | succ k ih => rw [H.pow_succ, f.map_mul, ih, Int.pow_succ]

theorem ObsHom.map_nsmul {B : Type} {H : CausalFrobHistory B} (f : ObsHom H) (b : B) :
    ∀ k : Nat, f.toFun (H.nsmul k b) = (k : Int) * f.toFun b := by
  intro k
  induction k with
  | zero => rw [H.nsmul_zero, f.map_zero]; simp
  | succ k ih =>
    rw [H.nsmul_succ, f.map_add, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

theorem CausalFrobHistory.psi_pow {B : Type} (H : CausalFrobHistory B)
    (p : Nat) (hp : IsPrime p) (b : B) :
    ∀ k : Nat, H.psi p hp (H.pow b k) = H.pow (H.psi p hp b) k := by
  intro k
  induction k with
  | zero => rw [H.pow_zero, H.pow_zero, H.psi_one]
  | succ k ih => rw [H.pow_succ, H.pow_succ, H.psi_mul, ih]

theorem CausalFrobHistory.psi_nsmul {B : Type} (H : CausalFrobHistory B)
    (p : Nat) (hp : IsPrime p) (b : B) :
    ∀ k : Nat, H.psi p hp (H.nsmul k b) = H.nsmul k (H.psi p hp b) := by
  intro k
  induction k with
  | zero => rw [H.nsmul_zero, H.nsmul_zero, H.psi_zero]
  | succ k ih => rw [H.nsmul_succ, H.nsmul_succ, H.psi_add, ih]

/-- Iterated prime Frobenius `psi^k_p : B -> B`. -/
def iterPsi {B : Type} (H : CausalFrobHistory B) (p : Nat) (hp : IsPrime p) : Nat → B → B
  | 0, b => b
  | k + 1, b => H.psi p hp (iterPsi H p hp k b)

theorem iterPsi_add {B : Type} (H : CausalFrobHistory B) (p : Nat) (hp : IsPrime p)
    (j k : Nat) (b : B) :
    iterPsi H p hp (j + k) b = iterPsi H p hp j (iterPsi H p hp k b) := by
  induction j with
  | zero => simp [iterPsi]
  | succ j ih =>
    have heq : (j + 1) + k = (j + k) + 1 := by omega
    rw [heq]
    simp only [iterPsi, ih]

theorem iterPsi_comm {B : Type} (H : CausalFrobHistory B) (p : Nat) (hp : IsPrime p)
    (q : Nat) (hq : IsPrime q) (k : Nat) (b : B) :
    H.psi q hq (iterPsi H p hp k b) = iterPsi H p hp k (H.psi q hq b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterPsi]
    rw [H.psi_comm q hq p hp, ih]

theorem iterPsi_ring_add {B : Type} (H : CausalFrobHistory B) (p : Nat) (hp : IsPrime p)
    (k : Nat) (x y : B) :
    iterPsi H p hp k (H.add x y) = H.add (iterPsi H p hp k x) (iterPsi H p hp k y) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterPsi, ih, H.psi_add]

theorem iterPsi_ring_mul {B : Type} (H : CausalFrobHistory B) (p : Nat) (hp : IsPrime p)
    (k : Nat) (x y : B) :
    iterPsi H p hp k (H.mul x y) = H.mul (iterPsi H p hp k x) (iterPsi H p hp k y) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterPsi, ih, H.psi_mul]

theorem iterPsi_pow {B : Type} (H : CausalFrobHistory B) (p : Nat) (hp : IsPrime p)
    (k m : Nat) (b : B) :
    iterPsi H p hp k (H.pow b m) = H.pow (iterPsi H p hp k b) m := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterPsi, ih, H.psi_pow]

theorem iterPsi_nsmul {B : Type} (H : CausalFrobHistory B) (p : Nat) (hp : IsPrime p)
    (k m : Nat) (b : B) :
    iterPsi H p hp k (H.nsmul m b) = H.nsmul m (iterPsi H p hp k b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterPsi, ih, H.psi_nsmul]

/-- The 5-line Generalized Dwork Induction on ANY `CausalFrobHistory B`:
    `p^r ∣ (f(psi_p^r(x)) - f(psi_p^(r-1)(x)))` for all `r ≥ 1` and `x : B`. -/
theorem obs_iterPsi_dwork {B : Type} {H : CausalFrobHistory B} (f : ObsHom H)
    {p : Nat} (hp : IsPrime p) :
    ∀ r : Nat, 1 ≤ r → ∀ x : B,
      (p : Int) ^ r ∣ (f.toFun (iterPsi H p hp r x) - f.toFun (iterPsi H p hp (r - 1) x)) := by
  intro r
  induction r with
  | zero => omega
  | succ r ih =>
    intro _ x
    cases r with
    | zero =>
      -- Base case `r = 1`: `f(psi_p(x)) = f(x)^p + p * f(y) ≡ f(x) (mod p)`
      rcases H.psi_lift p hp x with ⟨y, hy⟩
      simp only [iterPsi, Nat.sub_self]
      have hpow1 : (p : Int) ^ (0 + 1) = (p : Int) := Int.pow_one _
      rw [hpow1, hy, f.map_add, f.map_pow, f.map_nsmul]
      have hf := fermat_int hp (f.toFun x)
      have heq : (f.toFun x) ^ p + (p : Int) * f.toFun y - f.toFun x
          = ((f.toFun x) ^ p - f.toFun x) + (p : Int) * f.toFun y := by omega
      rw [heq]
      exact Int.dvd_add hf ⟨f.toFun y, rfl⟩
    | succ r =>
      -- Inductive step `r + 1 -> r + 2`:
      rcases H.psi_lift p hp x with ⟨y, hy⟩
      have h1 : iterPsi H p hp (r + 2) x = iterPsi H p hp (r + 1) (H.psi p hp x) := by
        have := iterPsi_add H p hp (r + 1) 1 x
        simpa [iterPsi] using this
      have h2 : iterPsi H p hp (r + 1) x = iterPsi H p hp r (H.psi p hp x) := by
        have := iterPsi_add H p hp r 1 x
        simpa [iterPsi] using this
      have hsub : r + 2 - 1 = r + 1 := by omega
      rw [hsub, h1, h2, hy]
      rw [iterPsi_ring_add, iterPsi_pow, iterPsi_nsmul,
          iterPsi_ring_add, iterPsi_pow, iterPsi_nsmul]
      rw [f.map_add, f.map_pow, f.map_nsmul, f.map_add, f.map_pow, f.map_nsmul]
      have ih_x := ih (by omega) x
      have ih_y := ih (by omega) y
      have hsub' : r + 1 - 1 = r := by omega
      rw [hsub'] at ih_x ih_y
      have hpart1 : (p : Int) ^ (r + 2) ∣
          ((f.toFun (iterPsi H p hp (r + 1) x)) ^ p - (f.toFun (iterPsi H p hp r x)) ^ p) :=
        prime_pow_lift_congr hp (by omega) ih_x
      have hpart2 : (p : Int) ^ (r + 2) ∣
          ((p : Int) * f.toFun (iterPsi H p hp (r + 1) y) - (p : Int) * f.toFun (iterPsi H p hp r y)) := by
        rw [← Int.mul_sub, Int.pow_succ, Int.mul_comm ((p : Int) ^ (r + 1)) (p : Int)]
        exact Int.mul_dvd_mul_left (p : Int) ih_y
      have hcomb := Int.dvd_add hpart1 hpart2
      have heq :
          ((f.toFun (iterPsi H p hp (r + 1) x)) ^ p - (f.toFun (iterPsi H p hp r x)) ^ p)
          + ((p : Int) * f.toFun (iterPsi H p hp (r + 1) y) - (p : Int) * f.toFun (iterPsi H p hp r y))
          = ((f.toFun (iterPsi H p hp (r + 1) x)) ^ p + (p : Int) * f.toFun (iterPsi H p hp (r + 1) y))
            - ((f.toFun (iterPsi H p hp r x)) ^ p + (p : Int) * f.toFun (iterPsi H p hp r y)) := by omega
      rw [heq] at hcomb
      exact hcomb

/-- Multiplicative action `psi^n` for arbitrary `n ≥ 1`, defined cleanly via
    applying `iterPsi H p hp (padicVal p n)` for every prime `p ≤ n`! -/
def psiUpTo {B : Type} (H : CausalFrobHistory B) (n : Nat) : Nat → B → B
  | 0, b => b
  | k + 1, b =>
    if h : IsPrime (k + 1) then
      iterPsi H (k + 1) h (padicVal (k + 1) n) (psiUpTo H n k b)
    else
      psiUpTo H n k b

def psiNat {B : Type} (H : CausalFrobHistory B) (n : Nat) (b : B) : B :=
  psiUpTo H n n b

theorem psiUpTo_eq_of_ge {B : Type} (H : CausalFrobHistory B) {n k : Nat} (hn : 1 ≤ n) (hk : n ≤ k)
    (b : B) : psiUpTo H n k b = psiUpTo H n n b := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : k + 1 = n
    · rw [heq]
    · simp only [psiUpTo]
      split
      · rename_i hpr
        have hnd : ¬ ((k + 1) ∣ n) := by
          intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        rw [padicVal_eq_zero_of_not_dvd hnd]
        simpa [iterPsi] using ih (by omega)
      · exact ih (by omega)

theorem psiUpTo_comm_psi {B : Type} (H : CausalFrobHistory B) (n k : Nat)
    (p : Nat) (hp : IsPrime p) (b : B) :
    H.psi p hp (psiUpTo H n k b) = psiUpTo H n k (H.psi p hp b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [psiUpTo]
    split
    · rename_i hpr
      rw [iterPsi_comm, ih]
    · exact ih

theorem psiUpTo_mul_prime {B : Type} (H : CausalFrobHistory B) {p n k : Nat}
    (hp : IsPrime p) (hn : 1 ≤ n) (hpk : p ≤ k) (b : B) :
    psiUpTo H (p * n) k b = H.psi p hp (psiUpTo H n k b) := by
  induction k with
  | zero => have := hp.1; omega
  | succ k ih =>
    simp only [psiUpTo]
    by_cases hkp : k + 1 = p
    · subst hkp
      simp only [hp, ↓reduceDIte]
      have hvp : padicVal (k + 1) ((k + 1) * n) = 1 + padicVal (k + 1) n :=
        padicVal_mul_prime hp.1 (by omega)
      -- For `j ≤ k < k + 1`, `v_j((k+1) * n) = v_j(n)` for every prime `j`!
      have hlow : ∀ j : Nat, j ≤ k → psiUpTo H ((k + 1) * n) j b = psiUpTo H n j b := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hj
          simp only [psiUpTo]
          split
          · rename_i hjpr
            have hvj : padicVal (j + 1) ((k + 1) * n) = padicVal (j + 1) n := by
              rw [padicVal_mul hjpr hp.pos (by omega)]
              have hnd : ¬ ((j + 1) ∣ k + 1) := by
                intro hd
                rcases hp.2 (j + 1) hd with h1 | h2
                · exact hjpr.ne_one h1
                · omega
              rw [padicVal_eq_zero_of_not_dvd hnd, Nat.zero_add]
            rw [hvj, ihj (by omega)]
          · exact ihj (by omega)
      rw [hvp, hlow k (Nat.le_refl k)]
      have hadd := iterPsi_add H (k + 1) hp 1 (padicVal (k + 1) n) (psiUpTo H n k b)
      simpa [iterPsi] using hadd
    · split
      · rename_i hq
        have hvq : padicVal (k + 1) (p * n) = padicVal (k + 1) n := by
          rw [padicVal_mul hq hp.pos (by omega)]
          have hnd : ¬ ((k + 1) ∣ p) := by
            intro hd
            rcases hp.2 (k + 1) hd with h1 | h2
            · exact hq.ne_one h1
            · exact hkp h2
          rw [padicVal_eq_zero_of_not_dvd hnd, Nat.zero_add]
        rw [hvq, ih (by omega), ← iterPsi_comm]
      · exact ih (by omega)

theorem psiNat_one {B : Type} (H : CausalFrobHistory B) (b : B) : psiNat H 1 b = b := by
  unfold psiNat psiUpTo
  have hnot1 : ¬ IsPrime 1 := fun h => by have := h.1; omega
  simp [hnot1, psiUpTo]

theorem psiNat_mul_prime {B : Type} (H : CausalFrobHistory B) {p n : Nat}
    (hp : IsPrime p) (hn : 1 ≤ n) (b : B) :
    psiNat H (p * n) b = H.psi p hp (psiNat H n b) := by
  unfold psiNat
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos (by omega)
  have hle_p : p ≤ p * n := Nat.le_mul_of_pos_right p (by omega)
  have hle_n : n ≤ p * n := Nat.le_mul_of_pos_left n hp.pos
  rw [psiUpTo_mul_prime H hp hn hle_p b, psiUpTo_eq_of_ge H hn hle_n b]

theorem psiNat_ring_zero {B : Type} (H : CausalFrobHistory B) (n : Nat) :
    psiNat H n H.zero = H.zero := by
  have hiter : ∀ (p : Nat) (hp : IsPrime p) (k : Nat), iterPsi H p hp k H.zero = H.zero := by
    intro p hp k; induction k with | zero => rfl | succ k ih => simp only [iterPsi, ih, H.psi_zero]
  unfold psiNat
  have aux : ∀ k : Nat, psiUpTo H n k H.zero = H.zero := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [psiUpTo]
      split
      · rw [ih, hiter]
      · exact ih
  exact aux n

theorem psiNat_ring_one {B : Type} (H : CausalFrobHistory B) (n : Nat) :
    psiNat H n H.one = H.one := by
  have hiter : ∀ (p : Nat) (hp : IsPrime p) (k : Nat), iterPsi H p hp k H.one = H.one := by
    intro p hp k; induction k with | zero => rfl | succ k ih => simp only [iterPsi, ih, H.psi_one]
  unfold psiNat
  have aux : ∀ k : Nat, psiUpTo H n k H.one = H.one := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [psiUpTo]
      split
      · rw [ih, hiter]
      · exact ih
  exact aux n

theorem psiNat_ring_neg {B : Type} (H : CausalFrobHistory B) (n : Nat) (x : B) :
    psiNat H n (H.neg x) = H.neg (psiNat H n x) := by
  have hiter : ∀ (p : Nat) (hp : IsPrime p) (k : Nat) (z : B),
      iterPsi H p hp k (H.neg z) = H.neg (iterPsi H p hp k z) := by
    intro p hp k z; induction k with | zero => rfl | succ k ih => simp only [iterPsi, ih, H.psi_neg]
  unfold psiNat
  have aux : ∀ k : Nat, psiUpTo H n k (H.neg x) = H.neg (psiUpTo H n k x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [psiUpTo]
      split
      · rw [ih, hiter]
      · exact ih
  exact aux n

theorem psiNat_ring_add {B : Type} (H : CausalFrobHistory B) (n : Nat) (x y : B) :
    psiNat H n (H.add x y) = H.add (psiNat H n x) (psiNat H n y) := by
  unfold psiNat
  have aux : ∀ k : Nat, psiUpTo H n k (H.add x y) = H.add (psiUpTo H n k x) (psiUpTo H n k y) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [psiUpTo]
      split
      · rw [ih, iterPsi_ring_add]
      · exact ih
  exact aux n

theorem psiNat_ring_mul {B : Type} (H : CausalFrobHistory B) (n : Nat) (x y : B) :
    psiNat H n (H.mul x y) = H.mul (psiNat H n x) (psiNat H n y) := by
  unfold psiNat
  have aux : ∀ k : Nat, psiUpTo H n k (H.mul x y) = H.mul (psiUpTo H n k x) (psiUpTo H n k y) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [psiUpTo]
      split
      · rw [ih, iterPsi_ring_mul]
      · exact ih
  exact aux n

/-- Extract `iterPsi H p hp r` out of `psiNat H (p^r * m)` when `p ∤ m`. -/
theorem psiNat_factor_prime_pow {B : Type} (H : CausalFrobHistory B) {p m : Nat}
    (hp : IsPrime p) (hm : 1 ≤ m) :
    ∀ r : Nat, ∀ b : B, psiNat H (p ^ r * m) b = iterPsi H p hp r (psiNat H m b) := by
  intro r
  induction r with
  | zero =>
    intro b; simp [iterPsi]
  | succ r ih =>
    intro b
    have hmul : p ^ (r + 1) * m = p * (p ^ r * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ r) p, Nat.mul_assoc]
    have hpos : 1 ≤ p ^ r * m := Nat.mul_pos (Nat.pow_pos hp.pos) (by omega)
    rw [hmul, psiNat_mul_prime H hp hpos, ih]
    rfl

/-- Canonical Universal Lift `universalLift f : B -> Nat -> Int` into `W(Z) = Dwork(Z)`. -/
def universalLift {B : Type} {H : CausalFrobHistory B} (f : ObsHom H) (b : B) (n : Nat) : Int :=
  f.toFun (psiNat H n b)

/-- Theorem 2D (Full Categorical Universal Property / Right-Adjoint Uniqueness of `W(Z) = Dwork(Z)`):
    For ANY causally-invariant commutative unital ring history `(B, {psi_p})` and ANY scale-1
    ring homomorphism `f : B -> Z`, `universalLift f` is the UNIQUE Frobenius-equivariant
    unital ring homomorphism `B -> Dwork(Z)` (preserving `0, 1, +, -, *`) lifting `f`! -/
theorem universal_witt_existence_and_uniqueness {B : Type} {H : CausalFrobHistory B} (f : ObsHom H) :
    -- 1. Lands in the Dwork coarse-graining filter (= Big Witt ring W(Z))
    (∀ b : B, DworkFilter (universalLift f b)) ∧
    -- 2. Preserves ALL unital ring operations (`0, 1, +, -, *`)
    (∀ n : Nat, universalLift f H.zero n = 0) ∧
    (∀ n : Nat, universalLift f H.one n = 1) ∧
    (∀ x : B, ∀ n : Nat, universalLift f (H.neg x) n = -(universalLift f x n)) ∧
    (∀ x y : B, ∀ n : Nat, universalLift f (H.add x y) n = universalLift f x n + universalLift f y n) ∧
    (∀ x y : B, ∀ n : Nat, universalLift f (H.mul x y) n = universalLift f x n * universalLift f y n) ∧
    -- 3. Frobenius-equivariant (intertwines `psi_p` with shift `sigma_p`)
    (∀ p : Nat, ∀ hp : IsPrime p, ∀ b : B, ∀ n : Nat, 1 ≤ n →
      universalLift f (H.psi p hp b) n = sigmaShift p (universalLift f b) n) ∧
    -- 4. Counit / scale-1 fidelity
    (∀ b : B, universalLift f b 1 = f.toFun b) ∧
    -- 5. UNIQUENESS: any Frobenius-equivariant lift of `f` equals `universalLift f` on all `n ≥ 1`!
    (∀ g : B → Nat → Int,
      (∀ p : Nat, ∀ hp : IsPrime p, ∀ b : B, ∀ n : Nat, 1 ≤ n →
        g (H.psi p hp b) n = sigmaShift p (g b) n) →
      (∀ b : B, g b 1 = f.toFun b) →
      ∀ b : B, ∀ n : Nat, 1 ≤ n → g b n = universalLift f b n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Lands in `DworkFilter`
    intro b p n hp hn
    unfold universalLift
    have hvk := pow_padicVal_dvd p n (by omega)
    have hnot := not_pow_succ_padicVal_dvd (n := n) hp.1 (by omega)
    have hv_pn : padicVal p (p * n) = padicVal p n + 1 := by
      rw [padicVal_mul_prime hp.1 (by omega)]; omega
    generalize padicVal p n = k at hvk hnot hv_pn
    rcases hvk with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      cases m with
      | zero => rw [Nat.mul_zero] at hm; omega
      | succ _ => omega
    have hpn_eq : p * n = p ^ (k + 1) * m := by
      rw [hm, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    rw [hv_pn, hpn_eq, hm]
    rw [psiNat_factor_prime_pow H hp hm_pos (k + 1) b,
        psiNat_factor_prime_pow H hp hm_pos k b]
    have hdw := obs_iterPsi_dwork f hp (k + 1) (by omega) (psiNat H m b)
    simpa using hdw
  · -- 2a. Zero
    intro n; unfold universalLift; rw [psiNat_ring_zero, f.map_zero]
  · -- 2b. One
    intro n; unfold universalLift; rw [psiNat_ring_one, f.map_one]
  · -- 2c. Negation
    intro x n; unfold universalLift; rw [psiNat_ring_neg, f.map_neg]
  · -- 2d. Addition
    intro x y n
    unfold universalLift
    rw [psiNat_ring_add, f.map_add]
  · -- 2e. Multiplication
    intro x y n
    unfold universalLift
    rw [psiNat_ring_mul, f.map_mul]
  · -- 3. Frobenius-equivariant
    intro p hp b n hn
    unfold universalLift sigmaShift
    dsimp only
    rw [psiNat_mul_prime H hp hn b]
    unfold psiNat
    rw [psiUpTo_comm_psi]
  · -- 4. Scale-1 fidelity
    intro b
    unfold universalLift
    rw [psiNat_one]
  · -- 5. UNIQUENESS by strong induction on `n ≥ 1`
    intro g hgequiv hg1 b n
    induction n using Nat.strongRecOn generalizing b with
    | ind n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        unfold universalLift
        rw [hg1 b, psiNat_one]
      · obtain ⟨p, hp, hpn⟩ := exists_prime_dvd n (by omega)
        rcases hpn with ⟨m, hm⟩
        have hm_pos : 1 ≤ m := by
          cases m with
          | zero => rw [Nat.mul_zero] at hm; omega
          | succ _ => omega
        have hm_lt : m < n := by
          have hp2 := hp.1
          have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp2
          omega
        rw [hm]
        have hstep_g : g b (p * m) = g (H.psi p hp b) m := (hgequiv p hp b m hm_pos).symm
        have hstep_u : universalLift f b (p * m) = universalLift f (H.psi p hp b) m := by
          unfold universalLift
          rw [psiNat_mul_prime H hp hm_pos b]
          unfold psiNat
          rw [psiUpTo_comm_psi]
        rw [hstep_g, hstep_u]
        exact ih m hm_lt (H.psi p hp b) hm_pos

/-! ### Theorem 2E: Transport of Commutative Ring & Frobenius Structure to Witt Coordinates -/

/-- Big Witt ring operations transported explicitly back to Witt coordinates `a : Nat -> Int`. -/
def wittZero : Nat → Int := wittCoord (fun _ => 0)
def wittOne : Nat → Int := wittCoord (fun _ => 1)
def wittAdd (a b : Nat → Int) : Nat → Int := wittCoord (fun n => ghostMap a n + ghostMap b n)
def wittNeg (a : Nat → Int) : Nat → Int := wittCoord (fun n => -(ghostMap a n))
def wittMul (a b : Nat → Int) : Nat → Int := wittCoord (fun n => ghostMap a n * ghostMap b n)
def wittFrob (p : Nat) (a : Nat → Int) : Nat → Int := wittCoord (sigmaShift p (ghostMap a))

theorem ghostMap_wittZero {n : Nat} (hn : 1 ≤ n) : ghostMap wittZero n = 0 :=
  dworkFilter_ghostMap_wittCoord dworkFilter_zero n hn

theorem ghostMap_wittOne {n : Nat} (hn : 1 ≤ n) : ghostMap wittOne n = 1 :=
  dworkFilter_ghostMap_wittCoord dworkFilter_one n hn

theorem ghostMap_wittAdd (a b : Nat → Int) {n : Nat} (hn : 1 ≤ n) :
    ghostMap (wittAdd a b) n = ghostMap a n + ghostMap b n :=
  dworkFilter_ghostMap_wittCoord (dworkFilter_add (ghostMap_mem_dworkFilter a) (ghostMap_mem_dworkFilter b)) n hn

theorem ghostMap_wittNeg (a : Nat → Int) {n : Nat} (hn : 1 ≤ n) :
    ghostMap (wittNeg a) n = -(ghostMap a n) :=
  dworkFilter_ghostMap_wittCoord (dworkFilter_neg (ghostMap_mem_dworkFilter a)) n hn

theorem ghostMap_wittMul (a b : Nat → Int) {n : Nat} (hn : 1 ≤ n) :
    ghostMap (wittMul a b) n = ghostMap a n * ghostMap b n :=
  dworkFilter_ghostMap_wittCoord (dworkFilter_mul (ghostMap_mem_dworkFilter a) (ghostMap_mem_dworkFilter b)) n hn

theorem ghostMap_wittFrob {p : Nat} (hp : IsPrime p) (a : Nat → Int) {n : Nat} (hn : 1 ≤ n) :
    ghostMap (wittFrob p a) n = ghostMap a (p * n) :=
  dworkFilter_ghostMap_wittCoord (dworkFilter_sigmaShift hp (ghostMap_mem_dworkFilter a)) n hn

/-- Theorem 2E (Complete Commutative Ring & Commuting Frobenius Laws on Big Witt Coordinates):
    All commutative unital ring laws + cross-prime Frobenius commutativity hold directly on
    Witt coordinates `a : Nat -> Int` (for all `n ≥ 1`), transported via `ghostMap_injective`. -/
theorem witt_coords_comm_ring_and_frob :
    (∀ a b n, 1 ≤ n → wittAdd a b n = wittAdd b a n) ∧
    (∀ a b c n, 1 ≤ n → wittAdd (wittAdd a b) c n = wittAdd a (wittAdd b c) n) ∧
    (∀ a n, 1 ≤ n → wittAdd wittZero a n = a n) ∧
    (∀ a n, 1 ≤ n → wittAdd (wittNeg a) a n = wittZero n) ∧
    (∀ a b n, 1 ≤ n → wittMul a b n = wittMul b a n) ∧
    (∀ a b c n, 1 ≤ n → wittMul (wittMul a b) c n = wittMul a (wittMul b c) n) ∧
    (∀ a n, 1 ≤ n → wittMul wittOne a n = a n) ∧
    (∀ a b c n, 1 ≤ n → wittMul a (wittAdd b c) n = wittAdd (wittMul a b) (wittMul a c) n) ∧
    (∀ p q, IsPrime p → IsPrime q → ∀ a n, 1 ≤ n →
      wittFrob p (wittFrob q a) n = wittFrob q (wittFrob p a) n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; apply ghostMap_injective; intro n hn
    rw [ghostMap_wittAdd a b hn, ghostMap_wittAdd b a hn, Int.add_comm]
  · intro a b c; apply ghostMap_injective; intro n hn
    rw [ghostMap_wittAdd _ c hn, ghostMap_wittAdd a b hn,
        ghostMap_wittAdd a _ hn, ghostMap_wittAdd b c hn, Int.add_assoc]
  · intro a; apply ghostMap_injective; intro n hn
    rw [ghostMap_wittAdd _ a hn, ghostMap_wittZero hn, Int.zero_add]
  · intro a; apply ghostMap_injective; intro n hn
    rw [ghostMap_wittAdd _ a hn, ghostMap_wittNeg a hn, ghostMap_wittZero hn, Int.add_left_neg]
  · intro a b; apply ghostMap_injective; intro n hn
    rw [ghostMap_wittMul a b hn, ghostMap_wittMul b a hn, Int.mul_comm]
  · intro a b c; apply ghostMap_injective; intro n hn
    rw [ghostMap_wittMul _ c hn, ghostMap_wittMul a b hn,
        ghostMap_wittMul a _ hn, ghostMap_wittMul b c hn, Int.mul_assoc]
  · intro a; apply ghostMap_injective; intro n hn
    rw [ghostMap_wittMul _ a hn, ghostMap_wittOne hn, Int.one_mul]
  · intro a b c; apply ghostMap_injective; intro n hn
    rw [ghostMap_wittMul a _ hn, ghostMap_wittAdd b c hn,
        ghostMap_wittAdd _ _ hn, ghostMap_wittMul a b hn, ghostMap_wittMul a c hn, Int.mul_add]
  · intro p q hp hq a; apply ghostMap_injective; intro n hn
    have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos (by omega)
    have hqn : 1 ≤ q * n := Nat.mul_pos hq.pos (by omega)
    rw [ghostMap_wittFrob hp _ hn, ghostMap_wittFrob hq a hpn,
        ghostMap_wittFrob hq _ hn, ghostMap_wittFrob hp a hqn]
    have hcomm : q * (p * n) = p * (q * n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q p, Nat.mul_assoc]
    rw [hcomm]

end RuliadShtuka
