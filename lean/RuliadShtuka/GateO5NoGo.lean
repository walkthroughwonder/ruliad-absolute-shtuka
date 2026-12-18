/-
  RuliadShtuka/GateO5NoGo.lean
  Deepening Gate (O5): Unconditional Archimedean Blowup & Single/Multi-Prime No-Go Theorems.

  In `ObstructionsAndGateO5.lean`, we proved that every odd prime `p` possesses a local
  observer arithmetic log-Wronskian `η_p(a, b) = (a^(p-1) - b^(p-1)) / p` satisfying local
  `(KS-1)` (`p^(v_p(c)-1) ∣ η_p`), and at `p = 2` the `Frob_2`-pullback `η_2^{(2)} = (a^2 - b^2)/2`
  restores `(KS-1)`.

  A natural question is whether ANY local Frobenius log-Wronskian `η_p`, ANY higher Frobenius
  iterate `η_{p,m} = (a^(p^m - 1) - b^(p^m - 1)) / p`, the `Frob_2`-pullback `η_2^{(2)}`,
  or ANY finite multi-prime product `∏_{p ∈ S} η_p` can satisfy the Archimedean Gate (O5)
  (`|η|^q ≤ K^q * c^r` with `r < q`).

  This module proves UNCONDITIONALLY in Lean 4 that the answer is NO:
    - Theorem 7A (`even_pow_diff_exp_lower_bound`, `iterated_frob_wronskian_exp_lower_bound`):
      For EVERY positive `a ≠ b` with `a + b = c` and EVERY even exponent `2k ≥ 2`,
        `2^(2k - 2) * |a^(2k) - b^(2k)| ≥ c^(2k - 1)`.
      In particular, for every odd prime `p` and Frobenius iterate `m ≥ 1`,
        `2^(p^m - 3) * |a^(p^m - 1) - b^(p^m - 1)| ≥ c^(p^m - 2)`
      (so iterating Frobenius makes the Archimedean blowup exponent `p^m - 2` grow exponentially!).
      Furthermore, `η_{p,m}` still satisfies exact integrality (`p ∣ (a^(p^m-1) - b^(p^m-1))`
      when `p ∤ a, p ∤ b`) AND local `(KS-1)` divisibility (`p^(v_p(c)-1) ∣ η_{p,m}` when `p ∣ c`).
    - Theorem 7B (`iterated_frob_wronskian_violates_gate_O5`, `frob2_pullback_violates_gate_O5`):
      For EVERY odd prime `p`, EVERY iterate `m ≥ 1`, EVERY `K ≥ 1`, and EVERY `r / q < 1`
      (`1 ≤ q`, `r < q`), there exists a coprime positive triple `a + b = c` (`a ≠ b`, `p ∤ a`,
      `p ∤ b`, so `η_{p,m} ∈ Z`) violating `|η_{p,m}|^q ≤ K^q * c^r`.
      The exact same unconditional failure holds for the `Frob_2`-pullback `η_2^{(2)}`.
    - Theorem 7C (`multi_prime_product_exp_lower_bound`, `multi_prime_product_violates_gate_O5`):
      For EVERY non-empty finite list `ps` of odd primes, multiplying local Wronskians across `ps`
      strictly WORSENS the Archimedean exponent to `∑_{p ∈ ps} (p - 2)` and unconditionally
      violates Gate (O5) for all `K ≥ 1` and `r < q`.
    - Theorem 7D (`local_wronskian_exceeds_any_gate_O5_gluing`):
      For any odd prime `p`, any Gate (O5) parameters `(K, q, r)` (`r < q`), and ANY arbitrary
      ratio bound `M ≥ 1`, there exists a coprime triple `a + b = c` on which `|η_p| > M * |η|`
      for EVERY rational `η = N / D` satisfying Gate (O5) — proving that the sublinear
      cancellation demanded by Gate (O5) is strictly global and cannot be achieved by rescaling
      any local Frobenius-orbit Wronskian.
-/
import RuliadShtuka.ObstructionsAndGateO5

namespace RuliadShtuka

/-! ### Part A: Universal Exponential Lower Bound for Even Power Differences -/

/-- Exact Nat identity: for `b ≤ a`, `(a + b) * (a - b) + b^2 = a^2`. -/
theorem nat_sq_diff_add {a b : Nat} (hba : b ≤ a) :
    (a + b) * (a - b) + b ^ 2 = a ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
  have hsub : b + d - b = d := by omega
  rw [hsub]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
  have h1 : b * d = d * b := Nat.mul_comm b d
  omega

/-- Additive even-power lower bound (avoids Nat subtraction pitfalls):
    for `b ≤ a` and any `m : Nat`,
      `(a + b) * (a - b) * a^(2 * m) + b^(2 * m + 2) ≤ a^(2 * m + 2)`. -/
theorem nat_even_pow_diff_add_le {a b : Nat} (hba : b ≤ a) :
    ∀ m : Nat, (a + b) * (a - b) * a ^ (2 * m) + b ^ (2 * m + 2) ≤ a ^ (2 * m + 2) := by
  intro m
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
    exact Nat.le_of_eq (nat_sq_diff_add hba)
  | succ m ih =>
    have hb2_le : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba 2
    have hexp1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hexp1]
    rw [Nat.pow_add a (2 * m) 2, Nat.pow_add b (2 * m + 2) 2, Nat.pow_add a (2 * m + 2) 2]
    have hstep1 : b ^ (2 * m + 2) * b ^ 2 ≤ b ^ (2 * m + 2) * a ^ 2 :=
      Nat.mul_le_mul_left _ hb2_le
    have hstep2 :
        (a + b) * (a - b) * (a ^ (2 * m) * a ^ 2) + b ^ (2 * m + 2) * a ^ 2
        = ((a + b) * (a - b) * a ^ (2 * m) + b ^ (2 * m + 2)) * a ^ 2 := by
      rw [Nat.add_mul ((a + b) * (a - b) * a ^ (2 * m)), ← Nat.mul_assoc ((a + b) * (a - b))]
    have hstep3 :
        ((a + b) * (a - b) * a ^ (2 * m) + b ^ (2 * m + 2)) * a ^ 2
        ≤ a ^ (2 * m + 2) * a ^ 2 :=
      Nat.mul_le_mul_right _ ih
    omega

/-- Helper: `((a : Int)^e - (b : Int)^e).natAbs = a^e - b^e` when `b ≤ a`. -/
theorem int_pow_sub_natAbs_of_ge {a b e : Nat} (hba : b ≤ a) :
    ((a : Int) ^ e - (b : Int) ^ e).natAbs = a ^ e - b ^ e := by
  have hpow_le : b ^ e ≤ a ^ e := Nat.pow_le_pow_left hba e
  have hcast : (a : Int) ^ e - (b : Int) ^ e = ((a ^ e - b ^ e : Nat) : Int) := by
    rw [← Int.natCast_pow, ← Int.natCast_pow]
    omega
  rw [hcast, Int.natAbs_natCast]

/-- Helper: symmetry `((a : Int)^e - (b : Int)^e).natAbs = ((b : Int)^e - (a : Int)^e).natAbs`. -/
theorem int_pow_sub_natAbs_comm (a b e : Nat) :
    ((a : Int) ^ e - (b : Int) ^ e).natAbs = ((b : Int) ^ e - (a : Int) ^ e).natAbs := by
  have hneg : (a : Int) ^ e - (b : Int) ^ e = -((b : Int) ^ e - (a : Int) ^ e) := by omega
  rw [hneg, Int.natAbs_neg]

/-- Theorem 7A.1 (Universal Exponential Lower Bound for Even Power Differences):
    For EVERY `a, b, c : Nat` with `0 < a`, `0 < b`, `a ≠ b`, `a + b = c`, and EVERY `k ≥ 1`,
      `2^(2*k - 2) * |(a : Int)^(2*k) - (b : Int)^(2*k)| ≥ c^(2*k - 1)`. -/
theorem even_pow_diff_exp_lower_bound {a b c k : Nat}
    (_ha : 0 < a) (_hb : 0 < b) (hne : a ≠ b) (hsum : a + b = c) (hk : 1 ≤ k) :
    c ^ (2 * k - 1) ≤ 2 ^ (2 * k - 2) * ((a : Int) ^ (2 * k) - (b : Int) ^ (2 * k)).natAbs := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h2m2 : 2 * (m + 1) - 2 = 2 * m := by omega
  have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h2k : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [h2m2, h2m1, h2k]
  -- WLOG lemma when `b < a`
  have hwlog : ∀ u v : Nat, v < u → u + v = c →
      c ^ (2 * m + 1) ≤ 2 ^ (2 * m) * ((u : Int) ^ (2 * m + 2) - (v : Int) ^ (2 * m + 2)).natAbs := by
    intro u v hvu huv
    rw [int_pow_sub_natAbs_of_ge (Nat.le_of_lt hvu)]
    have hbound := nat_even_pow_diff_add_le (Nat.le_of_lt hvu) m
    have hdiff_ge1 : 1 ≤ u - v := by omega
    have hcu_le : c * u ^ (2 * m) ≤ (u + v) * (u - v) * u ^ (2 * m) := by
      rw [huv]
      have h1 : c * 1 ≤ c * (u - v) := Nat.mul_le_mul_left c hdiff_ge1
      rw [Nat.mul_one] at h1
      exact Nat.mul_le_mul_right _ h1
    have hsub_ge : c * u ^ (2 * m) ≤ u ^ (2 * m + 2) - v ^ (2 * m + 2) := by omega
    have hmul2 : 2 ^ (2 * m) * (c * u ^ (2 * m))
        ≤ 2 ^ (2 * m) * (u ^ (2 * m + 2) - v ^ (2 * m + 2)) :=
      Nat.mul_le_mul_left _ hsub_ge
    have hrearr : 2 ^ (2 * m) * (c * u ^ (2 * m)) = c * (2 * u) ^ (2 * m) := by
      rw [Nat.mul_pow]
      calc
        2 ^ (2 * m) * (c * u ^ (2 * m))
            = (2 ^ (2 * m) * c) * u ^ (2 * m) := (Nat.mul_assoc _ _ _).symm
        _ = (c * 2 ^ (2 * m)) * u ^ (2 * m) := by rw [Nat.mul_comm (2 ^ (2 * m)) c]
        _ = c * (2 ^ (2 * m) * u ^ (2 * m)) := Nat.mul_assoc _ _ _
    have hc_le_2u : c ≤ 2 * u := by omega
    have hpow_le : c ^ (2 * m) ≤ (2 * u) ^ (2 * m) := Nat.pow_le_pow_left hc_le_2u (2 * m)
    have hcpow : c ^ (2 * m + 1) ≤ c * (2 * u) ^ (2 * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (c ^ (2 * m)) c]
      exact Nat.mul_le_mul_left c hpow_le
    omega
  by_cases hlt : b < a
  · exact hwlog a b hlt hsum
  · have hlt' : a < b := by omega
    rw [int_pow_sub_natAbs_comm]
    exact hwlog b a hlt' (by omega)

/-- Corollary: `c ≤ |(a : Int)^(2 * k) - (b : Int)^(2 * k)|` for every `k ≥ 1`, `0 < a, 0 < b, a ≠ b`. -/
theorem even_pow_diff_ge_c {a b c k : Nat}
    (_ha : 0 < a) (_hb : 0 < b) (hne : a ≠ b) (hsum : a + b = c) (hk : 1 ≤ k) :
    c ≤ ((a : Int) ^ (2 * k) - (b : Int) ^ (2 * k)).natAbs := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hwlog : ∀ u v : Nat, 0 < u → v < u → u + v = c →
      c ≤ ((u : Int) ^ (2 * (m + 1)) - (v : Int) ^ (2 * (m + 1))).natAbs := by
    intro u v hu hvu huv
    rw [int_pow_sub_natAbs_of_ge (Nat.le_of_lt hvu)]
    have h2k : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2k]
    have hbound := nat_even_pow_diff_add_le (Nat.le_of_lt hvu) m
    have hdiff_ge1 : 1 ≤ u - v := by omega
    have hupow_ge1 : 1 ≤ u ^ (2 * m) := Nat.one_le_pow (2 * m) u hu
    have h1 : c * 1 ≤ (u + v) * (u - v) := by rw [huv]; exact Nat.mul_le_mul_left c hdiff_ge1
    have h2 : c * 1 ≤ (u + v) * (u - v) * u ^ (2 * m) := by
      calc
        c * 1 ≤ (u + v) * (u - v) := h1
        _ = (u + v) * (u - v) * 1 := (Nat.mul_one _).symm
        _ ≤ (u + v) * (u - v) * u ^ (2 * m) := Nat.mul_le_mul_left _ hupow_ge1
    omega
  by_cases hlt : b < a
  · exact hwlog a b _ha hlt hsum
  · rw [int_pow_sub_natAbs_comm]
    exact hwlog b a _hb (by omega) (by omega)

/-! ### Part B: Iterated Frobenius Log-Wronskian `η_{p,m}`: Integrality, Local `(KS-1)`, and Blowup -/

/-- Helper: `p^m` is odd and `≥ 3` whenever `p` is an odd prime and `m ≥ 1`. -/
theorem odd_prime_pow_odd_ge_three {p m : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hm : 1 ≤ m) :
    (p ^ m) % 2 = 1 ∧ 3 ≤ p ^ m := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hodd_pow : ∀ n : Nat, (p ^ n) % 2 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, hodd]
  refine ⟨hodd_pow m, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hge1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  rw [Nat.pow_succ]
  have : 1 * 3 ≤ p ^ k * p := Nat.mul_le_mul hge1 hp3
  omega

/-- Helper: `(p - 1) ∣ (p^m - 1)` for all `p ≥ 1, m ≥ 1`. -/
theorem pred_dvd_pow_pred {p : Nat} (hp : 1 ≤ p) :
    ∀ m : Nat, (p - 1) ∣ (p ^ m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q * p + 1, ?_⟩
    have hge1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    have hpm : p ^ m = (p - 1) * q + 1 := by omega
    rw [Nat.pow_succ, hpm, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    have h1 : (p - 1) * q * p = (p - 1) * (q * p) := Nat.mul_assoc _ _ _
    omega

/-- Iterated Frobenius log-Wronskian `η_{p,m}(a, b) = (a^(p^m - 1) - b^(p^m - 1)) / p`. -/
def iteratedFrobWronskian (p m a b : Nat) : Int :=
  ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)) / (p : Int)

/-- Integrality of `η_{p,m}`: for any prime `p`, `m ≥ 1`, and `p ∤ a`, `p ∤ b`,
    `p ∣ (a^(p^m - 1) - b^(p^m - 1))`, so `p * η_{p,m}(a, b) = a^(p^m - 1) - b^(p^m - 1)`. -/
theorem iterated_frob_wronskian_exact {p m a b : Nat} (hp : IsPrime p) (_hm : 1 ≤ m)
    (hna : ¬ (p ∣ a)) (hnb : ¬ (p ∣ b)) :
    (p : Int) ∣ ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)) ∧
    (p : Int) * iteratedFrobWronskian p m a b = (a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1) := by
  have hpow1 : ∀ x : Nat, ¬ (p ∣ x) → (p : Int) ∣ ((x : Int) ^ (p - 1) - 1) := by
    intro x hnx
    have hf := fermat_nat hp x
    have hfac : (x : Int) ^ p - (x : Int) = (x : Int) * ((x : Int) ^ (p - 1) - 1) := by
      have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
      conv => lhs; arg 1; rw [hp1]
      rw [Int.pow_succ, Int.mul_sub, Int.mul_one, Int.mul_comm]
    rw [hfac] at hf
    have hnat_mul : p ∣ x * ((x : Int) ^ (p - 1) - 1).natAbs := by
      rcases hf with ⟨k, hk⟩
      refine ⟨k.natAbs, ?_⟩
      have habs := congrArg Int.natAbs hk
      simpa [Int.natAbs_mul] using habs
    have hnat_dvd : p ∣ ((x : Int) ^ (p - 1) - 1).natAbs :=
      (hp.dvd_mul hnat_mul).resolve_left hnx
    rcases hnat_dvd with ⟨k, hk⟩
    rcases Int.natAbs_eq ((x : Int) ^ (p - 1) - 1) with hpos | hneg
    · refine ⟨(k : Int), ?_⟩
      rw [hpos, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have : ((x : Int) ^ (p - 1) - 1) = -((((x : Int) ^ (p - 1) - 1).natAbs : Nat) : Int) := by omega
      rw [this, hk, Int.natCast_mul, Int.mul_neg]
  have hpow_iter : ∀ x : Nat, ¬ (p ∣ x) → (p : Int) ∣ ((x : Int) ^ (p ^ m - 1) - 1) := by
    intro x hnx
    rcases pred_dvd_pow_pred (p := p) (by have := hp.1; omega) m with ⟨q, hq⟩
    rw [hq, Int.pow_mul]
    have hbase := hpow1 x hnx
    clear hq
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Int.pow_succ]
      have hdecomp : ((x : Int) ^ (p - 1)) ^ q * (x : Int) ^ (p - 1) - 1
          = (((x : Int) ^ (p - 1)) ^ q - 1) * (x : Int) ^ (p - 1) + ((x : Int) ^ (p - 1) - 1) := by
        rw [Int.sub_mul, Int.one_mul]; omega
      rw [hdecomp]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih) hbase
  have ha1 := hpow_iter a hna
  have hb1 := hpow_iter b hnb
  have hdiff : (p : Int) ∣ ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)) := by
    have h := Int.dvd_sub ha1 hb1
    have heq : ((a : Int) ^ (p ^ m - 1) - 1) - ((b : Int) ^ (p ^ m - 1) - 1)
        = (a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1) := by omega
    rw [heq] at h
    exact h
  exact ⟨hdiff, Int.mul_ediv_cancel' hdiff⟩

/-- Full 3-case Local `(KS-1)` parity for EVERY iterated Frobenius log-Wronskian `η_{p,m}` at odd `p`:
    for coprime positive `a + b = c`, odd prime `p`, and iterate `m ≥ 1`:
      (1) Simple pole (`v_p(η_{p,m}) = -1`) when `p ∣ a * b`: `p ∤ (a^(p^m - 1) - b^(p^m - 1))`;
      (2) Integrality (`v_p(η_{p,m}) ≥ 0`) whenever `p ∤ a` and `p ∤ b`;
      (3) Zero of order `≥ v_p(c) - 1` when `p ∣ c` (and whenever `p ∤ a, p ∤ b`):
          `p^(v_p(c) - 1) ∣ η_{p,m}(a, b)`. -/
theorem iterated_frob_wronskian_local_KS1 {p m a b c : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (hm : 1 ≤ m)
    (hsum : a + b = c) (hc : 0 < c) (hcop : Nat.gcd a b = 1) :
    (p ∣ a * b → ¬ ((p : Int) ∣ ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)))) ∧
    (¬ (p ∣ a) → ¬ (p ∣ b) → (p : Int) ∣ ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1))) ∧
    (¬ (p ∣ a) → ¬ (p ∣ b) → ((p : Int) ^ (padicVal p c - 1)) ∣ iteratedFrobWronskian p m a b) := by
  have ⟨hpm_odd, hpm_ge3⟩ := odd_prime_pow_odd_ge_three hp hodd hm
  have he_pos : 1 ≤ p ^ m - 1 := by omega
  -- Helper: `p ∣ x` implies `(p : Int) ∣ (x : Int) ^ e` for `e ≥ 1`
  have hdvd_pow : ∀ (x e : Nat), 1 ≤ e → p ∣ x → (p : Int) ∣ (x : Int) ^ e := by
    intro x e he hx
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [Int.pow_succ]
    exact Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hx)
  -- Helper: `(p : Int) ∣ (x : Int) ^ e` implies `p ∣ x`
  have hdvd_of_pow : ∀ (x e : Nat), (p : Int) ∣ (x : Int) ^ e → p ∣ x := by
    intro x e
    induction e with
    | zero =>
      intro h1
      have h1nat : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
      have := Nat.le_of_dvd (by omega) h1nat
      have := hp.1
      omega
    | succ e ih =>
      intro hd
      rw [Int.pow_succ] at hd
      have hnat : p ∣ x ^ e * x := by
        rw [← Int.natCast_pow, ← Int.natCast_mul] at hd
        exact Int.natCast_dvd_natCast.mp hd
      rcases hp.dvd_mul hnat with hpow | hx
      · exact ih (by rw [← Int.natCast_pow]; exact Int.natCast_dvd_natCast.mpr hpow)
      · exact hx
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Simple pole when `p ∣ a * b`
    intro hab hdvd
    rcases hp.dvd_mul hab with hpa | hpb
    · have hpa_pow : (p : Int) ∣ (a : Int) ^ (p ^ m - 1) := hdvd_pow a _ he_pos hpa
      have hpb_pow : (p : Int) ∣ (b : Int) ^ (p ^ m - 1) := by
        have hsub := Int.dvd_sub hpa_pow hdvd
        have heq : (a : Int) ^ (p ^ m - 1) - ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1))
            = (b : Int) ^ (p ^ m - 1) := by omega
        rw [heq] at hsub
        exact hsub
      have hpb : p ∣ b := hdvd_of_pow b _ hpb_pow
      have hpgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hcop] at hpgcd
      have := Nat.le_of_dvd (by omega) hpgcd
      have := hp.1
      omega
    · have hpb_pow : (p : Int) ∣ (b : Int) ^ (p ^ m - 1) := hdvd_pow b _ he_pos hpb
      have hpa_pow : (p : Int) ∣ (a : Int) ^ (p ^ m - 1) := by
        have hadd := Int.dvd_add hdvd hpb_pow
        have heq : ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)) + (b : Int) ^ (p ^ m - 1)
            = (a : Int) ^ (p ^ m - 1) := by omega
        rw [heq] at hadd
        exact hadd
      have hpa : p ∣ a := hdvd_of_pow a _ hpa_pow
      have hpgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hcop] at hpgcd
      have := Nat.le_of_dvd (by omega) hpgcd
      have := hp.1
      omega
  · -- (2) Integrality off `p ∣ a * b`
    intro hna hnb
    exact (iterated_frob_wronskian_exact hp hm hna hnb).1
  · -- (3) Zero of order `≥ v_p(c) - 1`
    intro hna hnb
    let k := (p ^ m - 1) / 2
    have hk : p ^ m - 1 = 2 * k := by omega
    have ⟨_, hexact⟩ := iterated_frob_wronskian_exact hp hm hna hnb
    have hvdvd : p ^ padicVal p c ∣ c := pow_padicVal_dvd p c hc
    have hvdvd_int : (p : Int) ^ padicVal p c ∣ (c : Int) := by
      rw [← Int.natCast_pow]
      exact Int.natCast_dvd_natCast.mpr hvdvd
    have hc_dvd_pow : (c : Int) ∣ ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)) := by
      have hsum_int : (a : Int) + (b : Int) = (c : Int) := by omega
      rw [← hsum_int, hk]
      exact sum_dvd_even_pow_sub (q := k) (a : Int) (b : Int)
    have hpow_dvd : (p : Int) ^ padicVal p c ∣ ((p : Int) * iteratedFrobWronskian p m a b) := by
      rw [hexact]
      exact Int.dvd_trans hvdvd_int hc_dvd_pow
    by_cases hv : padicVal p c = 0
    · rw [hv]; simp
    · have hv_eq : padicVal p c = (padicVal p c - 1) + 1 := by omega
      rw [hv_eq, Int.pow_succ, Int.mul_comm ((p : Int) ^ (padicVal p c - 1)) (p : Int)] at hpow_dvd
      rcases hpow_dvd with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hp_nz : (p : Int) ≠ 0 := by have := hp.1; omega
      rw [Int.mul_assoc] at hw
      exact Int.eq_of_mul_eq_mul_left hp_nz hw

/-- Theorem 7A.2 (Exponential Archimedean Blowup of Iterated Frobenius Log-Wronskians `η_{p,m}`):
    For EVERY odd prime `p`, EVERY Frobenius iterate `m ≥ 1`, and EVERY `0 < a, 0 < b, a ≠ b, a + b = c`,
      `2^(p^m - 3) * |a^(p^m - 1) - b^(p^m - 1)| ≥ c^(p^m - 2)`,
    and whenever `p ∤ a` and `p ∤ b`,
      `2^(p^m - 3) * p * |η_{p,m}(a, b)| ≥ c^(p^m - 2)`. -/
theorem iterated_frob_wronskian_exp_lower_bound {p m a b c : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (hm : 1 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hsum : a + b = c) :
    c ^ (p ^ m - 2) ≤ 2 ^ (p ^ m - 3) * ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)).natAbs ∧
    (¬ (p ∣ a) → ¬ (p ∣ b) →
      c ^ (p ^ m - 2) ≤ 2 ^ (p ^ m - 3) * p * (iteratedFrobWronskian p m a b).natAbs) := by
  have ⟨hpm_odd, hpm_ge3⟩ := odd_prime_pow_odd_ge_three hp hodd hm
  let k := (p ^ m - 1) / 2
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k = p ^ m - 1 := by omega
  have hsub1 : p ^ m - 1 - 1 = p ^ m - 2 := by omega
  have hsub2 : p ^ m - 1 - 2 = p ^ m - 3 := by omega
  have hbound := even_pow_diff_exp_lower_bound ha hb hne hsum hk1
  rw [h2k, hsub1, hsub2] at hbound
  refine ⟨hbound, fun hna hnb => ?_⟩
  have ⟨_, hexact⟩ := iterated_frob_wronskian_exact hp hm hna hnb
  have hnat : ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)).natAbs
      = p * (iteratedFrobWronskian p m a b).natAbs := by
    rw [← hexact, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hnat, ← Nat.mul_assoc] at hbound
  exact hbound

/-! ### Part C: Unconditional Gate (O5) No-Go for ALL Single-Prime Iterated Frobenius Wronskians -/

/-- Helper: if `c^q ≤ B^q * c^r` with `1 ≤ c`, `1 ≤ q`, and `r < q`, then `c ≤ B^q`. -/
theorem nat_le_of_pow_le_mul_pow {c B q r : Nat}
    (hc : 1 ≤ c) (_hq : 1 ≤ q) (hrq : r < q)
    (h : c ^ q ≤ B ^ q * c ^ r) : c ≤ B ^ q := by
  have hsplit : q = r + (q - r) := by omega
  have hge1 : 1 ≤ q - r := by omega
  have hcpow_ge : c ≤ c ^ (q - r) := by
    obtain ⟨d, hd⟩ : ∃ d, q - r = d + 1 := ⟨q - r - 1, by omega⟩
    rw [hd, Nat.pow_succ]
    have h1 : 1 ≤ c ^ d := Nat.one_le_pow d c (by omega)
    have h2 : 1 * c ≤ c ^ d * c := Nat.mul_le_mul_right c h1
    omega
  have hcr_pos : 0 < c ^ r := Nat.pow_pos (by omega)
  have hle1 : c * c ^ r ≤ c ^ q := by
    rw [hsplit, Nat.pow_add, Nat.mul_comm (c ^ r) (c ^ (q - r))]
    exact Nat.mul_le_mul_right (c ^ r) hcpow_ge
  have hle2 : c * c ^ r ≤ B ^ q * c ^ r := Nat.le_trans hle1 h
  exact Nat.le_of_mul_le_mul_right hle2 hcr_pos

/-- Theorem 7B.1 (Unconditional Gate O5 No-Go for EVERY Iterated Odd-Prime Frobenius Wronskian):
    For EVERY odd prime `p`, EVERY Frobenius iterate `m ≥ 1`, EVERY constant `K ≥ 1`, and
    EVERY sublinear exponent `r / q < 1` (`1 ≤ q`, `r < q`), there exists a coprime positive
    triple `a + b = c` (`a ≠ b`, `p ∤ a`, `p ∤ b`) on which `η_{p,m}(a, b)` is an exact nonzero
    integer yet STRICTLY VIOLATES Gate (O5): `¬ (|η_{p,m}(a, b)|^q ≤ K^q * c^r)`. -/
theorem iterated_frob_wronskian_violates_gate_O5 {p m K q r : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (hm : 1 ≤ m)
    (hq : 1 ≤ q) (hrq : r < q) :
    ∃ a b c : Nat,
      0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = c ∧
      Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 ∧
      ¬ (p ∣ a) ∧ ¬ (p ∣ b) ∧
      (p : Int) * iteratedFrobWronskian p m a b = (a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1) ∧
      ¬ ((iteratedFrobWronskian p m a b).natAbs ^ q ≤ K ^ q * c ^ r) := by
  let B := p * K
  let a := 1
  let b := p * (B ^ q + 1) + 1
  let c := b + 1
  have hp2 := hp.1
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hne : a ≠ b := by
    have : 2 ≤ p * (B ^ q + 1) := by
      have : 2 * 1 ≤ p * (B ^ q + 1) := Nat.mul_le_mul hp2 (by omega)
      omega
    omega
  have hsum : a + b = c := by omega
  have hgcd_ab : Nat.gcd a b = 1 := Nat.gcd_one_left b
  have hgcd_ac : Nat.gcd a c = 1 := Nat.gcd_one_left c
  have hgcd_bc : Nat.gcd b c = 1 := by
    have : Nat.gcd b (b + 1) = Nat.gcd b 1 := by
      simp [Nat.add_comm]
    rw [this, Nat.gcd_one_right]
  have hna : ¬ (p ∣ a) := by
    intro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k =>
      have : p * (k + 1) ≥ 2 := by
        have := Nat.mul_le_mul hp2 (show 1 ≤ k + 1 by omega)
        omega
      omega
  have hnb : ¬ (p ∣ b) := by
    intro ⟨k, hk⟩
    have hmod : b % p = 0 := by rw [hk, Nat.mul_mod_right]
    have hmod1 : b % p = 1 := by
      change (p * (B ^ q + 1) + 1) % p = 1
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]
    omega
  have ⟨_, hexact⟩ := iterated_frob_wronskian_exact hp hm hna hnb
  refine ⟨a, b, c, ha, hb, hne, hsum, hgcd_ab, hgcd_ac, hgcd_bc, hna, hnb, hexact, ?_⟩
  intro hle
  have ⟨hpm_odd, hpm_ge3⟩ := odd_prime_pow_odd_ge_three hp hodd hm
  let k := (p ^ m - 1) / 2
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k = p ^ m - 1 := by omega
  have hge_c : c ≤ ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)).natAbs := by
    rw [← h2k]
    exact even_pow_diff_ge_c ha hb hne hsum hk1
  have hnat : ((a : Int) ^ (p ^ m - 1) - (b : Int) ^ (p ^ m - 1)).natAbs
      = p * (iteratedFrobWronskian p m a b).natAbs := by
    rw [← hexact, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hnat] at hge_c
  have hcq_le : c ^ q ≤ B ^ q * c ^ r := by
    calc
      c ^ q ≤ (p * (iteratedFrobWronskian p m a b).natAbs) ^ q := Nat.pow_le_pow_left hge_c q
      _ = p ^ q * (iteratedFrobWronskian p m a b).natAbs ^ q := Nat.mul_pow _ _ _
      _ ≤ p ^ q * (K ^ q * c ^ r) := Nat.mul_le_mul_left _ hle
      _ = (p ^ q * K ^ q) * c ^ r := (Nat.mul_assoc _ _ _).symm
      _ = B ^ q * c ^ r := by rw [← Nat.mul_pow]
  have hc_le_Bq : c ≤ B ^ q := nat_le_of_pow_le_mul_pow (by omega) hq hrq hcq_le
  have hc_gt : B ^ q < c := by
    have : 2 * (B ^ q + 1) ≤ p * (B ^ q + 1) := Nat.mul_le_mul_right _ hp2
    omega
  omega

/-- Theorem 7B.2 (Unconditional Gate O5 No-Go for the `Frob_2`-Pullback `η_2^{(2)} = (a^2 - b^2)/2`):
    Even though `η_2^{(2)}` fixes the naive `p = 2` `(KS-1)` failure (`frob2_pullback_wronskian_matches_KS1`),
    it STILL unconditionally violates Gate (O5) for every `K ≥ 1` and `r / q < 1` (`1 ≤ q, r < q`). -/
theorem frob2_pullback_violates_gate_O5 {K q r : Nat}
    (hq : 1 ≤ q) (hrq : r < q) :
    ∃ a b c : Nat,
      0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = c ∧
      Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 ∧
      (2 : Int) ∣ ((a : Int) ^ 2 - (b : Int) ^ 2) ∧
      ¬ ((((a : Int) ^ 2 - (b : Int) ^ 2) / 2).natAbs ^ q ≤ K ^ q * c ^ r) := by
  let B := 2 * K
  let a := 1
  let b := 2 * (B ^ q + 1) + 1
  let c := b + 1
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hne : a ≠ b := by omega
  have hsum : a + b = c := by omega
  have hgcd_ab : Nat.gcd a b = 1 := Nat.gcd_one_left b
  have hgcd_ac : Nat.gcd a c = 1 := Nat.gcd_one_left c
  have hgcd_bc : Nat.gcd b c = 1 := by
    have : Nat.gcd b (b + 1) = Nat.gcd b 1 := by
      simp [Nat.add_comm]
    rw [this, Nat.gcd_one_right]
  have hdvd2 : (2 : Int) ∣ ((a : Int) ^ 2 - (b : Int) ^ 2) := by
    have hfac : (a : Int) ^ 2 - (b : Int) ^ 2 = ((a : Int) + (b : Int)) * ((a : Int) - (b : Int)) := by
      rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one, Int.add_mul, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_comm (b : Int) (a : Int)]; omega
    rw [hfac]
    have heven : (2 : Int) ∣ ((a : Int) + (b : Int)) := ⟨((B ^ q + 1) + 1 : Nat), by omega⟩
    exact Int.dvd_mul_of_dvd_left heven
  refine ⟨a, b, c, ha, hb, hne, hsum, hgcd_ab, hgcd_ac, hgcd_bc, hdvd2, ?_⟩
  intro hle
  have hge_c : c ≤ ((a : Int) ^ 2 - (b : Int) ^ 2).natAbs :=
    even_pow_diff_ge_c ha hb hne hsum (k := 1) (by omega)
  have hexact : (2 : Int) * (((a : Int) ^ 2 - (b : Int) ^ 2) / 2) = (a : Int) ^ 2 - (b : Int) ^ 2 :=
    Int.mul_ediv_cancel' hdvd2
  have hnat : ((a : Int) ^ 2 - (b : Int) ^ 2).natAbs
      = 2 * (((a : Int) ^ 2 - (b : Int) ^ 2) / 2).natAbs := by
    conv => lhs; rw [← hexact]
    rw [Int.natAbs_mul]; rfl
  rw [hnat] at hge_c
  have hcq_le : c ^ q ≤ B ^ q * c ^ r := by
    calc
      c ^ q ≤ (2 * (((a : Int) ^ 2 - (b : Int) ^ 2) / 2).natAbs) ^ q := Nat.pow_le_pow_left hge_c q
      _ = 2 ^ q * (((a : Int) ^ 2 - (b : Int) ^ 2) / 2).natAbs ^ q := Nat.mul_pow _ _ _
      _ ≤ 2 ^ q * (K ^ q * c ^ r) := Nat.mul_le_mul_left _ hle
      _ = (2 ^ q * K ^ q) * c ^ r := (Nat.mul_assoc _ _ _).symm
      _ = B ^ q * c ^ r := by rw [← Nat.mul_pow]
  have hc_le_Bq : c ≤ B ^ q := nat_le_of_pow_le_mul_pow (by omega) hq hrq hcq_le
  omega

/-! ### Part D: Multi-Prime Multiplicative Product No-Go (Theorem 7C) -/

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def prodWronskianNum (ps : List Nat) (a b : Nat) : Nat :=
  listProd (ps.map (fun p => ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs))

def prodScaleFactor (ps : List Nat) : Nat :=
  listProd (ps.map (fun p => 2 ^ (p - 3)))

def sumExcessExp (ps : List Nat) : Nat :=
  listSum (ps.map (fun p => p - 2))

theorem listProd_pos {ps : List Nat} (hpos : ∀ p ∈ ps, 0 < p) : 0 < listProd ps := by
  induction ps with
  | nil => simp [listProd]
  | cons p ps ih =>
    simp only [listProd]
    exact Nat.mul_pos (hpos p (List.mem_cons_self ..))
      (ih (fun q hq => hpos q (List.mem_cons_of_mem p hq)))

theorem mem_dvd_listProd {p : Nat} {ps : List Nat} (hmem : p ∈ ps) : p ∣ listProd ps := by
  induction ps with
  | nil => cases hmem
  | cons q qs ih =>
    simp only [listProd]
    cases hmem with
    | head => exact Nat.dvd_mul_right p (listProd qs)
    | tail _ htail =>
      rcases ih htail with ⟨k, hk⟩
      exact ⟨q * k, by rw [hk, ← Nat.mul_assoc, Nat.mul_comm q p, Nat.mul_assoc]⟩

/-- Theorem 7C.1 (Multi-Prime Product Exponential Lower Bound):
    Multiplying the local arithmetic Wronskians across ANY finite list `ps` of odd primes
    strictly compounds the Archimedean blowup exponent to `∑_{p ∈ ps} (p - 2)`:
      `(∏_{p ∈ ps} 2^(p - 3)) * ∏_{p ∈ ps} |a^(p-1) - b^(p-1)| ≥ c^(∑_{p ∈ ps} (p - 2))`. -/
theorem multi_prime_product_exp_lower_bound {ps : List Nat}
    (hodd_primes : ∀ p ∈ ps, IsPrime p ∧ p % 2 = 1)
    {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hsum : a + b = c) :
    c ^ (sumExcessExp ps) ≤ prodScaleFactor ps * prodWronskianNum ps a b := by
  induction ps with
  | nil =>
    simp [sumExcessExp, prodScaleFactor, prodWronskianNum, listSum, listProd]
  | cons p ps ih =>
    have ⟨hp, hodd⟩ := hodd_primes p (List.mem_cons_self ..)
    have htail := ih (fun q hq => hodd_primes q (List.mem_cons_of_mem p hq))
    have hhead := (iterated_frob_wronskian_exp_lower_bound hp hodd (m := 1) (by omega) ha hb hne hsum).1
    simp only [Nat.pow_one] at hhead
    simp only [sumExcessExp, prodScaleFactor, prodWronskianNum, List.map, listSum, listProd]
    rw [Nat.pow_add]
    have hmul :
        c ^ (p - 2) * c ^ sumExcessExp ps
        ≤ (2 ^ (p - 3) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs)
          * (prodScaleFactor ps * prodWronskianNum ps a b) :=
      Nat.mul_le_mul hhead htail
    have hrearr :
        (2 ^ (p - 3) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs)
          * (prodScaleFactor ps * prodWronskianNum ps a b)
        = (2 ^ (p - 3) * prodScaleFactor ps)
          * (((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs * prodWronskianNum ps a b) := by
      calc
        (2 ^ (p - 3) * ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs)
            * (prodScaleFactor ps * prodWronskianNum ps a b)
            = 2 ^ (p - 3) * (((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs
              * (prodScaleFactor ps * prodWronskianNum ps a b)) := Nat.mul_assoc _ _ _
        _ = 2 ^ (p - 3) * (prodScaleFactor ps
              * (((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs * prodWronskianNum ps a b)) := by
              congr 1
              rw [← Nat.mul_assoc, Nat.mul_comm (((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs), Nat.mul_assoc]
        _ = (2 ^ (p - 3) * prodScaleFactor ps)
              * (((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs * prodWronskianNum ps a b) :=
              (Nat.mul_assoc _ _ _).symm
    rw [hrearr] at hmul
    exact hmul

/-- Helper: `prodWronskianNum ps a b ≥ c` for any non-empty list of odd primes and `0 < a, 0 < b, a ≠ b`. -/
theorem prodWronskianNum_ge_c {ps : List Nat} (hne_ps : ps ≠ [])
    (hodd_primes : ∀ p ∈ ps, IsPrime p ∧ p % 2 = 1)
    {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hsum : a + b = c) :
    c ≤ prodWronskianNum ps a b := by
  cases ps with
  | nil => exact absurd rfl hne_ps
  | cons p ps =>
    have ⟨hp, hodd⟩ := hodd_primes p (List.mem_cons_self ..)
    have hhead : c ≤ ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs := by
      have hp3 : 3 ≤ p := by have := hp.1; omega
      let k := (p - 1) / 2
      have h2k : 2 * k = p - 1 := by omega
      rw [← h2k]
      exact even_pow_diff_ge_c ha hb hne hsum (by omega)
    have htail_ge1 : 1 ≤ prodWronskianNum ps a b := by
      have hall_ge1 : ∀ l : List Nat, (∀ q ∈ l, IsPrime q ∧ q % 2 = 1) →
          1 ≤ prodWronskianNum l a b := by
        intro l hl
        induction l with
        | nil => simp [prodWronskianNum, listProd]
        | cons q qs ih =>
          have ⟨hq, hq_odd⟩ := hl q (List.mem_cons_self ..)
          have hq3 : 3 ≤ q := by have := hq.1; omega
          let kq := (q - 1) / 2
          have h2kq : 2 * kq = q - 1 := by omega
          have hq_gec : c ≤ ((a : Int) ^ (q - 1) - (b : Int) ^ (q - 1)).natAbs := by
            rw [← h2kq]; exact even_pow_diff_ge_c ha hb hne hsum (by omega)
          have hq_ge1 : 1 ≤ ((a : Int) ^ (q - 1) - (b : Int) ^ (q - 1)).natAbs := by omega
          have hqs := ih (fun r hr => hl r (List.mem_cons_of_mem q hr))
          change 1 ≤ ((a : Int) ^ (q - 1) - (b : Int) ^ (q - 1)).natAbs * prodWronskianNum qs a b
          have := Nat.mul_le_mul hq_ge1 hqs
          omega
      exact hall_ge1 ps (fun q hq => hodd_primes q (List.mem_cons_of_mem p hq))
    change c ≤ ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs * prodWronskianNum ps a b
    have := Nat.mul_le_mul hhead htail_ge1
    omega

/-- Theorem 7C.2 (Unconditional Multi-Prime Multiplicative Product No-Go):
    For EVERY non-empty finite list `ps` of odd primes (with denominator product `P = ∏_{p ∈ ps} p`),
    EVERY `K ≥ 1`, and EVERY `r / q < 1` (`1 ≤ q`, `r < q`), there exists a coprime positive
    triple `a + b = c` (`a ≠ b`) on which EVERY factor `η_p(a, b) ∈ Z` is an exact integer
    (`∀ p ∈ ps, p ∣ (a^(p-1) - b^(p-1))`), yet the multiplicative product `∏_{p ∈ ps} η_p`
    STRICTLY VIOLATES Gate (O5):
      `¬ ((prodWronskianNum ps a b) ^ q ≤ (listProd ps * K) ^ q * c ^ r)`. -/
theorem multi_prime_product_violates_gate_O5 {ps : List Nat} (hne_ps : ps ≠ [])
    (hodd_primes : ∀ p ∈ ps, IsPrime p ∧ p % 2 = 1)
    {K q r : Nat} (hq : 1 ≤ q) (hrq : r < q) :
    ∃ a b c : Nat,
      0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = c ∧
      Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 ∧
      (∀ p ∈ ps, (p : Int) ∣ ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1))) ∧
      ¬ ((prodWronskianNum ps a b) ^ q ≤ (listProd ps * K) ^ q * c ^ r) := by
  let P := listProd ps
  have hP_ge3 : 3 ≤ P := by
    cases ps with
    | nil => exact absurd rfl hne_ps
    | cons p qs =>
      have ⟨hp, hodd⟩ := hodd_primes p (List.mem_cons_self ..)
      have hp3 : 3 ≤ p := by have := hp.1; omega
      have hqs_pos : 0 < listProd qs :=
        listProd_pos (fun q hq => (hodd_primes q (List.mem_cons_of_mem p hq)).1.pos)
      change 3 ≤ p * listProd qs
      have := Nat.mul_le_mul hp3 (show 1 ≤ listProd qs by omega)
      omega
  let B := P * K
  let a := 1
  let b := P * (B ^ q + 1) + 1
  let c := b + 1
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hne : a ≠ b := by
    have : 3 * 1 ≤ P * (B ^ q + 1) := Nat.mul_le_mul hP_ge3 (by omega)
    omega
  have hsum : a + b = c := by omega
  have hgcd_ab : Nat.gcd a b = 1 := Nat.gcd_one_left b
  have hgcd_ac : Nat.gcd a c = 1 := Nat.gcd_one_left c
  have hgcd_bc : Nat.gcd b c = 1 := by
    have : Nat.gcd b (b + 1) = Nat.gcd b 1 := by
      simp [Nat.add_comm]
    rw [this, Nat.gcd_one_right]
  have hall_dvd : ∀ p ∈ ps, (p : Int) ∣ ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)) := by
    intro p hp_mem
    have ⟨hp, _⟩ := hodd_primes p hp_mem
    have hp2 := hp.1
    have hna : ¬ (p ∣ a) := by
      intro ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k =>
        have := Nat.mul_le_mul hp2 (show 1 ≤ k + 1 by omega)
        omega
    have hnb : ¬ (p ∣ b) := by
      rcases mem_dvd_listProd hp_mem with ⟨u, hu⟩
      intro ⟨k, hk⟩
      have hmod0 : b % p = 0 := by rw [hk, Nat.mul_mod_right]
      have hmod1 : b % p = 1 := by
        change (listProd ps * (B ^ q + 1) + 1) % p = 1
        rw [hu, Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]
      omega
    have h1 := (iterated_frob_wronskian_exact hp (m := 1) (by omega) hna hnb).1
    simpa [Nat.pow_one] using h1
  refine ⟨a, b, c, ha, hb, hne, hsum, hgcd_ab, hgcd_ac, hgcd_bc, hall_dvd, ?_⟩
  intro hle
  have hge_c : c ≤ prodWronskianNum ps a b :=
    prodWronskianNum_ge_c hne_ps hodd_primes ha hb hne hsum
  have hcq_le : c ^ q ≤ B ^ q * c ^ r :=
    Nat.le_trans (Nat.pow_le_pow_left hge_c q) hle
  have hc_le_Bq : c ≤ B ^ q := nat_le_of_pow_le_mul_pow (by omega) hq hrq hcq_le
  have hc_gt : B ^ q < c := by
    have : 3 * (B ^ q + 1) ≤ P * (B ^ q + 1) := Nat.mul_le_mul_right _ hP_ge3
    omega
  omega

/-! ### Part E: Local-vs-Global Cancellation Gap (Theorem 7D) -/

/-- Theorem 7D (Unbounded Local-vs-Global Cancellation Gap):
    For ANY odd prime `p`, ANY Gate (O5) parameters `(K, q, r)` (`K ≥ 1, 1 ≤ q, r < q`),
    and ANY ratio factor `M ≥ 1`, there exists a coprime positive triple `a + b = c` (`a ≠ b`,
    `p ∤ a`, `p ∤ b`) on which EVERY positive-denominator rational `N / D` satisfying Gate (O5)
    (`|N|^q ≤ (K * D)^q * c^r`) is strictly smaller than `|η_p(a, b)| / M` — i.e.,
      `M * |N| < D * |η_p(a, b)|`,
    where `η_p(a, b) = iteratedFrobWronskian p 1 a b = (a^(p - 1) - b^(p - 1)) / p`.
    Hence NO constant-multiple rescaling of any local Frobenius log-Wronskian `η_p` can ever
    satisfy Gate (O5). -/
theorem local_wronskian_exceeds_any_gate_O5_gluing {p K q r M : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1)
    (hq : 1 ≤ q) (hrq : r < q) :
    ∃ a b c : Nat,
      0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = c ∧
      Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 ∧
      ¬ (p ∣ a) ∧ ¬ (p ∣ b) ∧
      ∀ (N : Int) (D : Nat), 0 < D →
        N.natAbs ^ q ≤ (K * D) ^ q * c ^ r →
        M * N.natAbs < D * (iteratedFrobWronskian p 1 a b).natAbs := by
  let B := M * p * K
  let a := 1
  let b := p * (B ^ q + 1) + 1
  let c := b + 1
  have hp2 := hp.1
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hne : a ≠ b := by
    have := Nat.mul_le_mul hp2 (show 1 ≤ B ^ q + 1 by omega)
    omega
  have hsum : a + b = c := by omega
  have hgcd_ab : Nat.gcd a b = 1 := Nat.gcd_one_left b
  have hgcd_ac : Nat.gcd a c = 1 := Nat.gcd_one_left c
  have hgcd_bc : Nat.gcd b c = 1 := by
    have : Nat.gcd b (b + 1) = Nat.gcd b 1 := by
      have := Nat.gcd_add_self_right b 1
      simp [Nat.add_comm]
    rw [this, Nat.gcd_one_right]
  have hna : ¬ (p ∣ a) := by
    intro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k =>
      have := Nat.mul_le_mul hp2 (show 1 ≤ k + 1 by omega)
      omega
  have hnb : ¬ (p ∣ b) := by
    intro ⟨k, hk⟩
    have hmod0 : b % p = 0 := by rw [hk, Nat.mul_mod_right]
    have hmod1 : b % p = 1 := by
      change (p * (B ^ q + 1) + 1) % p = 1
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2]
    omega
  have ⟨_, hexact⟩ := iterated_frob_wronskian_exact hp (m := 1) (by omega) hna hnb
  refine ⟨a, b, c, ha, hb, hne, hsum, hgcd_ab, hgcd_ac, hgcd_bc, hna, hnb, ?_⟩
  intro N D hD hgate
  by_cases hlt : M * N.natAbs < D * (iteratedFrobWronskian p 1 a b).natAbs
  · exact hlt
  · exfalso
    have hge : D * (iteratedFrobWronskian p 1 a b).natAbs ≤ M * N.natAbs := by omega
    have hge_c : c ≤ p * (iteratedFrobWronskian p 1 a b).natAbs := by
      have h1 : c ≤ ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs := by
        have hp3 : 3 ≤ p := by omega
        let k := (p - 1) / 2
        have h2k : 2 * k = p - 1 := by omega
        rw [← h2k]
        exact even_pow_diff_ge_c ha hb hne hsum (by omega)
      have hnat : ((a : Int) ^ (p - 1) - (b : Int) ^ (p - 1)).natAbs
          = p * (iteratedFrobWronskian p 1 a b).natAbs := by
        have hex1 : (p : Int) * iteratedFrobWronskian p 1 a b = (a : Int) ^ (p - 1) - (b : Int) ^ (p - 1) := by
          simpa [Nat.pow_one] using hexact
        rw [← hex1, Int.natAbs_mul, Int.natAbs_natCast]
      omega
    have hDc_le : D * c ≤ M * p * N.natAbs := by
      calc
        D * c ≤ D * (p * (iteratedFrobWronskian p 1 a b).natAbs) := Nat.mul_le_mul_left D hge_c
        _ = p * (D * (iteratedFrobWronskian p 1 a b).natAbs) := by
              rw [← Nat.mul_assoc, Nat.mul_comm D p, Nat.mul_assoc]
        _ ≤ p * (M * N.natAbs) := Nat.mul_le_mul_left p hge
        _ = M * p * N.natAbs := by
              rw [← Nat.mul_assoc, Nat.mul_comm p M]
    have hDcq_le : D ^ q * c ^ q ≤ D ^ q * (B ^ q * c ^ r) := by
      calc
        D ^ q * c ^ q = (D * c) ^ q := (Nat.mul_pow D c q).symm
        _ ≤ (M * p * N.natAbs) ^ q := Nat.pow_le_pow_left hDc_le q
        _ = (M * p) ^ q * N.natAbs ^ q := Nat.mul_pow _ _ _
        _ ≤ (M * p) ^ q * ((K * D) ^ q * c ^ r) := Nat.mul_le_mul_left _ hgate
        _ = (M * p) ^ q * ((K ^ q * D ^ q) * c ^ r) := by rw [Nat.mul_pow K D q]
        _ = D ^ q * (((M * p) ^ q * K ^ q) * c ^ r) := by
              have h1 : (M * p) ^ q * ((K ^ q * D ^ q) * c ^ r)
                  = ((M * p) ^ q * (K ^ q * D ^ q)) * c ^ r := (Nat.mul_assoc _ _ _).symm
              have h2 : (M * p) ^ q * (K ^ q * D ^ q) = D ^ q * ((M * p) ^ q * K ^ q) := by
                rw [Nat.mul_comm (K ^ q) (D ^ q), ← Nat.mul_assoc, Nat.mul_comm ((M * p) ^ q) (D ^ q), Nat.mul_assoc]
              rw [h1, h2, Nat.mul_assoc]
        _ = D ^ q * (B ^ q * c ^ r) := by rw [← Nat.mul_pow]
    have hDq_pos : 0 < D ^ q := Nat.pow_pos hD
    have hcq_le : c ^ q ≤ B ^ q * c ^ r := Nat.le_of_mul_le_mul_left hDcq_le hDq_pos
    have hc_le_Bq : c ≤ B ^ q := nat_le_of_pow_le_mul_pow (by omega) hq hrq hcq_le
    have hc_gt : B ^ q < c := by
      have := Nat.mul_le_mul_right (B ^ q + 1) hp2
      omega
    omega

end RuliadShtuka
