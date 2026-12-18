/-
  RuliadShtuka/PrimeArith.lean
  Zero-dependency foundational prime arithmetic, binomial theorems,
  Fermat's Little Theorem, congruence lifting (LTE), p-adic valuations,
  prime factorization, and coprime prime-power gluing.
-/

namespace RuliadShtuka

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Helper: check that `p` has no divisor in `{2, ..., d}`. -/
def noDivUpTo (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 1 => if p % (d + 1) == 0 then false else noDivUpTo p d

/-- Decidable primality test on `Nat`. -/
def isPrimeBool (p : Nat) : Bool :=
  if p < 2 then false else noDivUpTo p (p - 1)

theorem noDivUpTo_true_iff (p : Nat) :
    ∀ k : Nat, noDivUpTo p k = true ↔ ∀ d : Nat, 2 ≤ d → d ≤ k → ¬ (d ∣ p) := by
  intro k
  induction k with
  | zero =>
    simp [noDivUpTo]
    intro d hd2 hd0; omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [noDivUpTo]
      intro d hd2 hd1; omega
    | succ m =>
      simp only [noDivUpTo]
      constructor
      · intro h d hd2 hdk hdv
        by_cases hmod : p % (m + 2) = 0
        · simp [hmod] at h
        · simp [hmod] at h
          have hih := ih.mp h
          by_cases hdeq : d = m + 2
          · subst hdeq
            exact hmod (Nat.mod_eq_zero_of_dvd hdv)
          · exact hih d hd2 (by omega) hdv
      · intro hall
        have hnd : ¬ ((m + 2) ∣ p) := hall (m + 2) (by omega) (by omega)
        have hmod : p % (m + 2) ≠ 0 := fun hm => hnd (Nat.dvd_of_mod_eq_zero hm)
        simp [hmod]
        exact ih.mpr (fun d hd2 hdk => hall d hd2 (by omega))

theorem isPrimeBool_true_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  unfold isPrimeBool IsPrime
  by_cases hlt : p < 2
  · simp [hlt]; omega
  · simp only [hlt, ↓reduceIte, noDivUpTo_true_iff]
    constructor
    · intro h
      refine ⟨by omega, fun d hdv => ?_⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdv (by omega)
      have hdle : d ≤ p := Nat.le_of_dvd (by omega) hdv
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdp : d = p
        · exact Or.inr hdp
        · exact False.elim (h d (by omega) (by omega) hdv)
    · intro ⟨h2, hdiv⟩ d hd2 hdp hdv
      rcases hdiv d hdv with rfl | rfl <;> omega

instance (p : Nat) : Decidable (IsPrime p) :=
  decidable_of_iff (isPrimeBool p = true) (isPrimeBool_true_iff p)

theorem IsPrime.ge_two {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega
theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by have := hp.1; omega

theorem IsPrime.eq_two_or_odd {p : Nat} (hp : IsPrime p) : p = 2 ∨ p % 2 = 1 := by
  by_cases h2 : p % 2 = 0
  · left
    have hdv : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
    rcases hp.2 2 hdv with h | h
    · omega
    · exact h.symm
  · right; omega

/-- Euclid's lemma via `Nat.gcd_mul_right`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hgcd1 : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) hgcd_dvd with h1 | hp'
      · exact h1
      · exfalso
        have : p ∣ a := hp' ▸ Nat.gcd_dvd_right p a
        exact ha this
    have h1 : p ∣ p * b := Nat.dvd_mul_right p b
    have h2 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd h1 h
    rw [Nat.gcd_mul_right, hgcd1, Nat.one_mul] at h2
    exact h2

theorem IsPrime.dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    have h1 : p ∣ 1 := by simpa using h
    have hle := Nat.le_of_dvd (by omega) h1
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem coprime_mul_dvd {m n x : Nat} (hg : Nat.gcd m n = 1) (hm : m ∣ x) (hn : n ∣ x) :
    m * n ∣ x := by
  have h1 : m * n ∣ m * x := Nat.mul_dvd_mul_left m hn
  have h2 : m * n ∣ n * x := by
    rw [Nat.mul_comm m n]
    exact Nat.mul_dvd_mul_left n hm
  have h3 : m * n ∣ Nat.gcd (m * x) (n * x) := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_right, hg, Nat.one_mul] at h3
  exact h3

theorem gcd_prime_eq_one_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
  · exact h1
  · exact False.elim (h (hp' ▸ Nat.gcd_dvd_right p a))

theorem gcd_prime_pow_eq_one_of_not_dvd {p a k : Nat} (hp : IsPrime p) (h : ¬ (p ∣ a)) :
    Nat.gcd (p ^ k) a = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hc1 : Nat.Coprime (p ^ k) a := ih
    have hc2 : Nat.Coprime p a := gcd_prime_eq_one_of_not_dvd hp h
    exact Nat.Coprime.mul_left hc1 hc2

/-- Constructive search for a nontrivial divisor in `[2, k]` of `n`. -/
def findDivFrom (n : Nat) : Nat → Option Nat
  | 0 => none
  | 1 => none
  | k + 1 => if n % (k + 1) == 0 then some (k + 1) else findDivFrom n k

theorem findDivFrom_some {n k d : Nat} (h : findDivFrom n k = some d) :
    2 ≤ d ∧ d ≤ k ∧ d ∣ n := by
  induction k with
  | zero => simp [findDivFrom] at h
  | succ k ih =>
    cases k with
    | zero => simp [findDivFrom] at h
    | succ m =>
      simp only [findDivFrom] at h
      by_cases hmod : n % (m + 2) = 0
      · simp [hmod] at h
        subst h
        exact ⟨by omega, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
      · simp [hmod] at h
        rcases ih h with ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩

theorem findDivFrom_none {n k : Nat} (h : findDivFrom n k = none) :
    ∀ d : Nat, 2 ≤ d → d ≤ k → ¬ (d ∣ n) := by
  induction k with
  | zero => intro d hd2 hd0; omega
  | succ k ih =>
    cases k with
    | zero => intro d hd2 hd1; omega
    | succ m =>
      simp only [findDivFrom] at h
      by_cases hmod : n % (m + 2) = 0
      · simp [hmod] at h
      · simp [hmod] at h
        intro d hd2 hdk hdv
        by_cases hdeq : d = m + 2
        · subst hdeq; exact hmod (Nat.mod_eq_zero_of_dvd hdv)
        · exact ih h d hd2 (by omega) hdv

/-- Existence of a prime divisor for every `n ≥ 2` (completely constructive!). -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    match hfd : findDivFrom n (n - 1) with
    | none =>
      refine ⟨n, ⟨hn, fun d hdv => ?_⟩, Nat.dvd_refl n⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdv (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdv
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdn : d = n
        · exact Or.inr hdn
        · exact False.elim (findDivFrom_none hfd d (by omega) (by omega) hdv)
    | some d =>
      rcases findDivFrom_some hfd with ⟨hd2, hdle, hdv⟩
      have hdlt : d < n := by omega
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdv⟩

/-- Lifting `Nat` divisibility to `Int` via `Int.natAbs`. -/
theorem int_coe_dvd_iff (m : Nat) (x : Int) : ((m : Int) ∣ x) ↔ m ∣ x.natAbs := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using this
  · rintro ⟨k, hk⟩
    by_cases hx : 0 ≤ x
    · refine ⟨(k : Int), ?_⟩
      have hx' : x = (x.natAbs : Int) := (Int.natAbs_of_nonneg hx).symm
      rw [hx', hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have hx' : x = -((x.natAbs : Int)) := by
        have hlt : x < 0 := by omega
        have := Int.ofNat_natAbs_of_nonpos (by omega : x ≤ 0)
        omega
      rw [hx', hk, Int.natCast_mul, Int.mul_neg]

theorem int_coprime_mul_dvd {m n : Nat} {x : Int} (hg : Nat.gcd m n = 1)
    (hm : (m : Int) ∣ x) (hn : (n : Int) ∣ x) : ((m * n : Nat) : Int) ∣ x := by
  rw [int_coe_dvd_iff] at hm hn ⊢
  exact coprime_mul_dvd hg hm hn

/-! ### Finite Sums -/

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.add_mul]

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumInt_dvd (d : Int) (n : Nat) (f : Nat → Int)
    (h : ∀ i, i < n → d ∣ f i) : d ∣ sumInt n f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ n ih =>
    simp only [sumInt]
    exact Int.dvd_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumInt_succ_shift (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    have h1 : sumInt (n + 2) f = sumInt (n + 1) f + f (n + 1) := rfl
    have h2 : sumInt (n + 1) (fun i => f (i + 1))
        = sumInt n (fun i => f (i + 1)) + f (n + 1) := rfl
    rw [h1, h2, ih]
    omega

theorem sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem sumInt_le_sumInt (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

/-! ### Binomial Coefficients & Binomial Theorem -/

/-- Binomial coefficients `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]

theorem choose_one_right : ∀ n : Nat, choose n 1 = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, choose_zero_right, ih]
    omega

/-- Absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose_succ :
    ∀ n k : Nat, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k => simp [choose]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      simp [choose_one_right, choose_zero_right]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have expand : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
      have expand2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      rw [expand, Nat.mul_add]
      have step : (k + 2) * choose (n + 1) (k + 1) =
          (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
        rw [Nat.succ_mul]
      rw [step, h1, h2]
      calc
        (n + 1) * choose n k + choose (n + 1) (k + 1) + (n + 1) * choose n (k + 1)
            = (n + 1) * choose n k + (n + 1) * choose n (k + 1) + choose (n + 1) (k + 1) := by omega
        _ = (n + 1) * (choose n k + choose n (k + 1)) + choose (n + 1) (k + 1) := by
            rw [← Nat.mul_add]
        _ = (n + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by rw [← expand2]
        _ = (n + 2) * choose (n + 1) (k + 1) := by rw [← Nat.succ_mul]

theorem choose_pos {n k : Nat} (hk : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      simp only [choose]
      have h1 := ih (k := k) (by omega)
      omega

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ choose p k := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have habs := succ_mul_choose_succ p' k'
  have hdv : (p' + 1) ∣ (k' + 1) * choose (p' + 1) (k' + 1) := ⟨choose p' k', habs⟩
  rcases hp.dvd_mul hdv with hk | hc
  · have := Nat.le_of_dvd (by omega) hk
    omega
  · exact hc

theorem prime_le_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ≤ choose p k :=
  Nat.le_of_dvd (choose_pos (by omega)) (prime_dvd_choose hp hk1 hkp)

/-- Binomial theorem on `Int`: `(a + b) ^ n = ∑_{k=0}^{n} C(n, k) * a^k * b^(n - k)`. -/
theorem int_add_pow (a b : Int) :
    ∀ n : Nat, (a + b) ^ n = sumInt (n + 1) (fun k => (choose n k : Int) * a ^ k * b ^ (n - k)) := by
  intro n
  induction n with
  | zero =>
    simp [sumInt, choose]
  | succ n ih =>
    rw [Int.pow_succ, ih, Int.mul_add]
    rw [← sumInt_mul_right, ← sumInt_mul_right]
    have rhs_split :
        sumInt (n + 2) (fun k => (choose (n + 1) k : Int) * a ^ k * b ^ (n + 1 - k))
          = b ^ (n + 1)
            + sumInt n (fun k => (choose (n + 1) (k + 1) : Int) * a ^ (k + 1) * b ^ (n - k))
            + a ^ (n + 1) := by
      have h1 : sumInt (n + 2) (fun k => (choose (n + 1) k : Int) * a ^ k * b ^ (n + 1 - k))
          = sumInt (n + 1) (fun k => (choose (n + 1) k : Int) * a ^ k * b ^ (n + 1 - k))
            + (choose (n + 1) (n + 1) : Int) * a ^ (n + 1) * b ^ (n + 1 - (n + 1)) := rfl
      rw [h1, choose_self, Nat.sub_self, Int.pow_zero, Int.mul_one]
      have hcast1 : ((1 : Nat) : Int) * a ^ (n + 1) = a ^ (n + 1) := Int.one_mul _
      rw [hcast1]
      rw [sumInt_succ_shift]
      simp only [choose_zero_right, Int.pow_zero, Int.mul_one, Nat.sub_zero,
        Nat.succ_sub_succ_eq_sub]
      have hcast2 : ((1 : Nat) : Int) * b ^ (n + 1) = b ^ (n + 1) := Int.one_mul _
      rw [hcast2]
    have termA :
        sumInt (n + 1) (fun k => (choose n k : Int) * a ^ k * b ^ (n - k) * a)
          = sumInt n (fun k => (choose n k : Int) * a ^ (k + 1) * b ^ (n - k)) + a ^ (n + 1) := by
      have h1 : sumInt (n + 1) (fun k => (choose n k : Int) * a ^ k * b ^ (n - k) * a)
          = sumInt n (fun k => (choose n k : Int) * a ^ k * b ^ (n - k) * a)
            + (choose n n : Int) * a ^ n * b ^ (n - n) * a := rfl
      rw [h1, choose_self, Nat.sub_self, Int.pow_zero, Int.mul_one]
      have hcast1 : ((1 : Nat) : Int) * a ^ n = a ^ n := Int.one_mul _
      rw [hcast1, ← Int.pow_succ]
      congr 1
      apply sumInt_congr
      intro k _
      rw [Int.pow_succ]
      have hsw : ∀ x y z : Int, x * y * z = x * z * y := fun x y z => by
        rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]
      calc
        (choose n k : Int) * a ^ k * b ^ (n - k) * a
            = (choose n k : Int) * a ^ k * a * b ^ (n - k) := hsw _ _ _
        _ = (choose n k : Int) * (a ^ k * a) * b ^ (n - k) := by rw [Int.mul_assoc ((choose n k : Int))]
    have termB :
        sumInt (n + 1) (fun k => (choose n k : Int) * a ^ k * b ^ (n - k) * b)
          = b ^ (n + 1)
            + sumInt n (fun k => (choose n (k + 1) : Int) * a ^ (k + 1) * b ^ (n - k)) := by
      rw [sumInt_succ_shift]
      simp only [choose_zero_right, Int.pow_zero, Int.mul_one, Nat.sub_zero]
      have hcast1 : ((1 : Nat) : Int) * b ^ n = b ^ n := Int.one_mul _
      rw [hcast1, ← Int.pow_succ]
      congr 1
      apply sumInt_congr
      intro k hk
      have hsub : (n - (k + 1)).succ = n - k := by omega
      rw [Int.mul_assoc, ← Int.pow_succ, hsub]
    rw [termA, termB, rhs_split]
    have hmid :
        sumInt n (fun k => (choose n k : Int) * a ^ (k + 1) * b ^ (n - k))
        + sumInt n (fun k => (choose n (k + 1) : Int) * a ^ (k + 1) * b ^ (n - k))
        = sumInt n (fun k => (choose (n + 1) (k + 1) : Int) * a ^ (k + 1) * b ^ (n - k)) := by
      rw [← sumInt_add]
      apply sumInt_congr
      intro k _
      have hc : (choose (n + 1) (k + 1) : Int) = (choose n k : Int) + (choose n (k + 1) : Int) := by
        simp [choose, Int.natCast_add]
      rw [hc, Int.add_mul, Int.add_mul]
    omega

/-- Splitting off the `k = 0` and `k = p` terms of `(a + b) ^ p`. -/
theorem int_add_pow_sub_endpoints (a b : Int) {p : Nat} (hp : 2 ≤ p) :
    (a + b) ^ p - a ^ p - b ^ p =
      sumInt (p - 1) (fun j => (choose p (j + 1) : Int) * a ^ (j + 1) * b ^ (p - (j + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  rw [int_add_pow a b (m + 2)]
  have htop : sumInt (m + 3) (fun k => (choose (m + 2) k : Int) * a ^ k * b ^ (m + 2 - k))
      = sumInt (m + 2) (fun k => (choose (m + 2) k : Int) * a ^ k * b ^ (m + 2 - k))
        + (choose (m + 2) (m + 2) : Int) * a ^ (m + 2) * b ^ (m + 2 - (m + 2)) := rfl
  rw [htop, choose_self, Nat.sub_self, Int.pow_zero, Int.mul_one]
  have hc1 : ((1 : Nat) : Int) * a ^ (m + 2) = a ^ (m + 2) := Int.one_mul _
  rw [hc1, sumInt_succ_shift]
  simp only [choose_zero_right, Int.pow_zero, Int.mul_one, Nat.sub_zero]
  have hc2 : ((1 : Nat) : Int) * b ^ (m + 2) = b ^ (m + 2) := Int.one_mul _
  have hm1 : m + 2 - 1 = m + 1 := by omega
  rw [hc2, hm1]
  omega

/-- Freshman's Dream over `Int`: `p ∣ ((a + b)^p - a^p - b^p)`. -/
theorem prime_dvd_add_pow_sub {p : Nat} (hp : IsPrime p) (a b : Int) :
    (p : Int) ∣ ((a + b) ^ p - a ^ p - b ^ p) := by
  rw [int_add_pow_sub_endpoints a b hp.1]
  apply sumInt_dvd
  intro j hj
  have hdv : p ∣ choose p (j + 1) := prime_dvd_choose hp (by omega) (by omega)
  rcases hdv with ⟨c, hc⟩
  refine ⟨(c : Int) * a ^ (j + 1) * b ^ (p - (j + 1)), ?_⟩
  have hci : (choose p (j + 1) : Int) = (p : Int) * (c : Int) := by
    rw [hc, Int.natCast_mul]
  rw [hci]
  simp only [Int.mul_assoc]

/-- Fermat's Little Theorem on `Nat` embedded in `Int`. -/
theorem fermat_nat {p : Nat} (hp : IsPrime p) (n : Nat) :
    (p : Int) ∣ (((n : Int) ^ p) - (n : Int)) := by
  induction n with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
    simp [Int.pow_succ]
  | succ n ih =>
    have hfd := prime_dvd_add_pow_sub hp (n : Int) 1
    have h1 : (1 : Int) ^ p = 1 := Int.one_pow
    rw [h1] at hfd
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast]
    have hsum := Int.dvd_add hfd ih
    have heq : (((n : Int) + 1) ^ p - (n : Int) ^ p - 1) + ((n : Int) ^ p - (n : Int))
        = ((n : Int) + 1) ^ p - ((n : Int) + 1) := by omega
    rw [heq] at hsum
    exact hsum

theorem int_neg_pow_even (x : Int) : ∀ q : Nat, (-x) ^ (2 * q) = x ^ (2 * q) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : 2 * (q + 1) = (2 * q) + 2 := by omega
    rw [heq, Int.pow_add, Int.pow_add, ih]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem int_neg_pow_odd (x : Int) (q : Nat) : (-x) ^ (2 * q + 1) = -(x ^ (2 * q + 1)) := by
  rw [Int.pow_succ, Int.pow_succ, int_neg_pow_even, Int.mul_neg]

/-- Fermat's Little Theorem on `Int`: for all prime `p` and `a : Int`, `p ∣ (a ^ p - a)`. -/
theorem fermat_int {p : Nat} (hp : IsPrime p) (a : Int) :
    (p : Int) ∣ (a ^ p - a) := by
  cases a with
  | ofNat n => exact fermat_nat hp n
  | negSucc n =>
    have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [hneg]
    rcases hp.eq_two_or_odd with rfl | hodd
    · have hfn := fermat_nat hp (n + 1)
      have heq : (-((n + 1 : Nat) : Int)) ^ 2 - -((n + 1 : Nat) : Int)
          = (((n + 1 : Nat) : Int) ^ 2 - ((n + 1 : Nat) : Int))
            + 2 * ((n + 1 : Nat) : Int) := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      rw [heq]
      exact Int.dvd_add hfn ⟨((n + 1 : Nat) : Int), rfl⟩
    · obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
      have hfn := fermat_nat hp (n + 1)
      rw [hq] at hfn ⊢
      rw [int_neg_pow_odd]
      have heq : -(((n + 1 : Nat) : Int) ^ (2 * q + 1)) - -((n + 1 : Nat) : Int)
          = -((((n + 1 : Nat) : Int) ^ (2 * q + 1)) - ((n + 1 : Nat) : Int)) := by omega
      rw [heq]
      exact Int.dvd_neg.mpr hfn

theorem int_mul_pow (x y : Int) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]
    calc
      x ^ k * y ^ k * (x * y) = x ^ k * (y ^ k * (x * y)) := by rw [Int.mul_assoc]
      _ = x ^ k * (x * (y ^ k * y)) := by
        congr 1
        rw [← Int.mul_assoc, Int.mul_comm (y ^ k) x, Int.mul_assoc]
      _ = x ^ k * x * (y ^ k * y) := by rw [← Int.mul_assoc]

theorem int_pow_mul (x : Int) (m : Nat) : ∀ k : Nat, (x ^ m) ^ k = x ^ (m * k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, ih, ← Int.pow_add, Nat.mul_succ]

/-- Congruence Lifting Lemma (LTE base):
    if `r ≥ 1` and `p^r ∣ (a - b)`, then `p^(r + 1) ∣ (a^p - b^p)`. -/
theorem prime_pow_lift_congr {p r : Nat} (hp : IsPrime p) (hr : 1 ≤ r) {a b : Int}
    (h : (p : Int) ^ r ∣ (a - b)) : (p : Int) ^ (r + 1) ∣ (a ^ p - b ^ p) := by
  rcases h with ⟨c, hc⟩
  have ha : a = b + (p : Int) ^ r * c := by omega
  rw [ha]
  have hexp := int_add_pow_sub_endpoints b ((p : Int) ^ r * c) hp.1
  have hdiff : (b + (p : Int) ^ r * c) ^ p - b ^ p
      = ((b + (p : Int) ^ r * c) ^ p - b ^ p - ((p : Int) ^ r * c) ^ p)
        + ((p : Int) ^ r * c) ^ p := by omega
  rw [hdiff, hexp]
  apply Int.dvd_add
  · apply sumInt_dvd
    intro j hj
    have hch : p ∣ choose p (j + 1) := prime_dvd_choose hp (by omega) (by omega)
    rcases hch with ⟨u, hu⟩
    have hci : (choose p (j + 1) : Int) = (p : Int) * (u : Int) := by
      rw [hu, Int.natCast_mul]
    obtain ⟨t, ht⟩ : ∃ t, p - (j + 1) = t + 1 := ⟨p - (j + 1) - 1, by omega⟩
    rw [hci, ht]
    refine ⟨(u : Int) * b ^ (j + 1) * ((p : Int) ^ r * c) ^ t * c, ?_⟩
    have hpow1 : ((p : Int) ^ r * c) ^ (t + 1) = ((p : Int) ^ r * c) ^ t * ((p : Int) ^ r * c) :=
      Int.pow_succ _ _
    have hpow2 : (p : Int) ^ (r + 1) = (p : Int) ^ r * (p : Int) := Int.pow_succ _ _
    rw [hpow1, hpow2]
    have hrearr : ∀ x y z w : Int, (p : Int) * x * y * (z * (w * c)) = w * (p : Int) * (x * y * z * c) := by
      intro x y z w
      calc
        (p : Int) * x * y * (z * (w * c))
            = (p : Int) * ((x * y * z) * w * c) := by simp only [Int.mul_assoc]
        _ = (p : Int) * (w * ((x * y * z) * c)) := by
              congr 1
              rw [Int.mul_comm (x * y * z) w, Int.mul_assoc]
        _ = ((p : Int) * w) * (x * y * z * c) := by rw [← Int.mul_assoc]
        _ = w * (p : Int) * (x * y * z * c) := by rw [Int.mul_comm (p : Int) w]
    exact hrearr (u : Int) (b ^ (j + 1)) (((p : Int) ^ r * c) ^ t) ((p : Int) ^ r)
  · rw [int_mul_pow, int_pow_mul]
    have hle : r + 1 ≤ r * p := by
      have : r * 2 ≤ r * p := Nat.mul_le_mul_left r hp.1
      omega
    obtain ⟨d, hd⟩ : ∃ d, r * p = (r + 1) + d := ⟨r * p - (r + 1), by omega⟩
    rw [hd, Int.pow_add (a := (p : Int)) (m := r + 1) (n := d)]
    exact ⟨(p : Int) ^ d * c ^ p, by rw [Int.mul_assoc]⟩

/-! ### p-adic Valuation on `Nat` -/

/-- The `p`-adic valuation `v_p(n)` for `n : Nat`. Returns `0` if `p < 2` or `n = 0`. -/
def padicVal (p n : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < n ∧ n % p = 0 then
    1 + padicVal p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 (by omega)

theorem padicVal_eq_zero_of_not_dvd {p n : Nat} (h : ¬ (p ∣ n)) : padicVal p n = 0 := by
  unfold padicVal
  split
  · rename_i hc
    exact False.elim (h (Nat.dvd_of_mod_eq_zero hc.2.2))
  · rfl

theorem padicVal_mul_prime {p m : Nat} (hp : 2 ≤ p) (hm : 0 < m) :
    padicVal p (p * m) = 1 + padicVal p m := by
  conv => lhs; unfold padicVal
  have hcond : 2 ≤ p ∧ 0 < p * m ∧ (p * m) % p = 0 :=
    ⟨hp, Nat.mul_pos (by omega) hm, Nat.mul_mod_right p m⟩
  split
  · rw [Nat.mul_div_right m (by omega)]
  · rename_i hneg; exact False.elim (hneg hcond)

theorem pow_padicVal_dvd (p n : Nat) (hn : 0 < n) : p ^ padicVal p n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold padicVal
    split
    · rename_i hc
      have hdiv : n / p < n := Nat.div_lt_self hc.2.1 (by omega)
      have hdv : p ∣ n := Nat.dvd_of_mod_eq_zero hc.2.2
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdv) (by omega)
      have hih : p ^ padicVal p (n / p) ∣ n / p := ih (n / p) hdiv hpos
      rw [Nat.add_comm 1, Nat.pow_succ]
      have hmul : n = (n / p) * p := by
        have := Nat.div_add_mod n p
        rw [hc.2.2, Nat.add_zero, Nat.mul_comm] at this
        exact this.symm
      conv => rhs; rw [hmul]
      exact Nat.mul_dvd_mul_right hih p
    · simp

theorem not_pow_succ_padicVal_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ^ (padicVal p n + 1) ∣ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hbad
    unfold padicVal at hbad
    split at hbad
    · rename_i hc
      have hdiv : n / p < n := Nat.div_lt_self hc.2.1 (by omega)
      have hdv : p ∣ n := Nat.dvd_of_mod_eq_zero hc.2.2
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdv) (by omega)
      have hih := ih (n / p) hdiv hpos
      have hmul : n = (n / p) * p := by
        have := Nat.div_add_mod n p
        rw [hc.2.2, Nat.add_zero, Nat.mul_comm] at this
        exact this.symm
      have hexp : 1 + padicVal p (n / p) + 1 = (padicVal p (n / p) + 1) + 1 := by omega
      rw [hexp, Nat.pow_succ] at hbad
      rcases hbad with ⟨c, hc'⟩
      have hcancel : p ^ (padicVal p (n / p) + 1) ∣ n / p := by
        refine ⟨c, ?_⟩
        have hstep : (n / p) * p = (p ^ (padicVal p (n / p) + 1) * c) * p := by
          calc
            (n / p) * p = n := hmul.symm
            _ = p ^ (padicVal p (n / p) + 1) * p * c := hc'
            _ = p ^ (padicVal p (n / p) + 1) * (p * c) := by rw [Nat.mul_assoc]
            _ = p ^ (padicVal p (n / p) + 1) * (c * p) := by rw [Nat.mul_comm p c]
            _ = (p ^ (padicVal p (n / p) + 1) * c) * p := by rw [← Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_right (by omega) hstep
      exact hih hcancel
    · rename_i hnc
      simp only [Nat.zero_add, Nat.pow_one] at hbad
      exact hnc ⟨hp, hn, Nat.mod_eq_zero_of_dvd hbad⟩

theorem pow_dvd_iff_le_padicVal {p n k : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ k ∣ n ↔ k ≤ padicVal p n := by
  constructor
  · intro hdv
    by_cases hle : k ≤ padicVal p n
    · exact hle
    · have hgt : padicVal p n + 1 ≤ k := by omega
      have hpow : p ^ (padicVal p n + 1) ∣ p ^ k := Nat.pow_dvd_pow p hgt
      exact False.elim (not_pow_succ_padicVal_dvd hp hn (Nat.dvd_trans hpow hdv))
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (pow_padicVal_dvd p n hn)

theorem padicVal_eq_of_dvd_iff {p a b : Nat} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ k : Nat, p ^ k ∣ a ↔ p ^ k ∣ b) : padicVal p a = padicVal p b := by
  have h1 : padicVal p a ≤ padicVal p b :=
    (pow_dvd_iff_le_padicVal hp hb).mp ((h _).mp (pow_padicVal_dvd p a ha))
  have h2 : padicVal p b ≤ padicVal p a :=
    (pow_dvd_iff_le_padicVal hp ha).mp ((h _).mpr (pow_padicVal_dvd p b hb))
  omega

theorem padicVal_prime_pow {p k : Nat} (hp : 2 ≤ p) : padicVal p (p ^ k) = k := by
  induction k with
  | zero =>
    apply padicVal_eq_zero_of_not_dvd
    intro h
    have h1 : p ∣ 1 := by simpa using h
    have := Nat.le_of_dvd (by omega) h1
    omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm, padicVal_mul_prime hp (Nat.pow_pos (by omega)), ih]
    omega

theorem padicVal_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  have hva_dvd := pow_padicVal_dvd p a ha
  have hvb_dvd := pow_padicVal_dvd p b hb
  have hnot_a := not_pow_succ_padicVal_dvd hp.1 ha
  have hnot_b := not_pow_succ_padicVal_dvd hp.1 hb
  generalize padicVal p a = va at hva_dvd hnot_a ⊢
  generalize padicVal p b = vb at hvb_dvd hnot_b ⊢
  rcases hva_dvd with ⟨qa, hqa⟩
  rcases hvb_dvd with ⟨qb, hqb⟩
  have hna : ¬ (p ∣ qa) := by
    intro h
    rcases h with ⟨r, hr⟩
    apply hnot_a
    refine ⟨r, ?_⟩
    rw [hqa, hr, Nat.pow_succ, Nat.mul_assoc]
  have hnb : ¬ (p ∣ qb) := by
    intro h
    rcases h with ⟨r, hr⟩
    apply hnot_b
    refine ⟨r, ?_⟩
    rw [hqb, hr, Nat.pow_succ, Nat.mul_assoc]
  have hnab : ¬ (p ∣ qa * qb) := by
    intro h
    rcases hp.dvd_mul h with h1 | h2
    · exact hna h1
    · exact hnb h2
  have hprod : a * b = p ^ (va + vb) * (qa * qb) := by
    rw [hqa, hqb, Nat.pow_add]
    calc
      p ^ va * qa * (p ^ vb * qb)
          = p ^ va * (qa * (p ^ vb * qb)) := by rw [Nat.mul_assoc]
      _ = p ^ va * (p ^ vb * (qa * qb)) := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm qa (p ^ vb), Nat.mul_assoc]
      _ = p ^ va * p ^ vb * (qa * qb) := by rw [← Nat.mul_assoc]
  have hle : va + vb ≤ padicVal p (a * b) := by
    rw [← pow_dvd_iff_le_padicVal hp.1 (Nat.mul_pos ha hb)]
    exact ⟨qa * qb, hprod⟩
  have hge : padicVal p (a * b) ≤ va + vb := by
    by_cases h : padicVal p (a * b) ≤ va + vb
    · exact h
    · exfalso
      have hd : p ^ (va + vb + 1) ∣ a * b :=
        (pow_dvd_iff_le_padicVal hp.1 (Nat.mul_pos ha hb)).mpr (by omega)
      rw [hprod, Nat.pow_succ] at hd
      rcases hd with ⟨c, hc⟩
      have hppos : 0 < p ^ (va + vb) := Nat.pow_pos hp.pos
      have hq : qa * qb = p * c := by
        have : p ^ (va + vb) * (qa * qb) = p ^ (va + vb) * (p * c) := by
          rw [← Nat.mul_assoc (p ^ (va + vb)) p c]; exact hc
        exact Nat.eq_of_mul_eq_mul_left hppos this
      exact hnab ⟨c, hq⟩
  omega

/-- Key Valuation Symmetry Lemma for Theorem 1:
    For `1 ≤ j < p^a` and `m ≥ 1`, `v_p(p^a * m - j) = v_p(j)`. -/
theorem padicVal_pow_mul_sub_eq {p a m j : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjlt : j < p ^ a) :
    padicVal p (p ^ a * m - j) = padicVal p j := by
  have hbig : j < p ^ a * m := by
    have : p ^ a ≤ p ^ a * m := Nat.le_mul_of_pos_right (p ^ a) (by omega)
    omega
  have hpos : 0 < p ^ a * m - j := by omega
  apply padicVal_eq_of_dvd_iff hp hpos (by omega)
  intro k
  by_cases hka : k ≤ a
  · have hpk : p ^ k ∣ p ^ a * m :=
      Nat.dvd_trans (Nat.pow_dvd_pow p hka) (Nat.dvd_mul_right (p ^ a) m)
    constructor
    · intro hsub
      have hadd : p ^ k ∣ (p ^ a * m - j) + j := by
        rw [Nat.sub_add_cancel (by omega)]
        exact hpk
      exact (Nat.dvd_add_right hsub).mp hadd
    · intro hj
      exact Nat.dvd_sub hpk hj
  · have hpa_le : p ^ a ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    constructor
    · intro hsub
      have hpa_sub : p ^ a ∣ p ^ a * m - j :=
        Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hsub
      have hadd : p ^ a ∣ (p ^ a * m - j) + j := by
        rw [Nat.sub_add_cancel (by omega)]
        exact Nat.dvd_mul_right (p ^ a) m
      have hpa_j : p ^ a ∣ j := (Nat.dvd_add_right hpa_sub).mp hadd
      have := Nat.le_of_dvd (by omega) hpa_j
      omega
    · intro hj
      have := Nat.le_of_dvd (by omega) hj
      omega

/-- Descending product `∏_{j=1}^{k} (N - j)` used for `choose (p^a * m - 1) (p^a - 1)`. -/
def descProd (N : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => descProd N k * (N - (k + 1))

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

theorem fact_pos : ∀ n : Nat, 0 < fact n := by
  intro n
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos n)

theorem descProd_pos {N k : Nat} (hk : k < N) : 0 < descProd N k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [descProd]
    exact Nat.mul_pos (ih (by omega)) (by omega)

/-- Auxiliary identity: `(j + 1) * choose n (j + 1) = (n - j) * choose n j` for `j ≤ n`. -/
theorem succ_mul_choose_eq_sub_mul :
    ∀ n j : Nat, j ≤ n → (j + 1) * choose n (j + 1) = (n - j) * choose n j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst this; simp [choose]
  | succ n ihn =>
    intro j hj
    by_cases hjn : j = n + 1
    · subst hjn
      simp [choose_eq_zero_of_lt (Nat.lt_succ_self (n + 1))]
    · cases j with
      | zero =>
        simp [choose_one_right, choose_zero_right]
      | succ j =>
        have hprev := ihn j (by omega)
        have habs := succ_mul_choose_succ n (j + 1)
        have hexp : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
        rw [habs, hexp, Nat.succ_sub_succ_eq_sub, Nat.mul_add, ← hprev]
        calc
          (n + 1) * choose n (j + 1)
              = ((j + 1) + (n - j)) * choose n (j + 1) := by
                  have : j + 1 + (n - j) = n + 1 := by omega
                  rw [this]
          _ = (j + 1) * choose n (j + 1) + (n - j) * choose n (j + 1) := by
                  rw [Nat.add_mul]

/-- Factorial-binomial identity: `choose (N - 1) k * fact k = descProd N k` for `k < N`. -/
theorem choose_mul_fact_eq_descProd :
    ∀ {N k : Nat}, k < N → choose (N - 1) k * fact k = descProd N k := by
  intro N k
  induction k with
  | zero =>
    intro _
    simp [choose_zero_right, fact, descProd]
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hstep := succ_mul_choose_eq_sub_mul (N - 1) k (by omega)
    simp only [fact, descProd]
    have hsub : N - 1 - k = N - (k + 1) := by omega
    rw [hsub] at hstep
    calc
      choose (N - 1) (k + 1) * (fact k * (k + 1))
          = ((k + 1) * choose (N - 1) (k + 1)) * fact k := by
              rw [← Nat.mul_assoc, Nat.mul_comm (choose (N - 1) (k + 1) * fact k) (k + 1),
                  ← Nat.mul_assoc]
      _ = ((N - (k + 1)) * choose (N - 1) k) * fact k := by rw [hstep]
      _ = (choose (N - 1) k * fact k) * (N - (k + 1)) := by
              rw [Nat.mul_assoc, Nat.mul_comm (N - (k + 1))]
      _ = descProd N k * (N - (k + 1)) := by rw [hih]

/-- Key Divisibility Non-Vanishing Theorem for Theorem 1:
    For prime `p`, `p ∤ m`, `m ≥ 1`, we have `¬ (p ∣ choose (p^a * m) (p^a))`. -/
theorem not_prime_dvd_choose_pow_mul {p a m : Nat} (hp : IsPrime p) (hm : 1 ≤ m) (hpm : ¬ (p ∣ m)) :
    ¬ (p ∣ choose (p ^ a * m) (p ^ a)) := by
  have hpa_pos : 1 ≤ p ^ a := Nat.pow_pos hp.pos
  have habs : p ^ a * choose (p ^ a * m) (p ^ a) = (p ^ a * m) * choose (p ^ a * m - 1) (p ^ a - 1) := by
    have h1 := succ_mul_choose_succ (p ^ a * m - 1) (p ^ a - 1)
    have he1 : p ^ a - 1 + 1 = p ^ a := by omega
    have he2 : p ^ a * m - 1 + 1 = p ^ a * m := by
      have : 1 ≤ p ^ a * m := Nat.mul_pos hpa_pos (by omega)
      omega
    rw [he1, he2] at h1
    exact h1
  have hch_eq : choose (p ^ a * m) (p ^ a) = m * choose (p ^ a * m - 1) (p ^ a - 1) := by
    have : p ^ a * choose (p ^ a * m) (p ^ a) = p ^ a * (m * choose (p ^ a * m - 1) (p ^ a - 1)) := by
      rw [← Nat.mul_assoc]; exact habs
    exact Nat.eq_of_mul_eq_mul_left hpa_pos this
  have hval_eq : ∀ k : Nat, k < p ^ a → padicVal p (descProd (p ^ a * m) k) = padicVal p (fact k) := by
    intro k
    induction k with
    | zero => intro _; simp [descProd, fact]
    | succ k ih =>
      intro hk
      simp only [descProd, fact]
      have hltN : k < p ^ a * m := by
        have : p ^ a ≤ p ^ a * m := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hpos1 : 0 < descProd (p ^ a * m) k := descProd_pos hltN
      have hpos2 : 0 < p ^ a * m - (k + 1) := by
        have : p ^ a ≤ p ^ a * m := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [padicVal_mul hp hpos1 hpos2, padicVal_mul hp (fact_pos k) (Nat.succ_pos k)]
      rw [ih (by omega), padicVal_pow_mul_sub_eq hp.1 hm (by omega) hk]
  have hlt_pa : p ^ a - 1 < p ^ a * m := by
    have : p ^ a ≤ p ^ a * m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hcf := choose_mul_fact_eq_descProd (N := p ^ a * m) (k := p ^ a - 1) hlt_pa
  have hval_cf : padicVal p (choose (p ^ a * m - 1) (p ^ a - 1)) = 0 := by
    have hch_pos : 0 < choose (p ^ a * m - 1) (p ^ a - 1) := choose_pos (by omega)
    have hv := congrArg (padicVal p) hcf
    rw [padicVal_mul hp hch_pos (fact_pos _), hval_eq (p ^ a - 1) (by omega)] at hv
    omega
  have hnd_ch : ¬ (p ∣ choose (p ^ a * m - 1) (p ^ a - 1)) := by
    intro hd
    have hch_pos : 0 < choose (p ^ a * m - 1) (p ^ a - 1) := choose_pos (by omega)
    have hge : 1 ≤ padicVal p (choose (p ^ a * m - 1) (p ^ a - 1)) :=
      (pow_dvd_iff_le_padicVal hp.1 hch_pos).mp (by simpa using hd)
    omega
  rw [hch_eq]
  intro hd
  rcases hp.dvd_mul hd with hm' | hc'
  · exact hpm hm'
  · exact hnd_ch hc'

/-! ### Prime-Power Gluing & Fundamental Theorem of Arithmetic Product -/

/-- Coprime Prime-Power Gluing on `Nat`:
    If `p^{v_p(n)} ∣ m` for every prime `p`, then `n ∣ m`. -/
theorem dvd_of_prime_pow_dvd :
    ∀ n : Nat, 1 ≤ n → ∀ m : Nat, (∀ p : Nat, IsPrime p → p ^ padicVal p n ∣ m) → n ∣ m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn m hall
    by_cases hn1 : n = 1
    · subst hn1; exact Nat.one_dvd m
    · obtain ⟨p, hp, hpn⟩ := exists_prime_dvd n (by omega)
      have hpk_dvd_n := pow_padicVal_dvd p n (by omega)
      have hnot_succ := not_pow_succ_padicVal_dvd (n := n) hp.1 (by omega)
      have hvk_pos : 1 ≤ padicVal p n :=
        (pow_dvd_iff_le_padicVal hp.1 (by omega)).mp (by simpa using hpn)
      have hpk_dvd_m : p ^ padicVal p n ∣ m := hall p hp
      generalize padicVal p n = k at hpk_dvd_n hnot_succ hvk_pos hpk_dvd_m
      rcases hpk_dvd_n with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        cases q with
        | zero => rw [Nat.mul_zero] at hq; omega
        | succ _ => omega
      have hp_nd_q : ¬ (p ∣ q) := by
        intro h
        rcases h with ⟨r, hr⟩
        apply hnot_succ
        refine ⟨r, ?_⟩
        rw [hq, hr, Nat.pow_succ, Nat.mul_assoc]
      have hq_lt : q < n := by
        have hpk2 : 2 ≤ p ^ k := by
          have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hvk_pos
          have hp2 := hp.1
          rw [Nat.pow_one] at h1
          omega
        have h2q : 2 * q ≤ p ^ k * q := Nat.mul_le_mul_right q hpk2
        omega
      have hq_dvd_m : q ∣ m := by
        apply ih q hq_lt hq_pos m
        intro r hr
        by_cases hrp : r = p
        · subst hrp
          rw [padicVal_eq_zero_of_not_dvd hp_nd_q, Nat.pow_zero]
          exact Nat.one_dvd m
        · have hvr_pk : padicVal r (p ^ k) = 0 := by
            apply padicVal_eq_zero_of_not_dvd
            intro hd
            have hrp' : r ∣ p := hr.dvd_pow hd
            rcases hp.2 r hrp' with h1 | h2
            · exact hr.ne_one h1
            · exact hrp h2
          have hvr_eq : padicVal r n = padicVal r q := by
            conv => lhs; rw [hq]
            rw [padicVal_mul hr (Nat.pow_pos hp.pos) hq_pos, hvr_pk, Nat.zero_add]
          rw [← hvr_eq]
          exact hall r hr
      have hgcd1 : Nat.gcd (p ^ k) q = 1 :=
        gcd_prime_pow_eq_one_of_not_dvd hp hp_nd_q
      rw [hq]
      exact coprime_mul_dvd hgcd1 hpk_dvd_m hq_dvd_m

/-- Coprime Prime-Power Gluing on `Int`:
    If `(p : Int)^{v_p(n)} ∣ x` for every prime `p`, then `(n : Int) ∣ x`. -/
theorem int_dvd_of_prime_pow_dvd {n : Nat} (hn : 1 ≤ n) {x : Int}
    (hall : ∀ p : Nat, IsPrime p → (p : Int) ^ padicVal p n ∣ x) : (n : Int) ∣ x := by
  rw [int_coe_dvd_iff]
  apply dvd_of_prime_pow_dvd n hn x.natAbs
  intro p hp
  have h := hall p hp
  rw [← Int.natCast_pow, int_coe_dvd_iff] at h
  exact h

/-- Prime-power reconstruction product `∏_{p ≤ k, p prime} p^{v_p(n)}`. -/
def primePowProdUpTo (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    primePowProdUpTo n k * (if isPrimeBool (k + 1) then (k + 1) ^ padicVal (k + 1) n else 1)

def primePowProd (n : Nat) : Nat := primePowProdUpTo n n

theorem primePowProdUpTo_pos (n k : Nat) : 0 < primePowProdUpTo n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [primePowProdUpTo]
    split
    · rename_i hp
      have hpr := (isPrimeBool_true_iff (k + 1)).mp hp
      exact Nat.mul_pos ih (Nat.pow_pos hpr.pos)
    · simpa using ih

theorem primePowProdUpTo_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) (k : Nat) :
    primePowProdUpTo (a * b) k = primePowProdUpTo a k * primePowProdUpTo b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [primePowProdUpTo, ih]
    split
    · rename_i hp
      have hpr := (isPrimeBool_true_iff (k + 1)).mp hp
      rw [padicVal_mul hpr ha hb, Nat.pow_add]
      calc
        primePowProdUpTo a k * primePowProdUpTo b k *
            ((k + 1) ^ padicVal (k + 1) a * (k + 1) ^ padicVal (k + 1) b)
            = primePowProdUpTo a k * (primePowProdUpTo b k *
                ((k + 1) ^ padicVal (k + 1) a * (k + 1) ^ padicVal (k + 1) b)) := by
                  rw [Nat.mul_assoc]
        _ = primePowProdUpTo a k * ((k + 1) ^ padicVal (k + 1) a *
                (primePowProdUpTo b k * (k + 1) ^ padicVal (k + 1) b)) := by
                  congr 1
                  rw [← Nat.mul_assoc, Nat.mul_comm (primePowProdUpTo b k) ((k + 1) ^ padicVal (k + 1) a),
                      Nat.mul_assoc]
        _ = (primePowProdUpTo a k * (k + 1) ^ padicVal (k + 1) a) *
              (primePowProdUpTo b k * (k + 1) ^ padicVal (k + 1) b) := by
                  rw [← Nat.mul_assoc]
    · simp

theorem primePowProdUpTo_eq_of_ge {n k : Nat} (hn : 1 ≤ n) (hk : n ≤ k) :
    primePowProdUpTo n k = primePowProdUpTo n n := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hkn : k + 1 = n
    · rw [hkn]
    · have hle : n ≤ k := by omega
      simp only [primePowProdUpTo]
      rw [ih hle]
      split
      · have hnd : ¬ ((k + 1) ∣ n) := by
          intro h
          have := Nat.le_of_dvd (by omega) h
          omega
        rw [padicVal_eq_zero_of_not_dvd hnd, Nat.pow_zero, Nat.mul_one]
      · rw [Nat.mul_one]

theorem primePowProdUpTo_prime {p k : Nat} (hp : IsPrime p) (hpk : p ≤ k) :
    primePowProdUpTo p k = p := by
  induction k with
  | zero => have := hp.1; omega
  | succ k ih =>
    simp only [primePowProdUpTo]
    by_cases heq : k + 1 = p
    · subst heq
      have hpre : primePowProdUpTo (k + 1) k = 1 := by
        have aux : ∀ j : Nat, j < k + 1 → primePowProdUpTo (k + 1) j = 1 := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro hj
            simp only [primePowProdUpTo, ihj (by omega)]
            split
            · rename_i hjb
              have hjpr := (isPrimeBool_true_iff (j + 1)).mp hjb
              have hnd : ¬ ((j + 1) ∣ k + 1) := by
                intro hd
                rcases hp.2 (j + 1) hd with h1 | h2
                · exact hjpr.ne_one h1
                · omega
              rw [padicVal_eq_zero_of_not_dvd hnd, Nat.pow_zero, Nat.mul_one]
            · rfl
        exact aux k (Nat.lt_succ_self k)
      have hpb : isPrimeBool (k + 1) = true := (isPrimeBool_true_iff (k + 1)).mpr hp
      have hvp : padicVal (k + 1) (k + 1) = 1 := by
        simpa using padicVal_prime_pow (p := k + 1) (k := 1) hp.1
      simp [hpre, hpb, hvp]
    · rw [ih (by omega)]
      split
      · have hnd : ¬ ((k + 1) ∣ p) := by
          intro hd
          have := Nat.le_of_dvd hp.pos hd
          omega
        rw [padicVal_eq_zero_of_not_dvd hnd, Nat.pow_zero, Nat.mul_one]
      · rw [Nat.mul_one]

/-- Fundamental Theorem of Arithmetic (Product Reconstruction Form):
    For every `n ≥ 1`, `∏_{p ≤ n, p prime} p^{v_p(n)} = n`. -/
theorem primePowProd_eq_self : ∀ n : Nat, 1 ≤ n → primePowProd n = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; decide
    · obtain ⟨p, hp, hpn⟩ := exists_prime_dvd n (by omega)
      rcases hpn with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        cases q with
        | zero => rw [Nat.mul_zero] at hq; omega
        | succ _ => omega
      have hq_lt : q < n := by
        have hp2 := hp.1
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
        omega
      have hp_le : p ≤ n := Nat.le_of_dvd (by omega) ⟨q, hq⟩
      have hq_le : q ≤ n := by omega
      unfold primePowProd
      have hmul : primePowProdUpTo (p * q) n = primePowProdUpTo p n * primePowProdUpTo q n :=
        primePowProdUpTo_mul hp.pos hq_pos n
      rw [← hq] at hmul
      rw [hmul, primePowProdUpTo_prime hp hp_le, primePowProdUpTo_eq_of_ge hq_pos hq_le]
      have hih : primePowProd q = q := ih q hq_lt hq_pos
      unfold primePowProd at hih
      rw [hih, ← hq]

end RuliadShtuka
