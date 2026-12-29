/-
  RuliadShtuka/UniversalWittPolynomials.lean
  Layer (O2) Upgrade (2A) — Countably-Infinite-Variable Integer Polynomial Ring `Z[X_0, X_1, ...]`
  as a `FrobLiftRing`, Witt's Fundamental Theorem of Universal Integral Witt Polynomials `S_k, N_k, P_k`
  for ALL `k ∈ Nat`, Full Commutative Ring Laws on `W_p(R)` over ANY Commutative Unital Ring `R`
  (Including Arbitrary Torsion Rings), and Independent Polynomial Ring Laws on `W_{p,n}(F_p)`:

    - Representation: By the Fundamental Theorem of Arithmetic (`primePowProd_eq_self`), the free
      commutative monoid on countably infinitely many indeterminates `{X_q : q prime}` is canonically
      isomorphic to `(Nat_{>0}, *, 1)`, with polynomial multiplication given by Dirichlet convolution
      `(f * g)(n) = ∑_{d ∣ n} f(d) * g(n / d)` and Frobenius lift `φ_p(X_q) = X_q^p` given by
      `φ_p(f)(m^p) = f(m)` (and `0` on non-`p`-th powers).
    - Theorem 12A (`mvPolyZFrobLiftRing`, `mvPolyZFrobLiftRing_phi_nontrivial`,
                   `mvPolyZ_eval_is_ring_hom`):
      Proves `MvPolyZ` is a `p`-torsion-free `FrobLiftRing` for EVERY prime `p` with non-trivial
      `φ(X_q) = X_q^p ≠ X_q`, and constructs the universal evaluation unital ring homomorphism
      `MvPolyZ.eval C val : MvPolyZ -> R` into ANY commutative unital ring `(R, C)` (no torsion
      assumption!).
    - Theorem 12B (`universal_witt_poly_existence_and_uniqueness`, `witt_poly_depends_only_upto_k`):
      Applies Theorem 6A (`FrobLiftRing.general_dwork_lemma`) to `mvPolyZFrobLiftRing p hp` to
      derive EXISTENCE, UNIQUENESS, exact ghost identities, and variable truncation (`≤ k`) of the
      universal integral Witt polynomials `S_k, N_k, P_k ∈ Z[X_0, ..., X_k, Y_0, ..., Y_k]` for ALL
      `k ∈ Nat`!
    - Theorem 12C (`witt_poly_comm_ring_over_any_ring`):
      Proves ALL 8 commutative unital ring axioms on `W_p(R) = Nat -> R` under the independent
      universal Witt polynomial operations `S_k, N_k, P_k` for ANY commutative unital ring `R`
      (including arbitrary torsion rings like `F_p`, `Z/p^mZ`, `F_p[t]`, etc.!).
    - Theorem 12D (`wittN_poly_laws_agree_with_transported`):
      Closes Round 6 MEDIUM-1 at the theorem level: for EVERY prime `p` (incl. `p = 2`) and EVERY
      length `n ≥ 1`, evaluating the independent universal Witt polynomials `S_k, N_k, P_k` in `F_p`
      agrees IDENTICALLY with `WittNFp.add/neg/mul` and yields an independent polynomial ring
      isomorphism `W_{p,n}^{poly}(F_p) ≃ Z/p^nZ`!
-/
import RuliadShtuka.PolyAndArbitraryWitt

namespace RuliadShtuka

/-! ### Part 1: Infinitely Many Primes (Euclid's Theorem) & Countable Variable Indexing -/

theorem dvd_fact {q n : Nat} (hq : 1 ≤ q) (hqn : q ≤ n) : q ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold fact
    by_cases heq : q = n + 1
    · subst heq; exact ⟨fact n, Nat.mul_comm _ _⟩
    · exact Nat.dvd_trans (ih (by omega)) ⟨n + 1, rfl⟩

/-- Euclid's Theorem: for every `n : Nat`, there is a prime `q` with `n < q ≤ fact n + 1`. -/
theorem exists_prime_gt (n : Nat) : ∃ q : Nat, IsPrime q ∧ n < q ∧ q ≤ fact n + 1 := by
  have hge2 : 2 ≤ fact n + 1 := by have := fact_pos n; omega
  rcases exists_prime_dvd (fact n + 1) hge2 with ⟨q, hq, hdvd⟩
  refine ⟨q, hq, ?_, Nat.le_of_dvd (by omega) hdvd⟩
  by_cases hle : q ≤ n
  · exfalso
    have hdf : q ∣ fact n := dvd_fact (by have := hq.1; omega) hle
    have h1 : q ∣ 1 := by
      rcases hdvd with ⟨a, ha⟩
      rcases hdf with ⟨b, hb⟩
      refine ⟨a - b, ?_⟩
      rw [Nat.mul_sub_left_distrib, ← ha, ← hb]; omega
    have := Nat.le_of_dvd (by omega) h1
    have := hq.1
    omega
  · omega

/-- Constructive search for the smallest prime in `[k, k + fuel]`. -/
def findPrimeFrom (k : Nat) : Nat → Option Nat
  | 0 => if isPrimeBool k then some k else none
  | fuel + 1 => if isPrimeBool k then some k else findPrimeFrom (k + 1) fuel

theorem findPrimeFrom_some {k fuel q : Nat} (h : findPrimeFrom k fuel = some q) :
    IsPrime q ∧ k ≤ q := by
  induction fuel generalizing k with
  | zero =>
    unfold findPrimeFrom at h
    split at h
    · rename_i hp
      injection h with hq; subst hq
      exact ⟨(isPrimeBool_true_iff k).mp hp, Nat.le_refl k⟩
    · contradiction
  | succ fuel ih =>
    unfold findPrimeFrom at h
    split at h
    · rename_i hp
      injection h with hq; subst hq
      exact ⟨(isPrimeBool_true_iff k).mp hp, Nat.le_refl k⟩
    · have ⟨hpq, hle⟩ := ih h
      exact ⟨hpq, by omega⟩

theorem findPrimeFrom_ne_none {k fuel q : Nat} (hq : IsPrime q) (hkq : k ≤ q) (hqf : q ≤ k + fuel) :
    ∃ r : Nat, findPrimeFrom k fuel = some r := by
  induction fuel generalizing k with
  | zero =>
    have heq : k = q := by omega
    subst heq
    exact ⟨k, by unfold findPrimeFrom; simp [(isPrimeBool_true_iff k).mpr hq]⟩
  | succ fuel ih =>
    unfold findPrimeFrom
    by_cases hp : isPrimeBool k = true
    · exact ⟨k, by simp [hp]⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hne : k ≠ q := by intro heq; subst heq; exact hp ((isPrimeBool_true_iff k).mpr hq)
      exact ih (by omega) (by omega)

/-- Next prime strictly greater than `n`. -/
def nextPrime (n : Nat) : Nat :=
  match findPrimeFrom (n + 1) (fact n) with
  | some q => q
  | none => 2

theorem nextPrime_spec (n : Nat) : IsPrime (nextPrime n) ∧ n < nextPrime n := by
  rcases exists_prime_gt n with ⟨q, hq, hgt, hle⟩
  rcases findPrimeFrom_ne_none (k := n + 1) (fuel := fact n) hq (by omega) (by omega) with ⟨r, hr⟩
  have ⟨hpr, hge⟩ := findPrimeFrom_some hr
  unfold nextPrime
  rw [hr]
  dsimp only
  exact ⟨hpr, by omega⟩

/-- Strictly increasing enumeration of infinitely many primes `nthPrime 0 < nthPrime 1 < ...`. -/
def nthPrime : Nat → Nat
  | 0 => 2
  | k + 1 => nextPrime (nthPrime k)

theorem isPrime_two_mv : IsPrime 2 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by omega) hd
  have := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

theorem nthPrime_isPrime : ∀ k : Nat, IsPrime (nthPrime k)
  | 0 => isPrime_two_mv
  | k + 1 => (nextPrime_spec (nthPrime k)).1

theorem nthPrime_lt_succ (k : Nat) : nthPrime k < nthPrime (k + 1) :=
  (nextPrime_spec (nthPrime k)).2

theorem nthPrime_strictMono {i j : Nat} (h : i < j) : nthPrime i < nthPrime j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst heq; exact nthPrime_lt_succ i
    · exact Nat.lt_trans (ih (by omega)) (nthPrime_lt_succ j)

theorem nthPrime_injective {i j : Nat} (h : nthPrime i = nthPrime j) : i = j := by
  by_cases hlt : i < j
  · have := nthPrime_strictMono hlt; omega
  · by_cases hgt : j < i
    · have := nthPrime_strictMono hgt; omega
    · omega

/-! ### Part 2: `sumInt` Helpers & Dirichlet-Monomial Ring `MvPolyZ ≃ Z[X_2, X_3, X_5, ...]` -/

theorem sumInt_zero_all (n : Nat) : sumInt n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumInt, ih]

theorem sumInt_neg_fn (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => -f i) = -(sumInt n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => F i j))
    = sumInt n (fun j => sumInt m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    exact (sumInt_zero_all n).symm
  | succ m ih =>
    simp only [sumInt, ih, sumInt_add]

theorem sumInt_single_mv {n k : Nat} (hk : k < n) (f : Nat → Int)
    (h0 : ∀ i, i < n → i ≠ k → f i = 0) : sumInt n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumInt]
    by_cases hkn : k = n
    · subst hkn
      have hpre : sumInt k f = 0 := by
        rw [sumInt_congr (fun i hi => h0 i (by omega) (by omega)), sumInt_zero_all]
      rw [hpre, Int.zero_add]
    · have hfn : f n = 0 := h0 n (by omega) (by omega)
      rw [hfn, Int.add_zero]
      exact ih (by omega) (fun i hi hne => h0 i (by omega) hne)

theorem sumInt_extend_zero {m n : Nat} (hmn : m ≤ n) (f : Nat → Int)
    (h0 : ∀ i, m ≤ i → i < n → f i = 0) : sumInt m f = sumInt n f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ n ih =>
    by_cases hmn' : m = n + 1
    · subst hmn'; rfl
    · simp only [sumInt, h0 n (by omega) (by omega), Int.add_zero]
      exact ih (by omega) (fun i h1 h2 => h0 i h1 (by omega))

/-- Bijective reindexing of a finite sum `sumInt m f = sumInt n g`. -/
theorem ite_true_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
theorem ite_false_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp [h]

theorem sumInt_bij {m n : Nat} (f g : Nat → Int)
    (fwd : Nat → Nat) (bwd : Nat → Nat)
    (hfwd_lt : ∀ i, i < m → f i ≠ 0 → fwd i < n)
    (hbwd_lt : ∀ j, j < n → g j ≠ 0 → bwd j < m)
    (hleft : ∀ i, i < m → f i ≠ 0 → bwd (fwd i) = i)
    (hright : ∀ j, j < n → g j ≠ 0 → fwd (bwd j) = j)
    (hval : ∀ i, i < m → f i ≠ 0 → g (fwd i) = f i)
    (hval_bwd : ∀ j, j < n → g j ≠ 0 → f (bwd j) = g j) :
    sumInt m f = sumInt n g := by
  have hL : sumInt m f = sumInt m (fun i => sumInt n (fun j => if j = fwd i ∧ f i ≠ 0 then f i else 0)) := by
    apply sumInt_congr; intro i hi
    by_cases hfi : f i = 0
    · rw [hfi]
      symm
      rw [sumInt_congr (fun j _ => ite_false_eq (fun h => h.2 rfl)), sumInt_zero_all]
    · symm
      rw [sumInt_single_mv (hfwd_lt i hi hfi) _ (fun j _ hne => ite_false_eq (fun h => hne h.1))]
      exact ite_true_eq ⟨rfl, hfi⟩
  have hR : sumInt n g = sumInt n (fun j => sumInt m (fun i => if j = fwd i ∧ f i ≠ 0 then f i else 0)) := by
    apply sumInt_congr; intro j hj
    by_cases hgj : g j = 0
    · rw [hgj]
      symm
      have hall0 : ∀ i, i < m → (if j = fwd i ∧ f i ≠ 0 then f i else 0) = 0 := by
        intro i hi
        by_cases hc : j = fwd i ∧ f i ≠ 0
        · exfalso
          have := hval i hi hc.2
          rw [← hc.1, hgj] at this
          exact hc.2 this.symm
        · rw [ite_false_eq hc]
      rw [sumInt_congr hall0, sumInt_zero_all]
    · symm
      have hbi_lt := hbwd_lt j hj hgj
      have hfbi : f (bwd j) ≠ 0 := by rw [hval_bwd j hj hgj]; exact hgj
      rw [sumInt_single_mv hbi_lt]
      · rw [ite_true_eq ⟨(hright j hj hgj).symm, hfbi⟩, hval_bwd j hj hgj]
      · intro i hi hne
        by_cases hc : j = fwd i ∧ f i ≠ 0
        · exfalso
          have h1 : bwd j = bwd (fwd i) := congrArg bwd hc.1
          rw [hleft i hi hc.2] at h1
          exact hne h1.symm
        · rw [ite_false_eq hc]
  rw [hL, sumInt_swap, ← hR]

/-- Finitely supported multivariable integer polynomial `Z[X_2, X_3, X_5, ...]` via FTA monomials:
    coefficient at `m ≥ 1` represents the monomial `∏_{q prime} X_q^{v_q(m)}`. -/
structure MvPolyZ where
  coeff : Nat → Int
  zero_at_zero : coeff 0 = 0
  has_bound : ∃ B : Nat, ∀ m : Nat, B < m → coeff m = 0

theorem MvPolyZ.ext {f g : MvPolyZ} (h : ∀ m : Nat, f.coeff m = g.coeff m) : f = g := by
  cases f; cases g
  have hc : _ = _ := funext h
  subst hc; rfl

def mvZero : MvPolyZ where
  coeff := fun _ => 0
  zero_at_zero := rfl
  has_bound := ⟨0, fun _ _ => rfl⟩

def mvMonom (k : Nat) (c : Int) : MvPolyZ where
  coeff := fun m => if m = k ∧ k ≠ 0 then c else 0
  zero_at_zero := by
    have hnot : ¬ (0 = k ∧ k ≠ 0) := by omega
    exact ite_false_eq hnot
  has_bound := ⟨k, fun m hm => by
    have hnot : ¬ (m = k ∧ k ≠ 0) := by omega
    exact ite_false_eq hnot⟩

def mvOne : MvPolyZ := mvMonom 1 1

def mvAdd (f g : MvPolyZ) : MvPolyZ where
  coeff := fun m => f.coeff m + g.coeff m
  zero_at_zero := by rw [f.zero_at_zero, g.zero_at_zero]; rfl
  has_bound := by
    rcases f.has_bound with ⟨Bf, hBf⟩
    rcases g.has_bound with ⟨Bg, hBg⟩
    refine ⟨max Bf Bg, fun m hm => ?_⟩
    rw [hBf m (by omega), hBg m (by omega)]; rfl

def mvNeg (f : MvPolyZ) : MvPolyZ where
  coeff := fun m => -(f.coeff m)
  zero_at_zero := by rw [f.zero_at_zero]; rfl
  has_bound := by
    rcases f.has_bound with ⟨Bf, hBf⟩
    refine ⟨Bf, fun m hm => ?_⟩
    rw [hBf m hm]; rfl

/-- Dirichlet convolution coefficient function. -/
def mvMulCoeff (f g : Nat → Int) (n : Nat) : Int :=
  if n = 0 then 0
  else sumInt (n + 1) (fun d => if d > 0 ∧ n % d = 0 then f d * g (n / d) else 0)

def mvMul (f g : MvPolyZ) : MvPolyZ where
  coeff := mvMulCoeff f.coeff g.coeff
  zero_at_zero := rfl
  has_bound := by
    rcases f.has_bound with ⟨Bf, hBf⟩
    rcases g.has_bound with ⟨Bg, hBg⟩
    refine ⟨Bf * Bg, fun n hn => ?_⟩
    unfold mvMulCoeff
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hall0 : ∀ d, d < n + 1 → (if d > 0 ∧ n % d = 0 then f.coeff d * g.coeff (n / d) else 0) = 0 := by
        intro d _
        by_cases hc : d > 0 ∧ n % d = 0
        · rw [ite_true_eq hc]
          have hdm : d * (n / d) = n := by
            have := Nat.div_add_mod n d; rw [hc.2] at this; omega
          by_cases hd : Bf < d
          · rw [hBf d hd, Int.zero_mul]
          · have hq : Bg < n / d := by
              by_cases hqle : n / d ≤ Bg
              · exfalso
                have := Nat.mul_le_mul (show d ≤ Bf by omega) hqle
                omega
              · omega
            rw [hBg (n / d) hq, Int.mul_zero]
        · rw [ite_false_eq hc]
      rw [sumInt_congr hall0, sumInt_zero_all]

theorem mvAdd_assoc (a b c : MvPolyZ) : mvAdd (mvAdd a b) c = mvAdd a (mvAdd b c) :=
  MvPolyZ.ext fun _ => Int.add_assoc _ _ _

theorem mvAdd_comm (a b : MvPolyZ) : mvAdd a b = mvAdd b a :=
  MvPolyZ.ext fun _ => Int.add_comm _ _

theorem mvZero_add (a : MvPolyZ) : mvAdd mvZero a = a :=
  MvPolyZ.ext fun _ => Int.zero_add _

theorem mvAdd_left_neg (a : MvPolyZ) : mvAdd (mvNeg a) a = mvZero :=
  MvPolyZ.ext fun _ => Int.add_left_neg _

theorem mvMul_comm (a b : MvPolyZ) : mvMul a b = mvMul b a := by
  apply MvPolyZ.ext; intro n
  change mvMulCoeff a.coeff b.coeff n = mvMulCoeff b.coeff a.coeff n
  unfold mvMulCoeff
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte]
    have hdiv_inv : ∀ d, d > 0 → n % d = 0 → n / d > 0 ∧ n % (n / d) = 0 ∧ n / (n / d) = d ∧ n / d < n + 1 := by
      intro d hd hmod
      have hprod : d * (n / d) = n := by have := Nat.div_add_mod n d; rw [hmod] at this; omega
      have hq_pos : 0 < n / d := by
        by_cases h0 : n / d = 0
        · rw [h0, Nat.mul_zero] at hprod; omega
        · exact Nat.pos_of_ne_zero h0
      have hmod2 : n % (n / d) = 0 := by
        have h := Nat.mul_mod_left d (n / d)
        rwa [hprod] at h
      have hdiv2 : n / (n / d) = d := by
        have h := Nat.mul_div_left d hq_pos
        rwa [hprod] at h
      have hle : n / d ≤ n := Nat.div_le_self n d
      exact ⟨hq_pos, hmod2, hdiv2, by omega⟩
    apply sumInt_bij _ _ (fun d => n / d) (fun d => n / d)
    · intro d _ hne
      by_cases hc : d > 0 ∧ n % d = 0
      · exact (hdiv_inv d hc.1 hc.2).2.2.2
      · exfalso; exact hne (ite_false_eq hc)
    · intro d _ hne
      by_cases hc : d > 0 ∧ n % d = 0
      · exact (hdiv_inv d hc.1 hc.2).2.2.2
      · exfalso; exact hne (ite_false_eq hc)
    · intro d _ hne
      by_cases hc : d > 0 ∧ n % d = 0
      · exact (hdiv_inv d hc.1 hc.2).2.2.1
      · exfalso; exact hne (ite_false_eq hc)
    · intro d _ hne
      by_cases hc : d > 0 ∧ n % d = 0
      · exact (hdiv_inv d hc.1 hc.2).2.2.1
      · exfalso; exact hne (ite_false_eq hc)
    · intro d _ hne
      by_cases hc : d > 0 ∧ n % d = 0
      · have ⟨h1, h2, h3, _⟩ := hdiv_inv d hc.1 hc.2
        rw [ite_true_eq ⟨h1, h2⟩, ite_true_eq hc, h3]
        exact Int.mul_comm _ _
      · exfalso; exact hne (ite_false_eq hc)
    · intro d _ hne
      by_cases hc : d > 0 ∧ n % d = 0
      · have ⟨h1, h2, h3, _⟩ := hdiv_inv d hc.1 hc.2
        rw [ite_true_eq ⟨h1, h2⟩, ite_true_eq hc, h3]
        exact Int.mul_comm _ _
      · exfalso; exact hne (ite_false_eq hc)

theorem mvMul_assoc (f g h : MvPolyZ) : mvMul (mvMul f g) h = mvMul f (mvMul g h) := by
  apply MvPolyZ.ext; intro n
  change mvMulCoeff (mvMulCoeff f.coeff g.coeff) h.coeff n = mvMulCoeff f.coeff (mvMulCoeff g.coeff h.coeff) n
  unfold mvMulCoeff
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte]
    -- Expand LHS as a double sum over `(s, a)` and swap to `(a, s)`!
    have hL :
        sumInt (n + 1) (fun s => if s > 0 ∧ n % s = 0 then
          (if s = 0 then 0 else sumInt (s + 1) (fun a => if a > 0 ∧ s % a = 0 then f.coeff a * g.coeff (s / a) else 0)) * h.coeff (n / s) else 0)
        = sumInt (n + 1) (fun s => sumInt (n + 1) (fun a =>
            if s > 0 ∧ n % s = 0 ∧ a > 0 ∧ s % a = 0 then f.coeff a * g.coeff (s / a) * h.coeff (n / s) else 0)) := by
      apply sumInt_congr; intro s hs
      by_cases hcs : s > 0 ∧ n % s = 0
      · have hs_ne0 : s ≠ 0 := by omega
        simp only [hcs, hs_ne0, ↓reduceIte, true_and]
        rw [← sumInt_mul_right]
        rw [sumInt_extend_zero (n := n + 1) (by omega)]
        · apply sumInt_congr; intro a _
          by_cases hca : a > 0 ∧ s % a = 0 <;> simp [hca]
        · intro a ha1 _
          have hns : ¬ (s % a = 0) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp [hns]
      · simp only [hcs, ↓reduceIte]
        symm
        have hall0 : ∀ a, a < n + 1 → (if s > 0 ∧ n % s = 0 ∧ a > 0 ∧ s % a = 0 then f.coeff a * g.coeff (s / a) * h.coeff (n / s) else 0) = 0 := by
          intro a _
          have hnot : ¬ (s > 0 ∧ n % s = 0 ∧ a > 0 ∧ s % a = 0) := by
            intro h4; exact hcs ⟨h4.1, h4.2.1⟩
          simp [hnot]
        rw [sumInt_congr hall0, sumInt_zero_all]
    rw [hL, sumInt_swap]
    apply sumInt_congr; intro a ha
    by_cases hca : a > 0 ∧ n % a = 0
    · rw [ite_true_eq hca]
      have hna_pos : 0 < n / a := by
        have hdm := Nat.div_add_mod n a; rw [hca.2] at hdm
        by_cases h0 : n / a = 0
        · rw [h0, Nat.mul_zero] at hdm; omega
        · exact Nat.pos_of_ne_zero h0
      have hna_ne0 : n / a ≠ 0 := by omega
      simp only [hna_ne0, ↓reduceIte]
      rw [← sumInt_mul_left]
      -- Reindex `s` (with `s ∣ n` and `a ∣ s`) ↔ `b = s / a` (with `b ∣ (n / a)`)!
      have hprod_na : a * (n / a) = n := by have := Nat.div_add_mod n a; rw [hca.2] at this; omega
      apply sumInt_bij _ _ (fun s => s / a) (fun b => a * b)
      · intro s hs hne
        have h4 : s > 0 ∧ n % s = 0 ∧ a > 0 ∧ s % a = 0 := Classical.byContradiction fun hc => hne (ite_false_eq hc)
        have hle : s ≤ n := by omega
        have hdiv_le : s / a ≤ n / a := Nat.div_le_div_right hle
        omega
      · intro b hb hne
        have h2 : b > 0 ∧ (n / a) % b = 0 := Classical.byContradiction fun hc => hne (by rw [ite_false_eq hc, Int.mul_zero])
        have hle : a * b ≤ a * (n / a) := Nat.mul_le_mul_left a (by omega)
        rw [hprod_na] at hle; omega
      · intro s _ hne
        have h4 : s > 0 ∧ n % s = 0 ∧ a > 0 ∧ s % a = 0 := Classical.byContradiction fun hc => hne (ite_false_eq hc)
        have := Nat.div_add_mod s a; rw [h4.2.2.2] at this; omega
      · intro b _ _
        exact Nat.mul_div_right b hca.1
      · intro s _ hne
        have h4 : s > 0 ∧ n % s = 0 ∧ a > 0 ∧ s % a = 0 := Classical.byContradiction fun hc => hne (ite_false_eq hc)
        have hps : a * (s / a) = s := by have := Nat.div_add_mod s a; rw [h4.2.2.2] at this; omega
        have hq_pos : 0 < s / a := by
          by_cases h0 : s / a = 0
          · rw [h0, Nat.mul_zero] at hps; omega
          · exact Nat.pos_of_ne_zero h0
        have hmod_b : (n / a) % (s / a) = 0 := by
          rcases Nat.dvd_of_mod_eq_zero h4.2.1 with ⟨k, hk⟩
          have heq : a * (n / a) = a * ((s / a) * k) := by
            calc
              a * (n / a) = n := hprod_na
              _ = s * k := hk
              _ = (a * (s / a)) * k := by rw [hps]
              _ = a * ((s / a) * k) := Nat.mul_assoc _ _ _
          have hna_eq : n / a = (s / a) * k := Nat.eq_of_mul_eq_mul_left hca.1 heq
          rw [hna_eq, Nat.mul_mod_right]
        have hdiv_eq : (n / a) / (s / a) = n / s := by
          rw [Nat.div_div_eq_div_mul, hps]
        rw [ite_true_eq ⟨hq_pos, hmod_b⟩, ite_true_eq h4, hdiv_eq, Int.mul_assoc]
      · intro b _ hne
        have h2 : b > 0 ∧ (n / a) % b = 0 := Classical.byContradiction fun hc => hne (by rw [ite_false_eq hc, Int.mul_zero])
        have hab_pos : 0 < a * b := Nat.mul_pos hca.1 h2.1
        have hmod_n : n % (a * b) = 0 := by
          rcases Nat.dvd_of_mod_eq_zero h2.2 with ⟨k, hk⟩
          have hn_eq : n = (a * b) * k := by rw [← hprod_na, hk, Nat.mul_assoc]
          rw [hn_eq, Nat.mul_mod_right]
        have hmod_a : (a * b) % a = 0 := Nat.mul_mod_right a b
        have hdiv1 : (a * b) / a = b := Nat.mul_div_right b hca.1
        have hdiv2 : n / (a * b) = (n / a) / b := (Nat.div_div_eq_div_mul n a b).symm
        rw [ite_true_eq ⟨hab_pos, hmod_n, hca.1, hmod_a⟩, ite_true_eq h2, hdiv1, hdiv2, Int.mul_assoc]
    · rw [ite_false_eq hca]
      have hall0 : ∀ s, s < n + 1 → (if s > 0 ∧ n % s = 0 ∧ a > 0 ∧ s % a = 0 then f.coeff a * g.coeff (s / a) * h.coeff (n / s) else 0) = 0 := by
        intro s _
        have hnot : ¬ (s > 0 ∧ n % s = 0 ∧ a > 0 ∧ s % a = 0) := by
          intro h4
          have hdvd_n : a ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h4.2.2.2) (Nat.dvd_of_mod_eq_zero h4.2.1)
          exact hca ⟨h4.2.2.1, Nat.mod_eq_zero_of_dvd hdvd_n⟩
        exact ite_false_eq hnot
      rw [sumInt_congr hall0, sumInt_zero_all]

theorem mvZero_mul (c : MvPolyZ) : mvMul mvZero c = mvZero := by
  apply MvPolyZ.ext; intro n
  change mvMulCoeff mvZero.coeff c.coeff n = 0
  unfold mvMulCoeff
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte]
    have hz : ∀ d, d < n + 1 → (if d > 0 ∧ n % d = 0 then mvZero.coeff d * c.coeff (n / d) else 0) = 0 := by
      intro d _; by_cases hc : d > 0 ∧ n % d = 0
      · rw [ite_true_eq hc]; exact Int.zero_mul _
      · rw [ite_false_eq hc]
    rw [sumInt_congr hz, sumInt_zero_all]

theorem mvOne_mul (f : MvPolyZ) : mvMul mvOne f = f := by
  apply MvPolyZ.ext; intro n
  change mvMulCoeff mvOne.coeff f.coeff n = f.coeff n
  unfold mvMulCoeff mvOne mvMonom
  by_cases hn0 : n = 0
  · subst hn0; simp [f.zero_at_zero]
  · simp only [hn0, ↓reduceIte]
    rw [sumInt_single_mv (k := 1) (by omega)]
    · rw [ite_true_eq ⟨by omega, Nat.mod_one n⟩]; simp
    · intro d _ hne
      by_cases hc : d > 0 ∧ n % d = 0
      · rw [ite_true_eq hc, ite_false_eq (fun h => hne h.1), Int.zero_mul]
      · rw [ite_false_eq hc]

theorem mvMul_add (f g h : MvPolyZ) : mvMul f (mvAdd g h) = mvAdd (mvMul f g) (mvMul f h) := by
  apply MvPolyZ.ext; intro n
  change mvMulCoeff f.coeff (fun m => g.coeff m + h.coeff m) n
       = mvMulCoeff f.coeff g.coeff n + mvMulCoeff f.coeff h.coeff n
  unfold mvMulCoeff
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte]
    rw [← sumInt_add]
    apply sumInt_congr; intro d _
    by_cases hc : d > 0 ∧ n % d = 0
    · rw [ite_true_eq hc, ite_true_eq hc, ite_true_eq hc]; exact Int.mul_add _ _ _
    · rw [ite_false_eq hc, ite_false_eq hc, ite_false_eq hc]; rfl

theorem mvMul_monom {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (ca cb : Int) :
    mvMul (mvMonom a ca) (mvMonom b cb) = mvMonom (a * b) (ca * cb) := by
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  apply MvPolyZ.ext; intro n
  change mvMulCoeff (mvMonom a ca).coeff (mvMonom b cb).coeff n = (mvMonom (a * b) (ca * cb)).coeff n
  unfold mvMulCoeff mvMonom
  by_cases hn0 : n = 0
  · subst hn0; simp [hab.symm]
  · simp only [hn0, ↓reduceIte]
    by_cases hnab : n = a * b
    · subst hnab
      have ha_pos : 0 < a := by omega
      have ha_le : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
      rw [sumInt_single_mv (k := a) (by omega)]
      · rw [ite_true_eq ⟨ha_pos, Nat.mul_mod_right a b⟩, ite_true_eq ⟨rfl, ha⟩,
            Nat.mul_div_right b ha_pos, ite_true_eq ⟨rfl, hb⟩, ite_true_eq ⟨rfl, hab⟩]
      · intro d _ hne
        by_cases hc : d > 0 ∧ a * b % d = 0
        · rw [ite_true_eq hc, ite_false_eq (fun h => hne h.1), Int.zero_mul]
        · rw [ite_false_eq hc]
    · rw [ite_false_eq (fun h => hnab h.1)]
      have hall0 : ∀ d, d < n + 1 → (if d > 0 ∧ n % d = 0 then (if d = a ∧ a ≠ 0 then ca else 0) * (if n / d = b ∧ b ≠ 0 then cb else 0) else 0) = 0 := by
        intro d _
        by_cases hc : d > 0 ∧ n % d = 0
        · rw [ite_true_eq hc]
          by_cases hda : d = a
          · subst hda
            have hqb : n / d ≠ b := by
              intro hq
              have hdm := Nat.div_add_mod n d; rw [hc.2, hq] at hdm; omega
            rw [ite_true_eq ⟨rfl, ha⟩, ite_false_eq (fun h => hqb h.1), Int.mul_zero]
          · rw [ite_false_eq (fun h => hda h.1), Int.zero_mul]
        · rw [ite_false_eq hc]
      rw [sumInt_congr hall0, sumInt_zero_all]

theorem mv_pow_ne_zero {a n : Nat} (ha : a ≠ 0) : a ^ n ≠ 0 :=
  Nat.ne_of_gt (Nat.pow_pos (by omega))

theorem mvRpow_monom {a : Nat} (ha : a ≠ 0) (c : Int) :
    ∀ k : Nat, ringRpow mvOne mvMul (mvMonom a c) k = mvMonom (a ^ k) (c ^ k) := by
  intro k; induction k with
  | zero =>
    apply MvPolyZ.ext; intro m; simp [ringRpow, mvOne, mvMonom]
  | succ k ih =>
    change mvMul (ringRpow mvOne mvMul (mvMonom a c) k) (mvMonom a c) = _
    rw [ih, mvMul_monom (mv_pow_ne_zero ha) ha, Nat.pow_succ, Int.pow_succ]

theorem mv_nsmul_coeff (k : Nat) (f : MvPolyZ) (m : Nat) :
    (ringNsmul mvZero mvAdd k f).coeff m = (k : Int) * f.coeff m := by
  induction k with
  | zero => simp [ringNsmul, mvZero]
  | succ k ih =>
    change (ringNsmul mvZero mvAdd k f).coeff m + f.coeff m = ((k + 1 : Nat) : Int) * f.coeff m
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-! ### Part 3: Frobenius Lift `φ_p(X_q) = X_q^p` on `MvPolyZ` & `FrobLiftRing MvPolyZ p` -/

theorem nat_pow_strictMono {p a b : Nat} (hp : 1 ≤ p) (hab : a < b) : a ^ p < b ^ p := by
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => simpa using hab
    | succ k =>
      have h1 := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hle : a ^ (k + 1) * a ≤ b ^ (k + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt h1)
      have hpos : 0 < b ^ (k + 1) := Nat.pow_pos (by omega)
      have hlt : b ^ (k + 1) * a < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_left hab hpos
      exact Nat.lt_of_le_of_lt hle hlt

theorem nat_pow_injective {p a b : Nat} (hp : 1 ≤ p) (h : a ^ p = b ^ p) : a = b := by
  by_cases hlt : a < b
  · have := nat_pow_strictMono hp hlt; omega
  · by_cases hgt : b < a
    · have := nat_pow_strictMono hp hgt; omega
    · omega

/-- Constructive search for the unique `m ∈ [1, n]` with `m ^ p = n`. -/
def findPthRootFrom (p n k : Nat) : Nat → Option Nat
  | 0 => if k ^ p = n then some k else none
  | fuel + 1 => if k ^ p = n then some k else findPthRootFrom p n (k + 1) fuel

def findPthRoot (p n : Nat) : Option Nat :=
  if n = 0 then none else findPthRootFrom p n 1 n

theorem findPthRootFrom_some {p n k fuel m : Nat} (h : findPthRootFrom p n k fuel = some m) :
    k ≤ m ∧ m ^ p = n := by
  induction fuel generalizing k with
  | zero =>
    unfold findPthRootFrom at h
    split at h
    · rename_i heq; injection h with hm; subst hm; exact ⟨Nat.le_refl _, heq⟩
    · contradiction
  | succ fuel ih =>
    unfold findPthRootFrom at h
    split at h
    · rename_i heq; injection h with hm; subst hm; exact ⟨Nat.le_refl _, heq⟩
    · have ⟨hle, heq⟩ := ih h; exact ⟨by omega, heq⟩

theorem findPthRootFrom_exists {p n k fuel m : Nat} (hp : 1 ≤ p) (hkm : k ≤ m) (hmf : m ≤ k + fuel) (heq : m ^ p = n) :
    findPthRootFrom p n k fuel = some m := by
  induction fuel generalizing k with
  | zero =>
    have : k = m := by omega
    subst this; unfold findPthRootFrom; simp [heq]
  | succ fuel ih =>
    unfold findPthRootFrom
    by_cases hkm_eq : k = m
    · subst hkm_eq; simp [heq]
    · have hne : k ^ p ≠ n := by intro h; exact hkm_eq (nat_pow_injective hp (h.trans heq.symm))
      simp only [hne, ↓reduceIte]
      exact ih (by omega) (by omega)

theorem findPthRoot_some_iff {p n m : Nat} (hp : 1 ≤ p) :
    findPthRoot p n = some m ↔ 1 ≤ m ∧ m ^ p = n := by
  constructor
  · intro h
    unfold findPthRoot at h
    split at h
    · contradiction
    · exact findPthRootFrom_some h
  · rintro ⟨hm1, heq⟩
    have hn_ne0 : n ≠ 0 := by rw [← heq]; exact mv_pow_ne_zero (by omega)
    have hm_le_n : m ≤ n := by
      rw [← heq]
      obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      rw [hr, Nat.pow_succ]
      have := Nat.one_le_pow r m (by omega)
      have := Nat.mul_le_mul_right m this
      omega
    unfold findPthRoot
    simp only [hn_ne0, ↓reduceIte]
    exact findPthRootFrom_exists hp hm1 (by omega) heq

theorem findPthRoot_none_iff {p n : Nat} (hp : 1 ≤ p) :
    findPthRoot p n = none ↔ ∀ m : Nat, 1 ≤ m → m ^ p ≠ n := by
  constructor
  · intro h m hm heq
    have hs := (findPthRoot_some_iff hp).mpr ⟨hm, heq⟩
    rw [h] at hs; contradiction
  · intro h
    cases hr : findPthRoot p n with
    | none => rfl
    | some m =>
      have ⟨hm1, heq⟩ := (findPthRoot_some_iff hp).mp hr
      exact absurd heq (h m hm1)

/-- If `u^p ∣ m^p` with `p ≥ 1` and `m ≥ 1`, then `u ∣ m` (proved from FTA `padicVal`!). -/
theorem dvd_of_pow_dvd_pow {p u m : Nat} (hp : 1 ≤ p) (hu : 1 ≤ u) (hm : 1 ≤ m)
    (hdvd : u ^ p ∣ m ^ p) : u ∣ m := by
  apply dvd_of_prime_pow_dvd u hu m
  intro q hq
  -- Compare `v_q(u^p) = p * v_q(u)` and `v_q(m^p) = p * v_q(m)`!
  have hvp_pow : ∀ x k : Nat, 1 ≤ x → padicVal q (x ^ k) = k * padicVal q x := by
    intro x k hx
    induction k with
    | zero =>
      simp only [Nat.pow_zero, Nat.zero_mul]
      exact padicVal_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by omega) h; have := hq.1; omega)
    | succ k ih =>
      rw [Nat.pow_succ, padicVal_mul hq (Nat.pow_pos (by omega)) (by omega), ih, Nat.succ_mul]
  have hle_val : padicVal q (u ^ p) ≤ padicVal q (m ^ p) := by
    rcases hdvd with ⟨r, hr⟩
    have hr_pos : 0 < r := by
      by_cases hr0 : r = 0
      · rw [hr0, Nat.mul_zero] at hr; have := Nat.pow_pos (by omega : 0 < m) (n := p); omega
      · omega
    rw [hr, padicVal_mul hq (Nat.pow_pos (by omega)) hr_pos]; omega
  rw [hvp_pow u p hu, hvp_pow m p hm] at hle_val
  have hvu_le : padicVal q u ≤ padicVal q m := by
    by_cases hgt : padicVal q m < padicVal q u
    · exfalso
      have : p * (padicVal q m + 1) ≤ p * padicVal q u := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_succ] at this; omega
    · omega
  exact Nat.dvd_trans (Nat.pow_dvd_pow q hvu_le) (pow_padicVal_dvd q m (by omega))

/-- Frobenius lift `φ_p : MvPolyZ -> MvPolyZ` sending every variable `X_q ↦ X_q^p`. -/
def mvPhi (p : Nat) (hp : IsPrime p) (f : MvPolyZ) : MvPolyZ where
  coeff := fun n =>
    match findPthRoot p n with
    | some m => f.coeff m
    | none => 0
  zero_at_zero := by simp [findPthRoot]
  has_bound := by
    rcases f.has_bound with ⟨Bf, hBf⟩
    refine ⟨Bf ^ p, fun n hn => ?_⟩
    cases hr : findPthRoot p n with
    | none => rfl
    | some m =>
      have ⟨_, hmp⟩ := (findPthRoot_some_iff (by have := hp.1; omega)).mp hr
      have hm_gt : Bf < m := by
        by_cases hle : m ≤ Bf
        · exfalso
          have := Nat.pow_le_pow_left hle p
          omega
        · omega
      exact hBf m hm_gt

theorem mvPhi_zero {p : Nat} (hp : IsPrime p) : mvPhi p hp mvZero = mvZero := by
  apply MvPolyZ.ext; intro n; dsimp only [mvPhi, mvZero]; cases findPthRoot p n <;> rfl

theorem mvPhi_one {p : Nat} (hp : IsPrime p) : mvPhi p hp mvOne = mvOne := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  apply MvPolyZ.ext; intro n; dsimp only [mvPhi, mvOne, mvMonom]
  cases hr : findPthRoot p n with
  | none =>
    have hne : n ≠ 1 := by
      intro h1; subst h1
      have := (findPthRoot_none_iff hp1).mp hr 1 (by omega)
      simp at this
    simp [hne]
  | some m =>
    have ⟨hm1, hmp⟩ := (findPthRoot_some_iff hp1).mp hr
    by_cases hm : m = 1
    · subst hm; simp at hmp; subst hmp; simp
    · have hn : n ≠ 1 := by
        intro h1; subst h1
        have := nat_pow_injective hp1 (hmp.trans (Nat.one_pow p).symm)
        exact hm this
      simp [hm, hn]

theorem mvPhi_add {p : Nat} (hp : IsPrime p) (f g : MvPolyZ) :
    mvPhi p hp (mvAdd f g) = mvAdd (mvPhi p hp f) (mvPhi p hp g) := by
  apply MvPolyZ.ext; intro n; dsimp only [mvPhi, mvAdd]
  cases findPthRoot p n <;> simp

theorem mvPhi_neg {p : Nat} (hp : IsPrime p) (f : MvPolyZ) :
    mvPhi p hp (mvNeg f) = mvNeg (mvPhi p hp f) := by
  apply MvPolyZ.ext; intro n; dsimp only [mvPhi, mvNeg]
  cases findPthRoot p n <;> simp

theorem mvPhi_monom {p a : Nat} (hp : IsPrime p) (ha : a ≠ 0) (c : Int) :
    mvPhi p hp (mvMonom a c) = mvMonom (a ^ p) c := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hap : a ^ p ≠ 0 := mv_pow_ne_zero ha
  apply MvPolyZ.ext; intro n; dsimp only [mvPhi, mvMonom]
  cases hr : findPthRoot p n with
  | none =>
    have hne : n ≠ a ^ p := by
      intro heq; exact (findPthRoot_none_iff hp1).mp hr a (by omega) heq.symm
    simp [hne]
  | some m =>
    have ⟨_, hmp⟩ := (findPthRoot_some_iff hp1).mp hr
    by_cases hma : m = a
    · subst hma; subst hmp; simp [ha]
    · have hne : n ≠ a ^ p := by
        intro heq; exact hma (nat_pow_injective hp1 (hmp.trans heq))
      simp [hma, hne]

theorem mvPhi_mul {p : Nat} (hp : IsPrime p) (f g : MvPolyZ) :
    mvPhi p hp (mvMul f g) = mvMul (mvPhi p hp f) (mvPhi p hp g) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  apply MvPolyZ.ext; intro n
  change (match findPthRoot p n with | some m => mvMulCoeff f.coeff g.coeff m | none => 0)
       = mvMulCoeff (mvPhi p hp f).coeff (mvPhi p hp g).coeff n
  cases hr : findPthRoot p n with
  | none =>
    unfold mvMulCoeff
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      symm
      have hall0 : ∀ d, d < n + 1 → (if d > 0 ∧ n % d = 0 then (mvPhi p hp f).coeff d * (mvPhi p hp g).coeff (n / d) else 0) = 0 := by
        intro d _
        by_cases hc : d > 0 ∧ n % d = 0
        · rw [ite_true_eq hc]
          dsimp only [mvPhi]
          cases hrd : findPthRoot p d with
          | none => simp
          | some u =>
            cases hrq : findPthRoot p (n / d) with
            | none => simp
            | some v =>
              exfalso
              have ⟨hu1, hup⟩ := (findPthRoot_some_iff hp1).mp hrd
              have ⟨hv1, hvp⟩ := (findPthRoot_some_iff hp1).mp hrq
              have hprod : d * (n / d) = n := by have := Nat.div_add_mod n d; rw [hc.2] at this; omega
              have huv : (u * v) ^ p = n := by rw [Nat.mul_pow, hup, hvp, hprod]
              exact (findPthRoot_none_iff hp1).mp hr (u * v) (Nat.mul_pos hu1 hv1) huv
        · rw [ite_false_eq hc]
      rw [sumInt_congr hall0, sumInt_zero_all]
  | some m =>
    have ⟨hm1, hmp⟩ := (findPthRoot_some_iff hp1).mp hr
    have hm_ne0 : m ≠ 0 := by omega
    have hn_ne0 : n ≠ 0 := by rw [← hmp]; exact mv_pow_ne_zero hm_ne0
    unfold mvMulCoeff
    simp only [hm_ne0, hn_ne0, ↓reduceIte]
    -- Reindex `u ∣ m` ↔ `d = u^p ∣ m^p = n`!
    apply sumInt_bij _ _ (fun u => u ^ p) (fun d => match findPthRoot p d with | some u => u | none => 0)
    · intro u hu hne
      have hcu : u > 0 ∧ m % u = 0 := Classical.byContradiction fun hc => hne (ite_false_eq hc)
      have hle : u ^ p ≤ m ^ p := Nat.pow_le_pow_left (by omega) p
      omega
    · intro d _ hne
      have hcd : d > 0 ∧ n % d = 0 := Classical.byContradiction fun hc => hne (ite_false_eq hc)
      cases hrd : findPthRoot p d with
      | none =>
        exfalso; apply hne
        rw [ite_true_eq hcd]; dsimp only [mvPhi]; rw [hrd]; simp
      | some u =>
        have ⟨hu1, hup⟩ := (findPthRoot_some_iff hp1).mp hrd
        have hdvd_p : u ^ p ∣ m ^ p := by rw [hup, hmp]; exact Nat.dvd_of_mod_eq_zero hcd.2
        have hdvd_m : u ∣ m := dvd_of_pow_dvd_pow hp1 hu1 hm1 hdvd_p
        have hle : u ≤ m := Nat.le_of_dvd (by omega) hdvd_m
        dsimp only; omega
    · intro u _ hne
      have hcu : u > 0 ∧ m % u = 0 := Classical.byContradiction fun hc => hne (ite_false_eq hc)
      rw [(findPthRoot_some_iff hp1).mpr ⟨hcu.1, rfl⟩]
    · intro d _ hne
      have hcd : d > 0 ∧ n % d = 0 := Classical.byContradiction fun hc => hne (ite_false_eq hc)
      cases hrd : findPthRoot p d with
      | none =>
        exfalso; apply hne
        rw [ite_true_eq hcd]; dsimp only [mvPhi]; rw [hrd]; simp
      | some u => exact ((findPthRoot_some_iff hp1).mp hrd).2
    · intro u _ hne
      have hcu : u > 0 ∧ m % u = 0 := Classical.byContradiction fun hc => hne (ite_false_eq hc)
      have hup_pos : 0 < u ^ p := Nat.pow_pos hcu.1
      have hq_pos : 0 < m / u := by
        have hdm := Nat.div_add_mod m u; rw [hcu.2] at hdm
        by_cases h0 : m / u = 0
        · rw [h0, Nat.mul_zero] at hdm; omega
        · exact Nat.pos_of_ne_zero h0
      have hprod_m : u * (m / u) = m := by have := Nat.div_add_mod m u; rw [hcu.2] at this; omega
      have hprod_n : u ^ p * (m / u) ^ p = n := by rw [← Nat.mul_pow, hprod_m, hmp]
      have hmod_n : n % (u ^ p) = 0 := by rw [← hprod_n, Nat.mul_mod_right]
      have hdiv_n : n / (u ^ p) = (m / u) ^ p := by rw [← hprod_n, Nat.mul_div_right _ hup_pos]
      have hru : findPthRoot p (u ^ p) = some u := (findPthRoot_some_iff hp1).mpr ⟨hcu.1, rfl⟩
      have hrq : findPthRoot p ((m / u) ^ p) = some (m / u) := (findPthRoot_some_iff hp1).mpr ⟨hq_pos, rfl⟩
      rw [ite_true_eq ⟨hup_pos, hmod_n⟩, ite_true_eq hcu, hdiv_n]
      dsimp only [mvPhi]; rw [hru, hrq]
    · intro d _ hne
      have hcd : d > 0 ∧ n % d = 0 := Classical.byContradiction fun hc => hne (ite_false_eq hc)
      cases hrd : findPthRoot p d with
      | none =>
        exfalso; apply hne
        rw [ite_true_eq hcd]; dsimp only [mvPhi]; rw [hrd]; simp
      | some u =>
        have ⟨hu1, hup⟩ := (findPthRoot_some_iff hp1).mp hrd
        have hdvd_m : u ∣ m := dvd_of_pow_dvd_pow hp1 hu1 hm1 (by rw [hup, hmp]; exact Nat.dvd_of_mod_eq_zero hcd.2)
        have hmod_m : m % u = 0 := Nat.mod_eq_zero_of_dvd hdvd_m
        have hprod_m : u * (m / u) = m := by have := Nat.div_add_mod m u; rw [hmod_m] at this; omega
        have hq_pos : 0 < m / u := by
          by_cases h0 : m / u = 0
          · rw [h0, Nat.mul_zero] at hprod_m; omega
          · exact Nat.pos_of_ne_zero h0
        have hprod_n : d * (m / u) ^ p = n := by rw [← hup, ← Nat.mul_pow, hprod_m, hmp]
        have hdiv_n : n / d = (m / u) ^ p := by rw [← hprod_n, Nat.mul_div_right _ hcd.1]
        have hrq : findPthRoot p (n / d) = some (m / u) := by rw [hdiv_n]; exact (findPthRoot_some_iff hp1).mpr ⟨hq_pos, rfl⟩
        rw [ite_true_eq ⟨hu1, hmod_m⟩, ite_true_eq hcd]
        dsimp only [mvPhi]; rw [hrd, hrq]

/-- Truncation of `f : MvPolyZ` to monomials `m < B`. -/
def mvTrunc (B : Nat) (f : MvPolyZ) : MvPolyZ where
  coeff := fun m => if m < B then f.coeff m else 0
  zero_at_zero := by split; exact f.zero_at_zero; rfl
  has_bound := ⟨B, fun m hm => by
    have hnot : ¬ (m < B) := by omega
    simp [hnot]⟩

/-- Binomial theorem in `MvPolyZ` (needed to prove `φ_p(f) ≡ f^p (mod p)`!). -/
def mvSum : Nat → (Nat → MvPolyZ) → MvPolyZ
  | 0, _ => mvZero
  | n + 1, f => mvAdd (mvSum n f) (f n)

theorem mvSum_coeff (n : Nat) (F : Nat → MvPolyZ) (m : Nat) :
    (mvSum n F).coeff m = sumInt n (fun i => (F i).coeff m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (mvSum n F).coeff m + (F n).coeff m = _
    rw [ih]; rfl

theorem mv_freshman_dream {p : Nat} (hp : IsPrime p) (u v : MvPolyZ) :
    ∀ m : Nat, (p : Int) ∣ ((ringRpow mvOne mvMul (mvAdd u v) p).coeff m
                            - (mvAdd (ringRpow mvOne mvMul u p) (ringRpow mvOne mvMul v p)).coeff m) := by
  have hbinom : ∀ (a b : MvPolyZ) (n : Nat),
      ringRpow mvOne mvMul (mvAdd a b) n
      = mvSum (n + 1) (fun k => ringNsmul mvZero mvAdd (choose n k)
          (mvMul (ringRpow mvOne mvMul a k) (ringRpow mvOne mvMul b (n - k)))) := by
    intro a b n
    induction n with
    | zero =>
      apply MvPolyZ.ext; intro m
      rw [mvSum_coeff]; simp [ringRpow, choose, mvOne_mul, sumInt, mv_nsmul_coeff]
    | succ n ih =>
      have hmul_sum : ∀ (r : Nat) (F : Nat → MvPolyZ) (c : MvPolyZ),
          mvMul (mvSum r F) c = mvSum r (fun k => mvMul (F k) c) := by
        intro r F c; induction r with
        | zero => exact mvZero_mul c
        | succ r ihr =>
          change mvMul (mvAdd (mvSum r F) (F r)) c = mvAdd (mvSum r (fun k => mvMul (F k) c)) (mvMul (F r) c)
          rw [mvMul_comm, mvMul_add, mvMul_comm c, mvMul_comm c, ihr]
      have hmul_nsmul : ∀ (s : Nat) (x y : MvPolyZ),
          mvMul (ringNsmul mvZero mvAdd s x) y = ringNsmul mvZero mvAdd s (mvMul x y) := by
        intro s x y; induction s with
        | zero => exact mvZero_mul y
        | succ s ihs =>
          change mvMul (mvAdd (ringNsmul mvZero mvAdd s x) x) y = mvAdd (ringNsmul mvZero mvAdd s (mvMul x y)) (mvMul x y)
          rw [mvMul_comm, mvMul_add, mvMul_comm y, mvMul_comm y, ihs]
      have hmvSum_congr : ∀ {r : Nat} {F G : Nat → MvPolyZ}, (∀ k, k < r → F k = G k) → mvSum r F = mvSum r G := by
        intro r F G h; apply MvPolyZ.ext; intro m; rw [mvSum_coeff, mvSum_coeff]
        exact sumInt_congr fun k hk => congrArg (fun z => z.coeff m) (h k hk)
      have hmvSum_add : ∀ (r : Nat) (F G : Nat → MvPolyZ),
          mvAdd (mvSum r F) (mvSum r G) = mvSum r (fun k => mvAdd (F k) (G k)) := by
        intro r F G; apply MvPolyZ.ext; intro m
        change (mvSum r F).coeff m + (mvSum r G).coeff m = _
        rw [mvSum_coeff, mvSum_coeff, mvSum_coeff, ← sumInt_add]; rfl
      have hmvSum_shift : ∀ (r : Nat) (F : Nat → MvPolyZ),
          mvSum (r + 1) F = mvAdd (F 0) (mvSum r (fun k => F (k + 1))) := by
        intro r F; apply MvPolyZ.ext; intro m
        change (mvSum (r + 1) F).coeff m = (F 0).coeff m + (mvSum r (fun k => F (k + 1))).coeff m
        rw [mvSum_coeff, mvSum_coeff, sumInt_succ_shift]
      change mvMul (ringRpow mvOne mvMul (mvAdd a b) n) (mvAdd a b) = _
      rw [ih, mvMul_add, hmul_sum, hmul_sum]
      have hA :
          mvSum (n + 1) (fun k => mvMul (ringNsmul mvZero mvAdd (choose n k) (mvMul (ringRpow mvOne mvMul a k) (ringRpow mvOne mvMul b (n - k)))) a)
          = mvAdd (mvSum n (fun k => ringNsmul mvZero mvAdd (choose n k) (mvMul (ringRpow mvOne mvMul a (k + 1)) (ringRpow mvOne mvMul b (n - k)))))
                  (ringRpow mvOne mvMul a (n + 1)) := by
        change mvAdd (mvSum n _) _ = _
        congr 1
        · apply hmvSum_congr; intro k _
          rw [hmul_nsmul]; congr 1
          rw [mvMul_assoc, mvMul_comm (ringRpow mvOne mvMul b (n - k)) a, ← mvMul_assoc]; rfl
        · dsimp only
          rw [choose_self, Nat.sub_self, hmul_nsmul]
          change ringNsmul mvZero mvAdd 1 (mvMul (mvMul (ringRpow mvOne mvMul a n) mvOne) a) = _
          rw [mvMul_comm _ mvOne, mvOne_mul]
          change mvAdd mvZero (ringRpow mvOne mvMul a (n + 1)) = _
          exact mvZero_add _
      have hB :
          mvSum (n + 1) (fun k => mvMul (ringNsmul mvZero mvAdd (choose n k) (mvMul (ringRpow mvOne mvMul a k) (ringRpow mvOne mvMul b (n - k)))) b)
          = mvAdd (ringRpow mvOne mvMul b (n + 1))
                  (mvSum n (fun k => ringNsmul mvZero mvAdd (choose n (k + 1)) (mvMul (ringRpow mvOne mvMul a (k + 1)) (ringRpow mvOne mvMul b (n - k))))) := by
        rw [hmvSum_shift, choose_zero_right, Nat.sub_zero, hmul_nsmul]
        congr 1
        · change ringNsmul mvZero mvAdd 1 (mvMul (mvMul mvOne (ringRpow mvOne mvMul b n)) b) = _
          rw [mvOne_mul]
          change mvAdd mvZero (ringRpow mvOne mvMul b (n + 1)) = _
          exact mvZero_add _
        · apply hmvSum_congr; intro k hk
          rw [hmul_nsmul]; congr 1
          rw [mvMul_assoc]
          have hsub : (n - (k + 1)) + 1 = n - k := by omega
          have hbpow : mvMul (ringRpow mvOne mvMul b (n - (k + 1))) b = ringRpow mvOne mvMul b (n - k) := by
            rw [← hsub]; rfl
          rw [hbpow]
      have hR :
          mvSum (n + 2) (fun k => ringNsmul mvZero mvAdd (choose (n + 1) k) (mvMul (ringRpow mvOne mvMul a k) (ringRpow mvOne mvMul b (n + 1 - k))))
          = mvAdd (mvAdd (ringRpow mvOne mvMul b (n + 1))
                         (mvSum n (fun k => ringNsmul mvZero mvAdd (choose (n + 1) (k + 1)) (mvMul (ringRpow mvOne mvMul a (k + 1)) (ringRpow mvOne mvMul b (n - k))))))
                  (ringRpow mvOne mvMul a (n + 1)) := by
        change mvAdd (mvSum (n + 1) _) _ = _
        congr 1
        · rw [hmvSum_shift, choose_zero_right, Nat.sub_zero]
          congr 1
          · change mvAdd mvZero (mvMul mvOne (ringRpow mvOne mvMul b (n + 1))) = _
            rw [mvZero_add, mvOne_mul]
          · apply hmvSum_congr; intro k _; rw [Nat.succ_sub_succ_eq_sub]
        · dsimp only
          rw [choose_self, Nat.sub_self]
          change mvAdd mvZero (mvMul (ringRpow mvOne mvMul a (n + 1)) mvOne) = _
          rw [mvZero_add, mvMul_comm, mvOne_mul]
      rw [hA, hB, hR]
      apply MvPolyZ.ext; intro m
      change ((mvSum n _).coeff m + (ringRpow mvOne mvMul a (n + 1)).coeff m)
             + ((ringRpow mvOne mvMul b (n + 1)).coeff m + (mvSum n _).coeff m)
           = ((ringRpow mvOne mvMul b (n + 1)).coeff m + (mvSum n _).coeff m)
             + (ringRpow mvOne mvMul a (n + 1)).coeff m
      have hmid :
          (mvSum n (fun k => ringNsmul mvZero mvAdd (choose n k) (mvMul (ringRpow mvOne mvMul a (k + 1)) (ringRpow mvOne mvMul b (n - k))))).coeff m
          + (mvSum n (fun k => ringNsmul mvZero mvAdd (choose n (k + 1)) (mvMul (ringRpow mvOne mvMul a (k + 1)) (ringRpow mvOne mvMul b (n - k))))).coeff m
          = (mvSum n (fun k => ringNsmul mvZero mvAdd (choose (n + 1) (k + 1)) (mvMul (ringRpow mvOne mvMul a (k + 1)) (ringRpow mvOne mvMul b (n - k))))).coeff m := by
        rw [mvSum_coeff, mvSum_coeff, mvSum_coeff, ← sumInt_add]
        apply sumInt_congr; intro k _
        rw [mv_nsmul_coeff, mv_nsmul_coeff, mv_nsmul_coeff]
        change _ = (((choose n k + choose n (k + 1) : Nat) : Int)) * _
        rw [Int.natCast_add, Int.add_mul]
      omega
  intro m
  rw [hbinom u v p, mvSum_coeff]
  have hp2 := hp.1
  have hsplit :
      sumInt (p + 1) (fun k => (ringNsmul mvZero mvAdd (choose p k) (mvMul (ringRpow mvOne mvMul u k) (ringRpow mvOne mvMul v (p - k)))).coeff m)
      = (ringRpow mvOne mvMul v p).coeff m
        + sumInt (p - 1) (fun j => (choose p (j + 1) : Int) * (mvMul (ringRpow mvOne mvMul u (j + 1)) (ringRpow mvOne mvMul v (p - (j + 1)))).coeff m)
        + (ringRpow mvOne mvMul u p).coeff m := by
    have htop : sumInt (p + 1) (fun k => (ringNsmul mvZero mvAdd (choose p k) (mvMul (ringRpow mvOne mvMul u k) (ringRpow mvOne mvMul v (p - k)))).coeff m)
        = sumInt p (fun k => (ringNsmul mvZero mvAdd (choose p k) (mvMul (ringRpow mvOne mvMul u k) (ringRpow mvOne mvMul v (p - k)))).coeff m)
          + (ringNsmul mvZero mvAdd (choose p p) (mvMul (ringRpow mvOne mvMul u p) (ringRpow mvOne mvMul v (p - p)))).coeff m := rfl
    rw [htop, choose_self, Nat.sub_self, mv_nsmul_coeff]
    have htop_r : ((1 : Nat) : Int) * (mvMul (ringRpow mvOne mvMul u p) (ringRpow mvOne mvMul v 0)).coeff m
        = (ringRpow mvOne mvMul u p).coeff m := by
      change (1 : Int) * (mvMul (ringRpow mvOne mvMul u p) mvOne).coeff m = _
      rw [Int.one_mul, mvMul_comm _ mvOne, mvOne_mul]
    rw [htop_r]
    have hp_eq : p = (p - 1) + 1 := by omega
    have hs : sumInt p (fun k => (ringNsmul mvZero mvAdd (choose p k) (mvMul (ringRpow mvOne mvMul u k) (ringRpow mvOne mvMul v (p - k)))).coeff m)
        = sumInt ((p - 1) + 1) (fun k => (ringNsmul mvZero mvAdd (choose p k) (mvMul (ringRpow mvOne mvMul u k) (ringRpow mvOne mvMul v (p - k)))).coeff m) :=
      congrArg (fun r => sumInt r _) hp_eq
    rw [hs, sumInt_succ_shift, choose_zero_right, Nat.sub_zero, mv_nsmul_coeff]
    have hbot_r : ((1 : Nat) : Int) * (mvMul (ringRpow mvOne mvMul u 0) (ringRpow mvOne mvMul v p)).coeff m
        = (ringRpow mvOne mvMul v p).coeff m := by
      change (1 : Int) * (mvMul mvOne (ringRpow mvOne mvMul v p)).coeff m = _
      rw [Int.one_mul, mvOne_mul]
    rw [hbot_r]
    congr 1; congr 1
    apply sumInt_congr; intro j _; rw [mv_nsmul_coeff]
  rw [hsplit]
  have heq :
      ((ringRpow mvOne mvMul v p).coeff m
       + sumInt (p - 1) (fun j => (choose p (j + 1) : Int) * (mvMul (ringRpow mvOne mvMul u (j + 1)) (ringRpow mvOne mvMul v (p - (j + 1)))).coeff m)
       + (ringRpow mvOne mvMul u p).coeff m)
      - (mvAdd (ringRpow mvOne mvMul u p) (ringRpow mvOne mvMul v p)).coeff m
      = sumInt (p - 1) (fun j => (choose p (j + 1) : Int) * (mvMul (ringRpow mvOne mvMul u (j + 1)) (ringRpow mvOne mvMul v (p - (j + 1)))).coeff m) := by
    change _ - ((ringRpow mvOne mvMul u p).coeff m + (ringRpow mvOne mvMul v p).coeff m) = _; omega
  rw [heq]
  apply sumInt_dvd
  intro j hj
  have hdvd : (p : Int) ∣ (choose p (j + 1) : Int) :=
    Int.natCast_dvd_natCast.mpr (prime_dvd_choose hp (k := j + 1) (by omega) (by omega))
  exact Int.dvd_mul_of_dvd_left hdvd

/-- Theorem 12A.1 (`MvPolyZ` is a `p`-Torsion-Free `FrobLiftRing` for EVERY prime `p`):
    The countably-infinite-variable polynomial ring `Z[X_2, X_3, X_5, ...]` with Frobenius lift
    `φ_p(X_q) = X_q^p` satisfies all `FrobLiftRing` axioms, unlocking Theorem 6A! -/
def mvPolyZFrobLiftRing (p : Nat) (hp : IsPrime p) : FrobLiftRing MvPolyZ p where
  zero := mvZero
  one := mvOne
  add := mvAdd
  neg := mvNeg
  mul := mvMul
  add_assoc := mvAdd_assoc
  add_comm := mvAdd_comm
  zero_add := mvZero_add
  add_left_neg := mvAdd_left_neg
  mul_assoc := mvMul_assoc
  mul_comm := mvMul_comm
  one_mul := mvOne_mul
  mul_add := mvMul_add
  phi := mvPhi p hp
  phi_zero := mvPhi_zero hp
  phi_one := mvPhi_one hp
  phi_add := mvPhi_add hp
  phi_neg := mvPhi_neg hp
  phi_mul := mvPhi_mul hp
  p_torsion_free := by
    intro f g h
    apply MvPolyZ.ext; intro m
    have hm := congrArg (fun z => z.coeff m) h
    rw [mv_nsmul_coeff, mv_nsmul_coeff] at hm
    exact Int.eq_of_mul_eq_mul_left (by have := hp.1; omega) hm
  phi_lift := by
    intro f
    -- Prove `∀ B m, p ∣ (mvPhi p hp (mvTrunc B f) - (mvTrunc B f)^p).coeff m` by induction on `B`!
    have htrunc_dvd : ∀ (B m : Nat),
        (p : Int) ∣ ((mvPhi p hp (mvTrunc B f)).coeff m - (ringRpow mvOne mvMul (mvTrunc B f) p).coeff m) := by
      intro B
      induction B with
      | zero =>
        intro m
        have h0 : mvTrunc 0 f = mvZero := MvPolyZ.ext fun k => by unfold mvTrunc mvZero; simp
        rw [h0, mvPhi_zero]
        have hrp0 : ringRpow mvOne mvMul mvZero p = mvZero := by
          obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.1; omega⟩
          rw [hr]; change mvMul (ringRpow mvOne mvMul mvZero r) mvZero = mvZero
          rw [mvMul_comm]; exact mvZero_mul _
        rw [hrp0]; simp [mvZero]
      | succ B ih =>
        intro m
        have hsplit : mvTrunc (B + 1) f = mvAdd (mvTrunc B f) (mvMonom B (f.coeff B)) := by
          apply MvPolyZ.ext; intro k; unfold mvTrunc mvAdd mvMonom
          by_cases hlt : k < B
          · have hlt1 : k < B + 1 := by omega
            have hne : k ≠ B := by omega
            simp [hlt, hlt1, hne]
          · by_cases heq : k = B
            · subst heq
              by_cases hB0 : k = 0
              · subst hB0; simp [f.zero_at_zero]
              · simp [hB0]
            · have hge : ¬ (k < B + 1) := by omega
              simp [hlt, heq, hge]
        rw [hsplit, mvPhi_add]
        have hmonom_dvd : (p : Int) ∣ ((mvPhi p hp (mvMonom B (f.coeff B))).coeff m
                                       - (ringRpow mvOne mvMul (mvMonom B (f.coeff B)) p).coeff m) := by
          by_cases hB0 : B = 0
          · subst hB0
            have hz : mvMonom 0 (f.coeff 0) = mvZero := MvPolyZ.ext fun k => by unfold mvMonom mvZero; simp
            rw [hz, mvPhi_zero]
            have hrp0 : ringRpow mvOne mvMul mvZero p = mvZero := by
              obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.1; omega⟩
              rw [hr]; change mvMul (ringRpow mvOne mvMul mvZero r) mvZero = mvZero
              rw [mvMul_comm]; exact mvZero_mul _
            rw [hrp0]; simp [mvZero]
          · rw [mvPhi_monom hp hB0, mvRpow_monom hB0]
            dsimp only [mvMonom]
            by_cases hm : m = B ^ p ∧ B ^ p ≠ 0
            · rw [ite_true_eq hm, ite_true_eq hm]
              have hf := fermat_int hp (f.coeff B)
              have : f.coeff B - (f.coeff B) ^ p = -((f.coeff B) ^ p - f.coeff B) := by omega
              rw [this]; exact Int.dvd_neg.mpr hf
            · rw [ite_false_eq hm, ite_false_eq hm]; simp
        have hfr := mv_freshman_dream hp (mvTrunc B f) (mvMonom B (f.coeff B)) m
        have hcomb := Int.dvd_sub (Int.dvd_add (ih m) hmonom_dvd) hfr
        have heq :
            (((mvPhi p hp (mvTrunc B f)).coeff m - (ringRpow mvOne mvMul (mvTrunc B f) p).coeff m)
             + ((mvPhi p hp (mvMonom B (f.coeff B))).coeff m - (ringRpow mvOne mvMul (mvMonom B (f.coeff B)) p).coeff m))
            - ((ringRpow mvOne mvMul (mvAdd (mvTrunc B f) (mvMonom B (f.coeff B))) p).coeff m
               - (mvAdd (ringRpow mvOne mvMul (mvTrunc B f) p) (ringRpow mvOne mvMul (mvMonom B (f.coeff B)) p)).coeff m)
            = (mvAdd (mvPhi p hp (mvTrunc B f)) (mvPhi p hp (mvMonom B (f.coeff B)))).coeff m
              - (ringRpow mvOne mvMul (mvAdd (mvTrunc B f) (mvMonom B (f.coeff B))) p).coeff m := by
          change _ = ((mvPhi p hp (mvTrunc B f)).coeff m + (mvPhi p hp (mvMonom B (f.coeff B))).coeff m) - _
          change (((mvPhi p hp (mvTrunc B f)).coeff m - (ringRpow mvOne mvMul (mvTrunc B f) p).coeff m)
                  + ((mvPhi p hp (mvMonom B (f.coeff B))).coeff m - (ringRpow mvOne mvMul (mvMonom B (f.coeff B)) p).coeff m))
                 - ((ringRpow mvOne mvMul (mvAdd (mvTrunc B f) (mvMonom B (f.coeff B))) p).coeff m
                    - ((ringRpow mvOne mvMul (mvTrunc B f) p).coeff m + (ringRpow mvOne mvMul (mvMonom B (f.coeff B)) p).coeff m))
                 = _
          omega
        rw [heq] at hcomb; exact hcomb
    rcases f.has_bound with ⟨Bf, hBf⟩
    have hf_eq : mvTrunc (Bf + 1) f = f := by
      apply MvPolyZ.ext; intro m; unfold mvTrunc
      by_cases hm : m < Bf + 1
      · simp [hm]
      · simp [hm, hBf m (by omega)]
    have hcoeff_dvd : ∀ m : Nat, (p : Int) ∣ ((mvPhi p hp f).coeff m - (ringRpow mvOne mvMul f p).coeff m) := by
      intro m; rw [← hf_eq]; exact htrunc_dvd (Bf + 1) m
    have hq_bound : ∃ B : Nat, ∀ m : Nat, B < m →
        ((mvPhi p hp f).coeff m - (ringRpow mvOne mvMul f p).coeff m) / (p : Int) = 0 := by
      rcases (mvPhi p hp f).has_bound with ⟨B1, hB1⟩
      rcases (ringRpow mvOne mvMul f p).has_bound with ⟨B2, hB2⟩
      refine ⟨max B1 B2, fun m hm => ?_⟩
      rw [hB1 m (by omega), hB2 m (by omega)]; simp
    let qPoly : MvPolyZ :=
      { coeff := fun m => ((mvPhi p hp f).coeff m - (ringRpow mvOne mvMul f p).coeff m) / (p : Int)
        zero_at_zero := by rw [(mvPhi p hp f).zero_at_zero, (ringRpow mvOne mvMul f p).zero_at_zero]; simp
        has_bound := hq_bound }
    refine ⟨qPoly, ?_⟩
    apply MvPolyZ.ext; intro m
    change (mvPhi p hp f).coeff m = (ringRpow mvOne mvMul f p).coeff m + (ringNsmul mvZero mvAdd p qPoly).coeff m
    rw [mv_nsmul_coeff]
    change (mvPhi p hp f).coeff m = (ringRpow mvOne mvMul f p).coeff m
      + (p : Int) * (((mvPhi p hp f).coeff m - (ringRpow mvOne mvMul f p).coeff m) / (p : Int))
    rw [Int.mul_ediv_cancel' (hcoeff_dvd m)]
    omega

/-- Variable `X_q` for prime `q`. -/
def mvVar (q : Nat) : MvPolyZ := mvMonom q 1

theorem mvPolyZFrobLiftRing_phi_nontrivial (p : Nat) (hp : IsPrime p) :
    (mvPolyZFrobLiftRing p hp).phi (mvVar 2) ≠ mvVar 2 := by
  intro h
  have h2 := congrArg (fun z => z.coeff 2) h
  change (mvPhi p hp (mvMonom 2 1)).coeff 2 = (mvMonom 2 1).coeff 2 at h2
  rw [mvPhi_monom hp (by omega)] at h2
  have hp_ge2 := hp.1
  have hpow_gt2 : 2 < 2 ^ p := by
    obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
    rw [hr, Nat.pow_succ, Nat.pow_succ]
    have := Nat.one_le_pow r 2 (by omega)
    omega
  unfold mvMonom at h2
  have hne : (2 : Nat) ≠ 2 ^ p := by omega
  simp [hne] at h2

/-! ### Part 4: Universal Evaluation Ring Homomorphism `MvPolyZ.eval` into ANY Commutative Unital Ring -/

/-- Any commutative unital ring `(R, 0, 1, +, -, *)` (NO `p`-torsion-freeness required —
    includes `F_p`, `Z/p^nZ`, `F_p[t]`, `Z`, `MvPolyZ`, etc.!). -/
structure CommRingStruct (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRingStruct

variable {R : Type} (C : CommRingStruct R)

def nsmul (n : Nat) (x : R) : R := ringNsmul C.zero C.add n x
def rpow (x : R) (n : Nat) : R := ringRpow C.one C.mul x n

def zsmul (z : Int) (x : R) : R :=
  match z with
  | Int.ofNat n => C.nsmul n x
  | Int.negSucc n => C.neg (C.nsmul (n + 1) x)

def sumC (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => C.zero
  | n + 1 => C.add (sumC n f) (f n)

theorem add_zero (a : R) : C.add a C.zero = a := by rw [C.add_comm, C.zero_add]
theorem add_right_neg (a : R) : C.add a (C.neg a) = C.zero := by rw [C.add_comm, C.add_left_neg]
theorem mul_one (a : R) : C.mul a C.one = a := by rw [C.mul_comm, C.one_mul]
theorem add_mul (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.mul_add, C.mul_comm c a, C.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : C.add a b = C.add a c) : b = c := by
  have h1 := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

theorem neg_eq_of_add_eq_zero {a b : R} (h : C.add a b = C.zero) : C.neg a = b := by
  apply C.add_left_cancel (a := a)
  rw [C.add_right_neg, h]

theorem neg_zero : C.neg C.zero = C.zero :=
  C.neg_eq_of_add_eq_zero (C.zero_add C.zero)

theorem neg_neg (a : R) : C.neg (C.neg a) = a :=
  C.neg_eq_of_add_eq_zero (C.add_left_neg a)

theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  apply C.neg_eq_of_add_eq_zero
  calc
    C.add (C.add a b) (C.add (C.neg a) (C.neg b))
        = C.add a (C.add b (C.add (C.neg a) (C.neg b))) := C.add_assoc _ _ _
    _ = C.add a (C.add (C.neg a) (C.add b (C.neg b))) := by
          congr 1; rw [← C.add_assoc, C.add_comm b (C.neg a), C.add_assoc]
    _ = C.add (C.add a (C.neg a)) (C.add b (C.neg b)) := (C.add_assoc _ _ _).symm
    _ = C.zero := by rw [C.add_right_neg, C.add_right_neg, C.zero_add]

theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  apply C.add_left_cancel (a := C.mul a C.zero)
  rw [← C.mul_add, C.zero_add, C.add_zero]

theorem zero_mul (a : R) : C.mul C.zero a = C.zero := by rw [C.mul_comm, C.mul_zero]

theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  symm; apply C.neg_eq_of_add_eq_zero
  rw [← C.mul_add, C.add_right_neg, C.mul_zero]

theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, C.mul_neg, C.mul_comm]

theorem nsmul_zero (x : R) : C.nsmul 0 x = C.zero := rfl
theorem nsmul_succ (n : Nat) (x : R) : C.nsmul (n + 1) x = C.add (C.nsmul n x) x := rfl

theorem nsmul_add (m n : Nat) (x : R) : C.nsmul (m + n) x = C.add (C.nsmul m x) (C.nsmul n x) := by
  induction n with
  | zero => rw [Nat.add_zero, C.nsmul_zero, C.add_zero]
  | succ n ih => rw [Nat.add_succ, C.nsmul_succ, C.nsmul_succ, ih, C.add_assoc]

theorem nsmul_zero_right (n : Nat) : C.nsmul n C.zero = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [C.nsmul_succ, ih, C.zero_add]

theorem nsmul_mul_left (n : Nat) (x y : R) : C.mul (C.nsmul n x) y = C.nsmul n (C.mul x y) := by
  induction n with
  | zero => exact C.zero_mul y
  | succ n ih => rw [C.nsmul_succ, C.nsmul_succ, C.add_mul, ih]

theorem nsmul_mul_right (n : Nat) (x y : R) : C.mul x (C.nsmul n y) = C.nsmul n (C.mul x y) := by
  rw [C.mul_comm, C.nsmul_mul_left, C.mul_comm]

theorem nsmul_mul (m n : Nat) (x : R) : C.nsmul (m * n) x = C.nsmul m (C.nsmul n x) := by
  induction m with
  | zero => simp [nsmul_zero]
  | succ m ih => rw [Nat.succ_mul, C.nsmul_add, ih, C.nsmul_succ]

theorem zsmul_zero_left (x : R) : C.zsmul 0 x = C.zero := rfl
theorem zsmul_one_left (x : R) : C.zsmul 1 x = x := by
  change C.add C.zero x = x; exact C.zero_add x
theorem zsmul_zero_right (z : Int) : C.zsmul z C.zero = C.zero := by
  cases z with
  | ofNat n => exact C.nsmul_zero_right n
  | negSucc n => change C.neg (C.nsmul (n + 1) C.zero) = C.zero; rw [C.nsmul_zero_right, C.neg_zero]

theorem zsmul_neg_left (z : Int) (x : R) : C.zsmul (-z) x = C.neg (C.zsmul z x) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact C.neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    change C.nsmul (n + 1) x = C.neg (C.neg (C.nsmul (n + 1) x))
    exact (C.neg_neg _).symm

theorem zsmul_add_left (a b : Int) (x : R) : C.zsmul (a + b) x = C.add (C.zsmul a x) (C.zsmul b x) := by
  have hsub_nat : ∀ m n : Nat, C.zsmul ((m : Int) - (n : Int)) x = C.add (C.nsmul m x) (C.neg (C.nsmul n x)) := by
    intro m n
    by_cases hle : n ≤ m
    · obtain ⟨d, hd⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
      subst hd
      have heq : (((n + d : Nat) : Int) - (n : Int)) = (d : Int) := by omega
      rw [heq]
      change C.nsmul d x = C.add (C.nsmul (n + d) x) (C.neg (C.nsmul n x))
      rw [C.nsmul_add, C.add_comm (C.nsmul n x), C.add_assoc, C.add_right_neg, C.add_zero]
    · obtain ⟨d, hd⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
      subst hd
      have heq : ((m : Int) - ((m + (d + 1) : Nat) : Int)) = Int.negSucc d := by
        rw [Int.negSucc_eq]; omega
      rw [heq]
      change C.neg (C.nsmul (d + 1) x) = C.add (C.nsmul m x) (C.neg (C.nsmul (m + (d + 1)) x))
      rw [C.nsmul_add m (d + 1), C.neg_add, ← C.add_assoc, C.add_right_neg, C.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change C.nsmul (m + n) x = C.add (C.nsmul m x) (C.nsmul n x)
      exact C.nsmul_add m n x
    | negSucc n =>
      have heq : (Int.ofNat m + Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = _; rw [Int.negSucc_eq]; omega
      rw [heq]; exact hsub_nat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : (Int.negSucc m + Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = _; rw [Int.negSucc_eq]; omega
      rw [heq, hsub_nat n (m + 1), C.add_comm]; rfl
    | negSucc n =>
      have heq : (Int.negSucc m + Int.negSucc n) = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq]
      change C.neg (C.nsmul (m + n + 2) x) = C.add (C.neg (C.nsmul (m + 1) x)) (C.neg (C.nsmul (n + 1) x))
      have hmn : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hmn, C.nsmul_add, C.neg_add]

theorem zsmul_mul (a b : Int) (x y : R) :
    C.mul (C.zsmul a x) (C.zsmul b y) = C.zsmul (a * b) (C.mul x y) := by
  have hnat_mul : ∀ (m n : Nat), C.mul (C.nsmul m x) (C.nsmul n y) = C.nsmul (m * n) (C.mul x y) := by
    intro m n; rw [C.nsmul_mul_left, C.nsmul_mul_right, ← C.nsmul_mul]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat_mul m n
    | negSucc n =>
      change C.mul (C.nsmul m x) (C.neg (C.nsmul (n + 1) y)) = C.zsmul ((m : Int) * -((n + 1 : Nat) : Int)) (C.mul x y)
      rw [C.mul_neg, hnat_mul, Int.mul_neg, C.zsmul_neg_left]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      change C.mul (C.neg (C.nsmul (m + 1) x)) (C.nsmul n y) = C.zsmul (-((m + 1 : Nat) : Int) * (n : Int)) (C.mul x y)
      rw [C.neg_mul, hnat_mul, Int.neg_mul, C.zsmul_neg_left]; rfl
    | negSucc n =>
      change C.mul (C.neg (C.nsmul (m + 1) x)) (C.neg (C.nsmul (n + 1) y))
           = C.zsmul (-((m + 1 : Nat) : Int) * -((n + 1 : Nat) : Int)) (C.mul x y)
      rw [C.neg_mul, C.mul_neg, C.neg_neg, hnat_mul, Int.neg_mul_neg]; rfl

theorem rpow_zero (x : R) : C.rpow x 0 = C.one := rfl
theorem rpow_succ (x : R) (n : Nat) : C.rpow x (n + 1) = C.mul (C.rpow x n) x := rfl
theorem rpow_one (x : R) : C.rpow x 1 = x := by rw [C.rpow_succ, C.rpow_zero, C.one_mul]

theorem rpow_add (x : R) (m n : Nat) : C.rpow x (m + n) = C.mul (C.rpow x m) (C.rpow x n) := by
  induction n with
  | zero => rw [Nat.add_zero, C.rpow_zero, C.mul_one]
  | succ n ih => rw [Nat.add_succ, C.rpow_succ, C.rpow_succ, ih, C.mul_assoc]

theorem sumC_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    C.sumC n f = C.sumC n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumC]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumC_zero (n : Nat) : C.sumC n (fun _ => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumC, ih, C.zero_add]

theorem sumC_add (n : Nat) (f g : Nat → R) :
    C.sumC n (fun i => C.add (f i) (g i)) = C.add (C.sumC n f) (C.sumC n g) := by
  induction n with
  | zero => exact (C.zero_add C.zero).symm
  | succ n ih =>
    simp only [sumC, ih]
    calc
      C.add (C.add (C.sumC n f) (C.sumC n g)) (C.add (f n) (g n))
          = C.add (C.sumC n f) (C.add (C.sumC n g) (C.add (f n) (g n))) := C.add_assoc _ _ _
      _ = C.add (C.sumC n f) (C.add (f n) (C.add (C.sumC n g) (g n))) := by
            congr 1; rw [← C.add_assoc, C.add_comm (C.sumC n g) (f n), C.add_assoc]
      _ = _ := (C.add_assoc _ _ _).symm

theorem sumC_neg (n : Nat) (f : Nat → R) :
    C.sumC n (fun i => C.neg (f i)) = C.neg (C.sumC n f) := by
  induction n with
  | zero => exact C.neg_zero.symm
  | succ n ih => simp only [sumC, ih, C.neg_add]

theorem sumC_mul_left (n : Nat) (a : R) (f : Nat → R) :
    C.sumC n (fun i => C.mul a (f i)) = C.mul a (C.sumC n f) := by
  induction n with
  | zero => exact (C.mul_zero a).symm
  | succ n ih => simp only [sumC, ih, C.mul_add]

theorem sumC_mul_right (n : Nat) (f : Nat → R) (a : R) :
    C.sumC n (fun i => C.mul (f i) a) = C.mul (C.sumC n f) a := by
  induction n with
  | zero => exact (C.zero_mul a).symm
  | succ n ih => simp only [sumC, ih, C.add_mul]

theorem sumC_swap (m n : Nat) (F : Nat → Nat → R) :
    C.sumC m (fun i => C.sumC n (fun j => F i j))
    = C.sumC n (fun j => C.sumC m (fun i => F i j)) := by
  induction m with
  | zero => simp only [sumC]; exact (C.sumC_zero n).symm
  | succ m ih => simp only [sumC, ih, C.sumC_add]

theorem sumC_extend_zero {m n : Nat} (hmn : m ≤ n) (f : Nat → R)
    (h0 : ∀ i, m ≤ i → i < n → f i = C.zero) : C.sumC m f = C.sumC n f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ n ih =>
    by_cases hmn' : m = n + 1
    · subst hmn'; rfl
    · simp only [sumC, h0 n (by omega) (by omega), C.add_zero]
      exact ih (by omega) (fun i h1 h2 => h0 i h1 (by omega))

theorem sumC_single {n k : Nat} (hk : k < n) (f : Nat → R)
    (h0 : ∀ i, i < n → i ≠ k → f i = C.zero) : C.sumC n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumC]
    by_cases hkn : k = n
    · subst hkn
      have hpre : C.sumC k f = C.zero := by
        rw [C.sumC_congr (fun i hi => h0 i (by omega) (by omega)), C.sumC_zero]
      rw [hpre, C.zero_add]
    · rw [h0 n (by omega) (by omega), C.add_zero]
      exact ih (by omega) (fun i hi hne => h0 i (by omega) hne)

theorem sumC_zsmul_int (n : Nat) (F : Nat → Int) (x : R) :
    C.zsmul (sumInt n F) x = C.sumC n (fun i => C.zsmul (F i) x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, sumC, C.zsmul_add_left, ih]

end CommRingStruct

/-- Evaluate FTA monomial `m ≥ 1` (`∏_{q prime} X_q^{v_q(m)}`) in ANY commutative unital ring `R`. -/
def evalMonomUpTo {R : Type} (C : CommRingStruct R) (val : Nat → R) (m : Nat) : Nat → R
  | 0 => C.one
  | k + 1 =>
      if isPrimeBool (k + 1) then
        C.mul (evalMonomUpTo C val m k) (C.rpow (val (k + 1)) (padicVal (k + 1) m))
      else
        evalMonomUpTo C val m k

def evalMonom {R : Type} (C : CommRingStruct R) (val : Nat → R) (m : Nat) : R :=
  evalMonomUpTo C val m m

theorem evalMonomUpTo_eq_of_ge {R : Type} (C : CommRingStruct R) (val : Nat → R)
    {m k : Nat} (hm : 1 ≤ m) (hmk : m ≤ k) :
    evalMonomUpTo C val m k = evalMonom C val m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hmk' : m = k + 1
    · subst hmk'; rfl
    · unfold evalMonomUpTo
      by_cases hp : isPrimeBool (k + 1) = true
      · simp only [hp, ↓reduceIte]
        have hndvd : ¬ ((k + 1) ∣ m) := by
          intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        rw [padicVal_eq_zero_of_not_dvd hndvd, C.rpow_zero, C.mul_one]
        exact ih (by omega)
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega)

theorem evalMonomUpTo_mul {R : Type} (C : CommRingStruct R) (val : Nat → R)
    {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : Nat) :
    evalMonomUpTo C val (a * b) k = C.mul (evalMonomUpTo C val a k) (evalMonomUpTo C val b k) := by
  induction k with
  | zero => exact (C.one_mul C.one).symm
  | succ k ih =>
    unfold evalMonomUpTo
    by_cases hp : isPrimeBool (k + 1) = true
    · simp only [hp, ↓reduceIte]
      have hpr : IsPrime (k + 1) := (isPrimeBool_true_iff (k + 1)).mp hp
      rw [ih, padicVal_mul hpr (by omega) (by omega), C.rpow_add]
      calc
        C.mul (C.mul (evalMonomUpTo C val a k) (evalMonomUpTo C val b k))
              (C.mul (C.rpow (val (k + 1)) (padicVal (k + 1) a)) (C.rpow (val (k + 1)) (padicVal (k + 1) b)))
            = C.mul (evalMonomUpTo C val a k)
                    (C.mul (evalMonomUpTo C val b k)
                           (C.mul (C.rpow (val (k + 1)) (padicVal (k + 1) a)) (C.rpow (val (k + 1)) (padicVal (k + 1) b)))) := C.mul_assoc _ _ _
        _ = C.mul (evalMonomUpTo C val a k)
                  (C.mul (C.rpow (val (k + 1)) (padicVal (k + 1) a))
                         (C.mul (evalMonomUpTo C val b k) (C.rpow (val (k + 1)) (padicVal (k + 1) b)))) := by
              congr 1; rw [← C.mul_assoc, C.mul_comm (evalMonomUpTo C val b k), C.mul_assoc]
        _ = _ := (C.mul_assoc _ _ _).symm
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem evalMonom_one {R : Type} (C : CommRingStruct R) (val : Nat → R) :
    evalMonom C val 1 = C.one := by
  have h1 : isPrimeBool 1 = false := by decide
  change (if isPrimeBool 1 = true then C.mul C.one (C.rpow (val 1) (padicVal 1 1)) else C.one) = C.one
  simp [h1]

theorem evalMonom_mul {R : Type} (C : CommRingStruct R) (val : Nat → R)
    {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    evalMonom C val (a * b) = C.mul (evalMonom C val a) (evalMonom C val b) := by
  have ha_le : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
  have hb_le : b ≤ a * b := Nat.le_mul_of_pos_left b (by omega)
  change evalMonomUpTo C val (a * b) (a * b) = C.mul (evalMonom C val a) (evalMonom C val b)
  rw [evalMonomUpTo_mul C val ha hb (a * b),
      evalMonomUpTo_eq_of_ge C val ha ha_le,
      evalMonomUpTo_eq_of_ge C val hb hb_le]

theorem evalMonom_prime {R : Type} (C : CommRingStruct R) (val : Nat → R)
    {q : Nat} (hq : IsPrime q) : evalMonom C val q = val q := by
  have hpre : ∀ k : Nat, k < q → evalMonomUpTo C val q k = C.one := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      unfold evalMonomUpTo
      by_cases hp : isPrimeBool (k + 1) = true
      · simp only [hp, ↓reduceIte]
        have hpr : IsPrime (k + 1) := (isPrimeBool_true_iff (k + 1)).mp hp
        have hndvd : ¬ ((k + 1) ∣ q) := by
          intro hd
          rcases hq.2 (k + 1) hd with h1 | h2
          · have := hpr.1; omega
          · omega
        rw [ih (by omega), padicVal_eq_zero_of_not_dvd hndvd, C.rpow_zero, C.one_mul]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ih (by omega)
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.1; omega⟩
  unfold evalMonom
  conv => lhs; rw [hr]; unfold evalMonomUpTo
  rw [← hr]
  simp only [(isPrimeBool_true_iff q).mpr hq, ↓reduceIte]
  rw [hpre r (by omega), C.one_mul]
  have hv : padicVal q q = 1 := by
    have := padicVal_prime_pow (p := q) (k := 1) hq.1
    simpa using this
  rw [hv, C.rpow_one]

/-- Bounded evaluation `∑_{m=0}^{B} f.coeff m • evalMonom C val m`. -/
def evalUpTo {R : Type} (C : CommRingStruct R) (val : Nat → R) (B : Nat) (f : MvPolyZ) : R :=
  C.sumC (B + 1) (fun m => C.zsmul (f.coeff m) (evalMonom C val m))

theorem evalUpTo_eq_of_bound {R : Type} (C : CommRingStruct R) (val : Nat → R)
    (f : MvPolyZ) {B1 B2 : Nat}
    (h1 : ∀ m, B1 < m → f.coeff m = 0) (h2 : ∀ m, B2 < m → f.coeff m = 0) :
    evalUpTo C val B1 f = evalUpTo C val B2 f := by
  have hmax : ∀ B : Nat, B ≤ max B1 B2 → (∀ m, B < m → f.coeff m = 0) →
      evalUpTo C val B f = evalUpTo C val (max B1 B2) f := by
    intro B hBle hB
    unfold evalUpTo
    apply C.sumC_extend_zero (by omega)
    intro m hm1 _
    rw [hB m (by omega), C.zsmul_zero_left]
  rw [hmax B1 (by omega) h1, ← hmax B2 (by omega) h2]

/-- Universal evaluation `MvPolyZ.eval C val : MvPolyZ -> R` into ANY commutative unital ring `R`. -/
noncomputable def MvPolyZ.eval {R : Type} (C : CommRingStruct R) (val : Nat → R) (f : MvPolyZ) : R :=
  evalUpTo C val (Classical.choose f.has_bound) f

theorem MvPolyZ.eval_eq_evalUpTo {R : Type} (C : CommRingStruct R) (val : Nat → R)
    (f : MvPolyZ) {B : Nat} (hB : ∀ m, B < m → f.coeff m = 0) :
    MvPolyZ.eval C val f = evalUpTo C val B f :=
  evalUpTo_eq_of_bound C val f (Classical.choose_spec f.has_bound) hB

/-- Theorem 12A.2 (Universal Evaluation Ring Homomorphism into ANY Commutative Unital Ring `R`):
    For ANY commutative unital ring `(R, C)` (including arbitrary torsion rings like `F_p`, `Z/p^nZ`)
    and ANY variable assignment `val : Nat -> R`, `MvPolyZ.eval C val : MvPolyZ -> R` is a full
    unital ring homomorphism (`0, 1, +, -, *`, `nsmul`, `rpow`, and `X_q ↦ val q`)! -/
theorem mvPolyZ_eval_is_ring_hom {R : Type} (C : CommRingStruct R) (val : Nat → R) :
    (MvPolyZ.eval C val mvZero = C.zero) ∧
    (MvPolyZ.eval C val mvOne = C.one) ∧
    (∀ f g, MvPolyZ.eval C val (mvAdd f g) = C.add (MvPolyZ.eval C val f) (MvPolyZ.eval C val g)) ∧
    (∀ f, MvPolyZ.eval C val (mvNeg f) = C.neg (MvPolyZ.eval C val f)) ∧
    (∀ f g, MvPolyZ.eval C val (mvMul f g) = C.mul (MvPolyZ.eval C val f) (MvPolyZ.eval C val g)) ∧
    (∀ q, IsPrime q → MvPolyZ.eval C val (mvVar q) = val q) := by
  have h0 : MvPolyZ.eval C val mvZero = C.zero := by
    rw [MvPolyZ.eval_eq_evalUpTo C val mvZero (B := 0) (fun _ _ => rfl)]
    unfold evalUpTo; simp [CommRingStruct.sumC, mvZero, C.zsmul_zero_left, C.zero_add]
  have h1 : MvPolyZ.eval C val mvOne = C.one := by
    have hB1 : ∀ m, 1 < m → mvOne.coeff m = 0 := fun m hm => by
      dsimp only [mvOne, mvMonom]
      exact ite_false_eq (by omega)
    rw [MvPolyZ.eval_eq_evalUpTo C val mvOne hB1]
    unfold evalUpTo; simp only [CommRingStruct.sumC]
    have hc0 : mvOne.coeff 0 = 0 := rfl
    have hc1 : mvOne.coeff 1 = 1 := rfl
    rw [hc0, hc1, C.zsmul_zero_left, C.zero_add, C.zero_add, C.zsmul_one_left, evalMonom_one]
  have hadd : ∀ f g, MvPolyZ.eval C val (mvAdd f g) = C.add (MvPolyZ.eval C val f) (MvPolyZ.eval C val g) := by
    intro f g
    rcases f.has_bound with ⟨Bf, hBf⟩
    rcases g.has_bound with ⟨Bg, hBg⟩
    let B := max Bf Bg
    have hBf' : ∀ m, B < m → f.coeff m = 0 := fun m hm => hBf m (by omega)
    have hBg' : ∀ m, B < m → g.coeff m = 0 := fun m hm => hBg m (by omega)
    have hBfg : ∀ m, B < m → (mvAdd f g).coeff m = 0 := fun m hm => by
      change f.coeff m + g.coeff m = 0; rw [hBf' m hm, hBg' m hm]; rfl
    rw [MvPolyZ.eval_eq_evalUpTo C val (mvAdd f g) hBfg,
        MvPolyZ.eval_eq_evalUpTo C val f hBf',
        MvPolyZ.eval_eq_evalUpTo C val g hBg']
    unfold evalUpTo
    rw [← C.sumC_add]
    apply C.sumC_congr; intro m _
    exact C.zsmul_add_left (f.coeff m) (g.coeff m) (evalMonom C val m)
  have hneg : ∀ f, MvPolyZ.eval C val (mvNeg f) = C.neg (MvPolyZ.eval C val f) := by
    intro f
    rcases f.has_bound with ⟨Bf, hBf⟩
    have hBn : ∀ m, Bf < m → (mvNeg f).coeff m = 0 := fun m hm => by
      change -(f.coeff m) = 0; rw [hBf m hm]; rfl
    rw [MvPolyZ.eval_eq_evalUpTo C val (mvNeg f) hBn, MvPolyZ.eval_eq_evalUpTo C val f hBf]
    unfold evalUpTo
    rw [← C.sumC_neg]
    apply C.sumC_congr; intro m _
    exact C.zsmul_neg_left (f.coeff m) (evalMonom C val m)
  have hmul : ∀ f g, MvPolyZ.eval C val (mvMul f g) = C.mul (MvPolyZ.eval C val f) (MvPolyZ.eval C val g) := by
    intro f g
    rcases f.has_bound with ⟨Bf, hBf⟩
    rcases g.has_bound with ⟨Bg, hBg⟩
    have hBfg : ∀ m, Bf * Bg < m → (mvMul f g).coeff m = 0 := by
      intro n hn; change mvMulCoeff f.coeff g.coeff n = 0; unfold mvMulCoeff
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hall0 : ∀ d, d < n + 1 → (if d > 0 ∧ n % d = 0 then f.coeff d * g.coeff (n / d) else 0) = 0 := by
          intro d _
          by_cases hc : d > 0 ∧ n % d = 0
          · rw [ite_true_eq hc]
            have hdm : d * (n / d) = n := by have := Nat.div_add_mod n d; rw [hc.2] at this; omega
            by_cases hd : Bf < d
            · rw [hBf d hd, Int.zero_mul]
            · have hq : Bg < n / d := by
                by_cases hqle : n / d ≤ Bg
                · exfalso; have := Nat.mul_le_mul (show d ≤ Bf by omega) hqle; omega
                · omega
              rw [hBg (n / d) hq, Int.mul_zero]
          · rw [ite_false_eq hc]
        rw [sumInt_congr hall0, sumInt_zero_all]
    rw [MvPolyZ.eval_eq_evalUpTo C val (mvMul f g) hBfg,
        MvPolyZ.eval_eq_evalUpTo C val f hBf,
        MvPolyZ.eval_eq_evalUpTo C val g hBg]
    unfold evalUpTo
    -- Expand RHS `C.mul (sumC (Bf+1) ...) (sumC (Bg+1) ...)` as a double sum over `(a, b)`!
    rw [← C.sumC_mul_right]
    have hR :
        C.sumC (Bf + 1) (fun a => C.mul (C.zsmul (f.coeff a) (evalMonom C val a))
                                         (C.sumC (Bg + 1) (fun b => C.zsmul (g.coeff b) (evalMonom C val b))))
        = C.sumC (Bf + 1) (fun a => C.sumC (Bg + 1) (fun b =>
            if a > 0 ∧ b > 0 then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val (a * b)) else C.zero)) := by
      apply C.sumC_congr; intro a _
      rw [← C.sumC_mul_left]
      apply C.sumC_congr; intro b _
      rw [C.zsmul_mul]
      by_cases hab : a > 0 ∧ b > 0
      · rw [ite_true_eq hab, evalMonom_mul C val hab.1 hab.2]
      · rw [ite_false_eq hab]
        have hzero : f.coeff a * g.coeff b = 0 := by
          by_cases ha0 : a = 0
          · subst ha0; rw [f.zero_at_zero, Int.zero_mul]
          · have hb0 : b = 0 := by omega
            subst hb0; rw [g.zero_at_zero, Int.mul_zero]
        rw [hzero, C.zsmul_zero_left]
    rw [hR]
    -- Expand LHS `sumC (Bf*Bg+1) (fun n => zsmul (mvMulCoeff f g n) (evalMonom n))` as a triple sum grouped by `(a, b)`!
    have hL :
        C.sumC (Bf * Bg + 1) (fun n => C.zsmul ((mvMul f g).coeff n) (evalMonom C val n))
        = C.sumC (Bf * Bg + 1) (fun n => C.sumC (Bf + 1) (fun a => C.sumC (Bg + 1) (fun b =>
            if a > 0 ∧ b > 0 ∧ a * b = n then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val n) else C.zero))) := by
      apply C.sumC_congr; intro n hn
      change C.zsmul (mvMulCoeff f.coeff g.coeff n) (evalMonom C val n) = _
      unfold mvMulCoeff
      by_cases hn0 : n = 0
      · subst hn0; simp only [↓reduceIte, C.zsmul_zero_left]
        symm
        have hinner0 : ∀ a, a < Bf + 1 →
            C.sumC (Bg + 1) (fun b => if a > 0 ∧ b > 0 ∧ a * b = 0 then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val 0) else C.zero) = C.zero := by
          intro a _
          have hb0 : ∀ b, b < Bg + 1 → (if a > 0 ∧ b > 0 ∧ a * b = 0 then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val 0) else C.zero) = C.zero := by
            intro b _
            have hnot : ¬ (a > 0 ∧ b > 0 ∧ a * b = 0) := by intro h3; have := Nat.mul_pos h3.1 h3.2.1; omega
            exact ite_false_eq hnot
          rw [C.sumC_congr hb0, C.sumC_zero]
        rw [C.sumC_congr hinner0, C.sumC_zero]
      · simp only [hn0, ↓reduceIte]
        rw [C.sumC_zsmul_int]
        -- Pad inner sum over `a` from `n + 1` vs `Bf + 1` cleanly via `max n Bf + 1`!
        let M := max n Bf
        have hpad1 :
            C.sumC (n + 1) (fun a => C.zsmul (if a > 0 ∧ n % a = 0 then f.coeff a * g.coeff (n / a) else 0) (evalMonom C val n))
            = C.sumC (M + 1) (fun a => C.zsmul (if a > 0 ∧ n % a = 0 then f.coeff a * g.coeff (n / a) else 0) (evalMonom C val n)) := by
          apply C.sumC_extend_zero (by omega)
          intro a ha1 _
          have hnot : ¬ (a > 0 ∧ n % a = 0) := by
            intro h2; have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2.2); omega
          rw [ite_false_eq hnot, C.zsmul_zero_left]
        have hpad2 :
            C.sumC (Bf + 1) (fun a => C.sumC (Bg + 1) (fun b =>
              if a > 0 ∧ b > 0 ∧ a * b = n then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val n) else C.zero))
            = C.sumC (M + 1) (fun a => C.sumC (Bg + 1) (fun b =>
              if a > 0 ∧ b > 0 ∧ a * b = n then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val n) else C.zero)) := by
          apply C.sumC_extend_zero (by omega)
          intro a ha1 _
          have hb0 : ∀ b, b < Bg + 1 → (if a > 0 ∧ b > 0 ∧ a * b = n then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val n) else C.zero) = C.zero := by
            intro b _; split
            · rw [hBf a (by omega), Int.zero_mul, C.zsmul_zero_left]
            · rfl
          rw [C.sumC_congr hb0, C.sumC_zero]
        rw [hpad1, hpad2]
        apply C.sumC_congr; intro a _
        by_cases hca : a > 0 ∧ n % a = 0
        · rw [ite_true_eq hca]
          have hprod : a * (n / a) = n := by have := Nat.div_add_mod n a; rw [hca.2] at this; omega
          have hq_pos : 0 < n / a := by
            by_cases h0 : n / a = 0
            · rw [h0, Nat.mul_zero] at hprod; omega
            · exact Nat.pos_of_ne_zero h0
          by_cases hq_le : n / a ≤ Bg
          · symm
            rw [C.sumC_single (k := n / a) (by omega)]
            · rw [ite_true_eq ⟨hca.1, hq_pos, hprod⟩]
            · intro b _ hne
              have hnot : ¬ (a > 0 ∧ b > 0 ∧ a * b = n) := by
                intro h3; exact hne (Nat.eq_of_mul_eq_mul_left hca.1 (h3.2.2.trans hprod.symm))
              exact ite_false_eq hnot
          · rw [hBg (n / a) (by omega), Int.mul_zero, C.zsmul_zero_left]
            symm
            have hb0 : ∀ b, b < Bg + 1 → (if a > 0 ∧ b > 0 ∧ a * b = n then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val n) else C.zero) = C.zero := by
              intro b hb
              have hnot : ¬ (a > 0 ∧ b > 0 ∧ a * b = n) := by
                intro h3
                have heq : b = n / a := Nat.eq_of_mul_eq_mul_left hca.1 (h3.2.2.trans hprod.symm)
                omega
              exact ite_false_eq hnot
            rw [C.sumC_congr hb0, C.sumC_zero]
        · rw [ite_false_eq hca, C.zsmul_zero_left]
          symm
          have hb0 : ∀ b, b < Bg + 1 → (if a > 0 ∧ b > 0 ∧ a * b = n then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val n) else C.zero) = C.zero := by
            intro b _
            have hnot : ¬ (a > 0 ∧ b > 0 ∧ a * b = n) := by
              intro h3
              have hmod : n % a = 0 := by rw [← h3.2.2, Nat.mul_mod_right]
              exact hca ⟨h3.1, hmod⟩
            exact ite_false_eq hnot
          rw [C.sumC_congr hb0, C.sumC_zero]
    rw [hL, C.sumC_swap]
    apply C.sumC_congr; intro a ha
    rw [C.sumC_swap]
    apply C.sumC_congr; intro b hb
    by_cases hab : a > 0 ∧ b > 0
    · rw [ite_true_eq hab]
      have hle : a * b ≤ Bf * Bg := Nat.mul_le_mul (by omega) (by omega)
      rw [C.sumC_single (k := a * b) (by omega)]
      · rw [ite_true_eq ⟨hab.1, hab.2, rfl⟩]
      · intro n _ hne; exact ite_false_eq (fun h3 => hne h3.2.2.symm)
    · rw [ite_false_eq hab]
      have hn0_all : ∀ n, n < Bf * Bg + 1 → (if a > 0 ∧ b > 0 ∧ a * b = n then C.zsmul (f.coeff a * g.coeff b) (evalMonom C val n) else C.zero) = C.zero := by
        intro n _
        exact ite_false_eq (fun h3 => hab ⟨h3.1, h3.2.1⟩)
      rw [C.sumC_congr hn0_all, C.sumC_zero]
  have hvar : ∀ q, IsPrime q → MvPolyZ.eval C val (mvVar q) = val q := by
    intro q hq
    have hq_ne0 : q ≠ 0 := by have := hq.1; omega
    have hBq : ∀ m, q < m → (mvVar q).coeff m = 0 := fun m hm => by
      dsimp only [mvVar, mvMonom]; exact ite_false_eq (by omega)
    rw [MvPolyZ.eval_eq_evalUpTo C val (mvVar q) hBq]
    unfold evalUpTo
    rw [C.sumC_single (k := q) (by omega)]
    · dsimp only [mvVar, mvMonom]; rw [ite_true_eq ⟨rfl, hq_ne0⟩, C.zsmul_one_left, evalMonom_prime C val hq]
    · intro m _ hne; dsimp only [mvVar, mvMonom]; rw [ite_false_eq (fun h => hne h.1), C.zsmul_zero_left]
  exact ⟨h0, h1, hadd, hneg, hmul, hvar⟩

theorem MvPolyZ.eval_nsmul {R : Type} (C : CommRingStruct R) (val : Nat → R) (n : Nat) (f : MvPolyZ) :
    MvPolyZ.eval C val (ringNsmul mvZero mvAdd n f) = C.nsmul n (MvPolyZ.eval C val f) := by
  have ⟨h0, _, hadd, _, _, _⟩ := mvPolyZ_eval_is_ring_hom C val
  induction n with
  | zero => exact h0
  | succ n ih =>
    change MvPolyZ.eval C val (mvAdd (ringNsmul mvZero mvAdd n f) f) = C.add (C.nsmul n _) _
    rw [hadd, ih]

theorem MvPolyZ.eval_rpow {R : Type} (C : CommRingStruct R) (val : Nat → R) (f : MvPolyZ) (n : Nat) :
    MvPolyZ.eval C val (ringRpow mvOne mvMul f n) = C.rpow (MvPolyZ.eval C val f) n := by
  have ⟨_, h1, _, _, hmul, _⟩ := mvPolyZ_eval_is_ring_hom C val
  induction n with
  | zero => exact h1
  | succ n ih =>
    change MvPolyZ.eval C val (mvMul (ringRpow mvOne mvMul f n) f) = C.mul (C.rpow _ n) _
    rw [hmul, ih]

theorem MvPolyZ.eval_sumR {R : Type} (C : CommRingStruct R) (val : Nat → R)
    {p : Nat} (hp : IsPrime p) (n : Nat) (F : Nat → MvPolyZ) :
    MvPolyZ.eval C val ((mvPolyZFrobLiftRing p hp).sumR n F)
    = C.sumC n (fun i => MvPolyZ.eval C val (F i)) := by
  have ⟨h0, _, hadd, _, _, _⟩ := mvPolyZ_eval_is_ring_hom C val
  induction n with
  | zero => exact h0
  | succ n ih =>
    change MvPolyZ.eval C val (mvAdd ((mvPolyZFrobLiftRing p hp).sumR n F) (F n)) = _
    rw [hadd, ih]; rfl

theorem MvPolyZ.eval_zsmul {R : Type} (C : CommRingStruct R) (val : Nat → R) (z : Int) (f : MvPolyZ) :
    MvPolyZ.eval C val (CommRingStruct.zsmul
      { zero := mvZero, one := mvOne, add := mvAdd, neg := mvNeg, mul := mvMul,
        add_assoc := mvAdd_assoc, add_comm := mvAdd_comm, zero_add := mvZero_add,
        add_left_neg := mvAdd_left_neg, mul_assoc := mvMul_assoc, mul_comm := mvMul_comm,
        one_mul := mvOne_mul, mul_add := mvMul_add } z f)
    = C.zsmul z (MvPolyZ.eval C val f) := by
  have ⟨_, _, _, hneg, _, _⟩ := mvPolyZ_eval_is_ring_hom C val
  cases z with
  | ofNat n => exact MvPolyZ.eval_nsmul C val n f
  | negSucc n =>
    change MvPolyZ.eval C val (mvNeg (ringNsmul mvZero mvAdd (n + 1) f)) = C.neg (C.nsmul (n + 1) _)
    rw [hneg, MvPolyZ.eval_nsmul]

def mvPolyZCommRing : CommRingStruct MvPolyZ where
  zero := mvZero
  one := mvOne
  add := mvAdd
  neg := mvNeg
  mul := mvMul
  add_assoc := mvAdd_assoc
  add_comm := mvAdd_comm
  zero_add := mvZero_add
  add_left_neg := mvAdd_left_neg
  mul_assoc := mvMul_assoc
  mul_comm := mvMul_comm
  one_mul := mvOne_mul
  mul_add := mvMul_add

/-- Universal polynomial substitution `mvSubst σ : MvPolyZ -> MvPolyZ` (`X_q ↦ σ q`). -/
noncomputable def mvSubst (σ : Nat → MvPolyZ) (f : MvPolyZ) : MvPolyZ :=
  MvPolyZ.eval mvPolyZCommRing σ f

/-- Functoriality of evaluation under polynomial substitution:
    `eval C val (mvSubst σ f) = eval C (fun q => eval C val (σ q)) f`! -/
theorem MvPolyZ.eval_mvSubst {R : Type} (C : CommRingStruct R) (val : Nat → R)
    (σ : Nat → MvPolyZ) (f : MvPolyZ) :
    MvPolyZ.eval C val (mvSubst σ f) = MvPolyZ.eval C (fun q => MvPolyZ.eval C val (σ q)) f := by
  have ⟨h0, h1, hadd, hneg, hmul, _⟩ := mvPolyZ_eval_is_ring_hom C val
  have hmon : ∀ m : Nat, MvPolyZ.eval C val (evalMonom mvPolyZCommRing σ m)
      = evalMonom C (fun q => MvPolyZ.eval C val (σ q)) m := by
    intro m
    unfold evalMonom
    have hup : ∀ k : Nat, MvPolyZ.eval C val (evalMonomUpTo mvPolyZCommRing σ m k)
        = evalMonomUpTo C (fun q => MvPolyZ.eval C val (σ q)) m k := by
      intro k; induction k with
      | zero => exact h1
      | succ k ih =>
        unfold evalMonomUpTo
        by_cases hp : isPrimeBool (k + 1) = true
        · simp only [hp, ↓reduceIte]
          change MvPolyZ.eval C val (mvMul (evalMonomUpTo mvPolyZCommRing σ m k) (ringRpow mvOne mvMul (σ (k + 1)) (padicVal (k + 1) m))) = _
          rw [hmul, ih, MvPolyZ.eval_rpow]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ih
    exact hup m
  have hsum : ∀ (n : Nat) (F : Nat → MvPolyZ),
      MvPolyZ.eval C val (mvPolyZCommRing.sumC n F) = C.sumC n (fun i => MvPolyZ.eval C val (F i)) := by
    intro n F; induction n with
    | zero => exact h0
    | succ n ih =>
      change MvPolyZ.eval C val (mvAdd (mvPolyZCommRing.sumC n F) (F n)) = _
      rw [hadd, ih]; rfl
  have hnsmul : ∀ (n : Nat) (g : MvPolyZ),
      MvPolyZ.eval C val (mvPolyZCommRing.nsmul n g) = C.nsmul n (MvPolyZ.eval C val g) := by
    intro n g; induction n with
    | zero => exact h0
    | succ n ih =>
      change MvPolyZ.eval C val (mvAdd (mvPolyZCommRing.nsmul n g) g) = _
      rw [hadd, ih]; rfl
  have hzsmul : ∀ (z : Int) (g : MvPolyZ),
      MvPolyZ.eval C val (mvPolyZCommRing.zsmul z g) = C.zsmul z (MvPolyZ.eval C val g) := by
    intro z g; cases z with
    | ofNat n => exact hnsmul n g
    | negSucc n =>
      change MvPolyZ.eval C val (mvNeg (mvPolyZCommRing.nsmul (n + 1) g)) = _
      rw [hneg, hnsmul]; rfl
  rcases f.has_bound with ⟨B, hB⟩
  unfold mvSubst
  rw [MvPolyZ.eval_eq_evalUpTo mvPolyZCommRing σ f hB,
      MvPolyZ.eval_eq_evalUpTo C (fun q => MvPolyZ.eval C val (σ q)) f hB]
  unfold evalUpTo
  rw [hsum]
  apply C.sumC_congr; intro m _
  rw [hzsmul, hmon]

theorem MvPolyZ.eval_congr_on_primes {R : Type} (C : CommRingStruct R) {val1 val2 : Nat → R}
    (h : ∀ q, IsPrime q → val1 q = val2 q) (f : MvPolyZ) :
    MvPolyZ.eval C val1 f = MvPolyZ.eval C val2 f := by
  have hmon : ∀ m k : Nat, evalMonomUpTo C val1 m k = evalMonomUpTo C val2 m k := by
    intro m k; induction k with
    | zero => rfl
    | succ k ih =>
      unfold evalMonomUpTo
      by_cases hp : isPrimeBool (k + 1) = true
      · simp only [hp, ↓reduceIte, ih, h (k + 1) ((isPrimeBool_true_iff (k + 1)).mp hp)]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, ih]
  rcases f.has_bound with ⟨B, hB⟩
  rw [MvPolyZ.eval_eq_evalUpTo C val1 f hB, MvPolyZ.eval_eq_evalUpTo C val2 f hB]
  unfold evalUpTo
  apply C.sumC_congr; intro m _
  unfold evalMonom; rw [hmon m m]

/-! ### Part 5: Witt's Fundamental Theorem — Universal Integral Witt Polynomials `S_k, N_k, P_k` -/

/-- Three countably infinite disjoint families of indeterminates in `MvPolyZ`:
    `varX k = X_{p_{3k}}`, `varY k = X_{p_{3k+1}}`, `varZ k = X_{p_{3k+2}}`. -/
def varX (k : Nat) : MvPolyZ := mvVar (nthPrime (3 * k))
def varY (k : Nat) : MvPolyZ := mvVar (nthPrime (3 * k + 1))
def varZ (k : Nat) : MvPolyZ := mvVar (nthPrime (3 * k + 2))

/-- Theorem 12B.1 (Witt's Fundamental Theorem of Universal Integral Witt Polynomials):
    Applying Theorem 6A (`FrobLiftRing.general_dwork_lemma`) to `mvPolyZFrobLiftRing p hp`
    yields UNIQUE sequences of universal integer polynomials `S_k, N_k, P_k ∈ MvPolyZ`
    for ALL `k ∈ Nat` satisfying the exact ghost polynomial identities:
      `w_k(S_0, ..., S_k) = w_k(X) + w_k(Y)`,
      `w_k(N_0, ..., N_k) = -w_k(X)`,
      `w_k(P_0, ..., P_k) = w_k(X) * w_k(Y)`! -/
theorem universal_witt_poly_existence_and_uniqueness (p : Nat) (hp : IsPrime p) :
    let A := mvPolyZFrobLiftRing p hp
    (∃ S : Nat → MvPolyZ,
      (∀ k, A.rGhostMap S k = mvAdd (A.rGhostMap varX k) (A.rGhostMap varY k)) ∧
      (∀ S', (∀ k, A.rGhostMap S' k = mvAdd (A.rGhostMap varX k) (A.rGhostMap varY k)) → ∀ k, S' k = S k)) ∧
    (∃ N : Nat → MvPolyZ,
      (∀ k, A.rGhostMap N k = mvNeg (A.rGhostMap varX k)) ∧
      (∀ N', (∀ k, A.rGhostMap N' k = mvNeg (A.rGhostMap varX k)) → ∀ k, N' k = N k)) ∧
    (∃ P : Nat → MvPolyZ,
      (∀ k, A.rGhostMap P k = mvMul (A.rGhostMap varX k) (A.rGhostMap varY k)) ∧
      (∀ P', (∀ k, A.rGhostMap P' k = mvMul (A.rGhostMap varX k) (A.rGhostMap varY k)) → ∀ k, P' k = P k)) := by
  let A := mvPolyZFrobLiftRing p hp
  have ⟨hsound, hinj, hcomp, hclos⟩ := A.general_dwork_lemma hp
  have hX := hsound varX
  have hY := hsound varY
  have ⟨hAddF, hNegF, hMulF⟩ := hclos _ _ hX hY
  rcases hcomp _ hAddF with ⟨S, hS⟩
  rcases hcomp _ hNegF with ⟨N, hN⟩
  rcases hcomp _ hMulF with ⟨P, hP⟩
  exact ⟨
    ⟨S, hS, fun S' hS' => hinj S' S (fun k => (hS' k).trans (hS k).symm)⟩,
    ⟨N, hN, fun N' hN' => hinj N' N (fun k => (hN' k).trans (hN k).symm)⟩,
    ⟨P, hP, fun P' hP' => hinj P' P (fun k => (hP' k).trans (hP k).symm)⟩
  ⟩

/-- Canonical universal Witt addition, negation, and multiplication polynomials `S_k, N_k, P_k`. -/
noncomputable def wittAddPoly (p : Nat) (hp : IsPrime p) : Nat → MvPolyZ :=
  Classical.choose (universal_witt_poly_existence_and_uniqueness p hp).1

noncomputable def wittNegPoly (p : Nat) (hp : IsPrime p) : Nat → MvPolyZ :=
  Classical.choose (universal_witt_poly_existence_and_uniqueness p hp).2.1

noncomputable def wittMulPoly (p : Nat) (hp : IsPrime p) : Nat → MvPolyZ :=
  Classical.choose (universal_witt_poly_existence_and_uniqueness p hp).2.2

theorem wittAddPoly_ghost (p : Nat) (hp : IsPrime p) (k : Nat) :
    (mvPolyZFrobLiftRing p hp).rGhostMap (wittAddPoly p hp) k
    = mvAdd ((mvPolyZFrobLiftRing p hp).rGhostMap varX k) ((mvPolyZFrobLiftRing p hp).rGhostMap varY k) :=
  (Classical.choose_spec (universal_witt_poly_existence_and_uniqueness p hp).1).1 k

theorem wittNegPoly_ghost (p : Nat) (hp : IsPrime p) (k : Nat) :
    (mvPolyZFrobLiftRing p hp).rGhostMap (wittNegPoly p hp) k
    = mvNeg ((mvPolyZFrobLiftRing p hp).rGhostMap varX k) :=
  (Classical.choose_spec (universal_witt_poly_existence_and_uniqueness p hp).2.1).1 k

theorem wittMulPoly_ghost (p : Nat) (hp : IsPrime p) (k : Nat) :
    (mvPolyZFrobLiftRing p hp).rGhostMap (wittMulPoly p hp) k
    = mvMul ((mvPolyZFrobLiftRing p hp).rGhostMap varX k) ((mvPolyZFrobLiftRing p hp).rGhostMap varY k) :=
  (Classical.choose_spec (universal_witt_poly_existence_and_uniqueness p hp).2.2).1 k

/-- Helper: universal ghost formula evaluated in ANY commutative unital ring `C`! -/
def commGhost {R : Type} (C : CommRingStruct R) (p : Nat) (a : Nat → R) (k : Nat) : R :=
  C.sumC (k + 1) (fun j => C.nsmul (p ^ j) (C.rpow (a j) (p ^ (k - j))))

theorem mvPolyZ_sumR_eq_sumC {p : Nat} (hp : IsPrime p) (n : Nat) (F : Nat → MvPolyZ) :
    (mvPolyZFrobLiftRing p hp).sumR n F = mvPolyZCommRing.sumC n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mvAdd ((mvPolyZFrobLiftRing p hp).sumR n F) (F n) = mvAdd (mvPolyZCommRing.sumC n F) (F n)
    rw [ih]

theorem mvPolyZ_rGhostMap_eq_commGhost {p : Nat} (hp : IsPrime p) (a : Nat → MvPolyZ) (k : Nat) :
    (mvPolyZFrobLiftRing p hp).rGhostMap a k = commGhost mvPolyZCommRing p a k :=
  mvPolyZ_sumR_eq_sumC hp (k + 1) _

theorem eval_rGhostMap {R : Type} (C : CommRingStruct R) (val : Nat → R)
    {p : Nat} (hp : IsPrime p) (a : Nat → MvPolyZ) (k : Nat) :
    MvPolyZ.eval C val ((mvPolyZFrobLiftRing p hp).rGhostMap a k)
    = commGhost C p (fun j => MvPolyZ.eval C val (a j)) k := by
  unfold FrobLiftRing.rGhostMap commGhost
  rw [MvPolyZ.eval_sumR C val hp]
  apply C.sumC_congr; intro j _
  change MvPolyZ.eval C val (ringNsmul mvZero mvAdd (p ^ j) (ringRpow mvOne mvMul (a j) (p ^ (k - j)))) = _
  rw [MvPolyZ.eval_nsmul, MvPolyZ.eval_rpow]

/-- Build a variable assignment mapping `varX j ↦ a j`, `varY j ↦ b j`, `varZ j ↦ c j` in ANY ring `R`. -/
def findNthPrimeIdx (q : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 => if nthPrime fuel = q then some fuel else findNthPrimeIdx q fuel

theorem findNthPrimeIdx_some {q fuel idx : Nat} (h : findNthPrimeIdx q fuel = some idx) :
    nthPrime idx = q := by
  induction fuel with
  | zero => contradiction
  | succ fuel ih =>
    unfold findNthPrimeIdx at h
    split at h
    · rename_i heq; injection h with hidx; subst hidx; exact heq
    · exact ih h

theorem findNthPrimeIdx_eq {idx fuel : Nat} (hlt : idx < fuel) :
    findNthPrimeIdx (nthPrime idx) fuel = some idx := by
  induction fuel with
  | zero => omega
  | succ fuel ih =>
    unfold findNthPrimeIdx
    by_cases heq : fuel = idx
    · subst heq; simp
    · have hne : nthPrime fuel ≠ nthPrime idx := fun h => heq (nthPrime_injective h)
      simp only [hne, ↓reduceIte]
      exact ih (by omega)

theorem idx_lt_nthPrime_succ (idx : Nat) : idx < nthPrime idx := by
  induction idx with
  | zero => decide
  | succ idx ih => have := nthPrime_lt_succ idx; omega

/-- Canonical assignment `assignXYZ C a b c` on primes: `nthPrime (3k) ↦ a k`, `nthPrime (3k+1) ↦ b k`,
    `nthPrime (3k+2) ↦ c k`, and `C.zero` on any other index. -/
def assignXYZ {R : Type} (C : CommRingStruct R) (a b c : Nat → R) (q : Nat) : R :=
  match findNthPrimeIdx q q with
  | some idx =>
      if idx % 3 = 0 then a (idx / 3)
      else if idx % 3 = 1 then b (idx / 3)
      else c (idx / 3)
  | none => C.zero

theorem assignXYZ_X {R : Type} (C : CommRingStruct R) (a b c : Nat → R) (k : Nat) :
    assignXYZ C a b c (nthPrime (3 * k)) = a k := by
  unfold assignXYZ
  rw [findNthPrimeIdx_eq (idx_lt_nthPrime_succ (3 * k))]
  have hmod : (3 * k) % 3 = 0 := Nat.mul_mod_right 3 k
  have hdiv : (3 * k) / 3 = k := Nat.mul_div_right k (by omega)
  simp [hmod, hdiv]

theorem assignXYZ_Y {R : Type} (C : CommRingStruct R) (a b c : Nat → R) (k : Nat) :
    assignXYZ C a b c (nthPrime (3 * k + 1)) = b k := by
  unfold assignXYZ
  rw [findNthPrimeIdx_eq (idx_lt_nthPrime_succ (3 * k + 1))]
  have hmod : (3 * k + 1) % 3 = 1 := by omega
  have hdiv : (3 * k + 1) / 3 = k := by omega
  simp [hmod, hdiv]

theorem assignXYZ_Z {R : Type} (C : CommRingStruct R) (a b c : Nat → R) (k : Nat) :
    assignXYZ C a b c (nthPrime (3 * k + 2)) = c k := by
  unfold assignXYZ
  rw [findNthPrimeIdx_eq (idx_lt_nthPrime_succ (3 * k + 2))]
  have hmod : (3 * k + 2) % 3 = 2 := by omega
  have hdiv : (3 * k + 2) / 3 = k := by omega
  simp [hmod, hdiv]

theorem eval_assignXYZ_varX {R : Type} (C : CommRingStruct R) (a b c : Nat → R) (k : Nat) :
    MvPolyZ.eval C (assignXYZ C a b c) (varX k) = a k := by
  unfold varX
  rw [(mvPolyZ_eval_is_ring_hom C _).2.2.2.2.2 _ (nthPrime_isPrime _), assignXYZ_X]

theorem eval_assignXYZ_varY {R : Type} (C : CommRingStruct R) (a b c : Nat → R) (k : Nat) :
    MvPolyZ.eval C (assignXYZ C a b c) (varY k) = b k := by
  unfold varY
  rw [(mvPolyZ_eval_is_ring_hom C _).2.2.2.2.2 _ (nthPrime_isPrime _), assignXYZ_Y]

theorem eval_assignXYZ_varZ {R : Type} (C : CommRingStruct R) (a b c : Nat → R) (k : Nat) :
    MvPolyZ.eval C (assignXYZ C a b c) (varZ k) = c k := by
  unfold varZ
  rw [(mvPolyZ_eval_is_ring_hom C _).2.2.2.2.2 _ (nthPrime_isPrime _), assignXYZ_Z]

/-- Prefix ghost injectivity in `MvPolyZ`: if `rGhostMap a j = rGhostMap b j` for all `j ≤ k`,
    then `a j = b j` for all `j ≤ k`! -/
theorem mvPolyZ_rGhostMap_prefix_inj {p : Nat} (hp : IsPrime p) {a b : Nat → MvPolyZ} {k : Nat}
    (h : ∀ j ≤ k, (mvPolyZFrobLiftRing p hp).rGhostMap a j = (mvPolyZFrobLiftRing p hp).rGhostMap b j) :
    ∀ j ≤ k, a j = b j := by
  let A := mvPolyZFrobLiftRing p hp
  intro j hj
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hgj := h j hj
    rw [A.rGhostMap_split, A.rGhostMap_split] at hgj
    have hprop : A.rGhostProper a j = A.rGhostProper b j := by
      unfold FrobLiftRing.rGhostProper; apply A.sumR_congr; intro i hi; rw [ih i hi (by omega)]
    rw [hprop] at hgj
    exact A.p_pow_torsion_free j (a j) (b j) (A.add_left_cancel hgj)

/-- Theorem 12B.2 (Variable Truncation — `S_k, N_k, P_k` Depend ONLY on Coordinates `0..k`):
    For ANY commutative unital ring `(R, C)`, ANY two pairs `(a1, b1)` and `(a2, b2)` agreeing
    on all coordinates `j ≤ k` evaluate identically on `S_k`, `N_k`, and `P_k`!
    Thus `S_k, N_k, P_k` genuinely lie in `Z[X_0, ..., X_k, Y_0, ..., Y_k]` and restrict cleanly
    to finite-length Witt vectors `W_{p,n}(R)`! -/
theorem witt_poly_depends_only_upto_k {R : Type} (C : CommRingStruct R)
    (p : Nat) (hp : IsPrime p) (k : Nat)
    {a1 a2 b1 b2 c1 c2 : Nat → R}
    (ha : ∀ j ≤ k, a1 j = a2 j) (hb : ∀ j ≤ k, b1 j = b2 j) :
    MvPolyZ.eval C (assignXYZ C a1 b1 c1) (wittAddPoly p hp k)
      = MvPolyZ.eval C (assignXYZ C a2 b2 c2) (wittAddPoly p hp k) ∧
    MvPolyZ.eval C (assignXYZ C a1 b1 c1) (wittNegPoly p hp k)
      = MvPolyZ.eval C (assignXYZ C a2 b2 c2) (wittNegPoly p hp k) ∧
    MvPolyZ.eval C (assignXYZ C a1 b1 c1) (wittMulPoly p hp k)
      = MvPolyZ.eval C (assignXYZ C a2 b2 c2) (wittMulPoly p hp k) := by
  let A := mvPolyZFrobLiftRing p hp
  -- Projection substitution `π_k` keeping ONLY `varX 0..k` and `varY 0..k` and zeroing all else!
  let truncX : Nat → MvPolyZ := fun j => if j ≤ k then varX j else mvZero
  let truncY : Nat → MvPolyZ := fun j => if j ≤ k then varY j else mvZero
  let σ : Nat → MvPolyZ := assignXYZ mvPolyZCommRing truncX truncY (fun _ => mvZero)
  have hS_fix : ∀ j ≤ k, mvSubst σ (wittAddPoly p hp j) = wittAddPoly p hp j := by
    apply mvPolyZ_rGhostMap_prefix_inj hp
    intro j hj
    have h1 : A.rGhostMap (fun i => mvSubst σ (wittAddPoly p hp i)) j
        = mvSubst σ (A.rGhostMap (wittAddPoly p hp) j) := by
      unfold mvSubst; rw [eval_rGhostMap mvPolyZCommRing σ hp, mvPolyZ_rGhostMap_eq_commGhost hp]
    rw [h1, wittAddPoly_ghost p hp j]
    unfold mvSubst
    rw [(mvPolyZ_eval_is_ring_hom mvPolyZCommRing σ).2.2.1,
        eval_rGhostMap mvPolyZCommRing σ hp, eval_rGhostMap mvPolyZCommRing σ hp,
        mvPolyZ_rGhostMap_eq_commGhost hp, mvPolyZ_rGhostMap_eq_commGhost hp]
    change mvAdd _ _ = mvAdd _ _
    congr 1
    · unfold commGhost
      apply mvPolyZCommRing.sumC_congr; intro i hi
      dsimp only [σ]; rw [eval_assignXYZ_varX]; simp [truncX, show i ≤ k by omega]
    · unfold commGhost
      apply mvPolyZCommRing.sumC_congr; intro i hi
      dsimp only [σ]; rw [eval_assignXYZ_varY]; simp [truncY, show i ≤ k by omega]
  have hN_fix : ∀ j ≤ k, mvSubst σ (wittNegPoly p hp j) = wittNegPoly p hp j := by
    apply mvPolyZ_rGhostMap_prefix_inj hp
    intro j hj
    have h1 : A.rGhostMap (fun i => mvSubst σ (wittNegPoly p hp i)) j
        = mvSubst σ (A.rGhostMap (wittNegPoly p hp) j) := by
      unfold mvSubst; rw [eval_rGhostMap mvPolyZCommRing σ hp, mvPolyZ_rGhostMap_eq_commGhost hp]
    rw [h1, wittNegPoly_ghost p hp j]
    unfold mvSubst
    rw [(mvPolyZ_eval_is_ring_hom mvPolyZCommRing σ).2.2.2.1,
        eval_rGhostMap mvPolyZCommRing σ hp, mvPolyZ_rGhostMap_eq_commGhost hp]
    change mvNeg _ = mvNeg _
    congr 1
    unfold commGhost
    apply mvPolyZCommRing.sumC_congr; intro i hi
    dsimp only [σ]; rw [eval_assignXYZ_varX]; simp [truncX, show i ≤ k by omega]
  have hP_fix : ∀ j ≤ k, mvSubst σ (wittMulPoly p hp j) = wittMulPoly p hp j := by
    apply mvPolyZ_rGhostMap_prefix_inj hp
    intro j hj
    have h1 : A.rGhostMap (fun i => mvSubst σ (wittMulPoly p hp i)) j
        = mvSubst σ (A.rGhostMap (wittMulPoly p hp) j) := by
      unfold mvSubst; rw [eval_rGhostMap mvPolyZCommRing σ hp, mvPolyZ_rGhostMap_eq_commGhost hp]
    rw [h1, wittMulPoly_ghost p hp j]
    unfold mvSubst
    rw [(mvPolyZ_eval_is_ring_hom mvPolyZCommRing σ).2.2.2.2.1,
        eval_rGhostMap mvPolyZCommRing σ hp, eval_rGhostMap mvPolyZCommRing σ hp,
        mvPolyZ_rGhostMap_eq_commGhost hp, mvPolyZ_rGhostMap_eq_commGhost hp]
    change mvMul _ _ = mvMul _ _
    congr 1
    · unfold commGhost
      apply mvPolyZCommRing.sumC_congr; intro i hi
      dsimp only [σ]; rw [eval_assignXYZ_varX]; simp [truncX, show i ≤ k by omega]
    · unfold commGhost
      apply mvPolyZCommRing.sumC_congr; intro i hi
      dsimp only [σ]; rw [eval_assignXYZ_varY]; simp [truncY, show i ≤ k by omega]
  have hσ_agree : ∀ q, IsPrime q →
      MvPolyZ.eval C (assignXYZ C a1 b1 c1) (σ q) = MvPolyZ.eval C (assignXYZ C a2 b2 c2) (σ q) := by
    intro q _
    have hσq : σ q = match findNthPrimeIdx q q with
      | some idx => if idx % 3 = 0 then truncX (idx / 3) else if idx % 3 = 1 then truncY (idx / 3) else mvZero
      | none => mvZero := rfl
    rw [hσq]
    cases findNthPrimeIdx q q with
    | none =>
      rw [(mvPolyZ_eval_is_ring_hom C _).1, (mvPolyZ_eval_is_ring_hom C _).1]
    | some idx =>
      dsimp only
      by_cases hm0 : idx % 3 = 0
      · rw [ite_true_eq hm0]
        by_cases hle : idx / 3 ≤ k
        · dsimp only [truncX]; rw [ite_true_eq hle, eval_assignXYZ_varX, eval_assignXYZ_varX, ha _ hle]
        · dsimp only [truncX]; rw [ite_false_eq hle, (mvPolyZ_eval_is_ring_hom C _).1, (mvPolyZ_eval_is_ring_hom C _).1]
      · rw [ite_false_eq hm0]
        by_cases hm1 : idx % 3 = 1
        · rw [ite_true_eq hm1]
          by_cases hle : idx / 3 ≤ k
          · dsimp only [truncY]; rw [ite_true_eq hle, eval_assignXYZ_varY, eval_assignXYZ_varY, hb _ hle]
          · dsimp only [truncY]; rw [ite_false_eq hle, (mvPolyZ_eval_is_ring_hom C _).1, (mvPolyZ_eval_is_ring_hom C _).1]
        · rw [ite_false_eq hm1, (mvPolyZ_eval_is_ring_hom C _).1, (mvPolyZ_eval_is_ring_hom C _).1]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hS_fix k (Nat.le_refl k), MvPolyZ.eval_mvSubst, MvPolyZ.eval_mvSubst]
    exact MvPolyZ.eval_congr_on_primes C hσ_agree _
  · rw [← hN_fix k (Nat.le_refl k), MvPolyZ.eval_mvSubst, MvPolyZ.eval_mvSubst]
    exact MvPolyZ.eval_congr_on_primes C hσ_agree _
  · rw [← hP_fix k (Nat.le_refl k), MvPolyZ.eval_mvSubst, MvPolyZ.eval_mvSubst]
    exact MvPolyZ.eval_congr_on_primes C hσ_agree _

/-! ### Part 6: Independent Polynomial Ring `W_p(R)` over ANY Commutative Unital Ring `R` -/

/-- Independent polynomial Witt operations on `W_p(R) = Nat -> R` for ANY commutative unital ring `(R, C)`! -/
def polyWittZero {R : Type} (C : CommRingStruct R) : Nat → R := fun _ => C.zero
def polyWittOne {R : Type} (C : CommRingStruct R) : Nat → R := fun k => if k = 0 then C.one else C.zero

noncomputable def polyWittAdd {R : Type} (C : CommRingStruct R) (p : Nat) (hp : IsPrime p)
    (a b : Nat → R) (k : Nat) : R :=
  MvPolyZ.eval C (assignXYZ C a b (fun _ => C.zero)) (wittAddPoly p hp k)

noncomputable def polyWittNeg {R : Type} (C : CommRingStruct R) (p : Nat) (hp : IsPrime p)
    (a : Nat → R) (k : Nat) : R :=
  MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero)) (wittNegPoly p hp k)

noncomputable def polyWittMul {R : Type} (C : CommRingStruct R) (p : Nat) (hp : IsPrime p)
    (a b : Nat → R) (k : Nat) : R :=
  MvPolyZ.eval C (assignXYZ C a b (fun _ => C.zero)) (wittMulPoly p hp k)

/-- Key transport lemma: evaluating `polyWittAdd/Neg/Mul` after `mvSubst` matches composing in `R`! -/
theorem eval_polyWittAdd_subst {R : Type} (C : CommRingStruct R) (val : Nat → R)
    (p : Nat) (hp : IsPrime p) (f g : Nat → MvPolyZ) (k : Nat) :
    MvPolyZ.eval C val (polyWittAdd mvPolyZCommRing p hp f g k)
    = polyWittAdd C p hp (fun j => MvPolyZ.eval C val (f j)) (fun j => MvPolyZ.eval C val (g j)) k := by
  change MvPolyZ.eval C val (mvSubst (assignXYZ mvPolyZCommRing f g (fun _ => mvPolyZCommRing.zero)) (wittAddPoly p hp k)) = _
  rw [MvPolyZ.eval_mvSubst]
  unfold polyWittAdd
  apply MvPolyZ.eval_congr_on_primes C
  intro q _
  unfold assignXYZ
  cases findNthPrimeIdx q q with
  | none => exact (mvPolyZ_eval_is_ring_hom C val).1
  | some idx =>
    dsimp only
    by_cases h0 : idx % 3 = 0
    · simp [h0]
    · by_cases h1 : idx % 3 = 1
      · simp [h1]
      · simp [h0, h1]; exact (mvPolyZ_eval_is_ring_hom C val).1

theorem eval_polyWittNeg_subst {R : Type} (C : CommRingStruct R) (val : Nat → R)
    (p : Nat) (hp : IsPrime p) (f : Nat → MvPolyZ) (k : Nat) :
    MvPolyZ.eval C val (polyWittNeg mvPolyZCommRing p hp f k)
    = polyWittNeg C p hp (fun j => MvPolyZ.eval C val (f j)) k := by
  change MvPolyZ.eval C val (mvSubst (assignXYZ mvPolyZCommRing f (fun _ => mvPolyZCommRing.zero) (fun _ => mvPolyZCommRing.zero)) (wittNegPoly p hp k)) = _
  rw [MvPolyZ.eval_mvSubst]
  unfold polyWittNeg
  apply MvPolyZ.eval_congr_on_primes C
  intro q _
  unfold assignXYZ
  cases findNthPrimeIdx q q with
  | none => exact (mvPolyZ_eval_is_ring_hom C val).1
  | some idx =>
    dsimp only
    by_cases h0 : idx % 3 = 0
    · simp [h0]
    · by_cases h1 : idx % 3 = 1
      · simp [h1]; exact (mvPolyZ_eval_is_ring_hom C val).1
      · simp [h0, h1]; exact (mvPolyZ_eval_is_ring_hom C val).1

theorem eval_polyWittMul_subst {R : Type} (C : CommRingStruct R) (val : Nat → R)
    (p : Nat) (hp : IsPrime p) (f g : Nat → MvPolyZ) (k : Nat) :
    MvPolyZ.eval C val (polyWittMul mvPolyZCommRing p hp f g k)
    = polyWittMul C p hp (fun j => MvPolyZ.eval C val (f j)) (fun j => MvPolyZ.eval C val (g j)) k := by
  change MvPolyZ.eval C val (mvSubst (assignXYZ mvPolyZCommRing f g (fun _ => mvPolyZCommRing.zero)) (wittMulPoly p hp k)) = _
  rw [MvPolyZ.eval_mvSubst]
  unfold polyWittMul
  apply MvPolyZ.eval_congr_on_primes C
  intro q _
  unfold assignXYZ
  cases findNthPrimeIdx q q with
  | none => exact (mvPolyZ_eval_is_ring_hom C val).1
  | some idx =>
    dsimp only
    by_cases h0 : idx % 3 = 0
    · simp [h0]
    · by_cases h1 : idx % 3 = 1
      · simp [h1]
      · simp [h0, h1]; exact (mvPolyZ_eval_is_ring_hom C val).1

/-- Ghost identities in `MvPolyZ` for arbitrary sequences `f, g : Nat -> MvPolyZ`! -/
theorem mvPolyZ_polyWitt_ghosts (p : Nat) (hp : IsPrime p) :
    let A := mvPolyZFrobLiftRing p hp
    (∀ k, A.rGhostMap (polyWittZero mvPolyZCommRing) k = mvZero) ∧
    (∀ k, A.rGhostMap (polyWittOne mvPolyZCommRing) k = mvOne) ∧
    (∀ f g k, A.rGhostMap (polyWittAdd mvPolyZCommRing p hp f g) k = mvAdd (A.rGhostMap f k) (A.rGhostMap g k)) ∧
    (∀ f k, A.rGhostMap (polyWittNeg mvPolyZCommRing p hp f) k = mvNeg (A.rGhostMap f k)) ∧
    (∀ f g k, A.rGhostMap (polyWittMul mvPolyZCommRing p hp f g) k = mvMul (A.rGhostMap f k) (A.rGhostMap g k)) := by
  let A := mvPolyZFrobLiftRing p hp
  have hp_pos : 0 < p := hp.pos
  have hsumR_zero : ∀ m : Nat, A.sumR m (fun _ => A.zero) = A.zero := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => change A.add (A.sumR m _) A.zero = A.zero; rw [ih, A.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; unfold FrobLiftRing.rGhostMap polyWittZero
    have hzero_term : ∀ j, j < k + 1 → A.nsmul (p ^ j) (A.rpow A.zero (p ^ (k - j))) = A.zero := by
      intro j _
      have hpow0 : A.rpow A.zero (p ^ (k - j)) = A.zero := by
        obtain ⟨r, hr⟩ : ∃ r, p ^ (k - j) = r + 1 := ⟨p ^ (k - j) - 1, by have := Nat.pow_pos hp_pos (n := k - j); omega⟩
        rw [hr, A.rpow_succ]; exact A.mul_zero _
      rw [hpow0, A.nsmul_zero_right]
    change A.sumR (k + 1) (fun j => A.nsmul (p ^ j) (A.rpow A.zero (p ^ (k - j)))) = A.zero
    rw [A.sumR_congr hzero_term, hsumR_zero]
  · intro k; unfold FrobLiftRing.rGhostMap polyWittOne
    change A.sumR (k + 1) (fun j => A.nsmul (p ^ j) (A.rpow (if j = 0 then A.one else A.zero) (p ^ (k - j)))) = A.one
    rw [A.sumR_succ_shift]; simp only [Nat.sub_zero, Nat.pow_zero, ↓reduceIte]
    have h1pow : ∀ m : Nat, A.rpow A.one m = A.one := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [A.rpow_succ, ih, A.one_mul]
    rw [h1pow, A.nsmul_succ, A.nsmul_zero, A.zero_add]
    have htail : A.sumR k (fun j => A.nsmul (p ^ (j + 1)) (A.rpow (if j + 1 = 0 then A.one else A.zero) (p ^ (k - (j + 1))))) = A.zero := by
      rw [A.sumR_congr (fun j _ => by
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        obtain ⟨r, hr⟩ : ∃ r, p ^ (k - (j + 1)) = r + 1 := ⟨p ^ (k - (j + 1)) - 1, by have := Nat.pow_pos hp_pos (n := k - (j + 1)); omega⟩
        rw [hr, A.rpow_succ, A.mul_zero, A.nsmul_zero_right]), hsumR_zero]
    rw [htail, A.add_zero]
  · intro f g k
    let σ := assignXYZ mvPolyZCommRing f g (fun _ => mvZero)
    have hL : A.rGhostMap (polyWittAdd mvPolyZCommRing p hp f g) k
        = MvPolyZ.eval mvPolyZCommRing σ (A.rGhostMap (wittAddPoly p hp) k) := by
      rw [eval_rGhostMap mvPolyZCommRing σ hp, mvPolyZ_rGhostMap_eq_commGhost hp]; rfl
    rw [hL, wittAddPoly_ghost p hp k, (mvPolyZ_eval_is_ring_hom mvPolyZCommRing σ).2.2.1,
        eval_rGhostMap mvPolyZCommRing σ hp, eval_rGhostMap mvPolyZCommRing σ hp,
        mvPolyZ_rGhostMap_eq_commGhost hp, mvPolyZ_rGhostMap_eq_commGhost hp]
    change mvAdd _ _ = mvAdd _ _
    congr 1
    · unfold commGhost; apply mvPolyZCommRing.sumC_congr; intro j _; dsimp only [σ]; rw [eval_assignXYZ_varX]
    · unfold commGhost; apply mvPolyZCommRing.sumC_congr; intro j _; dsimp only [σ]; rw [eval_assignXYZ_varY]
  · intro f k
    let σ := assignXYZ mvPolyZCommRing f (fun _ => mvZero) (fun _ => mvZero)
    have hL : A.rGhostMap (polyWittNeg mvPolyZCommRing p hp f) k
        = MvPolyZ.eval mvPolyZCommRing σ (A.rGhostMap (wittNegPoly p hp) k) := by
      rw [eval_rGhostMap mvPolyZCommRing σ hp, mvPolyZ_rGhostMap_eq_commGhost hp]; rfl
    rw [hL, wittNegPoly_ghost p hp k, (mvPolyZ_eval_is_ring_hom mvPolyZCommRing σ).2.2.2.1,
        eval_rGhostMap mvPolyZCommRing σ hp, mvPolyZ_rGhostMap_eq_commGhost hp]
    change mvNeg _ = mvNeg _
    congr 1
    unfold commGhost; apply mvPolyZCommRing.sumC_congr; intro j _; dsimp only [σ]; rw [eval_assignXYZ_varX]
  · intro f g k
    let σ := assignXYZ mvPolyZCommRing f g (fun _ => mvZero)
    have hL : A.rGhostMap (polyWittMul mvPolyZCommRing p hp f g) k
        = MvPolyZ.eval mvPolyZCommRing σ (A.rGhostMap (wittMulPoly p hp) k) := by
      rw [eval_rGhostMap mvPolyZCommRing σ hp, mvPolyZ_rGhostMap_eq_commGhost hp]; rfl
    rw [hL, wittMulPoly_ghost p hp k, (mvPolyZ_eval_is_ring_hom mvPolyZCommRing σ).2.2.2.2.1,
        eval_rGhostMap mvPolyZCommRing σ hp, eval_rGhostMap mvPolyZCommRing σ hp,
        mvPolyZ_rGhostMap_eq_commGhost hp, mvPolyZ_rGhostMap_eq_commGhost hp]
    change mvMul _ _ = mvMul _ _
    congr 1
    · unfold commGhost; apply mvPolyZCommRing.sumC_congr; intro j _; dsimp only [σ]; rw [eval_assignXYZ_varX]
    · unfold commGhost; apply mvPolyZCommRing.sumC_congr; intro j _; dsimp only [σ]; rw [eval_assignXYZ_varY]

/-- Theorem 12C (All 8 Commutative Unital Ring Laws on `W_p(R)` over ANY Commutative Unital Ring `R`):
    For EVERY prime `p` (incl. `p = 2`) and EVERY commutative unital ring `(R, C)` (including
    arbitrary torsion rings!), the independent universal Witt polynomial laws `S_k, N_k, P_k` make
    `W_p(R) = Nat -> R` a genuine commutative unital ring (`CommRingStruct (Nat -> R)`), proved by
    universal polynomial identities in `MvPolyZ` transported along `MvPolyZ.eval C`! -/
theorem witt_poly_comm_ring_over_any_ring {R : Type} (C : CommRingStruct R)
    (p : Nat) (hp : IsPrime p) :
    let zero := polyWittZero C
    let one := polyWittOne C
    let add := polyWittAdd C p hp
    let neg := polyWittNeg C p hp
    let mul := polyWittMul C p hp
    (∀ a b c, add (add a b) c = add a (add b c)) ∧
    (∀ a b, add a b = add b a) ∧
    (∀ a, add zero a = a) ∧
    (∀ a, add (neg a) a = zero) ∧
    (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a b, mul a b = mul b a) ∧
    (∀ a, mul one a = a) ∧
    (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) := by
  let A := mvPolyZFrobLiftRing p hp
  have hinj := (A.general_dwork_lemma hp).2.1
  have ⟨hg0, hg1, hgAdd, hgNeg, hgMul⟩ := mvPolyZ_polyWitt_ghosts p hp
  -- Prove all 8 universal identities once on generic `varX, varY, varZ` in `MvPolyZ`!
  have hId_add_assoc : ∀ k,
      polyWittAdd mvPolyZCommRing p hp (polyWittAdd mvPolyZCommRing p hp varX varY) varZ k
      = polyWittAdd mvPolyZCommRing p hp varX (polyWittAdd mvPolyZCommRing p hp varY varZ) k :=
    hinj _ _ (fun k => by rw [hgAdd, hgAdd, hgAdd, hgAdd, mvAdd_assoc])
  have hId_add_comm : ∀ k,
      polyWittAdd mvPolyZCommRing p hp varX varY k
      = polyWittAdd mvPolyZCommRing p hp varY varX k :=
    hinj _ _ (fun k => by rw [hgAdd, hgAdd, mvAdd_comm])
  have hId_zero_add : ∀ k,
      polyWittAdd mvPolyZCommRing p hp (polyWittZero mvPolyZCommRing) varX k = varX k :=
    hinj _ _ (fun k => by rw [hgAdd, hg0, mvZero_add])
  have hId_left_neg : ∀ k,
      polyWittAdd mvPolyZCommRing p hp (polyWittNeg mvPolyZCommRing p hp varX) varX k
      = polyWittZero mvPolyZCommRing k :=
    hinj _ _ (fun k => by rw [hgAdd, hgNeg, hg0, mvAdd_left_neg])
  have hId_mul_assoc : ∀ k,
      polyWittMul mvPolyZCommRing p hp (polyWittMul mvPolyZCommRing p hp varX varY) varZ k
      = polyWittMul mvPolyZCommRing p hp varX (polyWittMul mvPolyZCommRing p hp varY varZ) k :=
    hinj _ _ (fun k => by rw [hgMul, hgMul, hgMul, hgMul, mvMul_assoc])
  have hId_mul_comm : ∀ k,
      polyWittMul mvPolyZCommRing p hp varX varY k
      = polyWittMul mvPolyZCommRing p hp varY varX k :=
    hinj _ _ (fun k => by rw [hgMul, hgMul, mvMul_comm])
  have hId_one_mul : ∀ k,
      polyWittMul mvPolyZCommRing p hp (polyWittOne mvPolyZCommRing) varX k = varX k :=
    hinj _ _ (fun k => by rw [hgMul, hg1, mvOne_mul])
  have hId_mul_add : ∀ k,
      polyWittMul mvPolyZCommRing p hp varX (polyWittAdd mvPolyZCommRing p hp varY varZ) k
      = polyWittAdd mvPolyZCommRing p hp (polyWittMul mvPolyZCommRing p hp varX varY)
                                         (polyWittMul mvPolyZCommRing p hp varX varZ) k :=
    hinj _ _ (fun k => by rw [hgMul, hgAdd, hgAdd, hgMul, hgMul, mvMul_add])
  -- Transport all 8 identities to ANY ring `(R, C)` by applying `MvPolyZ.eval C (assignXYZ C a b c)`!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; funext k
    have h := congrArg (MvPolyZ.eval C (assignXYZ C a b c)) (hId_add_assoc k)
    simp only [eval_polyWittAdd_subst, eval_assignXYZ_varX, eval_assignXYZ_varY, eval_assignXYZ_varZ] at h
    exact h
  · intro a b; funext k
    have h := congrArg (MvPolyZ.eval C (assignXYZ C a b (fun _ => C.zero))) (hId_add_comm k)
    simp only [eval_polyWittAdd_subst, eval_assignXYZ_varX, eval_assignXYZ_varY] at h
    exact h
  · intro a; funext k
    have h := congrArg (MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero))) (hId_zero_add k)
    rw [eval_polyWittAdd_subst] at h
    have hz : (fun j => MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero)) (polyWittZero mvPolyZCommRing j))
        = polyWittZero C := funext fun _ => (mvPolyZ_eval_is_ring_hom C _).1
    have hx : (fun j => MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero)) (varX j))
        = a := funext fun j => eval_assignXYZ_varX C _ _ _ j
    rw [hz, hx, eval_assignXYZ_varX] at h
    exact h
  · intro a; funext k
    have h := congrArg (MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero))) (hId_left_neg k)
    rw [eval_polyWittAdd_subst] at h
    have hneg : (fun j => MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero)) (polyWittNeg mvPolyZCommRing p hp varX j))
        = polyWittNeg C p hp a := by
      funext j; rw [eval_polyWittNeg_subst]
      have hx : (fun i => MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero)) (varX i)) = a :=
        funext fun i => eval_assignXYZ_varX C _ _ _ i
      rw [hx]
    have hx : (fun j => MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero)) (varX j)) = a :=
      funext fun j => eval_assignXYZ_varX C _ _ _ j
    rw [hneg, hx] at h
    exact h.trans (mvPolyZ_eval_is_ring_hom C _).1
  · intro a b c; funext k
    have h := congrArg (MvPolyZ.eval C (assignXYZ C a b c)) (hId_mul_assoc k)
    simp only [eval_polyWittMul_subst, eval_assignXYZ_varX, eval_assignXYZ_varY, eval_assignXYZ_varZ] at h
    exact h
  · intro a b; funext k
    have h := congrArg (MvPolyZ.eval C (assignXYZ C a b (fun _ => C.zero))) (hId_mul_comm k)
    simp only [eval_polyWittMul_subst, eval_assignXYZ_varX, eval_assignXYZ_varY] at h
    exact h
  · intro a; funext k
    have h := congrArg (MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero))) (hId_one_mul k)
    rw [eval_polyWittMul_subst] at h
    have hone : (fun j => MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero)) (polyWittOne mvPolyZCommRing j))
        = polyWittOne C := by
      funext j; unfold polyWittOne; split
      · exact (mvPolyZ_eval_is_ring_hom C _).2.1
      · exact (mvPolyZ_eval_is_ring_hom C _).1
    have hx : (fun j => MvPolyZ.eval C (assignXYZ C a (fun _ => C.zero) (fun _ => C.zero)) (varX j)) = a :=
      funext fun j => eval_assignXYZ_varX C _ _ _ j
    rw [hone, hx, eval_assignXYZ_varX] at h
    exact h
  · intro a b c; funext k
    have h := congrArg (MvPolyZ.eval C (assignXYZ C a b c)) (hId_mul_add k)
    simp only [eval_polyWittAdd_subst, eval_polyWittMul_subst, eval_assignXYZ_varX, eval_assignXYZ_varY, eval_assignXYZ_varZ] at h
    exact h

/-! ### Part 7: Independent Polynomial Ring Laws on `W_{p,n}(F_p)` Match `WittNFp` Identically! -/

/-- Standard commutative unital ring structure on `Int`. -/
def intCommRing : CommRingStruct Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add

/-- Standard commutative unital ring structure on `F_p = Fin p` for any prime `p`. -/
def fpCommRing (p : Nat) (hp : IsPrime p) : CommRingStruct (Fin p) where
  zero := ⟨0, hp.pos⟩
  one := ⟨1 % p, Nat.mod_lt 1 hp.pos⟩
  add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ hp.pos⟩
  neg := fun a => ⟨(p - a.val) % p, Nat.mod_lt _ hp.pos⟩
  mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ hp.pos⟩
  add_assoc := fun a b c => Fin.ext (by dsimp only; simp [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  add_comm := fun a b => Fin.ext (by dsimp only; rw [Nat.add_comm])
  zero_add := fun a => Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_left_neg := fun a => Fin.ext (by
    dsimp only; rw [Nat.mod_add_mod]
    have hlt := a.isLt
    have : p - a.val + a.val = p := by omega
    rw [this, Nat.mod_self])
  mul_assoc := fun a b c => Fin.ext (by dsimp only; simp [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
  mul_comm := fun a b => Fin.ext (by dsimp only; rw [Nat.mul_comm])
  one_mul := fun a => Fin.ext (by dsimp only; rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt])
  mul_add := fun a b c => Fin.ext (by dsimp only; simp [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add])

/-- Canonical reduction homomorphism `Z ↠ F_p`. -/
def intToFp {p : Nat} (hp : IsPrime p) (z : Int) : Fin p :=
  ⟨(((z % (p : Int)) + (p : Int)) % (p : Int)).toNat % p, Nat.mod_lt _ hp.pos⟩

theorem intToFp_val_int_dvd {p : Nat} (hp : IsPrime p) (z : Int) :
    (p : Int) ∣ (((intToFp hp z).val : Int) - z) := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hnn : 0 ≤ (z % (p : Int) + (p : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
  have hlt : (z % (p : Int) + (p : Int)) % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ hp_pos
  have hto : (((z % (p : Int) + (p : Int)) % (p : Int)).toNat : Int)
      = (z % (p : Int) + (p : Int)) % (p : Int) := Int.toNat_of_nonneg hnn
  have hnoop : (((z % (p : Int) + (p : Int)) % (p : Int)).toNat % p)
      = ((z % (p : Int) + (p : Int)) % (p : Int)).toNat := Nat.mod_eq_of_lt (by omega)
  change (p : Int) ∣ ((((((z % (p : Int) + (p : Int)) % (p : Int)).toNat % p) : Nat) : Int) - z)
  rw [hnoop, hto]
  have hqp : (z % (p : Int) + (p : Int)) % (p : Int) = z % (p : Int) := by
    have h1 : z % (p : Int) + (p : Int) = z % (p : Int) + (p : Int) * 1 := by rw [Int.mul_one]
    rw [h1, Int.add_mul_emod_self_left, Int.emod_emod]
  rw [hqp]
  refine ⟨-(z / (p : Int)), ?_⟩
  have hdm := Int.mul_ediv_add_emod z (p : Int)
  rw [Int.mul_neg]; omega

theorem intToFp_of_fin {p : Nat} (hp : IsPrime p) (x : Fin p) :
    intToFp hp (x.val : Int) = x := by
  apply Fin.ext
  have hd := intToFp_val_int_dvd hp (x.val : Int)
  have hmeq := nat_mod_eq_of_int_dvd hd
  rw [Nat.mod_eq_of_lt (intToFp hp (x.val : Int)).isLt, Nat.mod_eq_of_lt x.isLt] at hmeq
  exact hmeq

theorem intToFp_is_ring_hom {p : Nat} (hp : IsPrime p) :
    let F := fpCommRing p hp
    (intToFp hp 0 = F.zero) ∧
    (intToFp hp 1 = F.one) ∧
    (∀ x y, intToFp hp (x + y) = F.add (intToFp hp x) (intToFp hp y)) ∧
    (∀ x, intToFp hp (-x) = F.neg (intToFp hp x)) ∧
    (∀ x y, intToFp hp (x * y) = F.mul (intToFp hp x) (intToFp hp y)) := by
  have heq_of_dvd : ∀ (a b : Fin p), (p : Int) ∣ ((a.val : Int) - (b.val : Int)) → a = b := by
    intro a b h
    apply Fin.ext
    have := nat_mod_eq_of_int_dvd h
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact intToFp_of_fin hp ⟨0, hp.pos⟩
  · apply heq_of_dvd
    have h1 := intToFp_val_int_dvd hp 1
    have h2 := int_dvd_mod_sub p 1
    have hs := Int.dvd_sub h1 h2
    rw [Int.natCast_one] at hs
    have heq : (((intToFp hp 1).val : Int) - 1) - (((1 % p : Nat) : Int) - 1)
        = ((intToFp hp 1).val : Int) - ((1 % p : Nat) : Int) := by omega
    rw [heq] at hs; exact hs
  · intro x y; apply heq_of_dvd
    have hx := intToFp_val_int_dvd hp x
    have hy := intToFp_val_int_dvd hp y
    have hxy := intToFp_val_int_dvd hp (x + y)
    have hmod := int_dvd_mod_sub p ((intToFp hp x).val + (intToFp hp y).val)
    have h1 := Int.dvd_sub hxy (Int.dvd_add hx hy)
    have h2 := Int.dvd_sub h1 hmod
    have heq : ((((intToFp hp (x + y)).val : Int) - (x + y))
                - ((((intToFp hp x).val : Int) - x) + (((intToFp hp y).val : Int) - y)))
               - (((((intToFp hp x).val + (intToFp hp y).val) % p : Nat) : Int)
                  - (((intToFp hp x).val + (intToFp hp y).val : Nat) : Int))
        = ((intToFp hp (x + y)).val : Int) - ((((intToFp hp x).val + (intToFp hp y).val) % p : Nat) : Int) := by
      simp only [Int.natCast_add]; omega
    rw [heq] at h2; exact h2
  · intro x; apply heq_of_dvd
    have hx := intToFp_val_int_dvd hp x
    have hnx := intToFp_val_int_dvd hp (-x)
    have hmod := int_dvd_mod_sub p (p - (intToFp hp x).val)
    have h1 := Int.dvd_add hnx hx
    have h2 := Int.dvd_sub h1 hmod
    have hp_self : (p : Int) ∣ (p : Int) := ⟨1, by omega⟩
    have h3 := Int.dvd_sub h2 hp_self
    have hlt := (intToFp hp x).isLt
    have hcast_sub : ((p - (intToFp hp x).val : Nat) : Int) = (p : Int) - ((intToFp hp x).val : Int) := by omega
    have heq : (((((intToFp hp (-x)).val : Int) - (-x)) + (((intToFp hp x).val : Int) - x))
                - ((((p - (intToFp hp x).val) % p : Nat) : Int) - ((p - (intToFp hp x).val : Nat) : Int)))
               - (p : Int)
        = ((intToFp hp (-x)).val : Int) - (((p - (intToFp hp x).val) % p : Nat) : Int) := by
      rw [hcast_sub]; omega
    rw [heq] at h3; exact h3
  · intro x y; apply heq_of_dvd
    have hx := intToFp_val_int_dvd hp x
    have hy := intToFp_val_int_dvd hp y
    have hxy := intToFp_val_int_dvd hp (x * y)
    have hmod := int_dvd_mod_sub p ((intToFp hp x).val * (intToFp hp y).val)
    have hmul_d : (p : Int) ∣ (((intToFp hp x).val : Int) * ((intToFp hp y).val : Int) - x * y) := by
      have h1 : (p : Int) ∣ (((intToFp hp x).val : Int) - x) * ((intToFp hp y).val : Int) := by
        rcases hx with ⟨k, hk⟩; exact ⟨k * ((intToFp hp y).val : Int), by rw [hk, Int.mul_assoc]⟩
      have h2 : (p : Int) ∣ x * (((intToFp hp y).val : Int) - y) := by
        rcases hy with ⟨k, hk⟩; exact ⟨x * k, by rw [hk, ← Int.mul_assoc, Int.mul_comm x (p : Int), Int.mul_assoc]⟩
      have hs := Int.dvd_add h1 h2
      have heq : (((intToFp hp x).val : Int) - x) * ((intToFp hp y).val : Int)
                 + x * (((intToFp hp y).val : Int) - y)
          = ((intToFp hp x).val : Int) * ((intToFp hp y).val : Int) - x * y := by
        rw [Int.sub_mul, Int.mul_sub]; omega
      rw [heq] at hs; exact hs
    have h1 := Int.dvd_sub hxy hmul_d
    have h2 := Int.dvd_sub h1 hmod
    have heq : ((((intToFp hp (x * y)).val : Int) - x * y)
                - (((intToFp hp x).val : Int) * ((intToFp hp y).val : Int) - x * y))
               - (((((intToFp hp x).val * (intToFp hp y).val) % p : Nat) : Int)
                  - (((intToFp hp x).val * (intToFp hp y).val : Nat) : Int))
        = ((intToFp hp (x * y)).val : Int) - ((((intToFp hp x).val * (intToFp hp y).val) % p : Nat) : Int) := by
      simp only [Int.natCast_mul]; omega
    rw [heq] at h2; exact h2

/-- Evaluation in `F_p` equals `intToFp` of evaluation in `Z`! -/
theorem eval_fp_eq_intToFp_eval_int {p : Nat} (hp : IsPrime p) (valZ : Nat → Int) (f : MvPolyZ) :
    MvPolyZ.eval (fpCommRing p hp) (fun q => intToFp hp (valZ q)) f
    = intToFp hp (MvPolyZ.eval intCommRing valZ f) := by
  let F := fpCommRing p hp
  have ⟨h0, h1, hadd, hneg, hmul⟩ := intToFp_is_ring_hom hp
  have hns : ∀ (n : Nat) (x : Int), F.nsmul n (intToFp hp x) = intToFp hp (intCommRing.nsmul n x) := by
    intro n x; induction n with
    | zero => exact h0.symm
    | succ n ih => rw [F.nsmul_succ, ih, ← hadd]; rfl
  have hzs : ∀ (z : Int) (x : Int), F.zsmul z (intToFp hp x) = intToFp hp (intCommRing.zsmul z x) := by
    intro z x; cases z with
    | ofNat n => exact hns n x
    | negSucc n => change F.neg (F.nsmul (n + 1) _) = _; rw [hns, ← hneg]; rfl
  have hrp : ∀ (x : Int) (n : Nat), F.rpow (intToFp hp x) n = intToFp hp (intCommRing.rpow x n) := by
    intro x n; induction n with
    | zero => exact h1.symm
    | succ n ih => rw [F.rpow_succ, ih, ← hmul]; rfl
  have hmon : ∀ m k : Nat,
      evalMonomUpTo F (fun q => intToFp hp (valZ q)) m k = intToFp hp (evalMonomUpTo intCommRing valZ m k) := by
    intro m k; induction k with
    | zero => exact h1.symm
    | succ k ih =>
      unfold evalMonomUpTo
      by_cases hp' : isPrimeBool (k + 1) = true
      · simp only [hp', ↓reduceIte, ih, hrp]; exact (hmul _ _).symm
      · simp only [hp', Bool.false_eq_true, ↓reduceIte, ih]
  have hsum : ∀ (n : Nat) (G : Nat → Int),
      F.sumC n (fun i => intToFp hp (G i)) = intToFp hp (intCommRing.sumC n G) := by
    intro n G; induction n with
    | zero => exact h0.symm
    | succ n ih => simp only [CommRingStruct.sumC, ih]; exact (hadd _ _).symm
  rcases f.has_bound with ⟨B, hB⟩
  rw [MvPolyZ.eval_eq_evalUpTo F _ f hB, MvPolyZ.eval_eq_evalUpTo intCommRing _ f hB]
  unfold evalUpTo
  rw [← hsum]
  apply F.sumC_congr; intro m _
  unfold evalMonom; rw [hmon m m, hzs]

/-- Independent universal-polynomial ring operations on `WittNFp p n = Fin n -> Fin p`!
    Defined DIRECTLY by evaluating `wittAddPoly`, `wittNegPoly`, `wittMulPoly` in `F_p`
    (zero reliance on `wittNTheta` or `wittNThetaInv`!). -/
def padFinToSeq {p n : Nat} (hp : IsPrime p) (a : WittNFp p n) : Nat → Fin p :=
  fun k => if hlt : k < n then a ⟨k, hlt⟩ else ⟨0, hp.pos⟩

noncomputable def WittNFp.polyAdd {p n : Nat} (hp : IsPrime p) (a b : WittNFp p n) : WittNFp p n :=
  fun j => polyWittAdd (fpCommRing p hp) p hp (padFinToSeq hp a) (padFinToSeq hp b) j.val

noncomputable def WittNFp.polyNeg {p n : Nat} (hp : IsPrime p) (a : WittNFp p n) : WittNFp p n :=
  fun j => polyWittNeg (fpCommRing p hp) p hp (padFinToSeq hp a) j.val

noncomputable def WittNFp.polyMul {p n : Nat} (hp : IsPrime p) (a b : WittNFp p n) : WittNFp p n :=
  fun j => polyWittMul (fpCommRing p hp) p hp (padFinToSeq hp a) (padFinToSeq hp b) j.val

/-- Helper: `intCommRing` ghost formula agrees with `wittNGhostNat` on `a : WittNFp p (k + 1)`! -/
theorem commGhost_int_eq_wittNGhostNat (p : Nat) :
    ∀ (k : Nat) (a : WittNFp p (k + 1)) (lift : Nat → Int),
      (∀ j : Fin (k + 1), lift j.val = (a j).val) →
      commGhost intCommRing p lift k = (wittNGhostNat p (k + 1) a : Int) := by
  have hns : ∀ (n : Nat) (x : Int), intCommRing.nsmul n x = (n : Int) * x := by
    intro n x; induction n with
    | zero => simp [CommRingStruct.nsmul, ringNsmul, intCommRing]
    | succ n ih =>
      change intCommRing.nsmul n x + x = _
      rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
  have hrp : ∀ (x : Int) (n : Nat), intCommRing.rpow x n = x ^ n := by
    intro x n; induction n with
    | zero => simp [CommRingStruct.rpow, ringRpow, intCommRing]
    | succ n ih => change intCommRing.rpow x n * x = _; rw [ih, Int.pow_succ]
  have hsum : ∀ (m : Nat) (F : Nat → Int), intCommRing.sumC m F = sumInt m F := by
    intro m F; induction m with
    | zero => rfl
    | succ m ih => change intCommRing.sumC m F + F m = _; rw [ih]; rfl
  intro k; induction k with
  | zero =>
    intro a lift hlift
    unfold commGhost; rw [hsum]
    simp only [sumInt, Nat.sub_self, Nat.pow_zero, hns, hrp, Int.zero_add, Int.natCast_one, Int.one_mul, Int.pow_one]
    rw [hlift ⟨0, by omega⟩]; rfl
  | succ k ih =>
    intro a lift hlift
    let aTail : WittNFp p (k + 1) := fun j => a ⟨j.val + 1, by omega⟩
    let liftTail : Nat → Int := fun j => lift (j + 1)
    have htail := ih aTail liftTail (fun j => hlift ⟨j.val + 1, by omega⟩)
    unfold commGhost at htail ⊢
    rw [hsum] at htail ⊢
    rw [sumInt_succ_shift]
    have h0 : intCommRing.nsmul (p ^ 0) (intCommRing.rpow (lift 0) (p ^ (k + 1 - 0)))
        = ((a ⟨0, by omega⟩).val : Int) ^ (p ^ (k + 1)) := by
      rw [hns, hrp, hlift ⟨0, by omega⟩]; simp
    have hrest :
        sumInt (k + 1) (fun j => intCommRing.nsmul (p ^ (j + 1)) (intCommRing.rpow (lift (j + 1)) (p ^ (k + 1 - (j + 1)))))
        = (p : Int) * sumInt (k + 1) (fun j => intCommRing.nsmul (p ^ j) (intCommRing.rpow (liftTail j) (p ^ (k - j)))) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro j _
      rw [hns, hns, hrp, hrp, Nat.succ_sub_succ_eq_sub, Nat.pow_succ, Nat.mul_comm, Int.natCast_mul, Int.mul_assoc]
    rw [h0, hrest, htail]
    change _ = (((a ⟨0, by omega⟩).val ^ (p ^ (k + 1)) + p * wittNGhostNat p (k + 1) aTail : Nat) : Int)
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]

/-- Iterated LTE on integers: if `p ∣ (x - y)`, then `p^(m + 1) ∣ (x^(p^m) - y^(p^m))`! -/
theorem int_lte_iter {p : Nat} (hp : IsPrime p) {x y : Int} (h : (p : Int) ∣ (x - y)) :
    ∀ m : Nat, (p : Int) ^ (m + 1) ∣ (x ^ (p ^ m) - y ^ (p ^ m)) := by
  intro m; induction m with
  | zero => simpa [Nat.pow_zero, Nat.pow_one, Int.pow_one] using h
  | succ m ih =>
    have hstep := prime_pow_lift_congr hp (by omega) ih
    rw [← Int.pow_mul, ← Int.pow_mul, ← Nat.pow_succ] at hstep
    exact hstep

/-- Theorem 12D (Full Closure of Round 6 MEDIUM-1 — Independent Universal Witt Polynomials Agree
    Identically with `WittNFp` for ALL Primes `p` and ALL Lengths `n ≥ 1`):
    For EVERY prime `p` (including `p = 2`) and EVERY length `n ≥ 1`, evaluating the independent
    universal Witt polynomials `S_k, N_k, P_k` directly in `F_p` produces the EXACT SAME ring
    operations as `WittNFp.add/neg/mul` (`WittNFp.polyAdd = WittNFp.add`, etc.), so
    `Θ_n : W_{p,n}^{poly}(F_p) ≃ Z/p^nZ` is a genuine ring isomorphism for the independently
    defined universal Witt polynomial ring structure! -/
theorem wittN_poly_laws_agree_with_transported {p n : Nat} (hp : IsPrime p) :
    (∀ a b : WittNFp p n, WittNFp.polyAdd hp a b = WittNFp.add hp a b) ∧
    (∀ a : WittNFp p n, WittNFp.polyNeg hp a = WittNFp.neg hp a) ∧
    (∀ a b : WittNFp p n, WittNFp.polyMul hp a b = WittNFp.mul hp a b) := by
  rcases wittN_theta_bijection hp n with ⟨_, hLn⟩
  have hinj : ∀ x y : WittNFp p n, (wittNTheta hp x).val = (wittNTheta hp y).val → x = y := by
    intro x y h; rw [← hLn x, ← hLn y, Fin.ext h]
  rcases wittN_Fp_iso_ZMod_p_pow (n := n) hp with ⟨_, _, haddT, hmulT, _, _, _, hnegT, _⟩
  cases n with
  | zero =>
    refine ⟨fun a b => funext fun j => absurd j.isLt (by omega),
            fun a => funext fun j => absurd j.isLt (by omega),
            fun a b => funext fun j => absurd j.isLt (by omega)⟩
  | succ k =>
    -- Helper: if `sZ : Nat -> Int` reduces mod `p` to `sFp : WittNFp p (k + 1)`, then
    -- `p^(k+1) ∣ (wittNGhostNat p (k + 1) sFp - commGhost intCommRing p sZ k)`!
    have hns : ∀ (r : Nat) (x : Int), intCommRing.nsmul r x = (r : Int) * x := by
      intro r x; induction r with
      | zero => simp [CommRingStruct.nsmul, ringNsmul, intCommRing]
      | succ r ih => change intCommRing.nsmul r x + x = _; rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    have hrp : ∀ (x : Int) (r : Nat), intCommRing.rpow x r = x ^ r := by
      intro x r; induction r with
      | zero => simp [CommRingStruct.rpow, ringRpow, intCommRing]
      | succ r ih => change intCommRing.rpow x r * x = _; rw [ih, Int.pow_succ]
    have hsum : ∀ (r : Nat) (F : Nat → Int), intCommRing.sumC r F = sumInt r F := by
      intro r F; induction r with
      | zero => rfl
      | succ r ih => change intCommRing.sumC r F + F r = _; rw [ih]; rfl
    have hghost_mod_p_pow : ∀ (sFp : WittNFp p (k + 1)) (sZ : Nat → Int),
        (∀ j : Fin (k + 1), sFp j = intToFp hp (sZ j.val)) →
        ((p ^ (k + 1) : Nat) : Int) ∣ ((wittNGhostNat p (k + 1) sFp : Int) - commGhost intCommRing p sZ k) := by
      intro sFp sZ hred
      let liftS : Nat → Int := fun j => if hlt : j < k + 1 then ((sFp ⟨j, hlt⟩).val : Int) else 0
      rw [← commGhost_int_eq_wittNGhostNat p k sFp liftS (fun j => by simp [liftS, j.isLt])]
      unfold commGhost; rw [hsum, hsum, Int.sub_eq_add_neg, ← sumInt_neg_fn, ← sumInt_add]
      apply sumInt_dvd
      intro j hj
      have hd1 : (p : Int) ∣ (liftS j - sZ j) := by
        simp only [liftS, hj, ↓reduceDIte, hred ⟨j, hj⟩]
        exact intToFp_val_int_dvd hp (sZ j)
      have hlte := int_lte_iter hp hd1 (k - j)
      have hmul := Int.mul_dvd_mul_left ((p : Int) ^ j) hlte
      rw [← Int.pow_add, Int.mul_sub] at hmul
      have hexp : j + (k - j + 1) = k + 1 := by omega
      rw [hexp, ← Int.natCast_pow] at hmul
      rw [hns, hns, hrp, hrp]
      have heq : ((p ^ j : Nat) : Int) * liftS j ^ p ^ (k - j) + -(((p ^ j : Nat) : Int) * sZ j ^ p ^ (k - j))
          = (p : Int) ^ j * liftS j ^ p ^ (k - j) - (p : Int) ^ j * sZ j ^ p ^ (k - j) := by
        rw [Int.natCast_pow]; omega
      rw [heq]; exact hmul
    -- Lift any `a : WittNFp p (k + 1)` to `Nat -> Int`
    let liftZ (a : WittNFp p (k + 1)) : Nat → Int := fun j => if hlt : j < k + 1 then ((a ⟨j, hlt⟩).val : Int) else 0
    have hlift_red : ∀ (a : WittNFp p (k + 1)) (j : Nat), intToFp hp (liftZ a j) = padFinToSeq hp a j := by
      intro a j; unfold liftZ padFinToSeq
      by_cases hlt : j < k + 1
      · simp only [hlt, ↓reduceDIte, intToFp_of_fin]
      · simp only [hlt, ↓reduceDIte]; exact (intToFp_is_ring_hom hp).1
    have hassign_red : ∀ (a b : WittNFp p (k + 1)) (q : Nat),
        assignXYZ (fpCommRing p hp) (padFinToSeq hp a) (padFinToSeq hp b) (fun _ => (fpCommRing p hp).zero) q
        = intToFp hp (assignXYZ intCommRing (liftZ a) (liftZ b) (fun _ => 0) q) := by
      intro a b q; unfold assignXYZ
      cases findNthPrimeIdx q q with
      | none => exact (intToFp_is_ring_hom hp).1.symm
      | some idx =>
        by_cases h0 : idx % 3 = 0
        · simp [h0, hlift_red]
        · by_cases h1 : idx % 3 = 1
          · simp [h1, hlift_red]
          · simp [h0, h1, (intToFp_is_ring_hom hp).1.symm]
    refine ⟨?_, ?_, ?_⟩
    · -- (1) `WittNFp.polyAdd hp a b = WittNFp.add hp a b`
      intro a b; apply hinj
      rw [haddT]
      let σZ := assignXYZ intCommRing (liftZ a) (liftZ b) (fun _ => 0)
      let sZ : Nat → Int := fun j => MvPolyZ.eval intCommRing σZ (wittAddPoly p hp j)
      have hred : ∀ j : Fin (k + 1), WittNFp.polyAdd hp a b j = intToFp hp (sZ j.val) := by
        intro j; unfold WittNFp.polyAdd polyWittAdd
        rw [MvPolyZ.eval_congr_on_primes (fpCommRing p hp) (fun q _ => hassign_red a b q),
            eval_fp_eq_intToFp_eval_int hp σZ]
      have hd1 := hghost_mod_p_pow (WittNFp.polyAdd hp a b) sZ hred
      have hghost_sZ : commGhost intCommRing p sZ k
          = (wittNGhostNat p (k + 1) a : Int) + (wittNGhostNat p (k + 1) b : Int) := by
        have h1 : commGhost intCommRing p sZ k
            = MvPolyZ.eval intCommRing σZ ((mvPolyZFrobLiftRing p hp).rGhostMap (wittAddPoly p hp) k) := by
          rw [eval_rGhostMap intCommRing σZ hp]
        rw [h1, wittAddPoly_ghost p hp k, (mvPolyZ_eval_is_ring_hom intCommRing σZ).2.2.1,
            eval_rGhostMap intCommRing σZ hp, eval_rGhostMap intCommRing σZ hp]
        have hX : (fun j => MvPolyZ.eval intCommRing σZ (varX j)) = liftZ a :=
          funext fun j => eval_assignXYZ_varX intCommRing _ _ _ j
        have hY : (fun j => MvPolyZ.eval intCommRing σZ (varY j)) = liftZ b :=
          funext fun j => eval_assignXYZ_varY intCommRing _ _ _ j
        rw [hX, hY,
            commGhost_int_eq_wittNGhostNat p k a (liftZ a) (fun j => by simp [liftZ, j.isLt]),
            commGhost_int_eq_wittNGhostNat p k b (liftZ b) (fun j => by simp [liftZ, j.isLt])]; rfl
      rw [hghost_sZ] at hd1
      have hmeq := nat_mod_eq_of_int_dvd (by rw [← Int.natCast_add] at hd1; exact hd1)
      unfold wittNTheta; dsimp only
      rw [hmeq, Nat.mod_add_mod, Nat.add_mod_mod]
    · -- (2) `WittNFp.polyNeg hp a = WittNFp.neg hp a`
      intro a; apply hinj
      -- Prove `wittNTheta (polyNeg a) = (wittNTheta (neg a))` by showing `add (polyNeg a) a = zero`!
      have hsum_zero : ((wittNTheta hp (WittNFp.polyNeg hp a)).val + (wittNTheta hp a).val) % (p ^ (k + 1)) = 0 := by
        let σZ := assignXYZ intCommRing (liftZ a) (fun _ => 0) (fun _ => 0)
        let nZ : Nat → Int := fun j => MvPolyZ.eval intCommRing σZ (wittNegPoly p hp j)
        have hred : ∀ j : Fin (k + 1), WittNFp.polyNeg hp a j = intToFp hp (nZ j.val) := by
          intro j; unfold WittNFp.polyNeg polyWittNeg
          have hassign_n : ∀ q,
              assignXYZ (fpCommRing p hp) (padFinToSeq hp a) (fun _ => (fpCommRing p hp).zero) (fun _ => (fpCommRing p hp).zero) q
              = intToFp hp (σZ q) := by
            intro q; unfold σZ assignXYZ
            cases findNthPrimeIdx q q with
            | none => exact (intToFp_is_ring_hom hp).1.symm
            | some idx =>
              by_cases h0 : idx % 3 = 0
              · simp [h0, hlift_red]
              · by_cases h1 : idx % 3 = 1
                · simp [h1, (intToFp_is_ring_hom hp).1.symm]
                · simp [h0, h1, (intToFp_is_ring_hom hp).1.symm]
          rw [MvPolyZ.eval_congr_on_primes (fpCommRing p hp) (fun q _ => hassign_n q),
              eval_fp_eq_intToFp_eval_int hp σZ]
        have hd1 := hghost_mod_p_pow (WittNFp.polyNeg hp a) nZ hred
        have hghost_nZ : commGhost intCommRing p nZ k = -(wittNGhostNat p (k + 1) a : Int) := by
          have h1 : commGhost intCommRing p nZ k
              = MvPolyZ.eval intCommRing σZ ((mvPolyZFrobLiftRing p hp).rGhostMap (wittNegPoly p hp) k) := by
            rw [eval_rGhostMap intCommRing σZ hp]
          rw [h1, wittNegPoly_ghost p hp k, (mvPolyZ_eval_is_ring_hom intCommRing σZ).2.2.2.1,
              eval_rGhostMap intCommRing σZ hp]
          have hX : (fun j => MvPolyZ.eval intCommRing σZ (varX j)) = liftZ a :=
            funext fun j => eval_assignXYZ_varX intCommRing _ _ _ j
          rw [hX, commGhost_int_eq_wittNGhostNat p k a (liftZ a) (fun j => by simp [liftZ, j.isLt])]; rfl
        rw [hghost_nZ] at hd1
        have hmeq : (wittNGhostNat p (k + 1) (WittNFp.polyNeg hp a) + wittNGhostNat p (k + 1) a) % (p ^ (k + 1)) = 0 := by
          have hd2 : ((p ^ (k + 1) : Nat) : Int) ∣ (((wittNGhostNat p (k + 1) (WittNFp.polyNeg hp a) + wittNGhostNat p (k + 1) a : Nat) : Int) - (0 : Nat)) := by
            simpa [Int.natCast_add] using hd1
          simpa using nat_mod_eq_of_int_dvd hd2
        change ((wittNGhostNat p (k + 1) (WittNFp.polyNeg hp a) % p ^ (k + 1)) + (wittNGhostNat p (k + 1) a % p ^ (k + 1))) % p ^ (k + 1) = 0 % p ^ (k + 1)
        rw [Nat.mod_add_mod, Nat.add_mod_mod, hmeq, Nat.zero_mod]
      have hneg_val : (wittNTheta hp (WittNFp.neg hp a)).val = (p ^ (k + 1) - (wittNTheta hp a).val) % p ^ (k + 1) := by
        unfold WittNFp.neg; rw [(wittN_theta_bijection hp (k + 1)).1]
      rw [hneg_val]
      have hlt1 := (wittNTheta hp (WittNFp.polyNeg hp a)).isLt
      have hlt2 := (wittNTheta hp a).isLt
      change ((wittNTheta hp (WittNFp.polyNeg hp a)).val + (wittNTheta hp a).val) % p ^ (k + 1) = 0 % p ^ (k + 1) at hsum_zero
      rw [Nat.zero_mod] at hsum_zero
      by_cases ha0 : (wittNTheta hp a).val = 0
      · rw [ha0, Nat.add_zero, Nat.mod_eq_of_lt hlt1] at hsum_zero
        rw [ha0, Nat.sub_zero, Nat.mod_self, hsum_zero]
      · have hsub_lt : p ^ (k + 1) - (wittNTheta hp a).val < p ^ (k + 1) := by omega
        rw [Nat.mod_eq_of_lt hsub_lt]
        have hsum_pos : 0 < (wittNTheta hp (WittNFp.polyNeg hp a)).val + (wittNTheta hp a).val := by omega
        have hsum_lt2 : (wittNTheta hp (WittNFp.polyNeg hp a)).val + (wittNTheta hp a).val < 2 * p ^ (k + 1) := by omega
        rcases Nat.dvd_of_mod_eq_zero hsum_zero with ⟨t, ht⟩
        have ht1 : t = 1 := by
          by_cases ht0 : t = 0
          · rw [ht0, Nat.mul_zero] at ht; omega
          · by_cases ht2 : 2 ≤ t
            · have := Nat.mul_le_mul_left (p ^ (k + 1)) ht2; omega
            · omega
        rw [ht1, Nat.mul_one] at ht; omega
    · -- (3) `WittNFp.polyMul hp a b = WittNFp.mul hp a b`
      intro a b; apply hinj
      rw [hmulT]
      let σZ := assignXYZ intCommRing (liftZ a) (liftZ b) (fun _ => 0)
      let pZ : Nat → Int := fun j => MvPolyZ.eval intCommRing σZ (wittMulPoly p hp j)
      have hred : ∀ j : Fin (k + 1), WittNFp.polyMul hp a b j = intToFp hp (pZ j.val) := by
        intro j; unfold WittNFp.polyMul polyWittMul
        rw [MvPolyZ.eval_congr_on_primes (fpCommRing p hp) (fun q _ => hassign_red a b q),
            eval_fp_eq_intToFp_eval_int hp σZ]
      have hd1 := hghost_mod_p_pow (WittNFp.polyMul hp a b) pZ hred
      have hghost_pZ : commGhost intCommRing p pZ k
          = (wittNGhostNat p (k + 1) a : Int) * (wittNGhostNat p (k + 1) b : Int) := by
        have h1 : commGhost intCommRing p pZ k
            = MvPolyZ.eval intCommRing σZ ((mvPolyZFrobLiftRing p hp).rGhostMap (wittMulPoly p hp) k) := by
          rw [eval_rGhostMap intCommRing σZ hp]
        rw [h1, wittMulPoly_ghost p hp k, (mvPolyZ_eval_is_ring_hom intCommRing σZ).2.2.2.2.1,
            eval_rGhostMap intCommRing σZ hp, eval_rGhostMap intCommRing σZ hp]
        have hX : (fun j => MvPolyZ.eval intCommRing σZ (varX j)) = liftZ a :=
          funext fun j => eval_assignXYZ_varX intCommRing _ _ _ j
        have hY : (fun j => MvPolyZ.eval intCommRing σZ (varY j)) = liftZ b :=
          funext fun j => eval_assignXYZ_varY intCommRing _ _ _ j
        rw [hX, hY,
            commGhost_int_eq_wittNGhostNat p k a (liftZ a) (fun j => by simp [liftZ, j.isLt]),
            commGhost_int_eq_wittNGhostNat p k b (liftZ b) (fun j => by simp [liftZ, j.isLt])]; rfl
      rw [hghost_pZ] at hd1
      have hmeq := nat_mod_eq_of_int_dvd (by rw [← Int.natCast_mul] at hd1; exact hd1)
      unfold wittNTheta; dsimp only
      rw [hmeq, Nat.mod_mul_mod, Nat.mul_mod_mod]

end RuliadShtuka
