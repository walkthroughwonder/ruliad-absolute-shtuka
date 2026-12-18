/-
  RuliadShtuka/UniversalWittTorsion.lean
  General p-Torsion-Free Dwork Lemma & Explicit Length-2 Torsion Lift W_{p,2}(F_p) ≃ Z/p^2Z:
    - Theorem 6A (General p-Typical Dwork Lemma over ANY p-Torsion-Free Commutative Ring):
      Given ANY commutative unital ring R that is p-torsion-free and equipped with a ring
      endomorphism phi : R -> R lifting Frobenius (phi(x) ≡ x^p mod pR):
        1. General ring LTE: p^r ∣ (x - y) => p^(r+1) ∣ (x^p - y^p) (r ≥ 1),
        2. General Frobenius-power congruence: p^(k+1) ∣ (phi(x^(p^k)) - x^(p^(k+1))),
        3. General Dwork Soundness & Uniqueness: a ghost sequence w : Nat -> R arises from
           a UNIQUE Witt coordinate sequence a : Nat -> R iff p^(k+1) ∣ (w_{k+1} - phi(w_k)),
        4. Subring Closure of the phi-Dwork Filter: w + w', -w, w * w' all pass the filter.
      Witnessed concretely by `intFrobLiftRing` (Z, phi = id) and `dualIntFrobLiftRing`
      (Z[ε]/(ε^2), phi(a + bε) = a ≠ id). (Instantiating on multivariable polynomial rings
      Z[X_0,...,Y_0,...] to obtain universal Witt laws S_k, P_k is standard algebra.)
    - Theorem 6B & Corollary 6C (Explicit Length-2 Torsion Lift W_{p,2}(F_p) ≃ Z/p^2Z):
      Using the EXACT carry polynomial C_p(x, y) = ((x+y)^p - x^p - y^p)/p from Theorem 2B
      (and specializing the general char-p Witt product a0^p b1 + b0^p a1 to a0 b1 + b0 a1
      on F_p via Fermat's identity x^p = x in F_p):
        1. Constructs the explicit ring W_{p,2}(F_p) = Fin p × Fin p (for all primes incl. p = 2),
        2. Proves the Teichmuller map Theta(x_0, x_1) = (x_0^p + p * x_1) mod p^2 is a
           BIJECTIVE UNITAL RING ISOMORPHISM W_{p,2}(F_p) ≃ Z/p^2Z,
        3. Transports all commutative unital ring laws onto W_{p,2}(F_p) via Theta, and proves
           the mixed-characteristic lift p • 1_W = (0, 1) ≠ 0_W and p^2 • 1_W = 0_W.
-/
import RuliadShtuka.BigWittDwork

namespace RuliadShtuka

/-! ### Part A: General p-Typical Dwork Lemma over ANY p-Torsion-Free Ring (R, phi) -/

/-- Repeated addition `n • x` on any additive carrier `(zero, add)`. -/
def ringNsmul {R : Type} (zero : R) (add : R → R → R) : Nat → R → R
  | 0, _ => zero
  | n + 1, x => add (ringNsmul zero add n x) x

/-- Repeated multiplication `x^n` on any multiplicative carrier `(one, mul)`. -/
def ringRpow {R : Type} (one : R) (mul : R → R → R) (x : R) : Nat → R
  | 0 => one
  | n + 1 => mul (ringRpow one mul x n) x

/-- A commutative unital ring `R` that is `p`-torsion-free and equipped with a Frobenius lift
    `phi : R -> R` (`phi(x) ≡ x^p mod pR`), capturing multivariable integer polynomial rings
    `Z[X_0, ..., Y_0, ...]` where universal Witt polynomials live, as well as `Z` and `Z[ε]/(ε^2)`. -/
structure FrobLiftRing (R : Type) (p : Nat) where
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
  /-- Ring endomorphism `phi : R -> R`. -/
  phi : R → R
  phi_zero : phi zero = zero
  phi_one : phi one = one
  phi_add : ∀ a b, phi (add a b) = add (phi a) (phi b)
  phi_neg : ∀ a, phi (neg a) = neg (phi a)
  phi_mul : ∀ a b, phi (mul a b) = mul (phi a) (phi b)
  /-- `p`-torsion-freeness: `p • x = p • y → x = y`. -/
  p_torsion_free : ∀ x y : R,
    ringNsmul zero add p x = ringNsmul zero add p y → x = y
  /-- Frobenius lift property: `∃ c, phi(x) = x^p + p • c`. -/
  phi_lift : ∀ x : R,
    ∃ c : R, phi x = add (ringRpow one mul x p) (ringNsmul zero add p c)

namespace FrobLiftRing

variable {R : Type} {p : Nat} (A : FrobLiftRing R p)

def sub (a b : R) : R := A.add a (A.neg b)

def nsmul (n : Nat) (x : R) : R := ringNsmul A.zero A.add n x

def rpow (x : R) (n : Nat) : R := ringRpow A.one A.mul x n

theorem nsmul_zero (x : R) : A.nsmul 0 x = A.zero := rfl
theorem nsmul_succ (n : Nat) (x : R) : A.nsmul (n + 1) x = A.add (A.nsmul n x) x := rfl
theorem rpow_zero (x : R) : A.rpow x 0 = A.one := rfl
theorem rpow_succ (x : R) (n : Nat) : A.rpow x (n + 1) = A.mul (A.rpow x n) x := rfl

def sumR : Nat → (Nat → R) → R
  | 0, _ => A.zero
  | n + 1, f => A.add (sumR n f) (f n)

/-- Divisibility by `p^k` in `R`: `∃ c : R, x = nsmul (p^k) c`. -/
def PDvd (k : Nat) (x : R) : Prop :=
  ∃ c : R, x = A.nsmul (p ^ k) c

theorem add_zero (a : R) : A.add a A.zero = a := by rw [A.add_comm, A.zero_add]
theorem add_right_neg (a : R) : A.add a (A.neg a) = A.zero := by rw [A.add_comm, A.add_left_neg]
theorem mul_one (a : R) : A.mul a A.one = a := by rw [A.mul_comm, A.one_mul]

theorem add_mul (a b c : R) : A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.mul_add, A.mul_comm c a, A.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : A.mul a A.zero = A.zero := by
  apply A.add_left_cancel (a := A.mul a A.zero)
  rw [← A.mul_add, A.zero_add, A.add_zero]

theorem zero_mul (a : R) : A.mul A.zero a = A.zero := by rw [A.mul_comm, A.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : A.add a b = A.zero) : b = A.neg a := by
  apply A.add_left_cancel (a := a); rw [h, A.add_right_neg]

theorem neg_zero : A.neg A.zero = A.zero :=
  (A.neg_eq_of_add_eq_zero (A.zero_add A.zero)).symm

theorem neg_add (a b : R) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply Eq.symm
  apply A.neg_eq_of_add_eq_zero
  calc
    A.add (A.add a b) (A.add (A.neg a) (A.neg b))
        = A.add a (A.add b (A.add (A.neg a) (A.neg b))) := A.add_assoc _ _ _
    _ = A.add a (A.add (A.neg a) (A.add b (A.neg b))) := by
          congr 1; rw [← A.add_assoc, A.add_comm b (A.neg a), A.add_assoc]
    _ = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := (A.add_assoc _ _ _).symm
    _ = A.zero := by rw [A.add_right_neg, A.add_right_neg, A.zero_add]

theorem mul_neg (a b : R) : A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply A.neg_eq_of_add_eq_zero
  rw [← A.mul_add, A.add_right_neg, A.mul_zero]

theorem neg_mul (a b : R) : A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [A.mul_comm, A.mul_neg, A.mul_comm]

theorem sub_self (a : R) : A.sub a a = A.zero := A.add_right_neg a
theorem sub_add_cancel (a b : R) : A.add (A.sub a b) b = a := by
  unfold sub; rw [A.add_assoc, A.add_left_neg, A.add_zero]
theorem add_sub_cancel (a b : R) : A.sub (A.add a b) b = a := by
  unfold sub; rw [A.add_assoc, A.add_right_neg, A.add_zero]

theorem sub_sub_cancel_mid (a b c : R) : A.add (A.sub a b) (A.sub b c) = A.sub a c := by
  unfold sub
  rw [A.add_assoc, ← A.add_assoc (A.neg b) b, A.add_left_neg, A.zero_add]

theorem mul_sub (a b c : R) : A.mul a (A.sub b c) = A.sub (A.mul a b) (A.mul a c) := by
  unfold sub; rw [A.mul_add, A.mul_neg]

theorem sub_mul (a b c : R) : A.mul (A.sub a b) c = A.sub (A.mul a c) (A.mul b c) := by
  unfold sub; rw [A.add_mul, A.neg_mul]

theorem nsmul_zero_right (n : Nat) : A.nsmul n A.zero = A.zero := by
  induction n with | zero => rfl | succ n ih => rw [A.nsmul_succ, ih, A.zero_add]

theorem nsmul_add (m n : Nat) (x : R) : A.nsmul (m + n) x = A.add (A.nsmul m x) (A.nsmul n x) := by
  induction n with
  | zero => rw [Nat.add_zero, A.nsmul_zero, A.add_zero]
  | succ n ih =>
    have heq : m + (n + 1) = (m + n) + 1 := by omega
    rw [heq, A.nsmul_succ, A.nsmul_succ, ih, A.add_assoc]

theorem nsmul_add_right (n : Nat) (x y : R) :
    A.nsmul n (A.add x y) = A.add (A.nsmul n x) (A.nsmul n y) := by
  induction n with
  | zero => rw [A.nsmul_zero, A.nsmul_zero, A.nsmul_zero, A.zero_add]
  | succ n ih =>
    rw [A.nsmul_succ, A.nsmul_succ, A.nsmul_succ, ih]
    calc
      A.add (A.add (A.nsmul n x) (A.nsmul n y)) (A.add x y)
          = A.add (A.nsmul n x) (A.add (A.nsmul n y) (A.add x y)) := A.add_assoc _ _ _
      _ = A.add (A.nsmul n x) (A.add x (A.add (A.nsmul n y) y)) := by
            congr 1; rw [← A.add_assoc, A.add_comm (A.nsmul n y) x, A.add_assoc]
      _ = A.add (A.add (A.nsmul n x) x) (A.add (A.nsmul n y) y) := (A.add_assoc _ _ _).symm

theorem nsmul_neg (n : Nat) (x : R) : A.nsmul n (A.neg x) = A.neg (A.nsmul n x) := by
  induction n with
  | zero => rw [A.nsmul_zero, A.nsmul_zero, A.neg_zero]
  | succ n ih => rw [A.nsmul_succ, A.nsmul_succ, ih, A.neg_add]

theorem nsmul_mul (m n : Nat) (x : R) : A.nsmul (m * n) x = A.nsmul m (A.nsmul n x) := by
  induction m with
  | zero => rw [Nat.zero_mul, A.nsmul_zero, A.nsmul_zero]
  | succ m ih =>
    rw [Nat.succ_mul, A.nsmul_add, ih, A.nsmul_succ]

theorem nsmul_mul_left (n : Nat) (x y : R) : A.mul (A.nsmul n x) y = A.nsmul n (A.mul x y) := by
  induction n with
  | zero => rw [A.nsmul_zero, A.nsmul_zero, A.zero_mul]
  | succ n ih => rw [A.nsmul_succ, A.nsmul_succ, A.add_mul, ih]

theorem nsmul_mul_right (n : Nat) (x y : R) : A.mul x (A.nsmul n y) = A.nsmul n (A.mul x y) := by
  rw [A.mul_comm, A.nsmul_mul_left, A.mul_comm]

theorem phi_nsmul (n : Nat) (x : R) : A.phi (A.nsmul n x) = A.nsmul n (A.phi x) := by
  induction n with
  | zero => exact A.phi_zero
  | succ n ih => rw [A.nsmul_succ, A.nsmul_succ, A.phi_add, ih]

theorem phi_sub (a b : R) : A.phi (A.sub a b) = A.sub (A.phi a) (A.phi b) := by
  unfold sub; rw [A.phi_add, A.phi_neg]

theorem phi_rpow (x : R) : ∀ k : Nat, A.phi (A.rpow x k) = A.rpow (A.phi x) k := by
  intro k
  induction k with
  | zero => exact A.phi_one
  | succ k ih => rw [A.rpow_succ, A.rpow_succ, A.phi_mul, ih]

theorem rpow_add (x : R) (m : Nat) : ∀ n : Nat, A.rpow x (m + n) = A.mul (A.rpow x m) (A.rpow x n) := by
  intro n
  induction n with
  | zero => rw [Nat.add_zero, A.rpow_zero, A.mul_one]
  | succ n ih =>
    have heq : m + (n + 1) = (m + n) + 1 := by omega
    rw [heq, A.rpow_succ, A.rpow_succ, ih, A.mul_assoc]

theorem rpow_mul (x : R) (m : Nat) : ∀ k : Nat, A.rpow (A.rpow x m) k = A.rpow x (m * k) := by
  intro k
  induction k with
  | zero => rw [Nat.mul_zero, A.rpow_zero, A.rpow_zero]
  | succ k ih =>
    rw [A.rpow_succ, ih, Nat.mul_succ, A.rpow_add]

theorem mul_rpow (x y : R) : ∀ k : Nat, A.rpow (A.mul x y) k = A.mul (A.rpow x k) (A.rpow y k) := by
  intro k
  induction k with
  | zero => rw [A.rpow_zero, A.rpow_zero, A.rpow_zero, A.one_mul]
  | succ k ih =>
    rw [A.rpow_succ, A.rpow_succ, A.rpow_succ, ih]
    calc
      A.mul (A.mul (A.rpow x k) (A.rpow y k)) (A.mul x y)
          = A.mul (A.rpow x k) (A.mul (A.rpow y k) (A.mul x y)) := A.mul_assoc _ _ _
      _ = A.mul (A.rpow x k) (A.mul x (A.mul (A.rpow y k) y)) := by
            congr 1; rw [← A.mul_assoc, A.mul_comm (A.rpow y k) x, A.mul_assoc]
      _ = A.mul (A.mul (A.rpow x k) x) (A.mul (A.rpow y k) y) := (A.mul_assoc _ _ _).symm

theorem nsmul_rpow (m : Nat) (x : R) : ∀ k : Nat, A.rpow (A.nsmul m x) k = A.nsmul (m ^ k) (A.rpow x k) := by
  intro k
  induction k with
  | zero => rw [Nat.pow_zero, A.rpow_zero, A.rpow_zero, A.nsmul_succ, A.nsmul_zero, A.zero_add]
  | succ k ih =>
    rw [A.rpow_succ, A.rpow_succ, ih, A.nsmul_mul_left, A.nsmul_mul_right, ← A.nsmul_mul, Nat.pow_succ, Nat.mul_comm (m ^ k) m]

theorem p_pow_torsion_free : ∀ (k : Nat) (x y : R), A.nsmul (p ^ k) x = A.nsmul (p ^ k) y → x = y := by
  intro k
  induction k with
  | zero =>
    intro x y h
    rw [Nat.pow_zero, A.nsmul_succ, A.nsmul_zero, A.zero_add, A.nsmul_succ, A.nsmul_zero, A.zero_add] at h
    exact h
  | succ k ih =>
    intro x y h
    rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, A.nsmul_mul, A.nsmul_mul] at h
    exact ih x y (A.p_torsion_free _ _ h)

/-- Sum helpers over `R`. -/
theorem sumR_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    A.sumR n f = A.sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumR_add (n : Nat) (f g : Nat → R) :
    A.sumR n (fun i => A.add (f i) (g i)) = A.add (A.sumR n f) (A.sumR n g) := by
  induction n with
  | zero => simp [sumR, A.zero_add]
  | succ n ih =>
    simp only [sumR, ih]
    calc
      A.add (A.add (A.sumR n f) (A.sumR n g)) (A.add (f n) (g n))
          = A.add (A.sumR n f) (A.add (A.sumR n g) (A.add (f n) (g n))) := A.add_assoc _ _ _
      _ = A.add (A.sumR n f) (A.add (f n) (A.add (A.sumR n g) (g n))) := by
            congr 1; rw [← A.add_assoc, A.add_comm (A.sumR n g) (f n), A.add_assoc]
      _ = A.add (A.add (A.sumR n f) (f n)) (A.add (A.sumR n g) (g n)) := (A.add_assoc _ _ _).symm

theorem sumR_sub (n : Nat) (f g : Nat → R) :
    A.sumR n (fun i => A.sub (f i) (g i)) = A.sub (A.sumR n f) (A.sumR n g) := by
  induction n with
  | zero => simp [sumR, sub, A.neg_zero, A.zero_add]
  | succ n ih =>
    simp only [sumR]
    rw [ih]
    unfold sub
    rw [A.neg_add]
    calc
      A.add (A.add (A.sumR n f) (A.neg (A.sumR n g))) (A.add (f n) (A.neg (g n)))
          = A.add (A.sumR n f) (A.add (A.neg (A.sumR n g)) (A.add (f n) (A.neg (g n)))) := A.add_assoc _ _ _
      _ = A.add (A.sumR n f) (A.add (f n) (A.add (A.neg (A.sumR n g)) (A.neg (g n)))) := by
            congr 1; rw [← A.add_assoc, A.add_comm (A.neg (A.sumR n g)) (f n), A.add_assoc]
      _ = A.add (A.add (A.sumR n f) (f n)) (A.add (A.neg (A.sumR n g)) (A.neg (g n))) := (A.add_assoc _ _ _).symm

theorem sumR_mul_right (n : Nat) (c : R) (f : Nat → R) :
    A.sumR n (fun i => A.mul (f i) c) = A.mul (A.sumR n f) c := by
  induction n with
  | zero => simp [sumR, A.zero_mul]
  | succ n ih => simp only [sumR, ih, A.add_mul]

theorem sumR_succ_shift (n : Nat) (f : Nat → R) :
    A.sumR (n + 1) f = A.add (f 0) (A.sumR n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp [sumR, A.zero_add, A.add_zero]
  | succ n ih =>
    have h1 : A.sumR (n + 2) f = A.add (A.sumR (n + 1) f) (f (n + 1)) := rfl
    have h2 : A.sumR (n + 1) (fun i => f (i + 1)) = A.add (A.sumR n (fun i => f (i + 1))) (f (n + 1)) := rfl
    rw [h1, h2, ih, A.add_assoc]

theorem phi_sumR (n : Nat) (f : Nat → R) : A.phi (A.sumR n f) = A.sumR n (fun i => A.phi (f i)) := by
  induction n with
  | zero => exact A.phi_zero
  | succ n ih => simp only [sumR, A.phi_add, ih]

/-- `PDvd` arithmetic lemmas in `R`. -/
theorem pDvd_zero (k : Nat) : A.PDvd k A.zero := ⟨A.zero, (A.nsmul_zero_right _).symm⟩

theorem pDvd_add {k : Nat} {x y : R} (hx : A.PDvd k x) (hy : A.PDvd k y) : A.PDvd k (A.add x y) := by
  rcases hx with ⟨cx, rfl⟩; rcases hy with ⟨cy, rfl⟩
  exact ⟨A.add cx cy, (A.nsmul_add_right _ _ _).symm⟩

theorem pDvd_neg {k : Nat} {x : R} (hx : A.PDvd k x) : A.PDvd k (A.neg x) := by
  rcases hx with ⟨cx, rfl⟩; exact ⟨A.neg cx, (A.nsmul_neg _ _).symm⟩

theorem pDvd_sub {k : Nat} {x y : R} (hx : A.PDvd k x) (hy : A.PDvd k y) : A.PDvd k (A.sub x y) :=
  A.pDvd_add hx (A.pDvd_neg hy)

theorem pDvd_mul_left {k : Nat} (y : R) {x : R} (hx : A.PDvd k x) : A.PDvd k (A.mul y x) := by
  rcases hx with ⟨cx, rfl⟩; exact ⟨A.mul y cx, A.nsmul_mul_right _ _ _⟩

theorem pDvd_mul_right {k : Nat} (y : R) {x : R} (hx : A.PDvd k x) : A.PDvd k (A.mul x y) := by
  rcases hx with ⟨cx, rfl⟩; exact ⟨A.mul cx y, A.nsmul_mul_left _ _ _⟩

theorem pDvd_mono {j k : Nat} (hle : j ≤ k) {x : R} (hx : A.PDvd k x) : A.PDvd j x := by
  rcases hx with ⟨c, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  rw [hd, Nat.pow_add, A.nsmul_mul]
  exact ⟨A.nsmul (p ^ d) c, rfl⟩

theorem pDvd_sumR {k n : Nat} {f : Nat → R} (h : ∀ i, i < n → A.PDvd k (f i)) :
    A.PDvd k (A.sumR n f) := by
  induction n with
  | zero => exact A.pDvd_zero k
  | succ n ih => simp only [sumR]; exact A.pDvd_add (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- Binomial theorem in any commutative ring `R`. -/
theorem rpow_add_binom (a b : R) :
    ∀ n : Nat, A.rpow (A.add a b) n = A.sumR (n + 1) (fun k => A.nsmul (choose n k) (A.mul (A.rpow a k) (A.rpow b (n - k)))) := by
  intro n
  induction n with
  | zero =>
    rw [A.rpow_zero]
    simp only [sumR, choose, Nat.sub_self]
    rw [A.rpow_zero, A.rpow_zero, A.one_mul, A.nsmul_succ, A.nsmul_zero, A.zero_add, A.zero_add]
  | succ n ih =>
    rw [A.rpow_succ, ih, A.mul_add, ← A.sumR_mul_right, ← A.sumR_mul_right]
    have termA :
        A.sumR (n + 1) (fun k => A.mul (A.nsmul (choose n k) (A.mul (A.rpow a k) (A.rpow b (n - k)))) a)
        = A.add (A.sumR n (fun k => A.nsmul (choose n k) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))))
                (A.rpow a (n + 1)) := by
      have h1 : A.sumR (n + 1) (fun k => A.mul (A.nsmul (choose n k) (A.mul (A.rpow a k) (A.rpow b (n - k)))) a)
          = A.add (A.sumR n (fun k => A.mul (A.nsmul (choose n k) (A.mul (A.rpow a k) (A.rpow b (n - k)))) a))
                  (A.mul (A.nsmul (choose n n) (A.mul (A.rpow a n) (A.rpow b (n - n)))) a) := rfl
      rw [h1, choose_self, Nat.sub_self]
      have htop : A.mul (A.nsmul 1 (A.mul (A.rpow a n) (A.rpow b 0))) a = A.rpow a (n + 1) := by
        rw [A.rpow_zero, A.mul_one, A.nsmul_succ, A.nsmul_zero, A.zero_add, A.rpow_succ]
      rw [htop]
      congr 1
      apply A.sumR_congr
      intro k _
      rw [A.nsmul_mul_left]
      congr 1
      rw [A.mul_assoc, A.mul_comm (A.rpow b (n - k)) a, ← A.mul_assoc, ← A.rpow_succ]
    have termB :
        A.sumR (n + 1) (fun k => A.mul (A.nsmul (choose n k) (A.mul (A.rpow a k) (A.rpow b (n - k)))) b)
        = A.add (A.rpow b (n + 1))
                (A.sumR n (fun k => A.nsmul (choose n (k + 1)) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k))))) := by
      rw [A.sumR_succ_shift, choose_zero_right, Nat.sub_zero]
      have hbot : A.mul (A.nsmul 1 (A.mul (A.rpow a 0) (A.rpow b n))) b = A.rpow b (n + 1) := by
        rw [A.rpow_zero, A.one_mul, A.nsmul_succ, A.nsmul_zero, A.zero_add, A.rpow_succ]
      rw [hbot]
      congr 1
      apply A.sumR_congr
      intro k hk
      rw [A.nsmul_mul_left]
      congr 1
      rw [A.mul_assoc]
      have hsub : (n - (k + 1)) + 1 = n - k := by omega
      have hbpow : A.mul (A.rpow b (n - (k + 1))) b = A.rpow b (n - k) := by
        rw [← hsub, A.rpow_succ]
      rw [hbpow]
    have rhsSplit :
        A.sumR (n + 2) (fun k => A.nsmul (choose (n + 1) k) (A.mul (A.rpow a k) (A.rpow b (n + 1 - k))))
        = A.add (A.add (A.rpow b (n + 1))
                       (A.sumR n (fun k => A.nsmul (choose (n + 1) (k + 1)) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k))))))
                (A.rpow a (n + 1)) := by
      have h1 : A.sumR (n + 2) (fun k => A.nsmul (choose (n + 1) k) (A.mul (A.rpow a k) (A.rpow b (n + 1 - k))))
          = A.add (A.sumR (n + 1) (fun k => A.nsmul (choose (n + 1) k) (A.mul (A.rpow a k) (A.rpow b (n + 1 - k)))))
                  (A.nsmul (choose (n + 1) (n + 1)) (A.mul (A.rpow a (n + 1)) (A.rpow b (n + 1 - (n + 1))))) := rfl
      rw [h1, choose_self, Nat.sub_self]
      have htop : A.nsmul 1 (A.mul (A.rpow a (n + 1)) (A.rpow b 0)) = A.rpow a (n + 1) := by
        rw [A.rpow_zero, A.mul_one, A.nsmul_succ, A.nsmul_zero, A.zero_add]
      rw [htop, A.sumR_succ_shift, choose_zero_right, Nat.sub_zero]
      have hbot : A.nsmul 1 (A.mul (A.rpow a 0) (A.rpow b (n + 1))) = A.rpow b (n + 1) := by
        rw [A.rpow_zero, A.one_mul, A.nsmul_succ, A.nsmul_zero, A.zero_add]
      rw [hbot]
      congr 1; congr 1
      apply A.sumR_congr
      intro k _
      rw [Nat.succ_sub_succ_eq_sub]
    rw [termA, termB, rhsSplit]
    have hmid :
        A.add (A.sumR n (fun k => A.nsmul (choose n k) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))))
              (A.sumR n (fun k => A.nsmul (choose n (k + 1)) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))))
        = A.sumR n (fun k => A.nsmul (choose (n + 1) (k + 1)) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))) := by
      rw [← A.sumR_add]
      apply A.sumR_congr
      intro k _
      change _ = A.nsmul (choose n k + choose n (k + 1)) _
      rw [A.nsmul_add]
    calc
      A.add (A.add (A.sumR n (fun k => A.nsmul (choose n k) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k))))) (A.rpow a (n + 1)))
            (A.add (A.rpow b (n + 1)) (A.sumR n (fun k => A.nsmul (choose n (k + 1)) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k))))))
          = A.add (A.add (A.rpow b (n + 1))
                         (A.add (A.sumR n (fun k => A.nsmul (choose n k) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))))
                                (A.sumR n (fun k => A.nsmul (choose n (k + 1)) (A.mul (A.rpow a (k + 1)) (A.rpow b (n - k)))))))
                  (A.rpow a (n + 1)) := by
            -- Pure abelian-group 4-term rearrangement `(X + A) + (B + Y) = (B + (X + Y)) + A`
            have h4 : ∀ X Y U V : R, A.add (A.add X U) (A.add V Y) = A.add (A.add V (A.add X Y)) U := by
              intro X Y U V
              calc
                A.add (A.add X U) (A.add V Y)
                    = A.add X (A.add U (A.add V Y)) := A.add_assoc _ _ _
                _ = A.add X (A.add (A.add V Y) U) := by rw [A.add_comm U (A.add V Y)]
                _ = A.add (A.add X (A.add V Y)) U := (A.add_assoc _ _ _).symm
                _ = A.add (A.add V (A.add X Y)) U := by
                      congr 1; rw [← A.add_assoc, A.add_comm X V, A.add_assoc]
            exact h4 _ _ _ _
      _ = _ := by rw [hmid]

/-- Theorem 6A.1 (General Ring Congruence Lifting / LTE in ANY Commutative Ring `R`):
    If `p` is prime, `r ≥ 1`, and `p^r ∣ (x - y)` in `R`, then `p^(r + 1) ∣ (x^p - y^p)` in `R`. -/
theorem ring_lte {r : Nat} (hp : IsPrime p) (hr : 1 ≤ r) {x y : R}
    (h : A.PDvd r (A.sub x y)) : A.PDvd (r + 1) (A.sub (A.rpow x p) (A.rpow y p)) := by
  rcases h with ⟨c, hc⟩
  have hx : x = A.add y (A.nsmul (p ^ r) c) := by rw [← hc, A.add_comm, A.sub_add_cancel]
  rw [hx, A.rpow_add_binom y (A.nsmul (p ^ r) c) p]
  -- Split `k = 0` (`y^p`) and `k = p` (`(p^r c)^p`) from the binomial sum
  obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.1; omega⟩
  have hsplit : A.sumR (p + 1) (fun k => A.nsmul (choose p k) (A.mul (A.rpow y k) (A.rpow (A.nsmul (p ^ r) c) (p - k))))
      = A.add (A.add (A.rpow (A.nsmul (p ^ r) c) p)
                     (A.sumR (p - 1) (fun j => A.nsmul (choose p (j + 1)) (A.mul (A.rpow y (j + 1)) (A.rpow (A.nsmul (p ^ r) c) (p - (j + 1)))))))
              (A.rpow y p) := by
    have htop : A.sumR (p + 1) (fun k => A.nsmul (choose p k) (A.mul (A.rpow y k) (A.rpow (A.nsmul (p ^ r) c) (p - k))))
        = A.add (A.sumR p (fun k => A.nsmul (choose p k) (A.mul (A.rpow y k) (A.rpow (A.nsmul (p ^ r) c) (p - k)))))
                (A.nsmul (choose p p) (A.mul (A.rpow y p) (A.rpow (A.nsmul (p ^ r) c) (p - p)))) := rfl
    rw [htop, choose_self, Nat.sub_self]
    have hytop : A.nsmul 1 (A.mul (A.rpow y p) (A.rpow (A.nsmul (p ^ r) c) 0)) = A.rpow y p := by
      rw [A.rpow_zero, A.mul_one, A.nsmul_succ, A.nsmul_zero, A.zero_add]
    rw [hytop]
    have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
    have hsum_p :
        A.sumR p (fun k => A.nsmul (choose p k) (A.mul (A.rpow y k) (A.rpow (A.nsmul (p ^ r) c) (p - k))))
        = A.sumR ((p - 1) + 1) (fun k => A.nsmul (choose p k) (A.mul (A.rpow y k) (A.rpow (A.nsmul (p ^ r) c) (p - k)))) :=
      congrArg (fun n => A.sumR n _) hp_eq
    rw [hsum_p, A.sumR_succ_shift, choose_zero_right, Nat.sub_zero]
    have hcbot : A.nsmul 1 (A.mul (A.rpow y 0) (A.rpow (A.nsmul (p ^ r) c) p)) = A.rpow (A.nsmul (p ^ r) c) p := by
      rw [A.rpow_zero, A.one_mul, A.nsmul_succ, A.nsmul_zero, A.zero_add]
    rw [hcbot]
  rw [hsplit, A.add_sub_cancel]
  apply A.pDvd_add
  · -- `k = 0` term: `(p^r c)^p = p^(r*p) c^p` with `r + 1 ≤ r * p`
    rw [A.nsmul_rpow, ← Nat.pow_mul]
    have hle : r + 1 ≤ r * p := by have : r * 2 ≤ r * p := Nat.mul_le_mul_left r hp.1; omega
    exact A.pDvd_mono hle ⟨A.rpow c p, rfl⟩
  · -- Middle terms `1 ≤ j + 1 < p`: `p ∣ choose p (j + 1)` and `p^r ∣ (p^r c)^(p - (j+1))`
    apply A.pDvd_sumR
    intro j hj
    have hp2 := hp.1
    rcases prime_dvd_choose hp (k := j + 1) (by omega) (by omega) with ⟨u, hu⟩
    rw [hu, A.nsmul_mul, A.nsmul_rpow, A.nsmul_mul_right]
    rw [← A.nsmul_mul, ← A.nsmul_mul]
    have hexp_ge : r + 1 ≤ r * (p - (j + 1)) + 1 := by
      have : 1 ≤ p - (j + 1) := by omega
      have : r * 1 ≤ r * (p - (j + 1)) := Nat.mul_le_mul_left r this
      omega
    have hpow_fac : p * (u * (p ^ r) ^ (p - (j + 1))) = p ^ (r * (p - (j + 1)) + 1) * u := by
      rw [← Nat.pow_mul, Nat.pow_succ]
      calc
        p * (u * p ^ (r * (p - (j + 1))))
            = p * (p ^ (r * (p - (j + 1))) * u) := by rw [Nat.mul_comm u]
        _ = (p * p ^ (r * (p - (j + 1)))) * u := by rw [← Nat.mul_assoc]
        _ = p ^ (r * (p - (j + 1))) * p * u := by rw [Nat.mul_comm p]
    rw [Nat.mul_assoc, hpow_fac, A.nsmul_mul]
    exact A.pDvd_mono hexp_ge ⟨A.nsmul u _, rfl⟩

/-- Theorem 6A.2 (General Frobenius-Power Congruence in `(R, phi)`):
    `p^(k + 1) ∣ (phi(x^(p^k)) - x^(p^(k + 1)))` for every `x : R` and `k : Nat`. -/
theorem phi_rpow_prime_pow_congr (hp : IsPrime p) (x : R) :
    ∀ k : Nat, A.PDvd (k + 1) (A.sub (A.phi (A.rpow x (p ^ k))) (A.rpow x (p ^ (k + 1)))) := by
  intro k
  induction k with
  | zero =>
    rcases A.phi_lift x with ⟨c, hc⟩
    change A.phi x = A.add (A.rpow x p) (A.nsmul p c) at hc
    refine ⟨c, ?_⟩
    have h1 : A.rpow x (p ^ 0) = x := by rw [Nat.pow_zero, A.rpow_succ, A.rpow_zero, A.one_mul]
    have h2 : A.rpow x (p ^ 1) = A.rpow x p := by rw [Nat.pow_one]
    rw [h1, h2, Nat.pow_one]
    have hsub : A.sub (A.phi x) (A.rpow x p) = A.nsmul p c := by
      rw [hc, A.add_comm, A.add_sub_cancel]
    exact hsub
  | succ k ih =>
    have hstep := A.ring_lte hp (by omega) ih
    rw [← A.phi_rpow, A.rpow_mul, A.rpow_mul, ← Nat.pow_succ, ← Nat.pow_succ] at hstep
    exact hstep

/-- The `p`-typical ghost map `w_k(a) = ∑_{j=0}^{k} p^j * a_j^{p^{k - j}}` in `R`. -/
def rGhostMap (a : Nat → R) (k : Nat) : R :=
  A.sumR (k + 1) (fun j => A.nsmul (p ^ j) (A.rpow (a j) (p ^ (k - j))))

def rGhostProper (a : Nat → R) (k : Nat) : R :=
  A.sumR k (fun j => A.nsmul (p ^ j) (A.rpow (a j) (p ^ (k - j))))

theorem rGhostMap_split (a : Nat → R) (k : Nat) :
    A.rGhostMap a k = A.add (A.rGhostProper a k) (A.nsmul (p ^ k) (a k)) := by
  unfold rGhostMap rGhostProper
  simp only [sumR, Nat.sub_self, Nat.pow_zero]
  have h1 : A.rpow (a k) 1 = a k := by rw [A.rpow_succ, A.rpow_zero, A.one_mul]
  rw [h1]

/-- The General `phi`-Dwork Filter in `(R, phi)`: `p^(k + 1) ∣ (w_{k + 1} - phi(w_k))`. -/
def GeneralDworkFilter (w : Nat → R) : Prop :=
  ∀ k : Nat, A.PDvd (k + 1) (A.sub (w (k + 1)) (A.phi (w k)))

/-- Theorem 6A.3 (General Dwork Lemma over ANY `p`-Torsion-Free Ring `(R, phi)`):
    A ghost sequence `w : Nat -> R` arises from a Witt sequence `a : Nat -> R`
    (which is UNIQUE by `p`-torsion-freeness!) IF AND ONLY IF `w` satisfies `GeneralDworkFilter`! -/
theorem general_dwork_lemma (hp : IsPrime p) :
    -- (1) Soundness: every ghost sequence passes `GeneralDworkFilter`
    (∀ a : Nat → R, A.GeneralDworkFilter (A.rGhostMap a)) ∧
    -- (2) Injectivity: ghost map determines Witt coordinates uniquely
    (∀ a b : Nat → R, (∀ k, A.rGhostMap a k = A.rGhostMap b k) → ∀ k, a k = b k) ∧
    -- (3) Completeness: every `w ∈ GeneralDworkFilter` has a Witt preimage `a`
    (∀ w : Nat → R, A.GeneralDworkFilter w → ∃ a : Nat → R, ∀ k, A.rGhostMap a k = w k) ∧
    -- (4) Subring closure of `GeneralDworkFilter` (yielding universal integral Witt laws `S_k, P_k`!)
    (∀ u v : Nat → R, A.GeneralDworkFilter u → A.GeneralDworkFilter v →
      A.GeneralDworkFilter (fun k => A.add (u k) (v k)) ∧
      A.GeneralDworkFilter (fun k => A.neg (u k)) ∧
      A.GeneralDworkFilter (fun k => A.mul (u k) (v k))) := by
  -- Helper: `p^(k+1) ∣ (rGhostProper a (k+1) - phi(rGhostMap a k))` for ANY `a`!
  have hprop_congr : ∀ (a : Nat → R) (k : Nat),
      A.PDvd (k + 1) (A.sub (A.rGhostProper a (k + 1)) (A.phi (A.rGhostMap a k))) := by
    intro a k
    unfold rGhostProper rGhostMap
    rw [A.phi_sumR, ← A.sumR_sub]
    apply A.pDvd_sumR
    intro j hj
    rw [A.phi_nsmul]
    have hstep : k + 1 - j = (k - j) + 1 := by omega
    rw [hstep]
    have hdiff : A.sub (A.nsmul (p ^ j) (A.rpow (a j) (p ^ ((k - j) + 1))))
                       (A.nsmul (p ^ j) (A.phi (A.rpow (a j) (p ^ (k - j)))))
        = A.nsmul (p ^ j) (A.sub (A.rpow (a j) (p ^ ((k - j) + 1))) (A.phi (A.rpow (a j) (p ^ (k - j))))) := by
      unfold sub; rw [A.nsmul_add_right, A.nsmul_neg]
    rw [hdiff]
    have hneg_congr : A.PDvd ((k - j) + 1)
        (A.sub (A.rpow (a j) (p ^ ((k - j) + 1))) (A.phi (A.rpow (a j) (p ^ (k - j))))) := by
      have hc := A.pDvd_neg (A.phi_rpow_prime_pow_congr hp (a j) (k - j))
      have heq : A.neg (A.sub (A.phi (A.rpow (a j) (p ^ (k - j)))) (A.rpow (a j) (p ^ ((k - j) + 1))))
          = A.sub (A.rpow (a j) (p ^ ((k - j) + 1))) (A.phi (A.rpow (a j) (p ^ (k - j)))) := by
        unfold sub
        rw [A.neg_add, A.add_comm]
        have hnn : A.neg (A.neg (A.rpow (a j) (p ^ ((k - j) + 1)))) = A.rpow (a j) (p ^ ((k - j) + 1)) :=
          (A.neg_eq_of_add_eq_zero (A.add_left_neg _)).symm
        rw [hnn]
      rw [heq] at hc
      exact hc
    rcases hneg_congr with ⟨c, hc⟩
    rw [hc, ← A.nsmul_mul, ← Nat.pow_add]
    have hexp : j + ((k - j) + 1) = k + 1 := by omega
    rw [hexp]
    exact ⟨c, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Soundness
    intro a k
    rw [A.rGhostMap_split a (k + 1)]
    have hrearr : A.sub (A.add (A.rGhostProper a (k + 1)) (A.nsmul (p ^ (k + 1)) (a (k + 1))))
                        (A.phi (A.rGhostMap a k))
        = A.add (A.sub (A.rGhostProper a (k + 1)) (A.phi (A.rGhostMap a k)))
                (A.nsmul (p ^ (k + 1)) (a (k + 1))) := by
      unfold sub
      rw [A.add_assoc, A.add_comm (A.nsmul _ _) (A.neg _), ← A.add_assoc]
    rw [hrearr]
    exact A.pDvd_add (hprop_congr a k) ⟨a (k + 1), rfl⟩
  · -- (2) Injectivity
    intro a b h k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hk := h k
      rw [A.rGhostMap_split, A.rGhostMap_split] at hk
      have hprop : A.rGhostProper a k = A.rGhostProper b k := by
        unfold rGhostProper; apply A.sumR_congr; intro j hj; rw [ih j hj]
      rw [hprop] at hk
      exact A.p_pow_torsion_free k (a k) (b k) (A.add_left_cancel hk)
  · -- (3) Completeness: build finite prefixes `∀ N, ∃ a, ∀ k ≤ N, rGhostMap a k = w k`
    --     and combine via uniqueness into a global sequence `a : Nat -> R`!
    intro w hw
    have hprefix : ∀ N : Nat, ∃ a : Nat → R, ∀ k : Nat, k ≤ N → A.rGhostMap a k = w k := by
      intro N
      induction N with
      | zero =>
        refine ⟨fun _ => w 0, fun k hk => ?_⟩
        have : k = 0 := by omega
        subst this
        rw [A.rGhostMap_split]
        simp only [rGhostProper, sumR, Nat.pow_zero]
        rw [A.zero_add, A.nsmul_succ, A.nsmul_zero, A.zero_add]
      | succ N ih =>
        rcases ih with ⟨a, ha⟩
        have hstep1 : A.PDvd (N + 1) (A.sub (w (N + 1)) (A.phi (w N))) := hw N
        have hstep2 : A.PDvd (N + 1) (A.sub (A.rGhostProper a (N + 1)) (A.phi (w N))) := by
          rw [← ha N (Nat.le_refl N)]
          exact hprop_congr a N
        have hdiff : A.PDvd (N + 1) (A.sub (w (N + 1)) (A.rGhostProper a (N + 1))) := by
          have hsub := A.pDvd_sub hstep1 hstep2
          have heq : A.sub (A.sub (w (N + 1)) (A.phi (w N))) (A.sub (A.rGhostProper a (N + 1)) (A.phi (w N)))
              = A.sub (w (N + 1)) (A.rGhostProper a (N + 1)) := by
            unfold sub
            rw [A.neg_add]
            have hnn : A.neg (A.neg (A.phi (w N))) = A.phi (w N) :=
              (A.neg_eq_of_add_eq_zero (A.add_left_neg _)).symm
            rw [hnn, A.add_assoc, A.add_comm (A.neg (A.rGhostProper a (N + 1))) (A.phi (w N)),
                ← A.add_assoc (A.neg (A.phi (w N))) (A.phi (w N)), A.add_left_neg, A.zero_add]
          rw [heq] at hsub
          exact hsub
        rcases hdiff with ⟨aNext, haNext⟩
        let a' : Nat → R := fun j => if j = N + 1 then aNext else a j
        refine ⟨a', fun k hk => ?_⟩
        have hprop_eq : ∀ j : Nat, j ≤ N + 1 → A.rGhostProper a' j = A.rGhostProper a j := by
          intro j hj
          unfold rGhostProper
          apply A.sumR_congr
          intro i hi
          have hne : i ≠ N + 1 := by omega
          simp [a', hne]
        by_cases hkeq : k = N + 1
        · subst hkeq
          rw [A.rGhostMap_split, hprop_eq (N + 1) (Nat.le_refl _)]
          have ha'N : a' (N + 1) = aNext := by simp [a']
          rw [ha'N, ← haNext, A.add_comm, A.sub_add_cancel]
        · have hkle : k ≤ N := by omega
          rw [A.rGhostMap_split, hprop_eq k (by omega)]
          have ha'k : a' k = a k := by simp [a', hkeq]
          rw [ha'k, ← A.rGhostMap_split]
          exact ha k hkle
    -- Define global `aGlob k` by choosing a prefix of length `k` via `Classical.choose`
    let aGlob : Nat → R := fun k => Classical.choose (hprefix k) k
    -- Prefix uniqueness: any two sequences with identical ghosts up to `m` agree up to `m`
    have huniq : ∀ m : Nat, ∀ f g : Nat → R,
        (∀ i ≤ m, A.rGhostMap f i = A.rGhostMap g i) → ∀ i ≤ m, f i = g i := by
      intro m f g hfg i hi
      induction i using Nat.strongRecOn with
      | ind i ihi =>
        have hiEq := hfg i hi
        rw [A.rGhostMap_split, A.rGhostMap_split] at hiEq
        have hpEq : A.rGhostProper f i = A.rGhostProper g i := by
          unfold rGhostProper; apply A.sumR_congr; intro t ht; rw [ihi t ht (by omega)]
        rw [hpEq] at hiEq
        exact A.p_pow_torsion_free i (f i) (g i) (A.add_left_cancel hiEq)
    have hagree : ∀ N : Nat, ∀ a : Nat → R, (∀ k ≤ N, A.rGhostMap a k = w k) →
        ∀ k ≤ N, aGlob k = a k := by
      intro N a ha k hk
      let ak := Classical.choose (hprefix k)
      have hak : ∀ j ≤ k, A.rGhostMap ak j = w j := Classical.choose_spec (hprefix k)
      exact huniq k ak a (fun i hi => by rw [hak i hi, ha i (by omega)]) k (Nat.le_refl k)
    refine ⟨aGlob, fun k => ?_⟩
    rcases hprefix k with ⟨ak, hak⟩
    have hsame : A.rGhostMap aGlob k = A.rGhostMap ak k := by
      unfold rGhostMap
      apply A.sumR_congr
      intro j hj
      rw [hagree k ak hak j (by omega)]
    rw [hsame, hak k (Nat.le_refl k)]
  · -- (4) Subring closure of `GeneralDworkFilter`
    intro u v hu hv
    refine ⟨?_, ?_, ?_⟩
    · intro k
      rw [A.phi_add]
      have hrearr : A.sub (A.add (u (k + 1)) (v (k + 1))) (A.add (A.phi (u k)) (A.phi (v k)))
          = A.add (A.sub (u (k + 1)) (A.phi (u k))) (A.sub (v (k + 1)) (A.phi (v k))) := by
        unfold sub; rw [A.neg_add]
        calc
          A.add (A.add (u (k + 1)) (v (k + 1))) (A.add (A.neg (A.phi (u k))) (A.neg (A.phi (v k))))
              = A.add (u (k + 1)) (A.add (v (k + 1)) (A.add (A.neg (A.phi (u k))) (A.neg (A.phi (v k))))) := A.add_assoc _ _ _
          _ = A.add (u (k + 1)) (A.add (A.neg (A.phi (u k))) (A.add (v (k + 1)) (A.neg (A.phi (v k))))) := by
                congr 1; rw [← A.add_assoc, A.add_comm (v (k + 1)) (A.neg (A.phi (u k))), A.add_assoc]
          _ = _ := (A.add_assoc _ _ _).symm
      rw [hrearr]
      exact A.pDvd_add (hu k) (hv k)
    · intro k
      rw [A.phi_neg]
      have hrearr : A.sub (A.neg (u (k + 1))) (A.neg (A.phi (u k)))
          = A.neg (A.sub (u (k + 1)) (A.phi (u k))) := by
        unfold sub; rw [A.neg_add]
      rw [hrearr]
      exact A.pDvd_neg (hu k)
    · intro k
      rw [A.phi_mul]
      have hrearr : A.sub (A.mul (u (k + 1)) (v (k + 1))) (A.mul (A.phi (u k)) (A.phi (v k)))
          = A.add (A.mul (A.sub (u (k + 1)) (A.phi (u k))) (v (k + 1)))
                  (A.mul (A.phi (u k)) (A.sub (v (k + 1)) (A.phi (v k)))) := by
        rw [A.sub_mul, A.mul_sub, A.sub_sub_cancel_mid]
      rw [hrearr]
      exact A.pDvd_add (A.pDvd_mul_right _ (hu k)) (A.pDvd_mul_left _ (hv k))

end FrobLiftRing

/-- Concrete non-vacuous witness 1: `Z` with `phi = id` is a `FrobLiftRing Int p`. -/
def intFrobLiftRing (p : Nat) (hp : IsPrime p) : FrobLiftRing Int p where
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
  phi := id
  phi_zero := rfl
  phi_one := rfl
  phi_add := fun _ _ => rfl
  phi_neg := fun _ => rfl
  phi_mul := fun _ _ => rfl
  p_torsion_free := by
    intro x y h
    have hns : ∀ (n : Nat) (z : Int), ringNsmul (0 : Int) (· + ·) n z = (n : Int) * z := by
      intro n z; induction n with
      | zero => simp [ringNsmul]
      | succ n ih =>
        simp only [ringNsmul, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [hns, hns] at h
    have hp_nz : (p : Int) ≠ 0 := by have := hp.1; omega
    exact Int.eq_of_mul_eq_mul_left hp_nz h
  phi_lift := by
    intro x
    have hns : ∀ (n : Nat) (z : Int), ringNsmul (0 : Int) (· + ·) n z = (n : Int) * z := by
      intro n z; induction n with
      | zero => simp [ringNsmul]
      | succ n ih =>
        simp only [ringNsmul, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    have hrp : ∀ (n : Nat) (z : Int), ringRpow (1 : Int) (· * ·) z n = z ^ n := by
      intro n z; induction n with
      | zero => simp [ringRpow]
      | succ n ih => simp only [ringRpow, ih, Int.pow_succ]
    rcases fermat_int hp x with ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    rw [hrp, hns]
    simp only [id, Int.mul_neg]
    omega

/-- Concrete non-vacuous witness 2 (with genuinely non-trivial `phi ≠ id`!):
    Dual integers `Z[ε]/(ε^2) = Int × Int` with Frobenius lift `phi(a + bε) = a` (mapping `ε ↦ ε^p = 0`). -/
def dualIntFrobLiftRing (p : Nat) (hp : IsPrime p) : FrobLiftRing (Int × Int) p where
  zero := (0, 0)
  one := (1, 0)
  add := fun u v => (u.1 + v.1, u.2 + v.2)
  neg := fun u => (-u.1, -u.2)
  mul := fun u v => (u.1 * v.1, u.1 * v.2 + u.2 * v.1)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm := fun a b => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add := fun a => Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_left_neg := fun a => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  mul_assoc := fun a b c => by
    apply Prod.ext
    · exact Int.mul_assoc _ _ _
    · simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
  mul_comm := fun a b => by
    apply Prod.ext
    · exact Int.mul_comm _ _
    · rw [Int.add_comm, Int.mul_comm a.1 b.2, Int.mul_comm a.2 b.1]
  one_mul := fun a => by
    apply Prod.ext <;> simp
  mul_add := fun a b c => by
    apply Prod.ext
    · exact Int.mul_add _ _ _
    · simp only [Int.mul_add]; omega
  phi := fun u => (u.1, 0)
  phi_zero := rfl
  phi_one := rfl
  phi_add := fun _ _ => Prod.ext rfl (by simp)
  phi_neg := fun _ => Prod.ext rfl (by simp)
  phi_mul := fun _ _ => Prod.ext rfl (by simp)
  p_torsion_free := by
    intro x y h
    have hns : ∀ (n : Nat) (z : Int × Int),
        ringNsmul ((0 : Int), (0 : Int)) (fun u v => (u.1 + v.1, u.2 + v.2)) n z
          = ((n : Int) * z.1, (n : Int) * z.2) := by
      intro n z; induction n with
      | zero => simp [ringNsmul]
      | succ n ih =>
        simp only [ringNsmul, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [hns, hns] at h
    have hp_nz : (p : Int) ≠ 0 := by have := hp.1; omega
    have h1 : (p : Int) * x.1 = (p : Int) * y.1 := congrArg Prod.fst h
    have h2 : (p : Int) * x.2 = (p : Int) * y.2 := congrArg Prod.snd h
    exact Prod.ext (Int.eq_of_mul_eq_mul_left hp_nz h1) (Int.eq_of_mul_eq_mul_left hp_nz h2)
  phi_lift := by
    intro x
    have hns : ∀ (n : Nat) (z : Int × Int),
        ringNsmul ((0 : Int), (0 : Int)) (fun u v => (u.1 + v.1, u.2 + v.2)) n z
          = ((n : Int) * z.1, (n : Int) * z.2) := by
      intro n z; induction n with
      | zero => simp [ringNsmul]
      | succ n ih =>
        simp only [ringNsmul, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    have hrp : ∀ (n : Nat) (z : Int × Int),
        ringRpow ((1 : Int), (0 : Int)) (fun u v => (u.1 * v.1, u.1 * v.2 + u.2 * v.1)) z (n + 1)
          = (z.1 ^ (n + 1), ((n + 1 : Nat) : Int) * z.1 ^ n * z.2) := by
      intro n z; induction n with
      | zero => simp [ringRpow, Int.pow_one]
      | succ n ih =>
        have hstep :
            ringRpow ((1 : Int), (0 : Int)) (fun u v => (u.1 * v.1, u.1 * v.2 + u.2 * v.1)) z (n + 1 + 1)
            = let prev := ringRpow ((1 : Int), (0 : Int)) (fun u v => (u.1 * v.1, u.1 * v.2 + u.2 * v.1)) z (n + 1)
              (prev.1 * z.1, prev.1 * z.2 + prev.2 * z.1) := rfl
        rw [hstep, ih]
        dsimp only
        apply Prod.ext
        · simp only [Int.pow_succ]
        · dsimp only
          rw [Int.pow_succ]
          have h1 : ((n + 1 : Nat) : Int) * z.1 ^ n * z.2 * z.1
              = ((n + 1 : Nat) : Int) * (z.1 ^ n * z.1) * z.2 := by
            calc
              ((n + 1 : Nat) : Int) * z.1 ^ n * z.2 * z.1
                  = ((n + 1 : Nat) : Int) * z.1 ^ n * (z.2 * z.1) := by rw [Int.mul_assoc]
              _ = ((n + 1 : Nat) : Int) * z.1 ^ n * (z.1 * z.2) := by rw [Int.mul_comm z.2 z.1]
              _ = ((n + 1 : Nat) : Int) * (z.1 ^ n * z.1) * z.2 := by simp [Int.mul_assoc]
          rw [h1]
          have h2 : z.1 ^ n * z.1 * z.2 + ((n + 1 : Nat) : Int) * (z.1 ^ n * z.1) * z.2
              = (1 + ((n + 1 : Nat) : Int)) * (z.1 ^ n * z.1) * z.2 := by
            simp only [Int.add_mul, Int.one_mul]
          rw [h2]
          have h3 : (1 : Int) + ((n + 1 : Nat) : Int) = ((n + 2 : Nat) : Int) := by omega
          rw [h3]
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
    rcases fermat_int hp x.1 with ⟨c, hc⟩
    refine ⟨(-c, -(x.1 ^ m * x.2)), ?_⟩
    rw [hns]
    have hrp_p : ringRpow ((1 : Int), (0 : Int)) (fun u v => (u.1 * v.1, u.1 * v.2 + u.2 * v.1)) x p
        = (x.1 ^ p, (p : Int) * x.1 ^ m * x.2) := by
      conv => lhs; rw [hm]
      rw [hrp m x, ← hm]
    rw [hrp_p]
    apply Prod.ext
    · simp only [Int.mul_neg]; omega
    · simp only [Int.mul_neg, Int.mul_assoc]; omega

theorem intFrobLiftRing_dwork_witness (p : Nat) (hp : IsPrime p) (x : Int) :
    (intFrobLiftRing p hp).phi x = x ∧
    ∀ a : Nat → Int, (intFrobLiftRing p hp).GeneralDworkFilter ((intFrobLiftRing p hp).rGhostMap a) :=
  ⟨rfl, ((intFrobLiftRing p hp).general_dwork_lemma hp).1⟩

theorem dualIntFrobLiftRing_phi_nontrivial (p : Nat) (hp : IsPrime p) :
    (dualIntFrobLiftRing p hp).phi (0, 1) ≠ (0, 1) := by
  intro h
  have := congrArg Prod.snd h
  simp [dualIntFrobLiftRing] at this

/-! ### Part B: Explicit Torsion-Ring Construction `W_{p,2}(F_p) ≃ Z/p^2Z` via Carry Polynomial `C_p` -/

/-- Length-2 `p`-typical Witt vectors `W_{p,2}(F_p) = Fin p × Fin p` over the characteristic-`p`
    torsion field `F_p`, with addition governed by the EXACT observer carry polynomial `C_p`! -/
structure Witt2Fp (p : Nat) where
  x0 : Fin p
  x1 : Fin p

/-- Carry polynomial evaluated mod `p` on `Fin p` representatives:
    `C_p(a, b) mod p = (((a + b)^p - a^p - b^p) / p) mod p`. -/
def carryModP (p : Nat) (a b : Fin p) : Nat :=
  (carryP p (a.val : Int) (b.val : Int)).toNat % p

/-- Length-2 Witt addition over `F_p`: `(a0, a1) +_W (b0, b1) = (a0 + b0, a1 + b1 - C_p(a0, b0))`.
    Note: using standard Witt sign convention with Teichmuller lift `a0^p + p * a1`,
    `(a0^p + p a1) + (b0^p + p b1) = (a0 + b0)^p + p (a1 + b1 - C_p(a0, b0)) (mod p^2)`! -/
def Witt2Fp.add {p : Nat} (hp : IsPrime p) (a b : Witt2Fp p) : Witt2Fp p :=
  have hp_pos : 0 < p := hp.pos
  let s0 : Fin p := ⟨(a.x0.val + b.x0.val) % p, Nat.mod_lt _ hp_pos⟩
  let c : Nat := carryModP p a.x0 b.x0
  let s1 : Fin p := ⟨(a.x1.val + b.x1.val + (p - c % p)) % p, Nat.mod_lt _ hp_pos⟩
  ⟨s0, s1⟩

/-- Length-2 Witt multiplication over `F_p` (where `p = 0`, so the `p * a1 * b1` term vanishes!):
    `(a0, a1) *_W (b0, b1) = (a0 * b0, a0^p * b1 + b0^p * a1) = (a0 * b0, a0 * b1 + b0 * a1)`. -/
def Witt2Fp.mul {p : Nat} (hp : IsPrime p) (a b : Witt2Fp p) : Witt2Fp p :=
  have hp_pos : 0 < p := hp.pos
  ⟨⟨(a.x0.val * b.x0.val) % p, Nat.mod_lt _ hp_pos⟩,
   ⟨(a.x0.val * b.x1.val + b.x0.val * a.x1.val) % p, Nat.mod_lt _ hp_pos⟩⟩

def Witt2Fp.zero {p : Nat} (hp : IsPrime p) : Witt2Fp p := ⟨⟨0, hp.pos⟩, ⟨0, hp.pos⟩⟩
def Witt2Fp.one {p : Nat} (hp : IsPrime p) : Witt2Fp p := ⟨⟨1 % p, Nat.mod_lt 1 hp.pos⟩, ⟨0, hp.pos⟩⟩

/-- Teichmuller-lift isomorphism `Theta : W_{p,2}(F_p) -> Z/p^2Z`:
    `Theta(x_0, x_1) = (x_0^p + p * x_1) mod p^2`. -/
def witt2Theta {p : Nat} (hp : IsPrime p) (a : Witt2Fp p) : Fin (p * p) :=
  ⟨(a.x0.val ^ p + p * a.x1.val) % (p * p), Nat.mod_lt _ (Nat.mul_pos hp.pos hp.pos)⟩

/-- Constructive inverse `Theta^{-1} : Z/p^2Z -> W_{p,2}(F_p)`:
    `x_0 = n mod p`, `x_1 = ((n - (n mod p)^p) / p) mod p` (exact integer division via Fermat!). -/
def witt2ThetaInv {p : Nat} (hp : IsPrime p) (n : Fin (p * p)) : Witt2Fp p :=
  let r : Nat := n.val % p
  let diff : Int := (n.val : Int) - (r : Int) ^ p
  let q : Int := diff / (p : Int)
  let qMod : Nat := (((q % (p : Int)) + (p : Int)) % (p : Int)).toNat
  ⟨⟨r, Nat.mod_lt _ hp.pos⟩, ⟨qMod % p, Nat.mod_lt _ hp.pos⟩⟩

theorem carryP_nonneg {p : Nat} (hp : IsPrime p) {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ carryP p a b := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hspec := carryP_spec hp a b
  rw [int_add_pow_sub_endpoints a b hp.1] at hspec
  have hsum_nn : 0 ≤ sumInt (p - 1) (fun j => (choose p (j + 1) : Int) * a ^ (j + 1) * b ^ (p - (j + 1))) := by
    apply sumInt_nonneg
    intro j _
    have hpow_nn : ∀ (x : Int) (k : Nat), 0 ≤ x → 0 ≤ x ^ k := by
      intro x k hx; induction k with | zero => simp | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hx
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (hpow_nn a _ ha)) (hpow_nn b _ hb)
  by_cases h : 0 ≤ carryP p a b
  · exact h
  · exfalso
    have hneg : (p : Int) * carryP p a b < 0 := by
      have : 0 < (p : Int) * (-carryP p a b) := Int.mul_pos hp_pos (by omega)
      rw [Int.mul_neg] at this; omega
    omega

/-- Helper: `Int` congruence `m ∣ (x % m - x)` for all `m, x : Nat`. -/
theorem int_dvd_mod_sub (m x : Nat) : (m : Int) ∣ (((x % m : Nat) : Int) - (x : Int)) := by
  refine ⟨-((x / m : Nat) : Int), ?_⟩
  have hdm : m * (x / m) + x % m = x := Nat.div_add_mod x m
  have hcast : ((m * (x / m) + x % m : Nat) : Int) = (x : Int) := congrArg Nat.cast hdm
  rw [Int.natCast_add, Int.natCast_mul] at hcast
  rw [Int.mul_neg]
  omega

/-- Helper: `Int` congruence `p^2 ∣ (x - y)` on nonnegative integers implies `x % p^2 = y % p^2`. -/
theorem nat_mod_eq_of_int_dvd {m x y : Nat} (h : (m : Int) ∣ ((x : Int) - (y : Int))) :
    x % m = y % m := by
  rcases h with ⟨k, hk⟩
  have heq : (x : Int) = (y : Int) + (m : Int) * k := by omega
  have h1 : (x : Int) % (m : Int) = (y : Int) % (m : Int) := by
    rw [heq, Int.add_mul_emod_self_left]
  have h2 : ((x % m : Nat) : Int) = (x : Int) % (m : Int) := Int.natCast_emod x m
  have h3 : ((y % m : Nat) : Int) = (y : Int) % (m : Int) := Int.natCast_emod y m
  omega

/-- Theorem 6B (Explicit Torsion-Ring Witt Isomorphism `W_{p,2}(F_p) ≃ Z/p^2Z`):
    Over the characteristic-`p` torsion field `F_p` (where `p = 0` and the ghost map collapses),
    the length-2 Witt addition governed by the observer carry polynomial `C_p` and Witt
    multiplication give a BIJECTIVE UNITAL RING ISOMORPHISM `witt2Theta : W_{p,2}(F_p) ≃ Z/p^2Z`!
    Consequently, `W_{p,2}(F_p)` is a commutative unital ring reconstructing mixed-characteristic
    arithmetic `Z/p^2Z` directly from `F_p`. -/
theorem witt2_Fp_iso_ZMod_p_sq {p : Nat} (hp : IsPrime p) :
    -- 1. Preserves 0 and 1
    (witt2Theta hp (Witt2Fp.zero hp) = ⟨0, Nat.mul_pos hp.pos hp.pos⟩) ∧
    (witt2Theta hp (Witt2Fp.one hp) = ⟨1 % (p * p), Nat.mod_lt 1 (Nat.mul_pos hp.pos hp.pos)⟩) ∧
    -- 2. Preserves addition (precisely via the observer carry polynomial `C_p`!)
    (∀ a b : Witt2Fp p,
      (witt2Theta hp (Witt2Fp.add hp a b)).val
        = ((witt2Theta hp a).val + (witt2Theta hp b).val) % (p * p)) ∧
    -- 3. Preserves multiplication
    (∀ a b : Witt2Fp p,
      (witt2Theta hp (Witt2Fp.mul hp a b)).val
        = ((witt2Theta hp a).val * (witt2Theta hp b).val) % (p * p)) ∧
    -- 4. Bijection: `witt2Theta` and `witt2ThetaInv` are mutual two-sided inverses!
    (∀ n : Fin (p * p), witt2Theta hp (witt2ThetaInv hp n) = n) ∧
    (∀ a : Witt2Fp p, witt2ThetaInv hp (witt2Theta hp a) = a) := by
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
  have hp_sq_cast : ((p * p : Nat) : Int) = (p : Int) ^ 2 := by
    rw [Int.natCast_mul, Int.pow_succ, Int.pow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1a. Zero
    apply Fin.ext
    unfold witt2Theta Witt2Fp.zero
    have hp_nz : p ≠ 0 := by omega
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    simp [hm]
  · -- 1b. One
    apply Fin.ext
    unfold witt2Theta Witt2Fp.one
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.1
    simp [h1]
  · -- 2. Preserves addition: `((a0+b0)%p)^p + p*(a1+b1+(p - C_p%p))%p ≡ (a0^p + p*a1) + (b0^p + p*b1) (mod p^2)`
    intro a b
    unfold witt2Theta Witt2Fp.add
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    apply nat_mod_eq_of_int_dvd
    rw [hp_sq_cast]
    -- Part (i): `p^2 ∣ (((a0 + b0) % p)^p - (a0 + b0)^p)` by LTE!
    have hlte_sum : (p : Int) ^ 2 ∣
        ((((a.x0.val + b.x0.val) % p : Nat) : Int) ^ p - ((a.x0.val + b.x0.val : Nat) : Int) ^ p) := by
      have hmod_dvd : (p : Int) ^ 1 ∣
          ((((a.x0.val + b.x0.val) % p : Nat) : Int) - ((a.x0.val + b.x0.val : Nat) : Int)) := by
        rw [Int.pow_one]
        exact int_dvd_mod_sub p (a.x0.val + b.x0.val)
      exact prime_pow_lift_congr hp (by omega) hmod_dvd
    -- Part (ii): `p^2 ∣ p * (s1 - (a1 + b1 - C_p(a0, b0)))`
    have hc_nn : 0 ≤ carryP p (a.x0.val : Int) (b.x0.val : Int) :=
      carryP_nonneg hp (by omega) (by omega)
    have hc_toNat : ((carryP p (a.x0.val : Int) (b.x0.val : Int)).toNat : Int)
        = carryP p (a.x0.val : Int) (b.x0.val : Int) := Int.toNat_of_nonneg hc_nn
    have hs1_dvd : (p : Int) ∣
        ((((a.x1.val + b.x1.val + (p - carryModP p a.x0 b.x0 % p)) % p : Nat) : Int)
          - ((a.x1.val : Int) + (b.x1.val : Int) - carryP p (a.x0.val : Int) (b.x0.val : Int))) := by
      -- Both sides are congruent mod `p`!
      let Cnat := (carryP p (a.x0.val : Int) (b.x0.val : Int)).toNat
      have hcm : carryModP p a.x0 b.x0 = Cnat % p := rfl
      have hmod1 : (p : Int) ∣
          ((((a.x1.val + b.x1.val + (p - (Cnat % p) % p)) % p : Nat) : Int)
            - ((a.x1.val + b.x1.val + (p - (Cnat % p) % p) : Nat) : Int)) :=
        int_dvd_mod_sub p (a.x1.val + b.x1.val + (p - (Cnat % p) % p))
      have hmod2 : (p : Int) ∣
          (((a.x1.val + b.x1.val + (p - (Cnat % p) % p) : Nat) : Int)
            - ((a.x1.val : Int) + (b.x1.val : Int) - (Cnat : Int))) := by
        have hlt : (Cnat % p) % p < p := Nat.mod_lt _ hp_pos
        have hdm : p * (Cnat / p) + Cnat % p = Cnat := Nat.div_add_mod Cnat p
        have hmodmod : (Cnat % p) % p = Cnat % p := Nat.mod_mod Cnat p
        have hcast_dm : ((p * (Cnat / p) + Cnat % p : Nat) : Int) = (Cnat : Int) := congrArg Nat.cast hdm
        rw [Int.natCast_add, Int.natCast_mul] at hcast_dm
        refine ⟨1 + ((Cnat / p : Nat) : Int), ?_⟩
        rw [Int.mul_add, Int.mul_one]
        have hsub_cast : ((p - (Cnat % p) % p : Nat) : Int) = (p : Int) - ((Cnat % p : Nat) : Int) := by
          rw [hmodmod]; omega
        simp only [Int.natCast_add]
        rw [hsub_cast]
        omega
      have hsum := Int.dvd_add hmod1 hmod2
      rw [hcm, ← hc_toNat]
      have heq :
          ((((a.x1.val + b.x1.val + (p - (Cnat % p) % p)) % p : Nat) : Int)
            - ((a.x1.val + b.x1.val + (p - (Cnat % p) % p) : Nat) : Int))
          + (((a.x1.val + b.x1.val + (p - (Cnat % p) % p) : Nat) : Int)
            - ((a.x1.val : Int) + (b.x1.val : Int) - (Cnat : Int)))
          = (((a.x1.val + b.x1.val + (p - (Cnat % p) % p)) % p : Nat) : Int)
            - ((a.x1.val : Int) + (b.x1.val : Int) - (Cnat : Int)) := by omega
      rw [heq] at hsum
      exact hsum
    have hs1_p2 : (p : Int) ^ 2 ∣
        ((p : Int) * (((a.x1.val + b.x1.val + (p - carryModP p a.x0 b.x0 % p)) % p : Nat) : Int)
         - (p : Int) * ((a.x1.val : Int) + (b.x1.val : Int) - carryP p (a.x0.val : Int) (b.x0.val : Int))) := by
      rw [← Int.mul_sub, Int.pow_succ, Int.pow_one]
      exact Int.mul_dvd_mul_left (p : Int) hs1_dvd
    have hcomb := Int.dvd_add hlte_sum hs1_p2
    -- Expand `p * carryP p a0 b0 = (a0 + b0)^p - a0^p - b0^p`!
    have hcspec := carryP_spec hp (a.x0.val : Int) (b.x0.val : Int)
    have hcast_sum : ((a.x0.val + b.x0.val : Nat) : Int) = (a.x0.val : Int) + (b.x0.val : Int) := by omega
    have hgoal_eq :
        (((((a.x0.val + b.x0.val) % p : Nat) : Int) ^ p - ((a.x0.val + b.x0.val : Nat) : Int) ^ p)
         + ((p : Int) * (((a.x1.val + b.x1.val + (p - carryModP p a.x0 b.x0 % p)) % p : Nat) : Int)
            - (p : Int) * ((a.x1.val : Int) + (b.x1.val : Int) - carryP p (a.x0.val : Int) (b.x0.val : Int))))
        = ((((a.x0.val + b.x0.val) % p) ^ p + p * ((a.x1.val + b.x1.val + (p - carryModP p a.x0 b.x0 % p)) % p) : Nat) : Int)
          - (((a.x0.val ^ p + p * a.x1.val) + (b.x0.val ^ p + p * b.x1.val) : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.mul_sub, Int.mul_add]
      rw [hcspec]
      omega
    rw [hgoal_eq] at hcomb
    exact hcomb
  · -- 3. Preserves multiplication: `((a0*b0)%p)^p + p*(a0*b1 + b0*a1)%p ≡ (a0^p + p*a1)*(b0^p + p*b1) (mod p^2)`
    intro a b
    unfold witt2Theta Witt2Fp.mul
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
    apply nat_mod_eq_of_int_dvd
    rw [hp_sq_cast]
    -- Part (i): `p^2 ∣ (((a0 * b0) % p)^p - (a0 * b0)^p)` by LTE!
    have hlte_mul : (p : Int) ^ 2 ∣
        ((((a.x0.val * b.x0.val) % p : Nat) : Int) ^ p - ((a.x0.val * b.x0.val : Nat) : Int) ^ p) := by
      have hmod_dvd : (p : Int) ^ 1 ∣
          ((((a.x0.val * b.x0.val) % p : Nat) : Int) - ((a.x0.val * b.x0.val : Nat) : Int)) := by
        rw [Int.pow_one]
        exact int_dvd_mod_sub p (a.x0.val * b.x0.val)
      exact prime_pow_lift_congr hp (by omega) hmod_dvd
    -- Part (ii): `p^2 ∣ p * ((a0*b1 + b0*a1)%p - (a0^p * b1 + b0^p * a1))` via Fermat!
    have hcross_p : (p : Int) ∣
        ((((a.x0.val * b.x1.val + b.x0.val * a.x1.val) % p : Nat) : Int)
          - ((a.x0.val : Int) ^ p * (b.x1.val : Int) + (b.x0.val : Int) ^ p * (a.x1.val : Int))) := by
      have hm1 : (p : Int) ∣
          ((((a.x0.val * b.x1.val + b.x0.val * a.x1.val) % p : Nat) : Int)
            - ((a.x0.val * b.x1.val + b.x0.val * a.x1.val : Nat) : Int)) :=
        int_dvd_mod_sub p (a.x0.val * b.x1.val + b.x0.val * a.x1.val)
      have hfa : (p : Int) ∣ ((a.x0.val : Int) - (a.x0.val : Int) ^ p) := by
        have hf := fermat_nat hp a.x0.val
        have : (a.x0.val : Int) - (a.x0.val : Int) ^ p = -((a.x0.val : Int) ^ p - (a.x0.val : Int)) := by omega
        rw [this]; exact Int.dvd_neg.mpr hf
      have hfb : (p : Int) ∣ ((b.x0.val : Int) - (b.x0.val : Int) ^ p) := by
        have hf := fermat_nat hp b.x0.val
        have : (b.x0.val : Int) - (b.x0.val : Int) ^ p = -((b.x0.val : Int) ^ p - (b.x0.val : Int)) := by omega
        rw [this]; exact Int.dvd_neg.mpr hf
      have hm2 : (p : Int) ∣
          (((a.x0.val : Int) - (a.x0.val : Int) ^ p) * (b.x1.val : Int)
            + ((b.x0.val : Int) - (b.x0.val : Int) ^ p) * (a.x1.val : Int)) :=
        Int.dvd_add (Int.dvd_mul_of_dvd_left hfa) (Int.dvd_mul_of_dvd_left hfb)
      have hsum := Int.dvd_add hm1 hm2
      have heq :
          (((((a.x0.val * b.x1.val + b.x0.val * a.x1.val) % p : Nat) : Int)
            - ((a.x0.val * b.x1.val + b.x0.val * a.x1.val : Nat) : Int))
           + (((a.x0.val : Int) - (a.x0.val : Int) ^ p) * (b.x1.val : Int)
              + ((b.x0.val : Int) - (b.x0.val : Int) ^ p) * (a.x1.val : Int)))
          = (((a.x0.val * b.x1.val + b.x0.val * a.x1.val) % p : Nat) : Int)
            - ((a.x0.val : Int) ^ p * (b.x1.val : Int) + (b.x0.val : Int) ^ p * (a.x1.val : Int)) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.sub_mul]
        omega
      rw [heq] at hsum
      exact hsum
    have hcross_p2 : (p : Int) ^ 2 ∣
        ((p : Int) * (((a.x0.val * b.x1.val + b.x0.val * a.x1.val) % p : Nat) : Int)
         - (p : Int) * ((a.x0.val : Int) ^ p * (b.x1.val : Int) + (b.x0.val : Int) ^ p * (a.x1.val : Int))) := by
      rw [← Int.mul_sub, Int.pow_succ, Int.pow_one]
      exact Int.mul_dvd_mul_left (p : Int) hcross_p
    -- Part (iii): `- p^2 * a1 * b1` is divisible by `p^2`
    have htail : (p : Int) ^ 2 ∣ (-( (p : Int) ^ 2 * ((a.x1.val : Int) * (b.x1.val : Int)) )) :=
      Int.dvd_neg.mpr ⟨(a.x1.val : Int) * (b.x1.val : Int), rfl⟩
    have hcomb := Int.dvd_add (Int.dvd_add hlte_mul hcross_p2) htail
    have hgoal_eq :
        (((((a.x0.val * b.x0.val) % p : Nat) : Int) ^ p - ((a.x0.val * b.x0.val : Nat) : Int) ^ p)
         + ((p : Int) * (((a.x0.val * b.x1.val + b.x0.val * a.x1.val) % p : Nat) : Int)
            - (p : Int) * ((a.x0.val : Int) ^ p * (b.x1.val : Int) + (b.x0.val : Int) ^ p * (a.x1.val : Int)))
         + -((p : Int) ^ 2 * ((a.x1.val : Int) * (b.x1.val : Int))))
        = ((((a.x0.val * b.x0.val) % p) ^ p + p * ((a.x0.val * b.x1.val + b.x0.val * a.x1.val) % p) : Nat) : Int)
          - (((a.x0.val ^ p + p * a.x1.val) * (b.x0.val ^ p + p * b.x1.val) : Nat) : Int) := by
      have hp2_eq : (p : Int) ^ 2 = (p : Int) * (p : Int) := by rw [Int.pow_succ, Int.pow_one]
      rw [hp2_eq]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, int_mul_pow,
                 Int.add_mul, Int.mul_add]
      have c1 : (a.x0.val : Int) ^ p * ((p : Int) * (b.x1.val : Int))
          = (p : Int) * ((a.x0.val : Int) ^ p * (b.x1.val : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm ((a.x0.val : Int) ^ p) (p : Int), Int.mul_assoc]
      have c2 : (p : Int) * (a.x1.val : Int) * (b.x0.val : Int) ^ p
          = (p : Int) * ((b.x0.val : Int) ^ p * (a.x1.val : Int)) := by
        rw [Int.mul_assoc, Int.mul_comm (a.x1.val : Int) ((b.x0.val : Int) ^ p)]
      have c3 : (p : Int) * (a.x1.val : Int) * ((p : Int) * (b.x1.val : Int))
          = (p : Int) * (p : Int) * ((a.x1.val : Int) * (b.x1.val : Int)) := by
        calc
          (p : Int) * (a.x1.val : Int) * ((p : Int) * (b.x1.val : Int))
              = (p : Int) * ((a.x1.val : Int) * ((p : Int) * (b.x1.val : Int))) := by rw [Int.mul_assoc]
          _ = (p : Int) * ((p : Int) * ((a.x1.val : Int) * (b.x1.val : Int))) := by
                congr 1; rw [← Int.mul_assoc, Int.mul_comm (a.x1.val : Int) (p : Int), Int.mul_assoc]
          _ = (p : Int) * (p : Int) * ((a.x1.val : Int) * (b.x1.val : Int)) := by rw [← Int.mul_assoc]
      rw [c1, c2, c3]
      omega
    rw [hgoal_eq] at hcomb
    exact hcomb
  · -- 4a. Right inverse: `witt2Theta (witt2ThetaInv n) = n`
    intro n
    apply Fin.ext
    unfold witt2Theta witt2ThetaInv
    dsimp only
    have hlt : n.val < p * p := n.isLt
    conv => rhs; rw [← Nat.mod_eq_of_lt hlt]
    apply nat_mod_eq_of_int_dvd
    rw [hp_sq_cast]
    -- Show `p ∣ (n - (n % p)^p)` via Fermat!
    have hdiv_diff : (p : Int) ∣ ((n.val : Int) - ((n.val % p : Nat) : Int) ^ p) := by
      have h1 : (p : Int) ∣ ((n.val : Int) - ((n.val % p : Nat) : Int)) := by
        have h := int_dvd_mod_sub p n.val
        have heq : (n.val : Int) - ((n.val % p : Nat) : Int) = -(((n.val % p : Nat) : Int) - (n.val : Int)) := by omega
        rw [heq]; exact Int.dvd_neg.mpr h
      have h2 : (p : Int) ∣ (((n.val % p : Nat) : Int) - ((n.val % p : Nat) : Int) ^ p) := by
        have hf := fermat_nat hp (n.val % p)
        have : ((n.val % p : Nat) : Int) - ((n.val % p : Nat) : Int) ^ p
            = -(((n.val % p : Nat) : Int) ^ p - ((n.val % p : Nat) : Int)) := by omega
        rw [this]; exact Int.dvd_neg.mpr hf
      have hsum := Int.dvd_add h1 h2
      have heq : ((n.val : Int) - ((n.val % p : Nat) : Int))
                 + (((n.val % p : Nat) : Int) - ((n.val % p : Nat) : Int) ^ p)
          = (n.val : Int) - ((n.val % p : Nat) : Int) ^ p := by omega
      rw [heq] at hsum; exact hsum
    have hq_spec : (p : Int) * (((n.val : Int) - ((n.val % p : Nat) : Int) ^ p) / (p : Int))
        = (n.val : Int) - ((n.val % p : Nat) : Int) ^ p := Int.mul_ediv_cancel' hdiv_diff
    -- Show `qMod % p ≡ q (mod p)`
    have hq_mod : (p : Int) ∣
        ((((( ((n.val : Int) - ((n.val % p : Nat) : Int) ^ p) / (p : Int) % (p : Int) + (p : Int)) % (p : Int)).toNat % p : Nat) : Int)
         - (((n.val : Int) - ((n.val % p : Nat) : Int) ^ p) / (p : Int))) := by
      generalize (((n.val : Int) - ((n.val % p : Nat) : Int) ^ p) / (p : Int)) = q
      have hq_nn : 0 ≤ (q % (p : Int) + (p : Int)) % (p : Int) :=
        Int.emod_nonneg _ (by omega)
      have hq_lt : (q % (p : Int) + (p : Int)) % (p : Int) < (p : Int) :=
        Int.emod_lt_of_pos _ (by omega)
      have hto : (((q % (p : Int) + (p : Int)) % (p : Int)).toNat : Int)
          = (q % (p : Int) + (p : Int)) % (p : Int) := Int.toNat_of_nonneg hq_nn
      have hmod_noop : ((q % (p : Int) + (p : Int)) % (p : Int)).toNat % p
          = ((q % (p : Int) + (p : Int)) % (p : Int)).toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod_noop, hto]
      have hqp : (q % (p : Int) + (p : Int)) % (p : Int) = q % (p : Int) := by
        have h1 : q % (p : Int) + (p : Int) = q % (p : Int) + (p : Int) * 1 := by rw [Int.mul_one]
        rw [h1, Int.add_mul_emod_self_left, Int.emod_emod]
      rw [hqp]
      refine ⟨-(q / (p : Int)), ?_⟩
      have hdm : (p : Int) * (q / (p : Int)) + q % (p : Int) = q := Int.mul_ediv_add_emod q (p : Int)
      rw [Int.mul_neg]
      omega
    have hmul_p2 : (p : Int) ^ 2 ∣
        ((p : Int) * ((((( ((n.val : Int) - ((n.val % p : Nat) : Int) ^ p) / (p : Int) % (p : Int) + (p : Int)) % (p : Int)).toNat % p : Nat) : Int)
         - (((n.val : Int) - ((n.val % p : Nat) : Int) ^ p) / (p : Int)))) := by
      rw [Int.pow_succ, Int.pow_one]
      exact Int.mul_dvd_mul_left (p : Int) hq_mod
    rw [Int.mul_sub, hq_spec] at hmul_p2
    have heq :
        ((p : Int) * (((( ((n.val : Int) - ((n.val % p : Nat) : Int) ^ p) / (p : Int) % (p : Int) + (p : Int)) % (p : Int)).toNat % p : Nat) : Int)
         - ((n.val : Int) - ((n.val % p : Nat) : Int) ^ p))
        = ((((n.val % p) ^ p + p * (((( ((n.val : Int) - ((n.val % p : Nat) : Int) ^ p) / (p : Int) % (p : Int) + (p : Int)) % (p : Int)).toNat % p)) : Nat) : Int)
           - (n.val : Int)) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      omega
    rw [heq] at hmul_p2
    exact hmul_p2
  · -- 4b. Left inverse: `witt2ThetaInv (witt2Theta a) = a`
    intro a
    cases a with
    | mk x0 x1 =>
      unfold witt2ThetaInv witt2Theta
      dsimp only
      -- Step 1: `((x0^p + p*x1) % p^2) % p = x0`!
      have hx0_eq : ((x0.val ^ p + p * x1.val) % (p * p)) % p = x0.val := by
        have hmodp : ((x0.val ^ p + p * x1.val) % (p * p)) % p = (x0.val ^ p + p * x1.val) % p :=
          Nat.mod_mul_left_mod _ p p
        rw [hmodp, Nat.add_mul_mod_self_left]
        have hf := fermat_nat hp x0.val
        have hmeq : x0.val ^ p % p = x0.val % p := nat_mod_eq_of_int_dvd (by simpa [Int.natCast_pow] using hf)
        rw [hmeq, Nat.mod_eq_of_lt x0.isLt]
      -- Step 2: `(((x0^p + p*x1) % p^2 - x0^p) / p) ≡ x1 (mod p)`!
      have hx1_eq :
          (((((((x0.val ^ p + p * x1.val) % (p * p) : Nat) : Int) - ((((x0.val ^ p + p * x1.val) % (p * p)) % p : Nat) : Int) ^ p)
              / (p : Int) % (p : Int) + (p : Int)) % (p : Int)).toNat % p) = x1.val := by
        rw [hx0_eq]
        -- Write `(x0^p + p*x1) % p^2 = x0^p + p*x1 - p^2 * q`
        let Q := (x0.val ^ p + p * x1.val) / (p * p)
        have hdm : p * p * Q + (x0.val ^ p + p * x1.val) % (p * p) = x0.val ^ p + p * x1.val :=
          Nat.div_add_mod (x0.val ^ p + p * x1.val) (p * p)
        have hcast_dm : ((p * p * Q + (x0.val ^ p + p * x1.val) % (p * p) : Nat) : Int)
            = ((x0.val ^ p + p * x1.val : Nat) : Int) := congrArg Nat.cast hdm
        have hdiff_eq : ((((x0.val ^ p + p * x1.val) % (p * p) : Nat) : Int) - (x0.val : Int) ^ p)
            = (p : Int) * ((x1.val : Int) - (p : Int) * (Q : Int)) := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hcast_dm
          rw [Int.mul_sub, ← Int.mul_assoc]
          omega
        rw [hdiff_eq, Int.mul_ediv_cancel_left _ (by omega : (p : Int) ≠ 0)]
        have hmod_x1 : ((x1.val : Int) - (p : Int) * (Q : Int)) % (p : Int) = (x1.val : Int) := by
          have hsub : (x1.val : Int) - (p : Int) * (Q : Int) = (x1.val : Int) + (p : Int) * (-(Q : Int)) := by
            rw [Int.mul_neg]; omega
          rw [hsub, Int.add_mul_emod_self_left, ← Int.natCast_emod, Nat.mod_eq_of_lt x1.isLt]
        rw [hmod_x1]
        have hadd1 : ((x1.val : Int) + (p : Int)) % (p : Int) = (x1.val : Int) := by
          have h1 : (x1.val : Int) + (p : Int) = (x1.val : Int) + (p : Int) * 1 := by rw [Int.mul_one]
          rw [h1, Int.add_mul_emod_self_left, ← Int.natCast_emod, Nat.mod_eq_of_lt x1.isLt]
        rw [hadd1]
        simp [Nat.mod_eq_of_lt x1.isLt]
      congr 1
      · apply Fin.ext; exact hx0_eq
      · apply Fin.ext; exact hx1_eq

/-- Additive inverse on `W_{p,2}(F_p)`, defined via the Teichmuller isomorphism `Theta`. -/
def Witt2Fp.neg {p : Nat} (hp : IsPrime p) (a : Witt2Fp p) : Witt2Fp p :=
  let m := p * p
  let v := (witt2Theta hp a).val
  witt2ThetaInv hp ⟨(m - v) % m, Nat.mod_lt _ (Nat.mul_pos hp.pos hp.pos)⟩

/-- Corollary 6B (Full Commutative Unital Ring Axioms on `W_{p,2}(F_p)`):
    Transporting ring laws back from `Z/p^2Z` across the explicit bijection `witt2Theta`
    proves that `W_{p,2}(F_p)` with carry-polynomial addition `C_p` is a genuine commutative
    unital ring of characteristic `p^2` (`p • 1 = (0, 1) ≠ 0` while `p^2 • 1 = 0`). -/
theorem witt2_Fp_comm_ring {p : Nat} (hp : IsPrime p) :
    let add := Witt2Fp.add hp
    let mul := Witt2Fp.mul hp
    let neg := Witt2Fp.neg hp
    let zero := Witt2Fp.zero hp
    let one := Witt2Fp.one hp
    (∀ a b c, add (add a b) c = add a (add b c)) ∧
    (∀ a b, add a b = add b a) ∧
    (∀ a, add zero a = a) ∧
    (∀ a, add (neg a) a = zero) ∧
    (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a b, mul a b = mul b a) ∧
    (∀ a, mul one a = a) ∧
    (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) := by
  rcases witt2_Fp_iso_ZMod_p_sq hp with ⟨h0, h1, hadd, hmul, hright, hleft⟩
  have hinj : ∀ x y : Witt2Fp p, (witt2Theta hp x).val = (witt2Theta hp y).val → x = y := by
    intro x y h
    have hfin : witt2Theta hp x = witt2Theta hp y := Fin.ext h
    rw [← hleft x, ← hleft y, hfin]
  have hp2_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have h1val : (witt2Theta hp (Witt2Fp.one hp)).val = 1 := by
    rw [h1]
    have hgt1 : 1 < p * p := by
      have hge4 : 2 * 2 ≤ p * p := Nat.mul_le_mul hp.1 hp.1
      omega
    exact Nat.mod_eq_of_lt hgt1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; apply hinj
    simp only [hadd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  · intro a b; apply hinj
    simp only [hadd, Nat.add_comm]
  · intro a; apply hinj
    simp only [hadd, h0, Nat.zero_add, Nat.mod_eq_of_lt (witt2Theta hp a).isLt]
  · intro a; apply hinj
    rw [hadd, h0]
    unfold Witt2Fp.neg
    rw [hright]
    dsimp only
    rw [Nat.mod_add_mod]
    have hlt : (witt2Theta hp a).val < p * p := (witt2Theta hp a).isLt
    have hsum : p * p - (witt2Theta hp a).val + (witt2Theta hp a).val = p * p := by omega
    rw [hsum, Nat.mod_self]
  · intro a b c; apply hinj
    simp only [hmul, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  · intro a b; apply hinj
    simp only [hmul, Nat.mul_comm]
  · intro a; apply hinj
    simp only [hmul, h1val, Nat.one_mul, Nat.mod_eq_of_lt (witt2Theta hp a).isLt]
  · intro a b c; apply hinj
    simp only [hmul, hadd, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

/-- Corollary 6C (Mixed-Characteristic Lift from `F_p` to `Z/p^2Z` via Carry `C_p`):
    Even though the base field `F_p` has characteristic `p` (`p = 0`), repeated Witt addition of
    `1_W = (1, 0)` governed by `C_p` satisfies `p • 1_W = (0, 1) ≠ 0_W` and `p^2 • 1_W = 0_W`,
    showing explicitly how the observer carry `C_p` generates `p`-adic ramification out of char `p`. -/
theorem witt2_Fp_mixed_characteristic_lift {p : Nat} (hp : IsPrime p) :
    let zero := Witt2Fp.zero hp
    let one := Witt2Fp.one hp
    let add := Witt2Fp.add hp
    let pElem : Witt2Fp p := ⟨⟨0, hp.pos⟩, ⟨1 % p, Nat.mod_lt 1 hp.pos⟩⟩
    ringNsmul zero add p one = pElem ∧
    pElem ≠ zero ∧
    ringNsmul zero add (p * p) one = zero := by
  rcases witt2_Fp_iso_ZMod_p_sq hp with ⟨h0, h1, hadd, _, _, hleft⟩
  have hinj : ∀ x y : Witt2Fp p, (witt2Theta hp x).val = (witt2Theta hp y).val → x = y := by
    intro x y h
    have hfin : witt2Theta hp x = witt2Theta hp y := Fin.ext h
    rw [← hleft x, ← hleft y, hfin]
  have hp_pos : 0 < p := hp.pos
  have hgt1 : 1 < p * p := by
    have hge4 : 2 * 2 ≤ p * p := Nat.mul_le_mul hp.1 hp.1
    omega
  have h1val : (witt2Theta hp (Witt2Fp.one hp)).val = 1 := by
    rw [h1]; exact Nat.mod_eq_of_lt hgt1
  have hns : ∀ n : Nat,
      (witt2Theta hp (ringNsmul (Witt2Fp.zero hp) (Witt2Fp.add hp) n (Witt2Fp.one hp))).val
        = n % (p * p) := by
    intro n
    induction n with
    | zero => simp [ringNsmul, h0]
    | succ n ih =>
      change (witt2Theta hp (Witt2Fp.add hp (ringNsmul (Witt2Fp.zero hp) (Witt2Fp.add hp) n (Witt2Fp.one hp)) (Witt2Fp.one hp))).val = _
      rw [hadd, ih, h1val, Nat.mod_add_mod]
  have hp_lt_p2 : p < p * p := by
    have h2 : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp.1
    omega
  refine ⟨?_, ?_, ?_⟩
  · apply hinj
    rw [hns p, Nat.mod_eq_of_lt hp_lt_p2]
    unfold witt2Theta
    dsimp only
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hp.1
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have h0pow : 0 ^ p = 0 := by rw [hm]; exact Nat.zero_pow (by omega)
    rw [h0pow, h1p, Nat.zero_add, Nat.mul_one, Nat.mod_eq_of_lt hp_lt_p2]
  · intro heq
    have hval := congrArg (fun x : Witt2Fp p => x.x1.val) heq
    dsimp only [Witt2Fp.zero] at hval
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hp.1
    omega
  · apply hinj
    rw [hns (p * p), Nat.mod_self, h0]

end RuliadShtuka
