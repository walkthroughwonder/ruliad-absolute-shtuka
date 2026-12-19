/-
  RuliadShtuka/DeltaRingPrisms.lean
  Layer (O3) Upgrade — Genuine Joyal δ-Rings & Derived Bhatt–Scholze Prisms:

  In `LocalShtukaAndArchimedean.lean`, `AbstractPrism` postulated Bhatt–Scholze's ideal
  membership `p ∈ (ξ, φ(ξ))` directly. Here we replace that postulate with a genuine
  Joyal δ-ring structure `(A, δ)` and DERIVE Bhatt–Scholze's prism condition and leg
  non-invariance from first principles:
    - Theorem 8A (`DeltaRing.phi_is_ring_end`):
      From the 4 Joyal δ-ring axioms (`δ(0) = 0`, `δ(1) = 0`, `δ(xy)`, `δ(x+y)` using the
      universal integral carry coefficients `choose p (j+1) / p`), the induced Frobenius
      lift `φ(x) := x^p + p • δ(x)` is PROVED to be a commutative unital ring endomorphism!
    - Theorem 8B (`DeltaRing.distinguished_implies_bhatt_scholze_prism`,
                  `DeltaRing.distinguished_leg_non_invariant`,
                  `DeltaRing.toAbstractPrism`):
      If `ξ ∈ A` is Bhatt–Scholze distinguished (`IsUnit (δ(ξ))`), then `p • 1 ∈ (ξ, φ(ξ))`
      is DERIVED directly (not postulated!), yielding a canonical `AbstractPrism`; and whenever
      `p • 1 ∉ (ξ)`, `φ(ξ) ∉ (ξ)` and `φ(ξ) ≠ ξ` follow unconditionally!
    - Theorem 8C (`FrobLiftRing.toDeltaRing`, `intDeltaRing`, `dualIntDeltaRing`,
                  `dualInt_p2_nondegenerate_distinguished_prism`):
      Every `p`-torsion-free `FrobLiftRing (R, φ)` is canonically a `DeltaRing R p`; and
      `(Z[ε]/(ε^2), ξ = 2 + ε)` at `p = 2` is a concrete, non-vacuous, non-degenerate algebraic
      distinguished `δ`-pair / pre-prism (`δ(2 + ε) = -1 - 2ε ∈ (Z[ε]/(ε^2))^×`, `2 • 1 ∉ (2 + ε)`),
      whose `2`-adic completion `Z_2[ε]/(ε^2)` is a Bhatt–Scholze prism (derived `(p, I)`-adic
      completeness is not formalized in Lean).
-/
import RuliadShtuka.LocalShtukaAndArchimedean
import RuliadShtuka.UniversalWittTorsion

namespace RuliadShtuka

/-- Universal `sumR` helper on any additive carrier `(zero, add)`. -/
def ringSum {A : Type} (zero : A) (add : A → A → A) : Nat → (Nat → A) → A
  | 0, _ => zero
  | n + 1, f => add (ringSum zero add n f) (f n)

/-- Universal integral binomial carry polynomial `C_p(x, y) = ∑_{j=0}^{p-2} (choose p (j+1) / p) • x^{j+1} y^{p-(j+1)}`
    defined in ANY commutative unital ring `(zero, one, add, mul)` (works even with `p`-torsion!). -/
def ringCarryP {A : Type} (zero one : A) (add mul : A → A → A) (p : Nat) (x y : A) : A :=
  ringSum zero add (p - 1) (fun j =>
    ringNsmul zero add (choose p (j + 1) / p)
      (mul (ringRpow one mul x (j + 1)) (ringRpow one mul y (p - (j + 1)))))

/-- A genuine Joyal `δ`-ring `(A, δ)` for a prime `p`: a commutative unital ring equipped with
    an operator `delta : A -> A` satisfying the exact Joyal identities (no `p`-torsion-freeness
    required; `φ(x) := x^p + p • δ(x)` is DERIVED to be a ring endomorphism below!). -/
structure DeltaRing (A : Type) (p : Nat) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  delta : A → A
  delta_zero : delta zero = zero
  delta_one : delta one = zero
  delta_mul : ∀ x y,
    delta (mul x y) =
      add (add (mul (ringRpow one mul x p) (delta y))
               (mul (ringRpow one mul y p) (delta x)))
          (ringNsmul zero add p (mul (delta x) (delta y)))
  delta_add : ∀ x y,
    delta (add x y) =
      add (add (delta x) (delta y))
          (neg (ringCarryP zero one add mul p x y))

namespace DeltaRing

variable {A : Type} {p : Nat} (D : DeltaRing A p)

def nsmul (n : Nat) (x : A) : A := ringNsmul D.zero D.add n x
def rpow (x : A) (n : Nat) : A := ringRpow D.one D.mul x n
def sumA (n : Nat) (f : Nat → A) : A := ringSum D.zero D.add n f
def carry (x y : A) : A := ringCarryP D.zero D.one D.add D.mul p x y

/-- Induced Frobenius lift `φ(x) := x^p + p • δ(x)`. -/
def phi (x : A) : A := D.add (D.rpow x p) (D.nsmul p (D.delta x))

/-- Unit predicate in `A`. -/
def IsUnit (u : A) : Prop := ∃ v : A, D.mul u v = D.one

/-- Principal ideal membership `x ∈ (g)`. -/
def IdealMem (g x : A) : Prop := ∃ r : A, x = D.mul r g

/-- Bhatt–Scholze distinguishedness in a `δ`-ring: `δ(ξ)` is a unit in `A`. -/
def IsDistinguished (xi : A) : Prop := D.IsUnit (D.delta xi)

theorem nsmul_zero (x : A) : D.nsmul 0 x = D.zero := rfl
theorem nsmul_succ (n : Nat) (x : A) : D.nsmul (n + 1) x = D.add (D.nsmul n x) x := rfl
theorem rpow_zero (x : A) : D.rpow x 0 = D.one := rfl
theorem rpow_succ (x : A) (n : Nat) : D.rpow x (n + 1) = D.mul (D.rpow x n) x := rfl
theorem sumA_zero (f : Nat → A) : D.sumA 0 f = D.zero := rfl
theorem sumA_succ (n : Nat) (f : Nat → A) : D.sumA (n + 1) f = D.add (D.sumA n f) (f n) := rfl

theorem add_zero (a : A) : D.add a D.zero = a := by rw [D.add_comm, D.zero_add]
theorem add_right_neg (a : A) : D.add a (D.neg a) = D.zero := by rw [D.add_comm, D.add_left_neg]
theorem mul_one (a : A) : D.mul a D.one = a := by rw [D.mul_comm, D.one_mul]

theorem add_mul (a b c : A) : D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.mul_add, D.mul_comm c a, D.mul_comm c b]

theorem add_left_cancel {a b c : A} (h : D.add a b = D.add a c) : b = c := by
  have h1 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, D.add_left_neg, D.zero_add, D.zero_add] at h1
  exact h1

theorem mul_zero (a : A) : D.mul a D.zero = D.zero := by
  apply D.add_left_cancel (a := D.mul a D.zero)
  rw [← D.mul_add, D.zero_add, D.add_zero]

theorem zero_mul (a : A) : D.mul D.zero a = D.zero := by rw [D.mul_comm, D.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : A} (h : D.add a b = D.zero) : b = D.neg a := by
  apply D.add_left_cancel (a := a); rw [h, D.add_right_neg]

theorem neg_zero : D.neg D.zero = D.zero :=
  (D.neg_eq_of_add_eq_zero (D.zero_add D.zero)).symm

theorem neg_add (a b : A) : D.neg (D.add a b) = D.add (D.neg a) (D.neg b) := by
  apply Eq.symm; apply D.neg_eq_of_add_eq_zero
  calc
    D.add (D.add a b) (D.add (D.neg a) (D.neg b))
        = D.add a (D.add b (D.add (D.neg a) (D.neg b))) := D.add_assoc _ _ _
    _ = D.add a (D.add (D.neg a) (D.add b (D.neg b))) := by
          congr 1; rw [← D.add_assoc, D.add_comm b (D.neg a), D.add_assoc]
    _ = D.add (D.add a (D.neg a)) (D.add b (D.neg b)) := (D.add_assoc _ _ _).symm
    _ = D.zero := by rw [D.add_right_neg, D.add_right_neg, D.zero_add]

theorem mul_neg (a b : A) : D.mul a (D.neg b) = D.neg (D.mul a b) := by
  apply D.neg_eq_of_add_eq_zero
  rw [← D.mul_add, D.add_right_neg, D.mul_zero]

theorem neg_mul (a b : A) : D.mul (D.neg a) b = D.neg (D.mul a b) := by
  rw [D.mul_comm, D.mul_neg, D.mul_comm]

theorem nsmul_zero_right (n : Nat) : D.nsmul n D.zero = D.zero := by
  induction n with | zero => rfl | succ n ih => rw [D.nsmul_succ, ih, D.zero_add]

theorem nsmul_add (m n : Nat) (x : A) : D.nsmul (m + n) x = D.add (D.nsmul m x) (D.nsmul n x) := by
  induction n with
  | zero => rw [Nat.add_zero, D.nsmul_zero, D.add_zero]
  | succ n ih =>
    have heq : m + (n + 1) = (m + n) + 1 := by omega
    rw [heq, D.nsmul_succ, D.nsmul_succ, ih, D.add_assoc]

theorem nsmul_add_right (n : Nat) (x y : A) :
    D.nsmul n (D.add x y) = D.add (D.nsmul n x) (D.nsmul n y) := by
  induction n with
  | zero => rw [D.nsmul_zero, D.nsmul_zero, D.nsmul_zero, D.zero_add]
  | succ n ih =>
    rw [D.nsmul_succ, D.nsmul_succ, D.nsmul_succ, ih]
    calc
      D.add (D.add (D.nsmul n x) (D.nsmul n y)) (D.add x y)
          = D.add (D.nsmul n x) (D.add (D.nsmul n y) (D.add x y)) := D.add_assoc _ _ _
      _ = D.add (D.nsmul n x) (D.add x (D.add (D.nsmul n y) y)) := by
            congr 1; rw [← D.add_assoc, D.add_comm (D.nsmul n y) x, D.add_assoc]
      _ = D.add (D.add (D.nsmul n x) x) (D.add (D.nsmul n y) y) := (D.add_assoc _ _ _).symm

theorem nsmul_neg (n : Nat) (x : A) : D.nsmul n (D.neg x) = D.neg (D.nsmul n x) := by
  induction n with
  | zero => rw [D.nsmul_zero, D.nsmul_zero, D.neg_zero]
  | succ n ih => rw [D.nsmul_succ, D.nsmul_succ, ih, D.neg_add]

theorem nsmul_mul (m n : Nat) (x : A) : D.nsmul (m * n) x = D.nsmul m (D.nsmul n x) := by
  induction m with
  | zero => rw [Nat.zero_mul, D.nsmul_zero, D.nsmul_zero]
  | succ m ih => rw [Nat.succ_mul, D.nsmul_add, ih, D.nsmul_succ]

theorem nsmul_mul_left (n : Nat) (x y : A) : D.mul (D.nsmul n x) y = D.nsmul n (D.mul x y) := by
  induction n with
  | zero => rw [D.nsmul_zero, D.nsmul_zero, D.zero_mul]
  | succ n ih => rw [D.nsmul_succ, D.nsmul_succ, D.add_mul, ih]

theorem nsmul_mul_right (n : Nat) (x y : A) : D.mul x (D.nsmul n y) = D.nsmul n (D.mul x y) := by
  rw [D.mul_comm, D.nsmul_mul_left, D.mul_comm]

theorem rpow_zero_base {n : Nat} (hn : 1 ≤ n) : D.rpow D.zero n = D.zero := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [D.rpow_succ, D.mul_zero]

theorem rpow_one_base : ∀ n : Nat, D.rpow D.one n = D.one := by
  intro n; induction n with | zero => rfl | succ n ih => rw [D.rpow_succ, ih, D.one_mul]

theorem mul_rpow (x y : A) : ∀ k : Nat, D.rpow (D.mul x y) k = D.mul (D.rpow x k) (D.rpow y k) := by
  intro k
  induction k with
  | zero => rw [D.rpow_zero, D.rpow_zero, D.rpow_zero, D.one_mul]
  | succ k ih =>
    rw [D.rpow_succ, D.rpow_succ, D.rpow_succ, ih]
    calc
      D.mul (D.mul (D.rpow x k) (D.rpow y k)) (D.mul x y)
          = D.mul (D.rpow x k) (D.mul (D.rpow y k) (D.mul x y)) := D.mul_assoc _ _ _
      _ = D.mul (D.rpow x k) (D.mul x (D.mul (D.rpow y k) y)) := by
            congr 1; rw [← D.mul_assoc, D.mul_comm (D.rpow y k) x, D.mul_assoc]
      _ = D.mul (D.mul (D.rpow x k) x) (D.mul (D.rpow y k) y) := (D.mul_assoc _ _ _).symm

theorem sumA_congr {n : Nat} {f g : Nat → A} (h : ∀ i, i < n → f i = g i) :
    D.sumA n f = D.sumA n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [D.sumA_succ, D.sumA_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumA_add (n : Nat) (f g : Nat → A) :
    D.sumA n (fun i => D.add (f i) (g i)) = D.add (D.sumA n f) (D.sumA n g) := by
  induction n with
  | zero => rw [D.sumA_zero, D.sumA_zero, D.sumA_zero, D.zero_add]
  | succ n ih =>
    rw [D.sumA_succ, D.sumA_succ, D.sumA_succ, ih]
    calc
      D.add (D.add (D.sumA n f) (D.sumA n g)) (D.add (f n) (g n))
          = D.add (D.sumA n f) (D.add (D.sumA n g) (D.add (f n) (g n))) := D.add_assoc _ _ _
      _ = D.add (D.sumA n f) (D.add (f n) (D.add (D.sumA n g) (g n))) := by
            congr 1; rw [← D.add_assoc, D.add_comm (D.sumA n g) (f n), D.add_assoc]
      _ = D.add (D.add (D.sumA n f) (f n)) (D.add (D.sumA n g) (g n)) := (D.add_assoc _ _ _).symm

theorem sumA_mul_right (n : Nat) (c : A) (f : Nat → A) :
    D.sumA n (fun i => D.mul (f i) c) = D.mul (D.sumA n f) c := by
  induction n with
  | zero => rw [D.sumA_zero, D.sumA_zero, D.zero_mul]
  | succ n ih => rw [D.sumA_succ, D.sumA_succ, ih, D.add_mul]

theorem sumA_nsmul (m n : Nat) (f : Nat → A) :
    D.nsmul m (D.sumA n f) = D.sumA n (fun i => D.nsmul m (f i)) := by
  induction n with
  | zero => rw [D.sumA_zero, D.sumA_zero, D.nsmul_zero_right]
  | succ n ih => rw [D.sumA_succ, D.sumA_succ, D.nsmul_add_right, ih]

theorem sumA_succ_shift (n : Nat) (f : Nat → A) :
    D.sumA (n + 1) f = D.add (f 0) (D.sumA n (fun i => f (i + 1))) := by
  induction n with
  | zero => rw [D.sumA_succ, D.sumA_zero, D.sumA_zero, D.zero_add, D.add_zero]
  | succ n ih =>
    have h1 : D.sumA (n + 2) f = D.add (D.sumA (n + 1) f) (f (n + 1)) := rfl
    have h2 : D.sumA (n + 1) (fun i => f (i + 1)) = D.add (D.sumA n (fun i => f (i + 1))) (f (n + 1)) := rfl
    rw [h1, h2, ih, D.add_assoc]

/-- Binomial theorem in any `DeltaRing A p`. -/
theorem rpow_add_binom (a b : A) :
    ∀ n : Nat, D.rpow (D.add a b) n =
      D.sumA (n + 1) (fun k => D.nsmul (choose n k) (D.mul (D.rpow a k) (D.rpow b (n - k)))) := by
  intro n
  induction n with
  | zero =>
    rw [D.rpow_zero, D.sumA_succ, D.sumA_zero, choose_self, Nat.sub_self,
        D.rpow_zero, D.rpow_zero, D.one_mul, D.nsmul_succ, D.nsmul_zero, D.zero_add, D.zero_add]
  | succ n ih =>
    rw [D.rpow_succ, ih, D.mul_add, ← D.sumA_mul_right, ← D.sumA_mul_right]
    have termA :
        D.sumA (n + 1) (fun k => D.mul (D.nsmul (choose n k) (D.mul (D.rpow a k) (D.rpow b (n - k)))) a)
        = D.add (D.sumA n (fun k => D.nsmul (choose n k) (D.mul (D.rpow a (k + 1)) (D.rpow b (n - k)))))
                (D.rpow a (n + 1)) := by
      rw [D.sumA_succ, choose_self, Nat.sub_self, D.rpow_zero, D.mul_one,
          D.nsmul_succ, D.nsmul_zero, D.zero_add, ← D.rpow_succ]
      congr 1
      apply D.sumA_congr
      intro k _
      rw [D.nsmul_mul_left]
      congr 1
      rw [D.mul_assoc, D.mul_comm (D.rpow b (n - k)) a, ← D.mul_assoc, ← D.rpow_succ]
    have termB :
        D.sumA (n + 1) (fun k => D.mul (D.nsmul (choose n k) (D.mul (D.rpow a k) (D.rpow b (n - k)))) b)
        = D.add (D.rpow b (n + 1))
                (D.sumA n (fun k => D.nsmul (choose n (k + 1)) (D.mul (D.rpow a (k + 1)) (D.rpow b (n - k))))) := by
      rw [D.sumA_succ_shift, choose_zero_right, Nat.sub_zero, D.rpow_zero, D.one_mul,
          D.nsmul_succ, D.nsmul_zero, D.zero_add, ← D.rpow_succ]
      congr 1
      apply D.sumA_congr
      intro k hk
      rw [D.nsmul_mul_left]
      congr 1
      rw [D.mul_assoc]
      have hsub : (n - (k + 1)) + 1 = n - k := by omega
      have hbpow : D.mul (D.rpow b (n - (k + 1))) b = D.rpow b (n - k) := by rw [← hsub, D.rpow_succ]
      rw [hbpow]
    have rhsSplit :
        D.sumA (n + 2) (fun k => D.nsmul (choose (n + 1) k) (D.mul (D.rpow a k) (D.rpow b (n + 1 - k))))
        = D.add (D.add (D.rpow b (n + 1))
                       (D.sumA n (fun k => D.nsmul (choose (n + 1) (k + 1)) (D.mul (D.rpow a (k + 1)) (D.rpow b (n - k))))))
                (D.rpow a (n + 1)) := by
      rw [D.sumA_succ, choose_self, Nat.sub_self, D.rpow_zero, D.mul_one,
          D.nsmul_succ, D.nsmul_zero, D.zero_add]
      rw [D.sumA_succ_shift, choose_zero_right, Nat.sub_zero, D.rpow_zero, D.one_mul,
          D.nsmul_succ, D.nsmul_zero, D.zero_add]
      congr 1; congr 1
      apply D.sumA_congr
      intro k _; rw [Nat.succ_sub_succ_eq_sub]
    rw [termA, termB, rhsSplit]
    have hmid :
        D.add (D.sumA n (fun k => D.nsmul (choose n k) (D.mul (D.rpow a (k + 1)) (D.rpow b (n - k)))))
              (D.sumA n (fun k => D.nsmul (choose n (k + 1)) (D.mul (D.rpow a (k + 1)) (D.rpow b (n - k)))))
        = D.sumA n (fun k => D.nsmul (choose (n + 1) (k + 1)) (D.mul (D.rpow a (k + 1)) (D.rpow b (n - k)))) := by
      rw [← D.sumA_add]
      apply D.sumA_congr
      intro k _
      change _ = D.nsmul (choose n k + choose n (k + 1)) _
      rw [D.nsmul_add]
    have h4 : ∀ X Y U V : A, D.add (D.add X U) (D.add V Y) = D.add (D.add V (D.add X Y)) U := by
      intro X Y U V
      calc
        D.add (D.add X U) (D.add V Y)
            = D.add X (D.add U (D.add V Y)) := D.add_assoc _ _ _
        _ = D.add X (D.add (D.add V Y) U) := by rw [D.add_comm U (D.add V Y)]
        _ = D.add (D.add X (D.add V Y)) U := (D.add_assoc _ _ _).symm
        _ = D.add (D.add V (D.add X Y)) U := by
              congr 1; rw [← D.add_assoc, D.add_comm X V, D.add_assoc]
    rw [h4, hmid]

/-- Exact carry expansion for prime `p`:
    `(x + y)^p = (x^p + y^p) + p • carry(x, y)`. -/
theorem rpow_add_prime_eq_carry (hp : IsPrime p) (x y : A) :
    D.rpow (D.add x y) p = D.add (D.add (D.rpow x p) (D.rpow y p)) (D.nsmul p (D.carry x y)) := by
  rw [D.rpow_add_binom x y p, D.sumA_succ, choose_self, Nat.sub_self, D.rpow_zero, D.mul_one,
      D.nsmul_succ, D.nsmul_zero, D.zero_add]
  have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
  have hsum_p :
      D.sumA p (fun k => D.nsmul (choose p k) (D.mul (D.rpow x k) (D.rpow y (p - k))))
      = D.sumA ((p - 1) + 1) (fun k => D.nsmul (choose p k) (D.mul (D.rpow x k) (D.rpow y (p - k)))) :=
    congrArg (fun n => D.sumA n _) hp_eq
  rw [hsum_p, D.sumA_succ_shift, choose_zero_right, Nat.sub_zero, D.rpow_zero, D.one_mul,
      D.nsmul_succ, D.nsmul_zero, D.zero_add]
  have hcarry_eq :
      D.nsmul p (D.carry x y)
      = D.sumA (p - 1) (fun j => D.nsmul (choose p (j + 1)) (D.mul (D.rpow x (j + 1)) (D.rpow y (p - (j + 1))))) := by
    unfold carry ringCarryP
    change D.nsmul p (D.sumA (p - 1) (fun j => D.nsmul (choose p (j + 1) / p) (D.mul (D.rpow x (j + 1)) (D.rpow y (p - (j + 1)))))) = _
    rw [D.sumA_nsmul]
    apply D.sumA_congr
    intro j hj
    rw [← D.nsmul_mul]
    have hp2 := hp.1
    have hdvd : p ∣ choose p (j + 1) := prime_dvd_choose hp (k := j + 1) (by omega) (by omega)
    have hmul : p * (choose p (j + 1) / p) = choose p (j + 1) := Nat.mul_div_cancel' hdvd
    rw [hmul]
  rw [← hcarry_eq]
  -- Rearrange `(y^p + p • carry) + x^p = (x^p + y^p) + p • carry`
  calc
    D.add (D.add (D.rpow y p) (D.nsmul p (D.carry x y))) (D.rpow x p)
        = D.add (D.rpow x p) (D.add (D.rpow y p) (D.nsmul p (D.carry x y))) := D.add_comm _ _
    _ = D.add (D.add (D.rpow x p) (D.rpow y p)) (D.nsmul p (D.carry x y)) := (D.add_assoc _ _ _).symm

/-- Theorem 8A (Joyal's Fundamental Theorem for `δ`-Rings):
    In ANY Joyal `δ`-ring `(A, δ)` (even with arbitrary `p`-torsion!), the induced map
    `φ(x) := x^p + p • δ(x)` is AUTOMATICALLY a commutative unital ring endomorphism lifting Frobenius! -/
theorem phi_is_ring_end (hp : IsPrime p) :
    D.phi D.zero = D.zero ∧
    D.phi D.one = D.one ∧
    (∀ x y : A, D.phi (D.add x y) = D.add (D.phi x) (D.phi y)) ∧
    (∀ x : A, D.phi (D.neg x) = D.neg (D.phi x)) ∧
    (∀ x y : A, D.phi (D.mul x y) = D.mul (D.phi x) (D.phi y)) := by
  have hphi0 : D.phi D.zero = D.zero := by
    unfold phi
    rw [D.rpow_zero_base (by have := hp.1; omega), D.delta_zero, D.nsmul_zero_right, D.zero_add]
  have hphi1 : D.phi D.one = D.one := by
    unfold phi
    rw [D.rpow_one_base, D.delta_one, D.nsmul_zero_right, D.add_zero]
  have hphi_add : ∀ x y : A, D.phi (D.add x y) = D.add (D.phi x) (D.phi y) := by
    intro x y
    unfold phi
    rw [D.rpow_add_prime_eq_carry hp x y, D.delta_add x y]
    change D.add (D.add (D.add (D.rpow x p) (D.rpow y p)) (D.nsmul p (D.carry x y)))
                 (D.nsmul p (D.add (D.add (D.delta x) (D.delta y)) (D.neg (D.carry x y)))) = _
    rw [D.nsmul_add_right, D.nsmul_add_right, D.nsmul_neg]
    -- Cancel `+ p • carry` against `- p • carry`!
    have hcancel : ∀ U V C : A,
        D.add (D.add U C) (D.add V (D.neg C)) = D.add U V := by
      intro U V C
      calc
        D.add (D.add U C) (D.add V (D.neg C))
            = D.add U (D.add C (D.add V (D.neg C))) := D.add_assoc _ _ _
        _ = D.add U (D.add V (D.add C (D.neg C))) := by
              congr 1; rw [← D.add_assoc, D.add_comm C V, D.add_assoc]
        _ = D.add U V := by rw [D.add_right_neg, D.add_zero]
    rw [hcancel]
    -- Rearrange `(x^p + y^p) + (p•δx + p•δy) = (x^p + p•δx) + (y^p + p•δy)`
    calc
      D.add (D.add (D.rpow x p) (D.rpow y p)) (D.add (D.nsmul p (D.delta x)) (D.nsmul p (D.delta y)))
          = D.add (D.rpow x p) (D.add (D.rpow y p) (D.add (D.nsmul p (D.delta x)) (D.nsmul p (D.delta y)))) := D.add_assoc _ _ _
      _ = D.add (D.rpow x p) (D.add (D.nsmul p (D.delta x)) (D.add (D.rpow y p) (D.nsmul p (D.delta y)))) := by
            congr 1; rw [← D.add_assoc, D.add_comm (D.rpow y p) (D.nsmul p (D.delta x)), D.add_assoc]
      _ = D.add (D.add (D.rpow x p) (D.nsmul p (D.delta x))) (D.add (D.rpow y p) (D.nsmul p (D.delta y))) := (D.add_assoc _ _ _).symm
  have hphi_neg : ∀ x : A, D.phi (D.neg x) = D.neg (D.phi x) := by
    intro x
    apply D.neg_eq_of_add_eq_zero
    rw [← hphi_add, D.add_right_neg, hphi0]
  have hphi_mul : ∀ x y : A, D.phi (D.mul x y) = D.mul (D.phi x) (D.phi y) := by
    intro x y
    unfold phi
    rw [D.mul_rpow, D.delta_mul]
    change D.add (D.mul (D.rpow x p) (D.rpow y p))
                 (D.nsmul p (D.add (D.add (D.mul (D.rpow x p) (D.delta y))
                                          (D.mul (D.rpow y p) (D.delta x)))
                                   (D.nsmul p (D.mul (D.delta x) (D.delta y))))) = _
    rw [D.nsmul_add_right, D.nsmul_add_right]
    rw [D.add_mul, D.mul_add, D.mul_add]
    rw [D.nsmul_mul_right, D.nsmul_mul_left, D.nsmul_mul_left, D.nsmul_mul_right]
    rw [D.mul_comm (D.delta x) (D.rpow y p)]
    -- Both sides equal `(x^p y^p + p•(x^p δy)) + (p•(y^p δx) + p•(p•(δx δy)))`!
    rw [D.add_assoc, D.add_assoc]
  exact ⟨hphi0, hphi1, hphi_add, hphi_neg, hphi_mul⟩

/-- Theorem 8B.1 (Bhatt–Scholze Distinguishedness Implies `p • 1 ∈ (ξ, φ(ξ))` — DERIVED, NOT POSTULATED!):
    In ANY Joyal `δ`-ring `(A, δ)` with prime `p`, if `ξ ∈ A` is distinguished (`δ(ξ) ∈ A^×`),
    then `p • 1 ∈ (ξ, φ(ξ))`! -/
theorem distinguished_implies_bhatt_scholze_prism (hp : IsPrime p) {xi : A}
    (hdist : D.IsDistinguished xi) :
    ∃ u v : A, D.nsmul p D.one = D.add (D.mul u xi) (D.mul v (D.phi xi)) := by
  rcases hdist with ⟨v, hv⟩
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
  -- `phi(xi) = xi^p + p • delta(xi)` implies `p • delta(xi) = phi(xi) + (-xi^p)`
  have h1 : D.add (D.nsmul p (D.delta xi)) (D.rpow xi p) = D.phi xi := by
    unfold phi; rw [D.add_comm]
  have h2 : D.nsmul p (D.delta xi) = D.add (D.neg (D.rpow xi p)) (D.phi xi) := by
    apply D.add_left_cancel (a := D.rpow xi p)
    rw [← D.add_assoc, D.add_right_neg, D.zero_add, D.add_comm, h1]
  -- Multiply both sides by `v` (where `delta(xi) * v = 1`):
  have h3 := congrArg (fun z => D.mul v z) h2
  rw [D.nsmul_mul_right, D.mul_comm v (D.delta xi), hv, D.mul_add] at h3
  have hxi_p : D.mul v (D.neg (D.rpow xi p)) = D.mul (D.neg (D.mul v (D.rpow xi m))) xi := by
    have hrp : D.rpow xi p = D.rpow xi (m + 1) := congrArg (D.rpow xi) hm
    rw [hrp, D.rpow_succ, D.mul_neg, D.neg_mul, D.mul_assoc]
  rw [hxi_p] at h3
  exact ⟨D.neg (D.mul v (D.rpow xi m)), v, h3⟩

/-- Canonical `AbstractPrism` constructed from ANY Joyal `δ`-ring `(A, δ)` and distinguished element `ξ`!
    Notice ZERO ideal-membership axioms are postulated: `prism_distinguished` and all `phi` hom laws
    are PROVED from `DeltaRing` + `IsDistinguished xi`! -/
noncomputable def toAbstractPrism (hp : IsPrime p) (xi : A) (hdist : D.IsDistinguished xi) :
    AbstractPrism A where
  zero := D.zero
  one := D.one
  add := D.add
  neg := D.neg
  mul := D.mul
  add_assoc := D.add_assoc
  add_comm := D.add_comm
  zero_add := D.zero_add
  add_left_neg := D.add_left_neg
  mul_comm := D.mul_comm
  mul_assoc := D.mul_assoc
  one_mul := D.one_mul
  add_mul := D.add_mul
  pElem := D.nsmul p D.one
  xi := xi
  phi := D.phi
  phi_zero := (D.phi_is_ring_end hp).1
  phi_one := (D.phi_is_ring_end hp).2.1
  phi_add := (D.phi_is_ring_end hp).2.2.1
  phi_mul := (D.phi_is_ring_end hp).2.2.2.2
  prism_distinguished := D.distinguished_implies_bhatt_scholze_prism hp hdist

/-- Theorem 8B.2 (Derived Prismatic Leg Non-Invariance for Distinguished `δ`-Ring Elements):
    In ANY Joyal `δ`-ring `(A, δ)` with prime `p`, if `ξ` is distinguished (`δ(ξ) ∈ A^×`)
    and `p • 1 ∉ (ξ)`, then `φ(ξ) ∉ (ξ)` and `φ(ξ) ≠ ξ`! -/
theorem distinguished_leg_non_invariant (hp : IsPrime p) {xi : A}
    (hdist : D.IsDistinguished xi) (hp_not_in_xi : ¬ D.IdealMem xi (D.nsmul p D.one)) :
    ¬ D.IdealMem xi (D.phi xi) ∧ D.phi xi ≠ xi := by
  let P := D.toAbstractPrism hp xi hdist
  have h1 : ¬ InPrincipalIdeal P (P.phi P.xi) := prism_leg_non_invariant P hp_not_in_xi
  have h2 : P.phi P.xi ≠ P.xi := prism_phi_xi_ne_xi P hp_not_in_xi
  exact ⟨h1, h2⟩

end DeltaRing

/-! ### Part C: Every `p`-Torsion-Free `FrobLiftRing` Is Canonically a `DeltaRing` + Concrete Distinguished Prism -/

/-- Theorem 8C.1 (Canonical `DeltaRing` from ANY `p`-Torsion-Free `FrobLiftRing (R, φ)`):
    By `p`-torsion-freeness, `δ(x) := (φ(x) - x^p) / p` is uniquely determined and satisfies
    all 4 Joyal `δ`-ring axioms, with `φ_δ(x) = x^p + p • δ(x) = φ(x)`! -/
noncomputable def FrobLiftRing.toDeltaRing {R : Type} {p : Nat} (A : FrobLiftRing R p) (hp : IsPrime p) :
    DeltaRing R p :=
  let deltaFn : R → R := fun x => Classical.choose (A.phi_lift x)
  have hspec : ∀ x : R, A.phi x = A.add (A.rpow x p) (A.nsmul p (deltaFn x)) :=
    fun x => Classical.choose_spec (A.phi_lift x)
  have hpow0 : A.rpow A.zero p = A.zero := by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
    have hrp : A.rpow A.zero p = A.rpow A.zero (m + 1) := congrArg (A.rpow A.zero) hm
    rw [hrp, A.rpow_succ, A.mul_zero]
  have hpow1 : A.rpow A.one p = A.one := by
    have hall : ∀ n : Nat, A.rpow A.one n = A.one := by
      intro n; induction n with | zero => rfl | succ n ih => rw [A.rpow_succ, ih, A.one_mul]
    exact hall p
  { zero := A.zero
    one := A.one
    add := A.add
    neg := A.neg
    mul := A.mul
    add_assoc := A.add_assoc
    add_comm := A.add_comm
    zero_add := A.zero_add
    add_left_neg := A.add_left_neg
    mul_assoc := A.mul_assoc
    mul_comm := A.mul_comm
    one_mul := A.one_mul
    mul_add := A.mul_add
    delta := deltaFn
    delta_zero := by
      apply A.p_torsion_free
      change A.nsmul p (deltaFn A.zero) = A.nsmul p A.zero
      have h0 := hspec A.zero
      rw [A.phi_zero, hpow0, A.zero_add] at h0
      rw [← h0, A.nsmul_zero_right]
    delta_one := by
      apply A.p_torsion_free
      change A.nsmul p (deltaFn A.one) = A.nsmul p A.zero
      have h1 := hspec A.one
      rw [A.phi_one, hpow1] at h1
      have h2 : A.add A.one (A.nsmul p (deltaFn A.one)) = A.add A.one A.zero := by
        rw [← h1, A.add_zero]
      rw [A.add_left_cancel h2, A.nsmul_zero_right]
    delta_mul := by
      intro x y
      apply A.p_torsion_free
      change A.nsmul p (deltaFn (A.mul x y)) =
        A.nsmul p (A.add (A.add (A.mul (A.rpow x p) (deltaFn y))
                                (A.mul (A.rpow y p) (deltaFn x)))
                         (A.nsmul p (A.mul (deltaFn x) (deltaFn y))))
      apply A.add_left_cancel (a := A.rpow (A.mul x y) p)
      rw [← hspec (A.mul x y), A.phi_mul, hspec x, hspec y]
      rw [A.mul_rpow, A.add_mul, A.mul_add, A.mul_add]
      rw [A.nsmul_add_right, A.nsmul_add_right]
      rw [A.nsmul_mul_right, A.nsmul_mul_left, A.nsmul_mul_left, A.nsmul_mul_right]
      rw [A.mul_comm (deltaFn x) (A.rpow y p), A.add_assoc, A.add_assoc]
    delta_add := by
      intro x y
      apply A.p_torsion_free
      let C := ringCarryP A.zero A.one A.add A.mul p x y
      change A.nsmul p (deltaFn (A.add x y)) =
        A.nsmul p (A.add (A.add (deltaFn x) (deltaFn y)) (A.neg C))
      -- Show `(x + y)^p = (x^p + y^p) + p • C` using `rpow_add_binom`!
      have hcarry : A.rpow (A.add x y) p = A.add (A.add (A.rpow x p) (A.rpow y p)) (A.nsmul p C) := by
        rw [A.rpow_add_binom x y p]
        have htop :
            A.sumR (p + 1) (fun k => A.nsmul (choose p k) (A.mul (A.rpow x k) (A.rpow y (p - k))))
            = A.add (A.sumR p (fun k => A.nsmul (choose p k) (A.mul (A.rpow x k) (A.rpow y (p - k)))))
                    (A.rpow x p) := by
          change A.add _ (A.nsmul (choose p p) (A.mul (A.rpow x p) (A.rpow y (p - p)))) = _
          rw [choose_self, Nat.sub_self, A.rpow_zero, A.mul_one, A.nsmul_succ, A.nsmul_zero, A.zero_add]
        rw [htop]
        have hp_eq : p = (p - 1) + 1 := by have := hp.1; omega
        have hsum_p :
            A.sumR p (fun k => A.nsmul (choose p k) (A.mul (A.rpow x k) (A.rpow y (p - k))))
            = A.sumR ((p - 1) + 1) (fun k => A.nsmul (choose p k) (A.mul (A.rpow x k) (A.rpow y (p - k)))) :=
          congrArg (fun n => A.sumR n _) hp_eq
        rw [hsum_p, A.sumR_succ_shift, choose_zero_right, Nat.sub_zero, A.rpow_zero, A.one_mul,
            A.nsmul_succ, A.nsmul_zero, A.zero_add]
        have hCeq :
            A.nsmul p C
            = A.sumR (p - 1) (fun j => A.nsmul (choose p (j + 1)) (A.mul (A.rpow x (j + 1)) (A.rpow y (p - (j + 1))))) := by
          have hsum_ns : ∀ (n : Nat) (f : Nat → R),
              A.nsmul p (ringSum A.zero A.add n f) = A.sumR n (fun i => A.nsmul p (f i)) := by
            intro n f
            induction n with
            | zero => exact A.nsmul_zero_right p
            | succ n ih =>
              change A.nsmul p (A.add (ringSum A.zero A.add n f) (f n)) = A.add _ _
              rw [A.nsmul_add_right, ih]
          change A.nsmul p (ringSum A.zero A.add (p - 1) (fun j => A.nsmul (choose p (j + 1) / p) (A.mul (A.rpow x (j + 1)) (A.rpow y (p - (j + 1)))))) = _
          rw [hsum_ns]
          apply A.sumR_congr
          intro j hj
          rw [← A.nsmul_mul]
          have hp2 := hp.1
          have hdvd := prime_dvd_choose hp (k := j + 1) (by omega) (by omega)
          rw [Nat.mul_div_cancel' hdvd]
        rw [← hCeq]
        calc
          A.add (A.add (A.rpow y p) (A.nsmul p C)) (A.rpow x p)
              = A.add (A.rpow x p) (A.add (A.rpow y p) (A.nsmul p C)) := A.add_comm _ _
          _ = A.add (A.add (A.rpow x p) (A.rpow y p)) (A.nsmul p C) := (A.add_assoc _ _ _).symm
      apply A.add_left_cancel (a := A.rpow (A.add x y) p)
      rw [← hspec (A.add x y), A.phi_add, hspec x, hspec y, hcarry]
      rw [A.nsmul_add_right, A.nsmul_add_right, A.nsmul_neg]
      have hcancel : ∀ U V W : R, A.add (A.add U W) (A.add V (A.neg W)) = A.add U V := by
        intro U V W
        calc
          A.add (A.add U W) (A.add V (A.neg W))
              = A.add U (A.add W (A.add V (A.neg W))) := A.add_assoc _ _ _
          _ = A.add U (A.add V (A.add W (A.neg W))) := by
                congr 1; rw [← A.add_assoc, A.add_comm W V, A.add_assoc]
          _ = A.add U V := by rw [A.add_right_neg, A.add_zero]
      rw [hcancel]
      calc
        A.add (A.add (A.rpow x p) (A.nsmul p (deltaFn x))) (A.add (A.rpow y p) (A.nsmul p (deltaFn y)))
            = A.add (A.rpow x p) (A.add (A.nsmul p (deltaFn x)) (A.add (A.rpow y p) (A.nsmul p (deltaFn y)))) := A.add_assoc _ _ _
        _ = A.add (A.rpow x p) (A.add (A.rpow y p) (A.add (A.nsmul p (deltaFn x)) (A.nsmul p (deltaFn y)))) := by
              congr 1; rw [← A.add_assoc, A.add_comm (A.nsmul p (deltaFn x)) (A.rpow y p), A.add_assoc]
        _ = A.add (A.add (A.rpow x p) (A.rpow y p)) (A.add (A.nsmul p (deltaFn x)) (A.nsmul p (deltaFn y))) := (A.add_assoc _ _ _).symm }

/-- Concrete Joyal `δ`-ring on `Z` for every prime `p`. -/
noncomputable def intDeltaRing (p : Nat) (hp : IsPrime p) : DeltaRing Int p :=
  (intFrobLiftRing p hp).toDeltaRing hp

/-- Concrete Joyal `δ`-ring on `Z[ε]/(ε^2)` with non-trivial `φ(a + bε) = a` for every prime `p`. -/
noncomputable def dualIntDeltaRing (p : Nat) (hp : IsPrime p) : DeltaRing (Int × Int) p :=
  (dualIntFrobLiftRing p hp).toDeltaRing hp

/-- Helper: `2` is prime (`IsPrime 2`). -/
theorem isPrime_two_witness : IsPrime 2 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

/-- Theorem 8C.2 (Concrete Non-Degenerate Algebraic Distinguished `δ`-Pair / Pre-Prism Witness):
    In the Joyal `δ`-ring `Z[ε]/(ε^2)` at `p = 2` (`dualIntDeltaRing 2`), the element
    `ξ = 2 + ε = (2, 1)` is genuinely distinguished (`δ(ξ) = (-1, -2)`, with explicit inverse
    `(-1, 2)`), obeys `2 • 1 = (2, 0) ∉ (ξ)`, and therefore has non-invariant leg
    `φ(ξ) ∉ (ξ)` and `φ(ξ) ≠ ξ` derived purely from Theorem 8B!
    (Scope note: derived `(p, ξ)`-adic completeness is not formalized in Lean; the `2`-adic
    completion `(Z_2[ε]/(ε^2), (2 + ε))` is the corresponding Bhatt–Scholze prism.) -/
theorem dualInt_p2_nondegenerate_distinguished_prism :
    let D := dualIntDeltaRing 2 isPrime_two_witness
    let xi : Int × Int := (2, 1)
    D.IsDistinguished xi ∧ ¬ D.IdealMem xi (D.nsmul 2 D.one) ∧
    ¬ D.IdealMem xi (D.phi xi) ∧ D.phi xi ≠ xi := by
  let hp2 := isPrime_two_witness
  let A := dualIntFrobLiftRing 2 hp2
  let D := dualIntDeltaRing 2 hp2
  let xi : Int × Int := (2, 1)
  -- Identify `D.delta xi = (-1, -2)` using `2`-torsion-freeness of `A`!
  have hdelta_xi : D.delta xi = (-1, -2) := by
    have hspec : A.phi xi = A.add (A.rpow xi 2) (A.nsmul 2 (D.delta xi)) :=
      Classical.choose_spec (A.phi_lift xi)
    apply A.p_torsion_free
    change A.nsmul 2 (D.delta xi) = A.nsmul 2 (-1, -2)
    have hphi_val : A.phi xi = (2, 0) := rfl
    have hrpow_val : A.rpow xi 2 = (4, 4) := rfl
    have hns_rhs : A.nsmul 2 (-1, -2) = (-2, -4) := rfl
    have hadd_eq : A.add (4, 4) (A.nsmul 2 (D.delta xi)) = (2, 0) := by
      rw [← hphi_val, ← hrpow_val]; exact hspec.symm
    have h1 : 4 + (A.nsmul 2 (D.delta xi)).1 = 2 := congrArg Prod.fst hadd_eq
    have h2 : 4 + (A.nsmul 2 (D.delta xi)).2 = 0 := congrArg Prod.snd hadd_eq
    rw [hns_rhs]
    exact Prod.ext (by omega) (by omega)
  have hdist : D.IsDistinguished xi := by
    refine ⟨(-1, 2), ?_⟩
    rw [hdelta_xi]
    rfl
  have hp_not_in_xi : ¬ D.IdealMem xi (D.nsmul 2 D.one) := by
    rintro ⟨⟨u, v⟩, h⟩
    have h2one : D.nsmul 2 D.one = (2, 0) := rfl
    rw [h2one] at h
    have h1 : (2 : Int) = u * 2 := congrArg Prod.fst h
    have h2 : (0 : Int) = u * 1 + v * 2 := congrArg Prod.snd h
    omega
  have ⟨hleg, hne⟩ := D.distinguished_leg_non_invariant hp2 hdist hp_not_in_xi
  exact ⟨hdist, hp_not_in_xi, hleg, hne⟩

end RuliadShtuka
