/-
  RuliadShtuka/FunctionFieldMason.lean
  Genuine zero-dependency Lean 4 formalization of the Mason-Stothers Theorem
  over polynomials k[t] for ANY field k, plus concrete instantiation over F_p[t]:
    - Full FieldStruct k + concrete prime field F_p (multiplicative inverse via FLT),
    - Polynomial ring k[t] (coefficient-function representation with finite support),
    - Real formal derivative d/dt with proved linearity, Leibniz rule, power rule,
      degree drop, and char-p Frobenius kernel theorem (deriv (f^p) = 0 in F_p[t]),
    - Real polynomial Euclidean division and constructive Bezout GCD,
    - Real Wronskian W(a, b) = a * b' - a' * b with proved identity W(a, b) = a * c' - a' * c
      and proved degree bound deg(W) + 1 <= deg(a) + deg(b),
    - Real Snyder-Mason-Stothers Theorem (mason_stothers_over_field & mason_stothers_over_Fp):
        deg(c) + 1 <= deg(a / gcd(a, a')) + deg(b / gcd(b, b')) + deg(c / gcd(c, c)),
    - Real squarefree-multiplicity lemma: q^m | f => q^(m-1) | f', certifying that
      f / gcd(f, f') divides the squarefree radical rad(f).
-/
import RuliadShtuka.PrimeArith

namespace RuliadShtuka

/-! ### 1. Field Structure & Concrete Prime Field F_p -/

/-- Minimal zero-dependency field axioms with decidable equality. -/
structure FieldStruct (k : Type) where
  zero : k
  one : k
  add : k → k → k
  neg : k → k
  mul : k → k → k
  inv : k → k
  decEq : DecidableEq k
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FieldStruct

variable {k : Type} (F : FieldStruct k)

def sub (a b : k) : k := F.add a (F.neg b)

def natCast : Nat → k
  | 0 => F.zero
  | n + 1 => F.add (natCast n) F.one

theorem add_zero (a : k) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : k) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem add_left_cancel {a b c : k} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_one (a : k) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem add_mul (a b c : k) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem mul_zero (a : k) : F.mul a F.zero = F.zero := by
  apply F.add_left_cancel (a := F.mul a F.zero)
  rw [← F.mul_add, F.zero_add, F.add_zero]

theorem zero_mul (a : k) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : k} (h : F.add a b = F.zero) : b = F.neg a := by
  apply F.add_left_cancel (a := a)
  rw [h, F.add_right_neg]

theorem neg_zero : F.neg F.zero = F.zero :=
  (F.neg_eq_of_add_eq_zero (F.zero_add F.zero)).symm

theorem neg_neg (a : k) : F.neg (F.neg a) = a :=
  (F.neg_eq_of_add_eq_zero (F.add_left_neg a)).symm

theorem neg_add (a b : k) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply F.neg_eq_of_add_eq_zero
  calc
    F.add (F.add a b) (F.add (F.neg a) (F.neg b))
        = F.add a (F.add b (F.add (F.neg a) (F.neg b))) := F.add_assoc _ _ _
    _ = F.add a (F.add (F.neg a) (F.add b (F.neg b))) := by
          congr 1; rw [← F.add_assoc, F.add_comm b (F.neg a), F.add_assoc]
    _ = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := (F.add_assoc _ _ _).symm
    _ = F.zero := by rw [F.add_right_neg, F.add_right_neg, F.zero_add]

theorem mul_neg (a b : k) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.neg_eq_of_add_eq_zero
  rw [← F.mul_add, F.add_right_neg, F.mul_zero]

theorem neg_mul (a b : k) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem sub_self (a : k) : F.sub a a = F.zero := F.add_right_neg a

theorem sub_zero (a : k) : F.sub a F.zero = a := by
  unfold sub; rw [F.neg_zero, F.add_zero]

theorem zero_sub (a : k) : F.sub F.zero a = F.neg a := by
  unfold sub; rw [F.zero_add]

theorem sub_add_cancel (a b : k) : F.add (F.sub a b) b = a := by
  unfold sub; rw [F.add_assoc, F.add_left_neg, F.add_zero]

theorem mul_sub (a b c : k) : F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  unfold sub; rw [F.mul_add, F.mul_neg]

theorem sub_mul (a b c : k) : F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  unfold sub; rw [F.add_mul, F.neg_mul]

theorem mul_ne_zero {a b : k} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  have h1 : F.mul (F.mul a b) (F.inv b) = F.zero := by rw [h, F.zero_mul]
  rw [F.mul_assoc, F.mul_inv_cancel b hb, F.mul_one] at h1
  exact ha h1

theorem natCast_add (m n : Nat) : F.natCast (m + n) = F.add (F.natCast m) (F.natCast n) := by
  induction n with
  | zero => simp [natCast, F.add_zero]
  | succ n ih =>
    have heq : m + (n + 1) = (m + n) + 1 := by omega
    rw [heq]
    simp only [natCast, ih, F.add_assoc]

/-- Finite sum `∑_{i=0}^{n-1} f i` over the field `F`. -/
def sumF : Nat → (Nat → k) → k
  | 0, _ => F.zero
  | n + 1, f => F.add (sumF n f) (f n)

theorem sumF_congr {n : Nat} {f g : Nat → k} (h : ∀ i, i < n → f i = g i) :
    F.sumF n f = F.sumF n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumF]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumF_zero (n : Nat) : F.sumF n (fun _ => F.zero) = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumF, ih, F.zero_add]

theorem sumF_add (n : Nat) (f g : Nat → k) :
    F.sumF n (fun i => F.add (f i) (g i)) = F.add (F.sumF n f) (F.sumF n g) := by
  induction n with
  | zero => simp [sumF, F.zero_add]
  | succ n ih =>
    simp only [sumF, ih]
    calc
      F.add (F.add (F.sumF n f) (F.sumF n g)) (F.add (f n) (g n))
          = F.add (F.sumF n f) (F.add (F.sumF n g) (F.add (f n) (g n))) := F.add_assoc _ _ _
      _ = F.add (F.sumF n f) (F.add (f n) (F.add (F.sumF n g) (g n))) := by
            congr 1; rw [← F.add_assoc, F.add_comm (F.sumF n g) (f n), F.add_assoc]
      _ = F.add (F.add (F.sumF n f) (f n)) (F.add (F.sumF n g) (g n)) := (F.add_assoc _ _ _).symm

theorem sumF_neg (n : Nat) (f : Nat → k) :
    F.sumF n (fun i => F.neg (f i)) = F.neg (F.sumF n f) := by
  induction n with
  | zero => simp [sumF, F.neg_zero]
  | succ n ih => simp only [sumF, ih, F.neg_add]

theorem sumF_mul_left (n : Nat) (c : k) (f : Nat → k) :
    F.sumF n (fun i => F.mul c (f i)) = F.mul c (F.sumF n f) := by
  induction n with
  | zero => simp [sumF, F.mul_zero]
  | succ n ih => simp only [sumF, ih, F.mul_add]

theorem sumF_mul_right (n : Nat) (c : k) (f : Nat → k) :
    F.sumF n (fun i => F.mul (f i) c) = F.mul (F.sumF n f) c := by
  induction n with
  | zero => simp [sumF, F.zero_mul]
  | succ n ih => simp only [sumF, ih, F.add_mul]

theorem sumF_succ_shift (n : Nat) (f : Nat → k) :
    F.sumF (n + 1) f = F.add (f 0) (F.sumF n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp [sumF, F.zero_add, F.add_zero]
  | succ n ih =>
    have h1 : F.sumF (n + 2) f = F.add (F.sumF (n + 1) f) (f (n + 1)) := rfl
    have h2 : F.sumF (n + 1) (fun i => f (i + 1)) = F.add (F.sumF n (fun i => f (i + 1))) (f (n + 1)) := rfl
    rw [h1, h2, ih, F.add_assoc]

theorem sumF_reverse (n : Nat) (f : Nat → k) :
    F.sumF n f = F.sumF n (fun i => f (n - 1 - i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : F.sumF (n + 1) f = F.add (F.sumF n f) (f n) := rfl
    rw [h1, ih, F.sumF_succ_shift]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [F.add_comm]
    congr 1
    apply F.sumF_congr
    intro i hi
    have hsub : n - (i + 1) = n - 1 - i := by omega
    rw [hsub]

/-- Single-term extraction from `sumF` when all other indices vanish. -/
theorem sumF_eq_single {n m : Nat} {f : Nat → k} (hm : m < n)
    (hzero : ∀ i, i < n → i ≠ m → f i = F.zero) :
    F.sumF n f = f m := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumF]
    by_cases hmn : m = n
    · subst hmn
      have hz : F.sumF m f = F.zero := by
        rw [← F.sumF_zero m]
        apply F.sumF_congr
        intro i hi
        exact hzero i (by omega) (by omega)
      rw [hz, F.zero_add]
    · have hm' : m < n := by omega
      rw [ih hm' (fun i hi hne => hzero i (by omega) hne), hzero n (by omega) (by omega), F.add_zero]

/-- Concrete prime field `F_p = Fin p` for any prime `p`, with inverse via Fermat's Little Theorem. -/
def fpField (p : Nat) (hp : IsPrime p) : FieldStruct (Fin p) :=
  have hp_pos : 0 < p := hp.pos
  { zero := ⟨0, hp_pos⟩
    one := ⟨1 % p, Nat.mod_lt 1 hp_pos⟩
    add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ hp_pos⟩
    neg := fun a => ⟨(p - a.val % p) % p, Nat.mod_lt _ hp_pos⟩
    mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ hp_pos⟩
    inv := fun a => ⟨(a.val ^ (p - 2)) % p, Nat.mod_lt _ hp_pos⟩
    decEq := inferInstance
    zero_ne_one := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.1
      rw [h1] at hv
      omega
    add_assoc := fun a b c => by
      apply Fin.ext
      simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    add_comm := fun a b => by
      apply Fin.ext
      simp only [Nat.add_comm]
    zero_add := fun a => by
      apply Fin.ext
      simp only [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
    add_left_neg := fun a => by
      apply Fin.ext
      have hlt : a.val < p := a.isLt
      simp only [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod]
      have hsub : p - a.val + a.val = p := by omega
      rw [hsub, Nat.mod_self]
    mul_assoc := fun a b c => by
      apply Fin.ext
      simp only [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]
    mul_comm := fun a b => by
      apply Fin.ext
      simp only [Nat.mul_comm]
    one_mul := fun a => by
      apply Fin.ext
      have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.1
      simp only [h1, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
    mul_add := fun a b c => by
      apply Fin.ext
      simp only [Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_add]
    mul_inv_cancel := fun a ha => by
      apply Fin.ext
      simp only [Nat.mul_mod_mod]
      have ha_pos : 0 < a.val := by
        cases h : a.val with
        | zero => exact False.elim (ha (Fin.ext h))
        | succ _ => omega
      have ha_nd : ¬ (p ∣ a.val) := by
        intro hd
        have := Nat.le_of_dvd ha_pos hd
        have := a.isLt
        omega
      have hp1 : (p - 2) + 1 = p - 1 := by have := hp.1; omega
      have hpow : a.val * a.val ^ (p - 2) = a.val ^ (p - 1) := by
        rw [← hp1, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      -- From Fermat's Little Theorem: `p ∣ a^p - a = a * (a^(p-1) - 1)`
      have hf := fermat_nat hp a.val
      have hpow_ge : 1 ≤ a.val ^ (p - 1) := Nat.pow_pos ha_pos
      have hpa : (a.val : Int) ^ p - (a.val : Int) = (a.val : Int) * ((a.val : Int) ^ (p - 1) - 1) := by
        have hp' : (p - 1) + 1 = p := by have := hp.1; omega
        have aux : ∀ x : Int, x ^ p = x * x ^ (p - 1) := fun x => by
          conv => lhs; rw [← hp', Int.pow_succ, Int.mul_comm]
        rw [aux (a.val : Int), Int.mul_sub, Int.mul_one]
      rw [hpa] at hf
      rw [int_coe_dvd_iff, Int.natAbs_mul, Int.natAbs_natCast] at hf
      rcases hp.dvd_mul hf with hbad | hdiff
      · exact False.elim (ha_nd hbad)
      · have hcast : ((a.val ^ (p - 1) - 1 : Nat) : Int) = (a.val : Int) ^ (p - 1) - 1 := by
          have : ((a.val ^ (p - 1) : Nat) : Int) = (a.val : Int) ^ (p - 1) := Int.natCast_pow _ _
          omega
        have hnat_dvd : p ∣ a.val ^ (p - 1) - 1 := by
          rw [← hcast, Int.natAbs_natCast] at hdiff
          exact hdiff
        rcases hnat_dvd with ⟨q, hq⟩
        have heq : a.val ^ (p - 1) = 1 + p * q := by omega
        rw [heq, Nat.add_mul_mod_self_left] }

theorem fpField_natCast {p : Nat} (hp : IsPrime p) (n : Nat) :
    ((fpField p hp).natCast n).val = n % p := by
  induction n with
  | zero => simp [natCast, fpField]
  | succ n ih =>
    change (((fpField p hp).natCast n).val + 1 % p) % p = (n + 1) % p
    rw [ih]
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.1
    rw [h1, Nat.mod_add_mod]

theorem fpField_natCast_prime {p : Nat} (hp : IsPrime p) :
    (fpField p hp).natCast p = (fpField p hp).zero := by
  apply Fin.ext
  rw [fpField_natCast hp p, Nat.mod_self]
  rfl

/-! ### 2. Polynomial Ring k[t] (Coefficient Functions with Finite Support) -/

def pZero : Nat → k := fun _ => F.zero

def pOne : Nat → k := fun i => if i = 0 then F.one else F.zero

def pConst (c : k) : Nat → k := fun i => if i = 0 then c else F.zero

def pMonomial (c : k) (d : Nat) : Nat → k := fun i => if i = d then c else F.zero

def pAdd (f g : Nat → k) : Nat → k := fun i => F.add (f i) (g i)

def pNeg (f : Nat → k) : Nat → k := fun i => F.neg (f i)

def pSub (f g : Nat → k) : Nat → k := fun i => F.sub (f i) (g i)

/-- Cauchy product `(f * g)_n = ∑_{i=0}^{n} f_i * g_{n - i}`. -/
def pMul (f g : Nat → k) : Nat → k :=
  fun n => F.sumF (n + 1) (fun i => F.mul (f i) (g (n - i)))

def pPow (f : Nat → k) : Nat → (Nat → k)
  | 0 => F.pOne
  | n + 1 => F.pMul (pPow f n) f

/-- Formal derivative `(d/dt f)_i = (i + 1) * f_{i + 1}`. -/
def pDeriv (f : Nat → k) : Nat → k :=
  fun i => F.mul (F.natCast (i + 1)) (f (i + 1))

/-- Exact degree predicate: `f d ≠ 0` and `f i = 0` for all `i > d`. -/
def IsDeg (f : Nat → k) (d : Nat) : Prop :=
  f d ≠ F.zero ∧ ∀ i : Nat, d < i → f i = F.zero

/-- Upper degree bound: `f i = 0` for all `i > N`. -/
def HasBound (f : Nat → k) (N : Nat) : Prop :=
  ∀ i : Nat, N < i → f i = F.zero

/-- Polynomial divisibility `g ∣ f` inside bounded polynomials. -/
def PolyDvd (g f : Nat → k) : Prop :=
  ∃ q : Nat → k, ∃ N : Nat, F.HasBound q N ∧ F.pMul g q = f

/-- Polynomial coprimality via Bezout identity `u * a + v * b = 1`. -/
def PolyCoprime (a b : Nat → k) : Prop :=
  ∃ u v : Nat → k, ∃ Nu Nv : Nat,
    F.HasBound u Nu ∧ F.HasBound v Nv ∧ F.pAdd (F.pMul u a) (F.pMul v b) = F.pOne

/-! ### 3. Polynomial Ring Laws & Degree Theorems -/

theorem pAdd_comm (f g : Nat → k) : F.pAdd f g = F.pAdd g f := by
  funext i; exact F.add_comm _ _

theorem pAdd_assoc (f g h : Nat → k) : F.pAdd (F.pAdd f g) h = F.pAdd f (F.pAdd g h) := by
  funext i; exact F.add_assoc _ _ _

theorem pZero_add (f : Nat → k) : F.pAdd F.pZero f = f := by
  funext i; exact F.zero_add _

theorem pAdd_zero (f : Nat → k) : F.pAdd f F.pZero = f := by
  funext i; exact F.add_zero _

theorem pSub_eq_add_neg (f g : Nat → k) : F.pSub f g = F.pAdd f (F.pNeg g) := rfl

theorem pAdd_sub_cancel (f g : Nat → k) : F.pAdd (F.pSub f g) g = f := by
  funext i; exact F.sub_add_cancel _ _

theorem pMul_comm (f g : Nat → k) : F.pMul f g = F.pMul g f := by
  funext n
  unfold pMul
  rw [F.sumF_reverse (n + 1)]
  apply F.sumF_congr
  intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, F.mul_comm]

theorem pMul_zero (f : Nat → k) : F.pMul f F.pZero = F.pZero := by
  funext n
  unfold pMul pZero
  conv => rhs; rw [← F.sumF_zero (n + 1)]
  apply F.sumF_congr
  intro i _
  exact F.mul_zero _

theorem pZero_mul (f : Nat → k) : F.pMul F.pZero f = F.pZero := by
  rw [F.pMul_comm, F.pMul_zero]

theorem pOne_mul (f : Nat → k) : F.pMul F.pOne f = f := by
  funext n
  unfold pMul pOne
  rw [F.sumF_eq_single (m := 0) (by omega)]
  · simp [F.one_mul]
  · intro i _ hne
    simp [hne, F.zero_mul]

theorem pMul_one (f : Nat → k) : F.pMul f F.pOne = f := by
  rw [F.pMul_comm, F.pOne_mul]

theorem pMul_add (f g h : Nat → k) : F.pMul f (F.pAdd g h) = F.pAdd (F.pMul f g) (F.pMul f h) := by
  funext n
  unfold pMul pAdd
  rw [← F.sumF_add]
  apply F.sumF_congr
  intro i _
  exact F.mul_add _ _ _

theorem pAdd_mul (f g h : Nat → k) : F.pMul (F.pAdd f g) h = F.pAdd (F.pMul f h) (F.pMul g h) := by
  rw [F.pMul_comm, F.pMul_add, F.pMul_comm h f, F.pMul_comm h g]

theorem pMul_neg (f g : Nat → k) : F.pMul f (F.pNeg g) = F.pNeg (F.pMul f g) := by
  funext n
  unfold pMul pNeg
  rw [← F.sumF_neg]
  apply F.sumF_congr
  intro i _
  exact F.mul_neg _ _

theorem pNeg_mul (f g : Nat → k) : F.pMul (F.pNeg f) g = F.pNeg (F.pMul f g) := by
  rw [F.pMul_comm, F.pMul_neg, F.pMul_comm]

theorem pMul_sub (f g h : Nat → k) : F.pMul f (F.pSub g h) = F.pSub (F.pMul f g) (F.pMul f h) := by
  rw [F.pSub_eq_add_neg, F.pMul_add, F.pMul_neg, ← F.pSub_eq_add_neg]

theorem pSub_mul (f g h : Nat → k) : F.pMul (F.pSub f g) h = F.pSub (F.pMul f h) (F.pMul g h) := by
  rw [F.pMul_comm, F.pMul_sub, F.pMul_comm h f, F.pMul_comm h g]

/-- Double-sum triangular transposition lemma for polynomial associativity. -/
theorem sumF_triangle_swap (n : Nat) (T : Nat → Nat → k) :
    F.sumF (n + 1) (fun j => F.sumF (j + 1) (fun i => T i (j - i)))
    = F.sumF (n + 1) (fun i => F.sumF (n - i + 1) (fun r => T i r)) := by
  induction n with
  | zero => simp [sumF, F.zero_add]
  | succ n ih =>
    have hL : F.sumF (n + 2) (fun j => F.sumF (j + 1) (fun i => T i (j - i)))
        = F.add (F.sumF (n + 1) (fun j => F.sumF (j + 1) (fun i => T i (j - i))))
                (F.sumF (n + 2) (fun i => T i (n + 1 - i))) := rfl
    rw [hL, ih]
    have hR : F.sumF (n + 2) (fun i => F.sumF (n + 1 - i + 1) (fun r => T i r))
        = F.add (F.sumF (n + 1) (fun i => F.sumF (n + 1 - i + 1) (fun r => T i r)))
                (F.sumF 1 (fun r => T (n + 1) r)) := by
      have : n + 1 - (n + 1) + 1 = 1 := by omega
      change F.add (F.sumF (n + 1) (fun i => F.sumF (n + 1 - i + 1) (fun r => T i r)))
                   (F.sumF (n + 1 - (n + 1) + 1) (fun r => T (n + 1) r)) = _
      rw [this]
    rw [hR]
    have hsplit : F.sumF (n + 1) (fun i => F.sumF (n + 1 - i + 1) (fun r => T i r))
        = F.add (F.sumF (n + 1) (fun i => F.sumF (n - i + 1) (fun r => T i r)))
                (F.sumF (n + 1) (fun i => T i (n + 1 - i))) := by
      rw [← F.sumF_add]
      apply F.sumF_congr
      intro i hi
      have hidx : n + 1 - i + 1 = (n - i + 1) + 1 := by omega
      have hidx2 : n - i + 1 = n + 1 - i := by omega
      rw [hidx]
      change F.add (F.sumF (n - i + 1) (fun r => T i r)) (T i (n - i + 1)) = _
      rw [hidx2]
    rw [hsplit, F.add_assoc]
    congr 1
    change F.add (F.sumF (n + 1) (fun i => T i (n + 1 - i))) (T (n + 1) (n + 1 - (n + 1)))
        = F.add (F.sumF (n + 1) (fun i => T i (n + 1 - i))) (F.add F.zero (T (n + 1) 0))
    rw [Nat.sub_self, F.zero_add]

theorem pMul_assoc (f g h : Nat → k) : F.pMul (F.pMul f g) h = F.pMul f (F.pMul g h) := by
  funext n
  unfold pMul
  have h1 : F.sumF (n + 1) (fun j => F.mul (F.sumF (j + 1) (fun i => F.mul (f i) (g (j - i)))) (h (n - j)))
      = F.sumF (n + 1) (fun j => F.sumF (j + 1) (fun i => F.mul (F.mul (f i) (g (j - i))) (h (n - j)))) := by
    apply F.sumF_congr
    intro j _
    rw [← F.sumF_mul_right]
  rw [h1]
  have hswap := F.sumF_triangle_swap n (fun i r => F.mul (F.mul (f i) (g r)) (h (n - (i + r))))
  have hmatch1 : F.sumF (n + 1) (fun j => F.sumF (j + 1) (fun i => F.mul (F.mul (f i) (g (j - i))) (h (n - j))))
      = F.sumF (n + 1) (fun j => F.sumF (j + 1) (fun i => F.mul (F.mul (f i) (g (j - i))) (h (n - (i + (j - i)))))) := by
    apply F.sumF_congr; intro j _
    apply F.sumF_congr; intro i hi
    have : i + (j - i) = j := by omega
    rw [this]
  rw [hmatch1, hswap]
  apply F.sumF_congr
  intro i hi
  rw [← F.sumF_mul_left]
  apply F.sumF_congr
  intro r hr
  have hsub : n - (i + r) = (n - i) - r := by omega
  rw [hsub, F.mul_assoc]

theorem isDeg_unique {f : Nat → k} {d1 d2 : Nat} (h1 : F.IsDeg f d1) (h2 : F.IsDeg f d2) :
    d1 = d2 := by
  by_cases hlt : d1 < d2
  · exact False.elim (h2.1 (h1.2 d2 hlt))
  · by_cases hgt : d2 < d1
    · exact False.elim (h1.1 (h2.2 d1 hgt))
    · omega

theorem hasBound_of_isDeg {f : Nat → k} {d : Nat} (h : F.IsDeg f d) : F.HasBound f d := h.2

theorem hasBound_mono {f : Nat → k} {M N : Nat} (h : F.HasBound f M) (hle : M ≤ N) :
    F.HasBound f N := fun i hi => h i (by omega)

theorem hasBound_pZero : F.HasBound F.pZero 0 := fun _ _ => rfl

theorem hasBound_pOne : F.HasBound F.pOne 0 := by
  intro i hi
  unfold pOne
  have hne : i ≠ 0 := by omega
  simp [hne]

theorem hasBound_pAdd {f g : Nat → k} {M N : Nat} (hf : F.HasBound f M) (hg : F.HasBound g N) :
    F.HasBound (F.pAdd f g) (Nat.max M N) := by
  intro i hi
  unfold pAdd
  have hM : M ≤ Nat.max M N := Nat.le_max_left M N
  have hN : N ≤ Nat.max M N := Nat.le_max_right M N
  rw [hf i (by omega), hg i (by omega), F.zero_add]

theorem hasBound_pSub {f g : Nat → k} {M N : Nat} (hf : F.HasBound f M) (hg : F.HasBound g N) :
    F.HasBound (F.pSub f g) (Nat.max M N) := by
  intro i hi
  unfold pSub
  have hM : M ≤ Nat.max M N := Nat.le_max_left M N
  have hN : N ≤ Nat.max M N := Nat.le_max_right M N
  rw [hf i (by omega), hg i (by omega), F.sub_zero]

theorem hasBound_pMul {f g : Nat → k} {M N : Nat} (hf : F.HasBound f M) (hg : F.HasBound g N) :
    F.HasBound (F.pMul f g) (M + N) := by
  intro n hn
  unfold pMul
  rw [← F.sumF_zero (n + 1)]
  apply F.sumF_congr
  intro i _
  by_cases hi : M < i
  · rw [hf i hi, F.zero_mul]
  · rw [hg (n - i) (by omega), F.mul_zero]

theorem hasBound_pDeriv {f : Nat → k} {N : Nat} (hf : F.HasBound f N) :
    F.HasBound (F.pDeriv f) N := by
  intro i hi
  unfold pDeriv
  rw [hf (i + 1) (by omega), F.mul_zero]

/-- Every bounded polynomial is either identically zero or has a unique exact degree `d ≤ N`. -/
theorem zero_or_exists_isDeg : ∀ (N : Nat) (f : Nat → k), F.HasBound f N →
    f = F.pZero ∨ ∃ d : Nat, d ≤ N ∧ F.IsDeg f d := by
  intro N
  induction N with
  | zero =>
    intro f hf
    letI := F.decEq
    by_cases h0 : f 0 = F.zero
    · left
      funext i
      cases i with
      | zero => exact h0
      | succ i => exact hf (i + 1) (by omega)
    · right
      exact ⟨0, Nat.le_refl 0, h0, hf⟩
  | succ N ih =>
    intro f hf
    letI := F.decEq
    by_cases htop : f (N + 1) = F.zero
    · have hf' : F.HasBound f N := by
        intro i hi
        by_cases heq : i = N + 1
        · subst heq; exact htop
        · exact hf i (by omega)
      rcases ih f hf' with rfl | ⟨d, hdle, hdeg⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨d, by omega, hdeg⟩
    · exact Or.inr ⟨N + 1, Nat.le_refl _, htop, hf⟩

/-- Degree of a product of nonzero polynomials over a field: `deg(f * g) = deg(f) + deg(g)`. -/
theorem isDeg_pMul {f g : Nat → k} {df dg : Nat} (hf : F.IsDeg f df) (hg : F.IsDeg g dg) :
    F.IsDeg (F.pMul f g) (df + dg) := by
  refine ⟨?_, F.hasBound_pMul hf.2 hg.2⟩
  unfold pMul
  rw [F.sumF_eq_single (m := df) (by omega)]
  · have hsub : df + dg - df = dg := by omega
    rw [hsub]
    exact F.mul_ne_zero hf.1 hg.1
  · intro i _ hne
    by_cases hlt : df < i
    · rw [hf.2 i hlt, F.zero_mul]
    · rw [hg.2 (df + dg - i) (by omega), F.mul_zero]

/-- Divisibility implies degree inequality `deg(g) ≤ deg(f)` for nonzero `f`. -/
theorem deg_le_of_polyDvd {g f : Nat → k} {dg df : Nat}
    (hg : F.IsDeg g dg) (hf : F.IsDeg f df) (hdvd : F.PolyDvd g f) :
    dg ≤ df ∧ ∃ dq : Nat, ∃ q : Nat → k, F.IsDeg q dq ∧ F.pMul g q = f ∧ dg + dq = df := by
  rcases hdvd with ⟨q, Nq, hbq, hmul⟩
  rcases F.zero_or_exists_isDeg Nq q hbq with rfl | ⟨dq, _, hqdeg⟩
  · exfalso
    rw [F.pMul_zero] at hmul
    exact hf.1 (congrFun hmul df).symm
  · have hprod := F.isDeg_pMul hg hqdeg
    rw [hmul] at hprod
    have heq := F.isDeg_unique hprod hf
    exact ⟨by omega, dq, q, hqdeg, hmul, heq⟩

/-! ### 4. Formal Derivative Laws (Linearity, Leibniz Rule, Frobenius Kernel in F_p[t]) -/

theorem pDeriv_add (f g : Nat → k) : F.pDeriv (F.pAdd f g) = F.pAdd (F.pDeriv f) (F.pDeriv g) := by
  funext i; unfold pDeriv pAdd; exact F.mul_add _ _ _

theorem pDeriv_neg (f : Nat → k) : F.pDeriv (F.pNeg f) = F.pNeg (F.pDeriv f) := by
  funext i; unfold pDeriv pNeg; exact F.mul_neg _ _

theorem pDeriv_sub (f g : Nat → k) : F.pDeriv (F.pSub f g) = F.pSub (F.pDeriv f) (F.pDeriv g) := by
  funext i; unfold pDeriv pSub; exact F.mul_sub _ _ _

/-- Real Leibniz rule for formal derivative: `(f * g)' = f' * g + f * g'`. -/
theorem pDeriv_pMul (f g : Nat → k) :
    F.pDeriv (F.pMul f g) = F.pAdd (F.pMul (F.pDeriv f) g) (F.pMul f (F.pDeriv g)) := by
  funext n
  unfold pDeriv pMul pAdd
  rw [← F.sumF_mul_left]
  -- Split `(n + 1) = i + (n + 1 - i)` inside `∑_{i=0}^{n+1} (n + 1) * f_i * g_{n + 1 - i}`
  have hsplit : F.sumF (n + 2) (fun i => F.mul (F.natCast (n + 1)) (F.mul (f i) (g (n + 1 - i))))
      = F.add
          (F.sumF (n + 2) (fun i => F.mul (F.mul (F.natCast i) (f i)) (g (n + 1 - i))))
          (F.sumF (n + 2) (fun i => F.mul (f i) (F.mul (F.natCast (n + 1 - i)) (g (n + 1 - i))))) := by
    rw [← F.sumF_add]
    apply F.sumF_congr
    intro i hi
    have hsum : n + 1 = i + (n + 1 - i) := by omega
    have hnc : F.natCast (n + 1) = F.add (F.natCast i) (F.natCast (n + 1 - i)) := by
      rw [← F.natCast_add, ← hsum]
    rw [hnc, F.add_mul]
    congr 1
    · rw [F.mul_assoc]
    · rw [← F.mul_assoc, F.mul_comm (F.natCast (n + 1 - i)) (f i), F.mul_assoc]
  rw [hsplit]
  congr 1
  · -- First sum: drop `i = 0` term (`natCast 0 = 0`), shift `i -> i + 1`
    rw [F.sumF_succ_shift]
    simp only [natCast, F.zero_mul, F.zero_add]
    apply F.sumF_congr
    intro i _
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub]
  · -- Second sum: drop `i = n + 1` term (`natCast 0 = 0`)
    have hstep : F.sumF (n + 2) (fun i => F.mul (f i) (F.mul (F.natCast (n + 1 - i)) (g (n + 1 - i))))
        = F.add (F.sumF (n + 1) (fun i => F.mul (f i) (F.mul (F.natCast (n + 1 - i)) (g (n + 1 - i)))))
                (F.mul (f (n + 1)) (F.mul (F.natCast (n + 1 - (n + 1))) (g (n + 1 - (n + 1))))) := rfl
    rw [hstep, Nat.sub_self]
    simp only [natCast, F.zero_mul, F.mul_zero, F.add_zero]
    apply F.sumF_congr
    intro i hi
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub]
    rfl

/-- Power rule: `(f^m)' = m * f^(m - 1) * f'` for `m ≥ 1`. -/
theorem pDeriv_pPow (f : Nat → k) : ∀ m : Nat,
    F.pDeriv (F.pPow f (m + 1)) = F.pMul (F.pConst (F.natCast (m + 1))) (F.pMul (F.pPow f m) (F.pDeriv f)) := by
  intro m
  induction m with
  | zero =>
    have h1 : F.pPow f 1 = f := by simp [pPow, F.pOne_mul]
    have h0 : F.pPow f 0 = F.pOne := rfl
    have hn1 : F.natCast 1 = F.one := F.zero_add F.one
    rw [h1, h0, F.pOne_mul, hn1]
    funext i
    unfold pMul pConst
    rw [F.sumF_eq_single (m := 0) (by omega)]
    · simp [F.one_mul]
    · intro j _ hne; simp [hne, F.zero_mul]
  | succ m ih =>
    have hpow : F.pPow f (m + 2) = F.pMul (F.pPow f (m + 1)) f := rfl
    rw [hpow, F.pDeriv_pMul, ih]
    have hcomm1 : F.pMul (F.pMul (F.pConst (F.natCast (m + 1))) (F.pMul (F.pPow f m) (F.pDeriv f))) f
        = F.pMul (F.pConst (F.natCast (m + 1))) (F.pMul (F.pPow f (m + 1)) (F.pDeriv f)) := by
      rw [F.pMul_assoc, F.pMul_assoc]
      congr 1
      rw [F.pMul_comm (F.pDeriv f) f, ← F.pMul_assoc]
      rfl
    have hone : F.pMul (F.pPow f (m + 1)) (F.pDeriv f)
        = F.pMul (F.pConst F.one) (F.pMul (F.pPow f (m + 1)) (F.pDeriv f)) := by
      have : F.pConst F.one = F.pOne := rfl
      rw [this, F.pOne_mul]
    rw [hcomm1]
    have hstep : F.pAdd (F.pMul (F.pConst (F.natCast (m + 1))) (F.pMul (F.pPow f (m + 1)) (F.pDeriv f)))
                        (F.pMul (F.pPow f (m + 1)) (F.pDeriv f))
        = F.pMul (F.pAdd (F.pConst (F.natCast (m + 1))) (F.pConst F.one))
                 (F.pMul (F.pPow f (m + 1)) (F.pDeriv f)) := by
      rw [F.pAdd_mul, ← hone]
    rw [hstep]
    congr 1
    funext i
    unfold pAdd pConst
    by_cases hi : i = 0
    · simp [hi]; rfl
    · simp [hi, F.zero_add]

/-- Frobenius Kernel Theorem in `F_p[t]`:
    For EVERY polynomial `f ∈ F_p[t]`, `d/dt(f^p) = 0`!
    (Links the linear derivation `d/dt` directly to `Frob_p` from Theorem 1.) -/
theorem pDeriv_frob_eq_zero_mod_p {p : Nat} (hp : IsPrime p) (f : Nat → Fin p) :
    (fpField p hp).pDeriv ((fpField p hp).pPow f p) = (fpField p hp).pZero := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
  have hp_eq : (fpField p hp).pPow f p = (fpField p hp).pPow f (m + 1) :=
    congrArg ((fpField p hp).pPow f) hm
  have hnc_eq : (fpField p hp).natCast (m + 1) = (fpField p hp).zero := by
    rw [← hm, fpField_natCast_prime hp]
  rw [hp_eq, (fpField p hp).pDeriv_pPow f m, hnc_eq]
  have hzc : (fpField p hp).pConst (fpField p hp).zero = (fpField p hp).pZero := by
    funext i; unfold pConst pZero; by_cases h : i = 0 <;> simp [h]
  rw [hzc, (fpField p hp).pZero_mul]

/-- Squarefree multiplicity lemma: if `q^(m+1) ∣ f`, then `q^m ∣ f'`.
    Consequently, `q^m ∣ gcd(f, f')`, so `f / gcd(f, f')` divides the squarefree radical `rad(f)`. -/
theorem pow_dvd_deriv_of_pow_succ_dvd {q f : Nat → k} {Nq m : Nat}
    (hbq : F.HasBound q Nq) (hdvd : F.PolyDvd (F.pPow q (m + 1)) f) :
    F.PolyDvd (F.pPow q m) (F.pDeriv f) := by
  rcases hdvd with ⟨s, Ns, hbs, rfl⟩
  have hpow_bound : ∀ r : Nat, ∃ Nr, F.HasBound (F.pPow q r) Nr := by
    intro r; induction r with
    | zero => exact ⟨0, F.hasBound_pOne⟩
    | succ r ihr => rcases ihr with ⟨Nr, hNr⟩; exact ⟨Nr + Nq, F.hasBound_pMul hNr hbq⟩
  rw [F.pDeriv_pMul, F.pDeriv_pPow]
  -- `f' = q^m * ((m+1) * q' * s + q * s')`
  refine ⟨F.pAdd (F.pMul (F.pConst (F.natCast (m + 1))) (F.pMul (F.pDeriv q) s))
                 (F.pMul q (F.pDeriv s)),
          Nat.max (0 + (Nq + Ns)) (Nq + Ns), ?_, ?_⟩
  · apply F.hasBound_pAdd
    · apply F.hasBound_pMul
      · intro i hi
        unfold pConst
        have hne : i ≠ 0 := by omega
        simp [hne]
      · exact F.hasBound_pMul (F.hasBound_pDeriv hbq) hbs
    · exact F.hasBound_pMul hbq (F.hasBound_pDeriv hbs)
  · rw [F.pMul_add]
    congr 1
    · rw [← F.pMul_assoc, F.pMul_comm (F.pPow q m) (F.pConst _), F.pMul_assoc, F.pMul_assoc, F.pMul_assoc]
    · rw [← F.pMul_assoc]; rfl

/-! ### 5. Real Polynomial Euclidean Division & Constructive Bezout GCD -/

theorem pMul_monomial_coeff (c : k) (s : Nat) (g : Nat → k) (n : Nat) :
    F.pMul (F.pMonomial c s) g n = if s ≤ n then F.mul c (g (n - s)) else F.zero := by
  unfold pMul pMonomial
  by_cases hs : s ≤ n
  · rw [F.sumF_eq_single (m := s) (by omega)]
    · simp [hs]
    · intro i _ hne; simp [hne, F.zero_mul]
  · simp only [hs, ↓reduceIte]
    conv => rhs; rw [← F.sumF_zero (n + 1)]
    apply F.sumF_congr
    intro i hi
    have hne : i ≠ s := by omega
    simp [hne, F.zero_mul]

/-- Real Polynomial Euclidean Division over any field `k`:
    For any bounded `f` and nonzero `g` of degree `dg`, there exist bounded `q, r` with
    `f = g * q + r` and (`r = 0` or `deg(r) < dg`). -/
theorem poly_div_mod {g : Nat → k} {dg : Nat} (hg : F.IsDeg g dg) :
    ∀ (N : Nat) (f : Nat → k), F.HasBound f N →
      ∃ q r : Nat → k, ∃ Nq Nr : Nat,
        F.HasBound q Nq ∧ F.HasBound r Nr ∧
        F.pAdd (F.pMul g q) r = f ∧
        (r = F.pZero ∨ ∃ dr : Nat, dr < dg ∧ F.IsDeg r dr) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro f hf
    by_cases hlt : N < dg
    · refine ⟨F.pZero, f, 0, N, F.hasBound_pZero, hf, by rw [F.pMul_zero, F.pZero_add], ?_⟩
      rcases F.zero_or_exists_isDeg N f hf with rfl | ⟨df, hdfle, hdeg⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨df, by omega, hdeg⟩
    · letI := F.decEq
      by_cases htop : f N = F.zero
      · cases N with
        | zero =>
          -- `dg = 0` and `f 0 = 0`, so `f = 0`
          have hf0 : f = F.pZero := by
            funext i; cases i with
            | zero => exact htop
            | succ i => exact hf (i + 1) (by omega)
          exact ⟨F.pZero, F.pZero, 0, 0, F.hasBound_pZero, F.hasBound_pZero,
                 by rw [F.pMul_zero, F.pZero_add, hf0], Or.inl rfl⟩
        | succ M =>
          have hf' : F.HasBound f M := by
            intro i hi
            by_cases heq : i = M + 1
            · subst heq; exact htop
            · exact hf i (by omega)
          exact ih M (Nat.lt_succ_self M) f hf'
      · -- Leading term elimination: `m = (f N / g dg) * t^(N - dg)`
        let c := F.mul (f N) (F.inv (g dg))
        let m := F.pMonomial c (N - dg)
        let f1 := F.pSub f (F.pMul g m)
        have hbm : F.HasBound m (N - dg) := by
          intro i hi
          unfold m pMonomial
          have hne : i ≠ N - dg := by omega
          simp [hne]
        have hf1_top : f1 N = F.zero := by
          unfold f1 pSub
          rw [F.pMul_comm g m, F.pMul_monomial_coeff c (N - dg) g N]
          have hle : N - dg ≤ N := by omega
          have hsub : N - (N - dg) = dg := by omega
          simp only [hle, ↓reduceIte, hsub]
          have hcancel : F.mul c (g dg) = f N := by
            unfold c
            rw [F.mul_assoc, F.mul_comm (F.inv (g dg)) (g dg), F.mul_inv_cancel (g dg) hg.1, F.mul_one]
          rw [hcancel, F.sub_self]
        cases N with
        | zero =>
          -- `N = 0`, `dg = 0`, so `f1 = 0`!
          have hf1_zero : f1 = F.pZero := by
            funext i
            cases i with
            | zero => exact hf1_top
            | succ i =>
              unfold f1 pSub
              have h1 := hf (i + 1) (by omega)
              have h2 : F.pMul g m (i + 1) = F.zero :=
                F.hasBound_pMul hg.2 hbm (i + 1) (by omega)
              rw [h1, h2, F.sub_zero]
              rfl
          have hbm0 : F.HasBound m 0 := by
            have h0 : 0 - dg = 0 := Nat.zero_sub dg
            rw [h0] at hbm; exact hbm
          refine ⟨m, F.pZero, 0, 0, hbm0, F.hasBound_pZero, ?_, Or.inl rfl⟩
          rw [F.pAdd_zero]
          have hrec := F.pAdd_sub_cancel f (F.pMul g m)
          change F.pAdd f1 (F.pMul g m) = f at hrec
          rw [hf1_zero, F.pZero_add] at hrec
          exact hrec
        | succ M =>
          have hbf1 : F.HasBound f1 M := by
            intro i hi
            by_cases heq : i = M + 1
            · subst heq; exact hf1_top
            · unfold f1 pSub
              have h1 := hf i (by omega)
              have h2 : F.pMul g m i = F.zero :=
                F.hasBound_pMul hg.2 hbm i (by omega)
              rw [h1, h2, F.sub_zero]
          rcases ih M (Nat.lt_succ_self M) f1 hbf1 with ⟨q1, r, Nq1, Nr, hbq1, hbr, hsum1, hrdeg⟩
          refine ⟨F.pAdd m q1, r, Nat.max (M + 1 - dg) Nq1, Nr,
                  F.hasBound_pAdd hbm hbq1, hbr, ?_, hrdeg⟩
          rw [F.pMul_add, F.pAdd_assoc, hsum1]
          have hrec := F.pAdd_sub_cancel f (F.pMul g m)
          rw [F.pAdd_comm] at hrec
          exact hrec

/-- Constructive Euclidean GCD + Bezout Identity for bounded polynomials over a field `k`:
    Given bounded `a` and nonzero `b`, returns a nonzero GCD `g` with `g ∣ a`, `g ∣ b`,
    and Bezout witnesses `u * a + v * b = g`. -/
theorem poly_exists_gcd_bezout :
    ∀ (db : Nat) (a b : Nat → k) (Na : Nat),
      F.HasBound a Na → F.IsDeg b db →
      ∃ g u v : Nat → k, ∃ dg Nu Nv : Nat,
        F.IsDeg g dg ∧ F.HasBound u Nu ∧ F.HasBound v Nv ∧
        F.PolyDvd g a ∧ F.PolyDvd g b ∧
        F.pAdd (F.pMul u a) (F.pMul v b) = g := by
  intro db
  induction db using Nat.strongRecOn with
  | ind db ih =>
    intro a b Na hba hdb
    rcases F.poly_div_mod hdb Na a hba with ⟨q, r, Nq, Nr, hbq, hbr, hdiv, hr_case⟩
    rcases hr_case with rfl | ⟨dr, hdr_lt, hdr⟩
    · -- `r = 0`, so `a = b * q` and `g = b` with `u = 0, v = 1`!
      rw [F.pAdd_zero] at hdiv
      refine ⟨b, F.pZero, F.pOne, db, 0, 0, hdb, F.hasBound_pZero, F.hasBound_pOne,
              ⟨q, Nq, hbq, hdiv⟩, ⟨F.pOne, 0, F.hasBound_pOne, F.pMul_one b⟩,
              by rw [F.pZero_mul, F.pOne_mul, F.pZero_add]⟩
    · -- `r ≠ 0` of degree `dr < db`: recurse on `(b, r)`!
      rcases ih dr hdr_lt b r db hdb.2 hdr with
        ⟨g, u1, v1, dg, Nu1, Nv1, hdg, hbu1, hbv1, hdvd_b, hdvd_r, hbez1⟩
      -- `g ∣ a = b * q + r`
      have hdvd_a : F.PolyDvd g a := by
        rcases hdvd_b with ⟨kb, Nkb, hbkb, hkb⟩
        rcases hdvd_r with ⟨kr, Nkr, hbkr, hkr⟩
        refine ⟨F.pAdd (F.pMul kb q) kr, Nat.max (Nkb + Nq) Nkr,
                F.hasBound_pAdd (F.hasBound_pMul hbkb hbq) hbkr, ?_⟩
        rw [F.pMul_add, ← F.pMul_assoc, hkb, hkr, hdiv]
      -- Bezout: `v1 * a + (u1 - v1 * q) * b = u1 * b + v1 * (a - b * q) = u1 * b + v1 * r = g`!
      have hr_eq : r = F.pSub a (F.pMul b q) := by
        have this := congrArg (fun x => F.pSub x (F.pMul b q)) hdiv
        have hcancel : F.pSub (F.pAdd (F.pMul b q) r) (F.pMul b q) = r := by
          funext i; unfold pSub pAdd FieldStruct.sub
          rw [F.add_comm (F.pMul b q i) (r i), F.add_assoc, F.add_right_neg, F.add_zero]
        rw [hcancel] at this
        exact this
      refine ⟨g, v1, F.pSub u1 (F.pMul v1 q), dg, Nv1, Nat.max Nu1 (Nv1 + Nq),
              hdg, hbv1, F.hasBound_pSub hbu1 (F.hasBound_pMul hbv1 hbq),
              hdvd_a, hdvd_b, ?_⟩
      rw [F.pSub_mul, F.pMul_assoc, F.pMul_comm q b]
      have hrearr : F.pAdd (F.pMul v1 a) (F.pSub (F.pMul u1 b) (F.pMul v1 (F.pMul b q)))
          = F.pAdd (F.pMul u1 b) (F.pMul v1 (F.pSub a (F.pMul b q))) := by
        rw [F.pMul_sub]
        funext i; unfold pAdd pSub FieldStruct.sub
        calc
          F.add (F.pMul v1 a i) (F.add (F.pMul u1 b i) (F.neg (F.pMul v1 (F.pMul b q) i)))
              = F.add (F.add (F.pMul v1 a i) (F.pMul u1 b i)) (F.neg (F.pMul v1 (F.pMul b q) i)) :=
                  (F.add_assoc _ _ _).symm
          _ = F.add (F.add (F.pMul u1 b i) (F.pMul v1 a i)) (F.neg (F.pMul v1 (F.pMul b q) i)) := by
                  rw [F.add_comm (F.pMul v1 a i) (F.pMul u1 b i)]
          _ = F.add (F.pMul u1 b i) (F.add (F.pMul v1 a i) (F.neg (F.pMul v1 (F.pMul b q) i))) :=
                  F.add_assoc _ _ _
      rw [hrearr, ← hr_eq, hbez1]

/-- Divisibility helpers for polynomial coprimality. -/
theorem polyDvd_trans {a b c : Nat → k} (h1 : F.PolyDvd a b) (h2 : F.PolyDvd b c) :
    F.PolyDvd a c := by
  rcases h1 with ⟨q1, N1, hb1, rfl⟩
  rcases h2 with ⟨q2, N2, hb2, rfl⟩
  exact ⟨F.pMul q1 q2, N1 + N2, F.hasBound_pMul hb1 hb2, (F.pMul_assoc _ _ _).symm⟩

theorem polyDvd_add {g a b : Nat → k} (ha : F.PolyDvd g a) (hb : F.PolyDvd g b) :
    F.PolyDvd g (F.pAdd a b) := by
  rcases ha with ⟨q1, N1, hb1, rfl⟩
  rcases hb with ⟨q2, N2, hb2, rfl⟩
  exact ⟨F.pAdd q1 q2, Nat.max N1 N2, F.hasBound_pAdd hb1 hb2, F.pMul_add _ _ _⟩

theorem polyDvd_sub {g a b : Nat → k} (ha : F.PolyDvd g a) (hb : F.PolyDvd g b) :
    F.PolyDvd g (F.pSub a b) := by
  rcases ha with ⟨q1, N1, hb1, rfl⟩
  rcases hb with ⟨q2, N2, hb2, rfl⟩
  exact ⟨F.pSub q1 q2, Nat.max N1 N2, F.hasBound_pSub hb1 hb2, F.pMul_sub _ _ _⟩

theorem polyDvd_mul_right {g a b : Nat → k} {Nb : Nat} (hbb : F.HasBound b Nb)
    (ha : F.PolyDvd g a) : F.PolyDvd g (F.pMul a b) := by
  rcases ha with ⟨q, Nq, hbq, rfl⟩
  exact ⟨F.pMul q b, Nq + Nb, F.hasBound_pMul hbq hbb, (F.pMul_assoc _ _ _).symm⟩

theorem polyDvd_mul_left {g a b : Nat → k} {Na : Nat} (hba : F.HasBound a Na)
    (hb : F.PolyDvd g b) : F.PolyDvd g (F.pMul a b) := by
  rw [F.pMul_comm]
  exact F.polyDvd_mul_right hba hb

/-- Universal polynomial GCD predicate: `g` divides `a` and `b`, and every common
    divisor `h` of `a` and `b` divides `g` (maximality!). -/
def IsPolyGcd (a b g : Nat → k) : Prop :=
  F.PolyDvd g a ∧ F.PolyDvd g b ∧ ∀ h : Nat → k, F.PolyDvd h a → F.PolyDvd h b → F.PolyDvd h g

/-- Any polynomial `f` of degree `df` has a TRUE greatest common divisor `g` with `f'`
    (retaining universal GCD maximality from the Bezout identity `u * f' + v * f = g`). -/
theorem poly_exists_deriv_gcd {f : Nat → k} {df : Nat} (hf : F.IsDeg f df) :
    ∃ g : Nat → k, ∃ dg : Nat,
      F.IsDeg g dg ∧ F.IsPolyGcd f (F.pDeriv f) g := by
  rcases F.poly_exists_gcd_bezout df (F.pDeriv f) f df (F.hasBound_pDeriv hf.2) hf with
    ⟨g, u, v, dg, Nu, Nv, hdg, hbu, hbv, hdvd_d, hdvd_f, hbez⟩
  refine ⟨g, dg, hdg, hdvd_f, hdvd_d, fun h hhf hhd => ?_⟩
  rw [← hbez]
  exact F.polyDvd_add (F.polyDvd_mul_left hbu hhd) (F.polyDvd_mul_left hbv hhf)

/-- If `a, b` are Bezout-coprime and `g1 ∣ a`, `g2 ∣ b`, then `g1, g2` are Bezout-coprime. -/
theorem polyCoprime_of_dvd {a b g1 g2 : Nat → k}
    (hcop : F.PolyCoprime a b) (h1 : F.PolyDvd g1 a) (h2 : F.PolyDvd g2 b) :
    F.PolyCoprime g1 g2 := by
  rcases hcop with ⟨u, v, Nu, Nv, hbu, hbv, hbez⟩
  rcases h1 with ⟨q1, Nq1, hbq1, rfl⟩
  rcases h2 with ⟨q2, Nq2, hbq2, rfl⟩
  refine ⟨F.pMul u q1, F.pMul v q2, Nu + Nq1, Nv + Nq2,
          F.hasBound_pMul hbu hbq1, F.hasBound_pMul hbv hbq2, ?_⟩
  rw [F.pMul_assoc, F.pMul_comm q1 g1, F.pMul_assoc, F.pMul_comm q2 g2]
  exact hbez

/-- If `a + b = c` and `PolyCoprime a b`, then `PolyCoprime a c` and `PolyCoprime b c`. -/
theorem polyCoprime_of_add {a b c : Nat → k} (hsum : F.pAdd a b = c)
    (hcop : F.PolyCoprime a b) : F.PolyCoprime a c ∧ F.PolyCoprime b c := by
  rcases hcop with ⟨u, v, Nu, Nv, hbu, hbv, hbez⟩
  constructor
  · -- `(u - v) * a + v * (a + b) = u * a + v * b = 1`
    refine ⟨F.pSub u v, v, Nat.max Nu Nv, Nv, F.hasBound_pSub hbu hbv, hbv, ?_⟩
    rw [← hsum, F.pSub_mul, F.pMul_add]
    have hrearr : F.pAdd (F.pSub (F.pMul u a) (F.pMul v a)) (F.pAdd (F.pMul v a) (F.pMul v b))
        = F.pAdd (F.pMul u a) (F.pMul v b) := by
      funext i; unfold pAdd pSub FieldStruct.sub
      rw [F.add_assoc, ← F.add_assoc (F.neg (F.pMul v a i)), F.add_left_neg, F.zero_add]
    rw [hrearr, hbez]
  · -- `(v - u) * b + u * (a + b) = u * a + v * b = 1`
    refine ⟨F.pSub v u, u, Nat.max Nv Nu, Nu, F.hasBound_pSub hbv hbu, hbu, ?_⟩
    rw [← hsum, F.pSub_mul, F.pMul_add]
    have hrearr : F.pAdd (F.pSub (F.pMul v b) (F.pMul u b)) (F.pAdd (F.pMul u a) (F.pMul u b))
        = F.pAdd (F.pMul u a) (F.pMul v b) := by
      funext i; unfold pAdd pSub FieldStruct.sub
      rw [F.add_comm (F.pMul u a i) (F.pMul u b i), F.add_assoc,
          ← F.add_assoc (F.neg (F.pMul u b i)), F.add_left_neg, F.zero_add, F.add_comm]
    rw [hrearr, hbez]

/-- Coprime product divisibility for polynomials:
    `PolyCoprime f g → PolyDvd f W → PolyDvd g W → PolyDvd (f * g) W`. -/
theorem poly_coprime_mul_dvd {f g W : Nat → k}
    (hcop : F.PolyCoprime f g) (hf : F.PolyDvd f W) (hg : F.PolyDvd g W) :
    F.PolyDvd (F.pMul f g) W := by
  rcases hcop with ⟨u, v, Nu, Nv, hbu, hbv, hbez⟩
  rcases hf with ⟨k1, N1, hb1, hk1⟩
  rcases hg with ⟨k2, N2, hb2, hk2⟩
  refine ⟨F.pAdd (F.pMul u k2) (F.pMul v k1), Nat.max (Nu + N2) (Nv + N1),
          F.hasBound_pAdd (F.hasBound_pMul hbu hb2) (F.hasBound_pMul hbv hb1), ?_⟩
  rw [F.pMul_add]
  have t1 : F.pMul (F.pMul f g) (F.pMul u k2) = F.pMul (F.pMul u f) W := by
    rw [← hk2]
    calc
      F.pMul (F.pMul f g) (F.pMul u k2)
          = F.pMul f (F.pMul g (F.pMul u k2)) := F.pMul_assoc _ _ _
      _ = F.pMul f (F.pMul u (F.pMul g k2)) := by
            congr 1; rw [← F.pMul_assoc, F.pMul_comm g u, F.pMul_assoc]
      _ = F.pMul (F.pMul f u) (F.pMul g k2) := (F.pMul_assoc _ _ _).symm
      _ = F.pMul (F.pMul u f) (F.pMul g k2) := by rw [F.pMul_comm f u]
  have t2 : F.pMul (F.pMul f g) (F.pMul v k1) = F.pMul (F.pMul v g) W := by
    rw [← hk1]
    calc
      F.pMul (F.pMul f g) (F.pMul v k1)
          = F.pMul (F.pMul g f) (F.pMul v k1) := by rw [F.pMul_comm f g]
      _ = F.pMul g (F.pMul f (F.pMul v k1)) := F.pMul_assoc _ _ _
      _ = F.pMul g (F.pMul v (F.pMul f k1)) := by
            congr 1; rw [← F.pMul_assoc, F.pMul_comm f v, F.pMul_assoc]
      _ = F.pMul (F.pMul g v) (F.pMul f k1) := (F.pMul_assoc _ _ _).symm
      _ = F.pMul (F.pMul v g) (F.pMul f k1) := by rw [F.pMul_comm g v]
  rw [t1, t2, ← F.pAdd_mul, hbez, F.pOne_mul]

/-- If `PolyCoprime g1 g3` and `PolyCoprime g2 g3`, then `PolyCoprime (g1 * g2) g3`. -/
theorem polyCoprime_mul_left {g1 g2 g3 : Nat → k} {N1 N2 N3 : Nat}
    (hb1 : F.HasBound g1 N1) (hb2 : F.HasBound g2 N2) (hb3 : F.HasBound g3 N3)
    (h13 : F.PolyCoprime g1 g3) (h23 : F.PolyCoprime g2 g3) :
    F.PolyCoprime (F.pMul g1 g2) g3 := by
  rcases h13 with ⟨u1, v1, Nu1, Nv1, hbu1, hbv1, hbez1⟩
  rcases h23 with ⟨u2, v2, Nu2, Nv2, hbu2, hbv2, hbez2⟩
  -- Multiply `(u1 * g1 + v1 * g3) * (u2 * g2 + v2 * g3) = 1`
  refine ⟨F.pMul u1 u2,
          F.pAdd (F.pMul (F.pMul u1 g1) v2) (F.pAdd (F.pMul v1 (F.pMul u2 g2)) (F.pMul (F.pMul v1 v2) g3)),
          Nu1 + Nu2,
          Nat.max ((Nu1 + N1) + Nv2) (Nat.max (Nv1 + (Nu2 + N2)) ((Nv1 + Nv2) + N3)),
          F.hasBound_pMul hbu1 hbu2,
          F.hasBound_pAdd
            (F.hasBound_pMul (F.hasBound_pMul hbu1 hb1) hbv2)
            (F.hasBound_pAdd (F.hasBound_pMul hbv1 (F.hasBound_pMul hbu2 hb2))
                             (F.hasBound_pMul (F.hasBound_pMul hbv1 hbv2) hb3)),
          ?_⟩
  have hprod : F.pMul (F.pAdd (F.pMul u1 g1) (F.pMul v1 g3)) (F.pAdd (F.pMul u2 g2) (F.pMul v2 g3)) = F.pOne := by
    rw [hbez1, hbez2, F.pOne_mul]
  rw [F.pAdd_mul, F.pMul_add, F.pMul_add] at hprod
  -- Match the 4 expanded terms
  have e1 : F.pMul (F.pMul u1 u2) (F.pMul g1 g2) = F.pMul (F.pMul u1 g1) (F.pMul u2 g2) := by
    calc
      F.pMul (F.pMul u1 u2) (F.pMul g1 g2)
          = F.pMul u1 (F.pMul u2 (F.pMul g1 g2)) := F.pMul_assoc _ _ _
      _ = F.pMul u1 (F.pMul g1 (F.pMul u2 g2)) := by
            congr 1; rw [← F.pMul_assoc, F.pMul_comm u2 g1, F.pMul_assoc]
      _ = F.pMul (F.pMul u1 g1) (F.pMul u2 g2) := (F.pMul_assoc _ _ _).symm
  have e2 : F.pMul (F.pMul (F.pMul u1 g1) v2) g3 = F.pMul (F.pMul u1 g1) (F.pMul v2 g3) :=
    F.pMul_assoc _ _ _
  have e3 : F.pMul (F.pMul v1 (F.pMul u2 g2)) g3 = F.pMul (F.pMul v1 g3) (F.pMul u2 g2) := by
    rw [F.pMul_assoc, F.pMul_comm (F.pMul u2 g2) g3, ← F.pMul_assoc]
  have e4 : F.pMul (F.pMul (F.pMul v1 v2) g3) g3 = F.pMul (F.pMul v1 g3) (F.pMul v2 g3) := by
    calc
      F.pMul (F.pMul (F.pMul v1 v2) g3) g3
          = F.pMul (F.pMul v1 v2) (F.pMul g3 g3) := F.pMul_assoc _ _ _
      _ = F.pMul v1 (F.pMul v2 (F.pMul g3 g3)) := F.pMul_assoc _ _ _
      _ = F.pMul v1 (F.pMul g3 (F.pMul v2 g3)) := by
            congr 1; rw [← F.pMul_assoc, F.pMul_comm v2 g3, F.pMul_assoc, F.pMul_comm g3 v2]
      _ = F.pMul (F.pMul v1 g3) (F.pMul v2 g3) := (F.pMul_assoc _ _ _).symm
  rw [F.pAdd_mul, F.pAdd_mul, e1, e2, e3, e4, ← F.pAdd_assoc]
  exact hprod

/-! ### 6. Real Polynomial Wronskian & Snyder-Mason-Stothers Theorem over ANY Field k -/

/-- The polynomial Wronskian `W(a, b) = a * b' - a' * b` in `k[t]`. -/
def pWronskian (a b : Nat → k) : Nat → k :=
  F.pSub (F.pMul a (F.pDeriv b)) (F.pMul (F.pDeriv a) b)

/-- Wronskian Symmetry on `a + b = c`: `W(a, b) = W(a, c)` (from zero-carry linearity of `d/dt`!). -/
theorem pWronskian_eq_ac {a b c : Nat → k} (hsum : F.pAdd a b = c) :
    F.pWronskian a b = F.pWronskian a c := by
  unfold pWronskian
  rw [← hsum, F.pDeriv_add, F.pMul_add, F.pMul_add]
  funext i; unfold pSub pAdd FieldStruct.sub
  -- `(a * a' + a * b') - (a' * a + a' * b) = a * b' - a' * b`
  have hc : F.pMul a (F.pDeriv a) i = F.pMul (F.pDeriv a) a i :=
    congrFun (F.pMul_comm a (F.pDeriv a)) i
  rw [hc, F.neg_add]
  calc
    F.add (F.pMul a (F.pDeriv b) i) (F.neg (F.pMul (F.pDeriv a) b i))
        = F.add F.zero (F.add (F.pMul a (F.pDeriv b) i) (F.neg (F.pMul (F.pDeriv a) b i))) :=
            (F.zero_add _).symm
    _ = F.add (F.add (F.pMul (F.pDeriv a) a i) (F.neg (F.pMul (F.pDeriv a) a i)))
              (F.add (F.pMul a (F.pDeriv b) i) (F.neg (F.pMul (F.pDeriv a) b i))) := by
            rw [F.add_right_neg]
    _ = F.add (F.add (F.pMul (F.pDeriv a) a i) (F.pMul a (F.pDeriv b) i))
              (F.add (F.neg (F.pMul (F.pDeriv a) a i)) (F.neg (F.pMul (F.pDeriv a) b i))) := by
            rw [F.add_assoc, F.add_assoc]
            congr 1
            rw [← F.add_assoc, F.add_comm (F.neg (F.pMul (F.pDeriv a) a i)) (F.pMul a (F.pDeriv b) i),
                F.add_assoc]

/-- Zero-Carry Degree Bound on the Polynomial Wronskian:
    For nonzero `a, b` of degrees `da, db`, if `W(a, b)` has degree `dw`,
    then `dw + 1 ≤ da + db`! (Zero case splits on `da = 0` or `db = 0`.) -/
theorem pWronskian_deg_le {a b : Nat → k} {da db dw : Nat}
    (ha : F.IsDeg a da) (hb : F.IsDeg b db) (hw : F.IsDeg (F.pWronskian a b) dw) :
    dw + 1 ≤ da + db := by
  have hvan : ∀ n : Nat, da + db ≤ n → F.pWronskian a b n = F.zero := by
    intro n hn
    unfold pWronskian pSub
    have t1 : F.pMul a (F.pDeriv b) n = F.zero := by
      unfold pMul
      rw [← F.sumF_zero (n + 1)]
      apply F.sumF_congr
      intro i _
      by_cases hi : da < i
      · rw [ha.2 i hi, F.zero_mul]
      · unfold pDeriv
        rw [hb.2 (n - i + 1) (by omega), F.mul_zero, F.mul_zero]
    have t2 : F.pMul (F.pDeriv a) b n = F.zero := by
      unfold pMul
      rw [← F.sumF_zero (n + 1)]
      apply F.sumF_congr
      intro i _
      by_cases hi : da ≤ i
      · unfold pDeriv
        rw [ha.2 (i + 1) (by omega), F.mul_zero, F.zero_mul]
      · rw [hb.2 (n - i) (by omega), F.mul_zero]
    rw [t1, t2, F.sub_zero]
  by_cases hlt : dw < da + db
  · omega
  · exact False.elim (hw.1 (hvan dw (by omega)))

/-- THE REAL SNYDER-MASON-STOTHERS THEOREM OVER ANY FIELD `k`:
    Let `a, b, c ∈ k[t]` be nonzero polynomials of degrees `da, db, dc` such that:
      - `a + b = c`,
      - `PolyCoprime a b` (Bezout-coprime),
      - `W(a, b) = a * b' - a' * b ≠ 0` (i.e., in char `p`, not all `p`-th powers!).
    Let `g_a = gcd(a, a')`, `g_b = gcd(b, b')`, `g_c = gcd(c, c')` with quotient
    separable radicals `r_a = a / g_a`, `r_b = b / g_b`, `r_c = c / g_c` of degrees
    `dra, drb, drc` (where `deg(r_f) ≤ deg(rad(f))`, with equality in char 0!).
    Then UNCONDITIONALLY:
      `dc + 1 ≤ dra + drb + drc`  (i.e. `deg(c) ≤ deg(r_a * r_b * r_c) - 1`)! -/
theorem mason_stothers_over_field {a b c : Nat → k} {da db dc : Nat}
    (ha : F.IsDeg a da) (hb : F.IsDeg b db) (hc : F.IsDeg c dc)
    (hsum : F.pAdd a b = c)
    (hcop : F.PolyCoprime a b)
    (hw_nz : F.pWronskian a b ≠ F.pZero)
    {ga gb gc ra rb rc : Nat → k} {dga dgb dgc dra drb drc : Nat}
    (hga_deg : F.IsDeg ga dga) (hga_f : F.PolyDvd ga a) (hga_d : F.PolyDvd ga (F.pDeriv a))
    (hgb_deg : F.IsDeg gb dgb) (hgb_f : F.PolyDvd gb b) (hgb_d : F.PolyDvd gb (F.pDeriv b))
    (hgc_deg : F.IsDeg gc dgc) (hgc_f : F.PolyDvd gc c) (hgc_d : F.PolyDvd gc (F.pDeriv c))
    (hra_deg : F.IsDeg ra dra) (hra_eq : F.pMul ga ra = a)
    (hrb_deg : F.IsDeg rb drb) (hrb_eq : F.pMul gb rb = b)
    (hrc_deg : F.IsDeg rc drc) (hrc_eq : F.pMul gc rc = c) :
    dc + 1 ≤ dra + drb + drc := by
  -- Step 1: Degrees satisfy `dga + dra = da`, `dgb + drb = db`, `dgc + drc = dc`
  have hda : dga + dra = da := by
    have hp := F.isDeg_pMul hga_deg hra_deg; rw [hra_eq] at hp; exact F.isDeg_unique hp ha
  have hdb : dgb + drb = db := by
    have hp := F.isDeg_pMul hgb_deg hrb_deg; rw [hrb_eq] at hp; exact F.isDeg_unique hp hb
  have hdc : dgc + drc = dc := by
    have hp := F.isDeg_pMul hgc_deg hrc_deg; rw [hrc_eq] at hp; exact F.isDeg_unique hp hc
  -- Step 2: `ga ∣ W`, `gb ∣ W`, `gc ∣ W`
  have hga_W : F.PolyDvd ga (F.pWronskian a b) := by
    unfold pWronskian
    exact F.polyDvd_sub (F.polyDvd_mul_right (F.hasBound_pDeriv hb.2) hga_f)
                        (F.polyDvd_mul_right hb.2 hga_d)
  have hgb_W : F.PolyDvd gb (F.pWronskian a b) := by
    unfold pWronskian
    exact F.polyDvd_sub (F.polyDvd_mul_left ha.2 hgb_d)
                        (F.polyDvd_mul_left (F.hasBound_pDeriv ha.2) hgb_f)
  have hgc_W : F.PolyDvd gc (F.pWronskian a b) := by
    rw [F.pWronskian_eq_ac hsum]
    unfold pWronskian
    exact F.polyDvd_sub (F.polyDvd_mul_left ha.2 hgc_d)
                        (F.polyDvd_mul_left (F.hasBound_pDeriv ha.2) hgc_f)
  -- Step 3: `ga, gb, gc` are pairwise coprime, hence `ga * gb * gc ∣ W`!
  have hcop_ac_bc := F.polyCoprime_of_add hsum hcop
  have hcop_gagb : F.PolyCoprime ga gb := F.polyCoprime_of_dvd hcop hga_f hgb_f
  have hcop_gagc : F.PolyCoprime ga gc := F.polyCoprime_of_dvd hcop_ac_bc.1 hga_f hgc_f
  have hcop_gbgc : F.PolyCoprime gb gc := F.polyCoprime_of_dvd hcop_ac_bc.2 hgb_f hgc_f
  have hgab_W : F.PolyDvd (F.pMul ga gb) (F.pWronskian a b) :=
    F.poly_coprime_mul_dvd hcop_gagb hga_W hgb_W
  have hcop_gab_gc : F.PolyCoprime (F.pMul ga gb) gc :=
    F.polyCoprime_mul_left hga_deg.2 hgb_deg.2 hgc_deg.2 hcop_gagc hcop_gbgc
  have hgabc_W : F.PolyDvd (F.pMul (F.pMul ga gb) gc) (F.pWronskian a b) :=
    F.poly_coprime_mul_dvd hcop_gab_gc hgab_W hgc_W
  -- Step 4: `W` is bounded and nonzero, so `W` has an exact degree `dw` with `dw + 1 ≤ da + db`!
  have hbw : F.HasBound (F.pWronskian a b) (Nat.max (da + db) (da + db)) := by
    unfold pWronskian
    exact F.hasBound_pSub (F.hasBound_pMul ha.2 (F.hasBound_pDeriv hb.2))
                          (F.hasBound_pMul (F.hasBound_pDeriv ha.2) hb.2)
  rcases F.zero_or_exists_isDeg _ (F.pWronskian a b) hbw with hw0 | ⟨dw, _, hdw⟩
  · exact False.elim (hw_nz hw0)
  · have hdeg_gabc : F.IsDeg (F.pMul (F.pMul ga gb) gc) (dga + dgb + dgc) :=
      F.isDeg_pMul (F.isDeg_pMul hga_deg hgb_deg) hgc_deg
    have hle_dw : dga + dgb + dgc ≤ dw := (F.deg_le_of_polyDvd hdeg_gabc hdw hgabc_W).1
    have hdw_bound : dw + 1 ≤ da + db := F.pWronskian_deg_le ha hb hdw
    omega

/-- Existential Packaging of Snyder-Mason-Stothers directly over `F_p[t]` for every prime `p`:
    Constructs TRUE greatest common divisors `ga = gcd(a, a')`, `gb = gcd(b, b')`, `gc = gcd(c, c')`
    (with universal GCD maximality `IsPolyGcd`, ruling out trivial `ga = gb = gc = 1` witnesses!)
    and their separable-radical quotients `ra, rb, rc`, proving `deg(c) + 1 ≤ deg(ra) + deg(rb) + deg(rc)`. -/
theorem mason_stothers_over_Fp {p : Nat} (hp : IsPrime p)
    {a b c : Nat → Fin p} {da db dc : Nat}
    (ha : (fpField p hp).IsDeg a da) (hb : (fpField p hp).IsDeg b db) (hc : (fpField p hp).IsDeg c dc)
    (hsum : (fpField p hp).pAdd a b = c)
    (hcop : (fpField p hp).PolyCoprime a b)
    (hw_nz : (fpField p hp).pWronskian a b ≠ (fpField p hp).pZero) :
    ∃ (ga gb gc ra rb rc : Nat → Fin p) (dga dgb dgc dra drb drc : Nat),
      (fpField p hp).IsDeg ga dga ∧ (fpField p hp).IsPolyGcd a ((fpField p hp).pDeriv a) ga ∧
      (fpField p hp).IsDeg gb dgb ∧ (fpField p hp).IsPolyGcd b ((fpField p hp).pDeriv b) gb ∧
      (fpField p hp).IsDeg gc dgc ∧ (fpField p hp).IsPolyGcd c ((fpField p hp).pDeriv c) gc ∧
      (fpField p hp).IsDeg ra dra ∧ (fpField p hp).pMul ga ra = a ∧
      (fpField p hp).IsDeg rb drb ∧ (fpField p hp).pMul gb rb = b ∧
      (fpField p hp).IsDeg rc drc ∧ (fpField p hp).pMul gc rc = c ∧
      dc + 1 ≤ dra + drb + drc := by
  let F := fpField p hp
  rcases F.poly_exists_deriv_gcd ha with ⟨ga, dga, hga_deg, hga_gcd⟩
  rcases F.poly_exists_deriv_gcd hb with ⟨gb, dgb, hgb_deg, hgb_gcd⟩
  rcases F.poly_exists_deriv_gcd hc with ⟨gc, dgc, hgc_deg, hgc_gcd⟩
  rcases (F.deg_le_of_polyDvd hga_deg ha hga_gcd.1).2 with ⟨dra, ra, hra_deg, hra_eq, _⟩
  rcases (F.deg_le_of_polyDvd hgb_deg hb hgb_gcd.1).2 with ⟨drb, rb, hrb_deg, hrb_eq, _⟩
  rcases (F.deg_le_of_polyDvd hgc_deg hc hgc_gcd.1).2 with ⟨drc, rc, hrc_deg, hrc_eq, _⟩
  have hms := F.mason_stothers_over_field ha hb hc hsum hcop hw_nz
    hga_deg hga_gcd.1 hga_gcd.2.1 hgb_deg hgb_gcd.1 hgb_gcd.2.1 hgc_deg hgc_gcd.1 hgc_gcd.2.1
    hra_deg hra_eq hrb_deg hrb_eq hrc_deg hrc_eq
  exact ⟨ga, gb, gc, ra, rb, rc, dga, dgb, dgc, dra, drb, drc,
         hga_deg, hga_gcd, hgb_deg, hgb_gcd, hgc_deg, hgc_gcd,
         hra_deg, hra_eq, hrb_deg, hrb_eq, hrc_deg, hrc_eq, hms⟩

end FieldStruct

end RuliadShtuka
