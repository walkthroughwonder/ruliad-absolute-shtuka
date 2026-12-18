/-
  RuliadShtuka/LocalShtukaAndArchimedean.lean
  Theorems 3 & 4 (Axioms O3 & O4 — Exact Formalized Scope):
    - Theorem 3A (Ideal-Theoretic Prismatic Leg Non-Invariance Lemma):
      Given a commutative unital ring A with a ring endomorphism phi : A -> A
      and a distinguished element xi satisfying the Bhatt-Scholze prism condition
      p ∈ (xi, phi(xi)), if the quotient slice A/(xi) does not kill p (p ∉ (xi)),
      then phi(xi) ∉ (xi) and phi(xi) ≠ xi.
      (Note: Bhatt-Scholze 2022 Thm. 3.10/Lem. 4.8 and Fargues 2018 are cited in
       MONOGRAPH.md for perfect prisms and X_FF; Lean verifies the algebraic core.)
    - Theorem 3B (p-Typical Witt / Dwork Universal Coarse-Graining):
      Exact constructive bijection between p-typical Witt coordinates and p-typical
      Dwork trajectories (p^(k+1) ∣ w_{k+1} - w_k), plus universal ghost lifting
      among single-prime delta_p-histories over Z.
    - Theorem 4 (FTA Product-Formula Determination of the Archimedean Norm):
      Given the finite-prime product ∏_p |n|_p = 1 / ∏_{p ≤ n} p^{v_p(n)} (= 1/n by FTA),
      any multiplicative norm N_infty : Q_{>0} -> Q_{>0} obeying the Product Formula
      equals a/b uniquely; more generally, for integer exponent k ≥ 1, ∏_p |n|_p^k = 1/n^k
      forces N_infty(a/b) = (a/b)^k, and the triangle inequality rules out all k ≥ 2
      (while standard |x| satisfies the signed triangle inequality |x + y| ≤ |x| + |y|).
      (Note: Ostrowski's theorem and Haar measure normalization for real exponents
       alpha ∈ (0, 1] are standard literature results, not formalized here.)
-/
import RuliadShtuka.BigWittDwork

namespace RuliadShtuka

/-! ### Theorem 3A: Ideal-Theoretic Prismatic Leg Non-Invariance Lemma -/

/-- Commutative unital ring + ring endomorphism `phi` + distinguished prism element `xi`
    satisfying the Bhatt-Scholze prism condition `p ∈ (xi, phi(xi))`. -/
structure AbstractPrism (A : Type) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  pElem : A
  xi : A
  phi : A → A
  phi_zero : phi zero = zero
  phi_one : phi one = one
  phi_add : ∀ x y, phi (add x y) = add (phi x) (phi y)
  phi_mul : ∀ x y, phi (mul x y) = mul (phi x) (phi y)
  /-- Bhatt-Scholze prism distinguishedness condition: `p ∈ (xi, phi(xi))`. -/
  prism_distinguished : ∃ u v : A, pElem = add (mul u xi) (mul v (phi xi))

/-- Membership in the principal ideal `(xi) ⊂ A`. -/
def InPrincipalIdeal {A : Type} (P : AbstractPrism A) (x : A) : Prop :=
  ∃ r : A, x = P.mul r P.xi

/-- Theorem 3A (Ideal-Theoretic Prismatic Leg Non-Invariance Lemma, zero Lean axioms):
    Given `p ∈ (xi, phi(xi))`, if `p ∉ (xi)` (e.g. `A / (xi)` has characteristic `0`),
    then `phi(xi) ∉ (xi)`: the principal ideal `(xi)` is strictly non-invariant under `phi`. -/
theorem prism_leg_non_invariant {A : Type} (P : AbstractPrism A)
    (hchar : ¬ InPrincipalIdeal P P.pElem) :
    ¬ InPrincipalIdeal P (P.phi P.xi) := by
  intro ⟨s, hs⟩
  apply hchar
  rcases P.prism_distinguished with ⟨u, v, huv⟩
  refine ⟨P.add u (P.mul v s), ?_⟩
  rw [huv, hs, P.add_mul, P.mul_assoc]

/-- Corollary (zero Lean axioms): under the same hypotheses, `phi(xi) ≠ xi`. -/
theorem prism_phi_xi_ne_xi {A : Type} (P : AbstractPrism A)
    (hchar : ¬ InPrincipalIdeal P P.pElem) :
    P.phi P.xi ≠ P.xi := by
  intro heq
  apply prism_leg_non_invariant P hchar
  exact ⟨P.one, by rw [heq, P.one_mul]⟩

/-! ### Theorem 3B: Local p-Typical Witt / Dwork Universal Coarse-Graining -/

/-- The `p`-typical Dwork observer filter on single-prime multiway histories `Nat -> Int`:
    `p^(k + 1) ∣ (w (k + 1) - w k)` for all `k : Nat`. -/
def PTypicalDwork (p : Nat) (w : Nat → Int) : Prop :=
  ∀ k : Nat, (p : Int) ^ (k + 1) ∣ (w (k + 1) - w k)

/-- The `p`-typical Witt ghost polynomial `w_k(a) = ∑_{j=0}^{k} p^j * a_j^{p^{k - j}}`. -/
def pGhostMap (p : Nat) (a : Nat → Int) (k : Nat) : Int :=
  sumInt (k + 1) (fun j => (p : Int) ^ j * (a j) ^ (p ^ (k - j)))

def pGhostProper (p : Nat) (a : Nat → Int) (k : Nat) : Int :=
  sumInt k (fun j => (p : Int) ^ j * (a j) ^ (p ^ (k - j)))

theorem pGhostMap_split (p : Nat) (a : Nat → Int) (k : Nat) :
    pGhostMap p a k = pGhostProper p a k + (p : Int) ^ k * a k := by
  unfold pGhostMap pGhostProper
  simp only [sumInt, Nat.sub_self, Nat.pow_zero, Int.pow_one]

/-- Soundness of `p`-typical ghost map into `PTypicalDwork p`. -/
theorem pGhostMap_mem_pTypicalDwork {p : Nat} (hp : IsPrime p) (a : Nat → Int) :
    PTypicalDwork p (pGhostMap p a) := by
  intro k
  rw [pGhostMap_split p a (k + 1)]
  have hsub : pGhostProper p a (k + 1) + (p : Int) ^ (k + 1) * a (k + 1) - pGhostMap p a k
      = (pGhostProper p a (k + 1) - pGhostMap p a k) + (p : Int) ^ (k + 1) * a (k + 1) := by omega
  rw [hsub]
  apply Int.dvd_add _ ⟨a (k + 1), rfl⟩
  unfold pGhostProper pGhostMap
  have hdiff_sum : ∀ M : Nat,
      sumInt M (fun j => (p : Int) ^ j * (a j) ^ (p ^ (k + 1 - j)))
      - sumInt M (fun j => (p : Int) ^ j * (a j) ^ (p ^ (k - j)))
      = sumInt M (fun j =>
          (p : Int) ^ j * ((a j) ^ (p ^ (k + 1 - j)) - (a j) ^ (p ^ (k - j)))) := by
    intro M
    induction M with
    | zero => simp [sumInt]
    | succ m ihm =>
      simp only [sumInt]
      rw [Int.mul_sub, ← ihm]
      omega
  rw [hdiff_sum (k + 1)]
  apply sumInt_dvd
  intro j hj
  have hstep : k + 1 - j = (k - j) + 1 := by omega
  rw [hstep]
  have hpow : (p : Int) ^ ((k - j) + 1) ∣ ((a j) ^ (p ^ ((k - j) + 1)) - (a j) ^ (p ^ (k - j))) :=
    int_pow_prime_pow_sub_dvd hp (a j) (k - j)
  rcases hpow with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hexp : j + ((k - j) + 1) = k + 1 := by omega
  rw [hc, ← Int.mul_assoc, ← Int.pow_add, hexp]

/-- Injectivity of `p`-typical ghost map. -/
theorem pGhostMap_injective {p : Nat} (hp : IsPrime p) {a b : Nat → Int}
    (h : ∀ k : Nat, pGhostMap p a k = pGhostMap p b k) :
    ∀ k : Nat, a k = b k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hk := h k
    rw [pGhostMap_split, pGhostMap_split] at hk
    have hprop : pGhostProper p a k = pGhostProper p b k := by
      unfold pGhostProper
      apply sumInt_congr
      intro j hj
      rw [ih j hj]
    rw [hprop] at hk
    have hmul : (p : Int) ^ k * a k = (p : Int) ^ k * b k := by omega
    have hpk0 : (p : Int) ^ k ≠ 0 := by
      have hpos : 0 < p ^ k := Nat.pow_pos hp.pos
      have : ((p ^ k : Nat) : Int) = (p : Int) ^ k := Int.natCast_pow p k
      omega
    exact int_mul_left_cancel hpk0 hmul

/-- Constructive `p`-typical Witt coordinate inversion. -/
def pWittCoord (p : Nat) (w : Nat → Int) (k : Nat) : Int :=
  (w k - sumInt k (fun j =>
    if _hj : j < k then (p : Int) ^ j * (pWittCoord p w j) ^ (p ^ (k - j)) else 0))
  / (p : Int) ^ k
termination_by k
decreasing_by
  exact _hj

theorem pGhostProper_pWittCoord (p : Nat) (w : Nat → Int) (k : Nat) :
    sumInt k (fun j => if _hj : j < k then (p : Int) ^ j * (pWittCoord p w j) ^ (p ^ (k - j)) else 0)
    = pGhostProper p (pWittCoord p w) k := by
  unfold pGhostProper
  apply sumInt_congr
  intro j hj
  simp [hj]

/-- Completeness (Bijection) of `p`-typical Witt coordinates with `PTypicalDwork p`. -/
theorem pTypicalDwork_unique_witt {p : Nat} (hp : IsPrime p) {w : Nat → Int}
    (hw : PTypicalDwork p w) :
    (∀ k : Nat, pGhostMap p (pWittCoord p w) k = w k) ∧
    (∀ a : Nat → Int, (∀ k : Nat, pGhostMap p a k = w k) → ∀ k : Nat, a k = pWittCoord p w k) := by
  have hsurj : ∀ k : Nat, pGhostMap p (pWittCoord p w) k = w k := by
    intro k
    induction k with
    | zero =>
      rw [pGhostMap_split]
      have hdef : pWittCoord p w 0 = w 0 := by
        conv => lhs; unfold pWittCoord
        simp [sumInt]
      simp [pGhostProper, sumInt, hdef]
    | succ k ih =>
      have hcong_diff : (p : Int) ^ (k + 1) ∣ (pGhostProper p (pWittCoord p w) (k + 1) - w k) := by
        rw [← ih]
        unfold pGhostProper pGhostMap
        have hdiff_sum : ∀ M : Nat,
            sumInt M (fun j => (p : Int) ^ j * (pWittCoord p w j) ^ (p ^ (k + 1 - j)))
            - sumInt M (fun j => (p : Int) ^ j * (pWittCoord p w j) ^ (p ^ (k - j)))
            = sumInt M (fun j =>
                (p : Int) ^ j * ((pWittCoord p w j) ^ (p ^ (k + 1 - j))
                  - (pWittCoord p w j) ^ (p ^ (k - j)))) := by
          intro M
          induction M with
          | zero => simp [sumInt]
          | succ m ihm =>
            simp only [sumInt]
            rw [Int.mul_sub, ← ihm]
            omega
        rw [hdiff_sum (k + 1)]
        apply sumInt_dvd
        intro j hj
        have hstep : k + 1 - j = (k - j) + 1 := by omega
        rw [hstep]
        rcases int_pow_prime_pow_sub_dvd hp (pWittCoord p w j) (k - j) with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hexp : j + ((k - j) + 1) = k + 1 := by omega
        rw [hc, ← Int.mul_assoc, ← Int.pow_add, hexp]
      have hdw : (p : Int) ^ (k + 1) ∣ (w (k + 1) - w k) := hw k
      have hdiv : (p : Int) ^ (k + 1) ∣ (w (k + 1) - pGhostProper p (pWittCoord p w) (k + 1)) := by
        have hsub := Int.dvd_sub hdw hcong_diff
        have heq : (w (k + 1) - w k) - (pGhostProper p (pWittCoord p w) (k + 1) - w k)
            = w (k + 1) - pGhostProper p (pWittCoord p w) (k + 1) := by omega
        rw [heq] at hsub
        exact hsub
      rw [pGhostMap_split]
      have hdef : pWittCoord p w (k + 1)
          = (w (k + 1) - pGhostProper p (pWittCoord p w) (k + 1)) / (p : Int) ^ (k + 1) := by
        conv => lhs; unfold pWittCoord
        rw [pGhostProper_pWittCoord]
      rw [hdef, Int.mul_ediv_cancel' hdiv]
      omega
  refine ⟨hsurj, ?_⟩
  intro a ha
  apply pGhostMap_injective hp
  intro k
  rw [ha k, hsurj k]

/-- Single-prime `delta_p`-history universal uniqueness into `W_p(Z) = PTypicalDwork p`. -/
theorem pTypical_universal_uniqueness {B : Type} {H : CausalFrobHistory B} (f : ObsHom H)
    {p : Nat} (hp : IsPrime p) :
    let liftP : B → Nat → Int := fun b k => f.toFun (iterPsi H p hp k b)
    (∀ b : B, PTypicalDwork p (liftP b)) ∧
    (∀ b k, liftP (H.psi p hp b) k = liftP b (k + 1)) ∧
    (∀ b, liftP b 0 = f.toFun b) ∧
    (∀ g : B → Nat → Int,
      (∀ b k, g (H.psi p hp b) k = g b (k + 1)) →
      (∀ b, g b 0 = f.toFun b) →
      ∀ b k, g b k = liftP b k) := by
  intro liftP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b k
    simpa [liftP] using obs_iterPsi_dwork f hp (k + 1) (by omega) b
  · intro b k
    have hcomm : iterPsi H p hp k (H.psi p hp b) = iterPsi H p hp (k + 1) b := by
      have := iterPsi_add H p hp k 1 b
      simpa [iterPsi] using this.symm
    simp only [liftP, hcomm]
  · intro b; rfl
  · intro g hgequiv hg0 b k
    induction k generalizing b with
    | zero => exact hg0 b
    | succ k ih =>
      rw [← hgequiv b k, ih (H.psi p hp b)]
      have hcomm : iterPsi H p hp k (H.psi p hp b) = iterPsi H p hp (k + 1) b := by
        have := iterPsi_add H p hp k 1 b
        simpa [iterPsi] using this.symm
      simp only [liftP, hcomm]

/-! ### Theorem 4: Uniqueness of the Archimedean Place from Product Formula (Axiom O4) -/

/-- Positive rational numbers represented as reduced-free pairs `(num, den)` with `num, den > 0`. -/
structure PosRat where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

/-- Exact rational equality `a/b = c/d` iff `a * d = c * b`. -/
def PosRat.Eq (x y : PosRat) : Prop := x.num * y.den = y.num * x.den

def PosRat.mul (x y : PosRat) : PosRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.num_pos y.num_pos, Nat.mul_pos x.den_pos y.den_pos⟩

def PosRat.one : PosRat := ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩

def PosRat.ofNatPos (n : Nat) (hn : 0 < n) : PosRat := ⟨n, 1, hn, Nat.zero_lt_one⟩

/-- Exact rational inequality `a/b ≤ c/d` iff `a * d ≤ c * b`. -/
def PosRat.Le (x y : PosRat) : Prop := x.num * y.den ≤ y.num * x.den

def PosRat.add (x y : PosRat) : PosRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den,
   by have := Nat.mul_pos x.num_pos y.den_pos; omega,
   Nat.mul_pos x.den_pos y.den_pos⟩

def PosRat.pow (x : PosRat) (k : Nat) : PosRat :=
  ⟨x.num ^ k, x.den ^ k, Nat.pow_pos x.num_pos, Nat.pow_pos x.den_pos⟩

/-- The finite-prime product `∏_{p prime} |n|_p^k = 1 / (∏_{p ≤ n} p^{v_p(n)})^k`. -/
def finitePrimeNormProdPow (k n : Nat) (_hn : 0 < n) : PosRat :=
  ⟨1, (primePowProd n) ^ k, Nat.zero_lt_one, Nat.pow_pos (primePowProdUpTo_pos n n)⟩

def finitePrimeNormProd (n : Nat) (hn : 0 < n) : PosRat :=
  finitePrimeNormProdPow 1 n hn

/-- Parametric Global Scale Conservation (Product Formula at integer scaling exponent `k ≥ 1`):
    A multiplicative map `norm : Q_{>0} -> Q_{>0}` obeying `norm(n) * ∏_p |n|_p^k = 1`
    and `norm(a/b) * norm(b) = norm(a)`. -/
structure ParametricGlobalScaleNorm (k : Nat) where
  norm : PosRat → PosRat
  product_formula_nat : ∀ (n : Nat) (hn : 0 < n),
    PosRat.Eq (PosRat.mul (norm (PosRat.ofNatPos n hn)) (finitePrimeNormProdPow k n hn)) PosRat.one
  mul_frac : ∀ (a b : Nat) (ha : 0 < a) (hb : 0 < b),
    PosRat.Eq
      (PosRat.mul (norm ⟨a, b, ha, hb⟩) (norm (PosRat.ofNatPos b hb)))
      (norm (PosRat.ofNatPos a ha))

/-- Specialization `k = 1` (Haar / Frobenius-branching degree normalization `|p|_p = p^{-1}`). -/
abbrev GlobalScaleNorm := ParametricGlobalScaleNorm 1

/-- Theorem 4A (Parametric FTA Product-Formula Determination):
    For any integer scaling exponent `k ≥ 1`, the Product Formula against `∏_p |n|_p^k`
    together with multiplicativity uniquely determines `G.norm(a/b) = (a/b)^k`. -/
theorem archimedean_norm_parametric_pow {k : Nat} (G : ParametricGlobalScaleNorm k) :
    ∀ (x : PosRat), PosRat.Eq (G.norm x) (PosRat.pow x k) := by
  have hnat : ∀ (n : Nat) (hn : 0 < n),
      PosRat.Eq (G.norm (PosRat.ofNatPos n hn)) (PosRat.pow (PosRat.ofNatPos n hn) k) := by
    intro n hn
    have hpf := G.product_formula_nat n hn
    unfold PosRat.Eq PosRat.mul PosRat.one finitePrimeNormProdPow PosRat.ofNatPos at hpf
    unfold PosRat.Eq PosRat.pow PosRat.ofNatPos
    simp only [Nat.mul_one, Nat.one_mul, Nat.one_pow] at hpf ⊢
    rw [primePowProd_eq_self n hn] at hpf
    rw [hpf, Nat.mul_comm]
  intro x
  have hmf := G.mul_frac x.num x.den x.num_pos x.den_pos
  have ha := hnat x.num x.num_pos
  have hb := hnat x.den x.den_pos
  unfold PosRat.Eq PosRat.mul PosRat.ofNatPos at hmf
  unfold PosRat.Eq PosRat.pow PosRat.ofNatPos at ha hb
  unfold PosRat.Eq PosRat.pow
  simp only [Nat.mul_one, Nat.one_pow] at ha hb
  dsimp only at hmf
  rw [ha, hb] at hmf
  have hpos_da : 0 < (G.norm (PosRat.ofNatPos x.num x.num_pos)).den :=
    (G.norm (PosRat.ofNatPos x.num x.num_pos)).den_pos
  have hpos_db : 0 < (G.norm (PosRat.ofNatPos x.den x.den_pos)).den :=
    (G.norm (PosRat.ofNatPos x.den x.den_pos)).den_pos
  have hpos_prod : 0 < (G.norm (PosRat.ofNatPos x.num x.num_pos)).den
      * (G.norm (PosRat.ofNatPos x.den x.den_pos)).den := Nat.mul_pos hpos_da hpos_db
  have hrearr : ∀ nx dx da db xn xd : Nat,
      nx * (xd * db) * da = xn * da * (dx * db) →
      (nx * xd) * (da * db) = (xn * dx) * (da * db) := by
    intro nx dx da db xn xd h
    calc
      (nx * xd) * (da * db)
          = nx * (xd * (da * db)) := by rw [Nat.mul_assoc]
      _ = nx * (xd * (db * da)) := by rw [Nat.mul_comm da db]
      _ = nx * (xd * db) * da := by simp only [Nat.mul_assoc]
      _ = xn * da * (dx * db) := h
      _ = xn * (da * (dx * db)) := by rw [Nat.mul_assoc]
      _ = xn * (dx * (da * db)) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm da dx, Nat.mul_assoc]
      _ = (xn * dx) * (da * db) := by rw [← Nat.mul_assoc]
  have hcancel := hrearr _ _ _ _ _ _ hmf
  exact Nat.eq_of_mul_eq_mul_right hpos_prod hcancel

/-- Theorem 4B (FTA Product-Formula Uniqueness at `k = 1`):
    Given `∏_p |n|_p = 1 / ∏_{p ≤ n} p^{v_p(n)}`, ANY multiplicative map obeying the
    Product Formula equals `a/b` uniquely. -/
theorem archimedean_norm_unique_from_product_formula (G : GlobalScaleNorm) :
    ∀ (x : PosRat), PosRat.Eq (G.norm x) x := by
  intro x
  have h := archimedean_norm_parametric_pow G x
  unfold PosRat.Eq PosRat.pow at h
  unfold PosRat.Eq
  simpa [Nat.pow_one] using h

/-- Theorem 4C (Triangle Inequality Selection for Integer Exponents `k ≥ 1`):
    (1) Every integer scaling exponent `k ≥ 2` violates the triangle inequality on `1 + 1 = 2`
        (since `2^k ≥ 4 > 2 = 1^k + 1^k`).
    (2) At `k = 1`, the standard signed rational norm `|a/b| = |a|/b` satisfies the full
        triangle inequality `|x + y| ≤ |x| + |y|`.
    (For real exponents `alpha ∈ (0, 1]`, selecting `alpha = 1` relies on Frobenius/Haar
     measure normalization, cited from standard literature.) -/
theorem triangle_ineq_rules_out_integer_pow_ge_two {k : Nat} (hk : 2 ≤ k) :
    ¬ PosRat.Le (PosRat.pow (PosRat.ofNatPos 2 (by omega)) k)
                (PosRat.add (PosRat.pow PosRat.one k) (PosRat.pow PosRat.one k)) := by
  unfold PosRat.Le PosRat.pow PosRat.add PosRat.ofNatPos PosRat.one
  simp only [Nat.one_pow, Nat.mul_one]
  have hge4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  omega

/-- Signed rationals `(num : Int, den : Nat)` with `0 < den`, verifying `|x + y| ≤ |x| + |y|`. -/
theorem signed_rat_triangle_ineq (a c : Int) (b d : Nat) :
    (a * (d : Int) + c * (b : Int)).natAbs ≤ a.natAbs * d + c.natAbs * b := by
  have h1 : (a * (d : Int) + c * (b : Int)).natAbs ≤ (a * (d : Int)).natAbs + (c * (b : Int)).natAbs :=
    Int.natAbs_add_le _ _
  simpa [Int.natAbs_mul, Int.natAbs_natCast] using h1

end RuliadShtuka
