/-
  RuliadShtuka/PolyAndArbitraryWitt.lean
  Layer (O2) Upgrade — Infinite-Dimensional `FrobLiftRing` on `Z[[X]]` (containing `Z[X]`)
  and Arbitrary-Length Torsion Witt Inverse System `W_{p,n}(F_p) ≃ Z/p^nZ`:

    - Theorem 11A (`seriesZFrobLiftRing`, `seriesZFrobLiftRing_phi_nontrivial`,
                   `seriesZ_general_dwork_witness`):
      Constructs the formal power series ring `Z[[X]] = Nat -> Int` (containing the univariate
      polynomial ring `Z[X]` as finitely supported sequences) with Cauchy product and genuinely
      non-trivial Frobenius lift `φ(f)(X) = f(X^p)` (`φ(X) = X^p ≠ X`), proves it is a full
      `FrobLiftRing (Nat -> Int) p` for EVERY prime `p` (via truncation + Freshman's Dream +
      Fermat's Little Theorem), and therefore inherits the general `p`-typical Dwork Lemma!
    - Theorem 11B (`wittN_theta_bijection`, `wittN_Fp_iso_ZMod_p_pow`,
                   `wittN_trunc_is_surjective_ring_hom`, `wittN_Fp_mixed_char_verschiebung`,
                   `wittN_at_2_agrees_with_witt2`):
      Constructs arbitrary-length `p`-typical Witt vectors `W_{p,n}(F_p) = Fin n -> Fin p` for
      EVERY prime `p` (including `p = 2`) and EVERY length `n ≥ 1`, proves:
        1. The ghost/Teichmuller map `Θ_n(a) = (∑_{j=0}^{n-1} p^j a_j^{p^{n-1-j}}) mod p^n`
           is a constructive Hensel-peeling bijection `W_{p,n}(F_p) ≃ Z/p^nZ`; transporting
           the ring laws of `Z/p^nZ` along `Θ_n` (uniquely characterizing the Witt ring on
           `F_p`, without separately defining multivariable universal polynomials `S_k, P_k`
           for `n ≥ 3`) yields a full commutative unital ring isomorphism `W_{p,n}(F_p) ≃ Z/p^nZ`,
        2. Direct coordinate truncation `π_n : W_{p,n+1}(F_p) ↠ W_{p,n}(F_p)` is a surjective
           unital ring homomorphism commuting with `Z/p^{n+1}Z ↠ Z/p^nZ` (proved via iterated
           LTE on Teichmuller powers), forming the full `p`-adic inverse system with limit `Z_p`,
        3. For every `k < n`, `p^k • 1_W = V^k(1) ≠ 0_W` (unit vector in coordinate `k`) while
           `p^n • 1_W = 0_W`,
        4. At `n = 2`, this `Θ_2`-transported ring structure agrees identically with the explicit
           carry-polynomial ring `Witt2Fp p` from Theorem 6B!
-/
import RuliadShtuka.UniversalWittTorsion

namespace RuliadShtuka

/-! ### Part A: Infinite-Dimensional `FrobLiftRing` on `Z[[X]]` with `φ(f)(X) = f(X^p)` -/

def seriesZero : Nat → Int := fun _ => 0
def seriesOne : Nat → Int := fun n => if n = 0 then 1 else 0
def seriesX : Nat → Int := fun n => if n = 1 then 1 else 0
def seriesAdd (f g : Nat → Int) : Nat → Int := fun n => f n + g n
def seriesNeg (f : Nat → Int) : Nat → Int := fun n => -f n
def seriesMul (f g : Nat → Int) : Nat → Int := fun n => sumInt (n + 1) (fun i => f i * g (n - i))
def seriesPhi (p : Nat) (f : Nat → Int) : Nat → Int := fun n => if n % p = 0 then f (n / p) else 0
def seriesMonom (k : Nat) (c : Int) : Nat → Int := fun n => if n = k then c else 0
def seriesTrunc (N : Nat) (f : Nat → Int) : Nat → Int := fun n => if n < N then f n else 0

theorem sumInt_zero_fn (n : Nat) : sumInt n (fun _ => (0 : Int)) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [sumInt, ih]

theorem sumInt_single {n k : Nat} (hk : k < n) (f : Nat → Int)
    (hzero : ∀ i, i < n → i ≠ k → f i = 0) : sumInt n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumInt]
    by_cases hkn : k = n
    · subst hkn
      have hpre : sumInt k f = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun i hi => hzero i (by omega) (by omega))]
        exact sumInt_zero_fn k
      rw [hpre, Int.zero_add]
    · have hk_lt : k < n := by omega
      rw [ih hk_lt (fun i hi hne => hzero i (by omega) hne), hzero n (by omega) (by omega), Int.add_zero]

theorem sumInt_reverse (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) (fun i => f (n - i)) = sumInt (n + 1) f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    have hL : sumInt (n + 2) (fun i => f (n + 1 - i))
        = f (n + 1) + sumInt (n + 1) (fun i => f (n - i)) := by
      rw [sumInt_succ_shift]; simp only [Nat.sub_zero]
      congr 1; apply sumInt_congr; intro i _; rw [Nat.succ_sub_succ_eq_sub]
    have hR : sumInt (n + 2) f = sumInt (n + 1) f + f (n + 1) := rfl
    rw [hL, hR, ih, Int.add_comm]

theorem sumInt_mul_left_int (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right_int (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Int.add_mul]

/-- Double-sum exchange over the triangle `i + j ≤ n`:
    `∑_{s=0}^n ∑_{i=0}^s F(i, s - i, n - s) = ∑_{i=0}^n ∑_{j=0}^{n-i} F(i, j, n - i - j)`. -/
theorem sumInt_triangle_swap :
    ∀ (n : Nat) (F : Nat → Nat → Nat → Int),
      sumInt (n + 1) (fun s => sumInt (s + 1) (fun i => F i (s - i) (n - s)))
      = sumInt (n + 1) (fun i => sumInt (n - i + 1) (fun j => F i j (n - i - j))) := by
  intro n
  induction n with
  | zero => intro F; simp [sumInt]
  | succ n ih =>
    intro F
    -- Split `i = 0` from both sides and shift `i → i + 1`!
    have hL :
        sumInt (n + 2) (fun s => sumInt (s + 1) (fun i => F i (s - i) (n + 1 - s)))
        = sumInt (n + 2) (fun s => F 0 s (n + 1 - s))
          + sumInt (n + 1) (fun s => sumInt (s + 1) (fun i => F (i + 1) (s - i) (n - s))) := by
      have hshift : ∀ s : Nat,
          sumInt (s + 1) (fun i => F i (s - i) (n + 1 - s))
          = F 0 s (n + 1 - s) + sumInt s (fun i => F (i + 1) (s - (i + 1)) (n + 1 - s)) := by
        intro s; rw [sumInt_succ_shift]; simp only [Nat.sub_zero]
      rw [sumInt_congr (fun s _ => hshift s), sumInt_add]
      congr 1
      rw [sumInt_succ_shift]
      have hz : sumInt 0 (fun i => F (i + 1) (0 - (i + 1)) (n + 1 - 0)) = 0 := rfl
      rw [hz, Int.zero_add]
      apply sumInt_congr
      intro s _
      apply sumInt_congr
      intro i _
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
    have hR :
        sumInt (n + 2) (fun i => sumInt (n + 1 - i + 1) (fun j => F i j (n + 1 - i - j)))
        = sumInt (n + 2) (fun j => F 0 j (n + 1 - j))
          + sumInt (n + 1) (fun i => sumInt (n - i + 1) (fun j => F (i + 1) j (n - i - j))) := by
      rw [sumInt_succ_shift]; simp only [Nat.sub_zero]
      congr 1
      apply sumInt_congr
      intro i _
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hL, hR, ih (fun i j k => F (i + 1) j k)]

theorem seriesMul_comm (f g : Nat → Int) : seriesMul f g = seriesMul g f := by
  funext n; unfold seriesMul
  rw [← sumInt_reverse n (fun i => f i * g (n - i))]
  apply sumInt_congr
  intro i hi
  have hsub : n - (n - i) = i := by omega
  rw [hsub, Int.mul_comm]

theorem seriesMul_assoc (f g h : Nat → Int) :
    seriesMul (seriesMul f g) h = seriesMul f (seriesMul g h) := by
  funext n; unfold seriesMul
  have h1 : sumInt (n + 1) (fun s => sumInt (s + 1) (fun i => f i * g (s - i)) * h (n - s))
      = sumInt (n + 1) (fun s => sumInt (s + 1) (fun i => f i * g (s - i) * h (n - s))) := by
    apply sumInt_congr; intro s _; rw [← sumInt_mul_right_int]
  have h2 : sumInt (n + 1) (fun i => f i * sumInt (n - i + 1) (fun j => g j * h (n - i - j)))
      = sumInt (n + 1) (fun i => sumInt (n - i + 1) (fun j => f i * g j * h (n - i - j))) := by
    apply sumInt_congr; intro i _; rw [← sumInt_mul_left_int]
    apply sumInt_congr; intro j _; rw [Int.mul_assoc]
  rw [h1, h2, sumInt_triangle_swap n (fun i j k => f i * g j * h k)]

theorem seriesOne_mul (f : Nat → Int) : seriesMul seriesOne f = f := by
  funext n; unfold seriesMul seriesOne
  rw [sumInt_single (k := 0) (by omega) _ (fun i _ hne => by simp [hne])]
  simp

theorem seriesMul_add (f g h : Nat → Int) :
    seriesMul f (seriesAdd g h) = seriesAdd (seriesMul f g) (seriesMul f h) := by
  funext n; unfold seriesMul seriesAdd
  rw [← sumInt_add]
  apply sumInt_congr; intro i _; rw [Int.mul_add]

theorem seriesPhi_mul {p : Nat} (hp : IsPrime p) (f g : Nat → Int) :
    seriesPhi p (seriesMul f g) = seriesMul (seriesPhi p f) (seriesPhi p g) := by
  have hp_pos : 0 < p := hp.pos
  funext n
  unfold seriesPhi seriesMul
  by_cases hdiv : n % p = 0
  · simp only [hdiv, ↓reduceIte]
    rcases Nat.dvd_of_mod_eq_zero hdiv with ⟨m, hm⟩
    have hdiv_eq : n / p = m := by
      rw [hm, Nat.mul_div_right m hp_pos]
    rw [hdiv_eq]
    -- Show `∑_{i=0}^{p*m} (if p∣i then f(i/p) else 0) * (if p∣(p*m-i) then g((p*m-i)/p) else 0) = ∑_{j=0}^m f(j)*g(m-j)`
    have hsum_stride : ∀ (m : Nat) (F : Nat → Int),
        sumInt (p * m + 1) (fun i => if i % p = 0 then F (i / p) else 0)
        = sumInt (m + 1) F := by
      intro m F
      induction m with
      | zero => simp [sumInt]
      | succ m ih =>
        -- Split `sumInt (p*(m+1) + 1)` at `p*m + 1`: the last `p` indices are `p*m + 1, ..., p*m + p`
        have hstep : ∀ d : Nat, d < p →
            sumInt (p * m + 1 + d) (fun i => if i % p = 0 then F (i / p) else 0)
            = sumInt (p * m + 1) (fun i => if i % p = 0 then F (i / p) else 0) := by
          intro d
          induction d with
          | zero => intro _; rfl
          | succ d ihd =>
            intro hd_lt
            have heq : p * m + 1 + (d + 1) = (p * m + 1 + d) + 1 := by omega
            rw [heq]; simp only [sumInt]
            have hmod : (p * m + (d + 1)) % p = d + 1 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt]
            have hmod_ne : (p * m + 1 + d) % p ≠ 0 := by
              have : p * m + 1 + d = p * m + (d + 1) := by omega
              rw [this, hmod]; omega
            simp only [hmod_ne, ↓reduceIte, Int.add_zero]
            exact ihd (by omega)
        have heq_top : p * (m + 1) + 1 = (p * m + 1 + (p - 1)) + 1 := by
          rw [Nat.mul_succ]; omega
        rw [heq_top]; simp only [sumInt]
        have hlast_idx : p * m + 1 + (p - 1) = p * (m + 1) := by rw [Nat.mul_succ]; omega
        have hlast_term : (if (p * m + 1 + (p - 1)) % p = 0 then F ((p * m + 1 + (p - 1)) / p) else 0) = F (m + 1) := by
          rw [hlast_idx, Nat.mul_mod_right, Nat.mul_div_right (m + 1) hp_pos]; simp
        rw [hlast_term, hstep (p - 1) (by omega), ih]
        rfl
    rw [hm]
    have hcongr : sumInt (p * m + 1) (fun i => (if i % p = 0 then f (i / p) else 0) *
                                               (if (p * m - i) % p = 0 then g ((p * m - i) / p) else 0))
        = sumInt (p * m + 1) (fun i => if i % p = 0 then f (i / p) * g (m - i / p) else 0) := by
      apply sumInt_congr
      intro i hi
      by_cases hi0 : i % p = 0
      · simp only [hi0, ↓reduceIte]
        rcases Nat.dvd_of_mod_eq_zero hi0 with ⟨j, hj⟩
        have hj_le : j ≤ m := by
          by_cases hgt : m < j
          · exfalso
            have : p * (m + 1) ≤ p * j := Nat.mul_le_mul_left p (by omega)
            rw [Nat.mul_succ] at this
            omega
          · omega
        have hsub : p * m - i = p * (m - j) := by rw [hj, ← Nat.mul_sub_left_distrib]
        rw [hsub, Nat.mul_mod_right, Nat.mul_div_right (m - j) hp_pos, hj, Nat.mul_div_right j hp_pos]
        simp only [↓reduceIte]
      · simp [hi0]
    rw [hcongr, hsum_stride m (fun j => f j * g (m - j))]
  · simp only [hdiv, ↓reduceIte]
    symm
    have hall0 : ∀ i, i < n + 1 →
        (if i % p = 0 then f (i / p) else 0) * (if (n - i) % p = 0 then g ((n - i) / p) else 0) = 0 := by
      intro i hi
      by_cases hi0 : i % p = 0
      · have hni0 : (n - i) % p ≠ 0 := by
          intro h0
          rcases Nat.dvd_of_mod_eq_zero hi0 with ⟨u, hu⟩
          rcases Nat.dvd_of_mod_eq_zero h0 with ⟨v, hv⟩
          have hn : n = p * (u + v) := by rw [Nat.mul_add, ← hu, ← hv]; omega
          have : n % p = 0 := by rw [hn, Nat.mul_mod_right]
          exact hdiv this
        simp [hni0]
      · simp [hi0]
    rw [sumInt_congr hall0, sumInt_zero_fn]

theorem series_nsmul_eq (n : Nat) (f : Nat → Int) (i : Nat) :
    ringNsmul seriesZero seriesAdd n f i = (n : Int) * f i := by
  induction n with
  | zero => simp [ringNsmul, seriesZero]
  | succ n ih =>
    change ringNsmul seriesZero seriesAdd n f i + f i = ((n + 1 : Nat) : Int) * f i
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-- Truncation agreement: if `f` and `g` agree on all indices `≤ n`, so do `f * h` and `g * h`,
    and hence `f^k` and `g^k`! -/
theorem seriesMul_congr_upto {n : Nat} {f1 f2 g1 g2 : Nat → Int}
    (hf : ∀ i ≤ n, f1 i = f2 i) (hg : ∀ i ≤ n, g1 i = g2 i) :
    ∀ i ≤ n, seriesMul f1 g1 i = seriesMul f2 g2 i := by
  intro i hi; unfold seriesMul
  apply sumInt_congr; intro j hj
  rw [hf j (by omega), hg (i - j) (by omega)]

theorem seriesRpow_congr_upto {n : Nat} {f g : Nat → Int} (hfg : ∀ i ≤ n, f i = g i) :
    ∀ k : Nat, ∀ i ≤ n, ringRpow seriesOne seriesMul f k i = ringRpow seriesOne seriesMul g k i := by
  intro k
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    exact seriesMul_congr_upto ih hfg i hi

theorem seriesMul_monom (k1 k2 : Nat) (c1 c2 : Int) :
    seriesMul (seriesMonom k1 c1) (seriesMonom k2 c2) = seriesMonom (k1 + k2) (c1 * c2) := by
  funext n; unfold seriesMul seriesMonom
  by_cases hkn : n = k1 + k2
  · subst hkn
    rw [sumInt_single (k := k1) (by omega) _ (fun i _ hne => by simp [hne])]
    have hsub : k1 + k2 - k1 = k2 := by omega
    simp [hsub]
  · simp only [hkn, ↓reduceIte]
    have hall0 : ∀ i, i < n + 1 → (if i = k1 then c1 else 0) * (if n - i = k2 then c2 else 0) = 0 := by
      intro i hi
      by_cases hi1 : i = k1
      · have hne2 : n - i ≠ k2 := by omega
        simp [hne2]
      · simp [hi1]
    rw [sumInt_congr hall0, sumInt_zero_fn]

theorem seriesRpow_monom (k : Nat) (c : Int) :
    ∀ m : Nat, ringRpow seriesOne seriesMul (seriesMonom k c) m = seriesMonom (k * m) (c ^ m) := by
  intro m; induction m with
  | zero =>
    funext n; simp [ringRpow, seriesOne, seriesMonom]
  | succ m ih =>
    change seriesMul (ringRpow seriesOne seriesMul (seriesMonom k c) m) (seriesMonom k c) = _
    rw [ih, seriesMul_monom, Nat.mul_succ, Int.pow_succ]

/-- Freshman's Dream in `Z[[X]]`: `(u + v)^p ≡ u^p + v^p (mod p)` coefficient-wise! -/
theorem series_freshman_dream {p : Nat} (hp : IsPrime p) (u v : Nat → Int) :
    ∀ i : Nat, (p : Int) ∣ (ringRpow seriesOne seriesMul (seriesAdd u v) p i
                            - seriesAdd (ringRpow seriesOne seriesMul u p) (ringRpow seriesOne seriesMul v p) i) := by
  -- Prove binomial theorem for `Z[[X]]` via a lightweight induction on `n`
  have hbinom : ∀ (a b : Nat → Int) (n : Nat),
      ringRpow seriesOne seriesMul (seriesAdd a b) n
      = fun i => sumInt (n + 1) (fun k => (choose n k : Int) *
          seriesMul (ringRpow seriesOne seriesMul a k) (ringRpow seriesOne seriesMul b (n - k)) i) := by
    intro a b n
    induction n with
    | zero =>
      funext i; simp [ringRpow, seriesOne, sumInt, choose, seriesOne_mul]
    | succ n ih =>
      have hmul_sum : ∀ (m : Nat) (F : Nat → Nat → Int) (c : Nat → Int) (i : Nat),
          seriesMul (fun t => sumInt m (fun k => F k t)) c i
          = sumInt m (fun k => seriesMul (F k) c i) := by
        intro m F c i
        induction m with
        | zero =>
          unfold seriesMul; simp only [sumInt, Int.zero_mul]; exact sumInt_zero_fn (i + 1)
        | succ m ihm =>
          have hadd : (fun t => sumInt (m + 1) (fun k => F k t)) = seriesAdd (fun t => sumInt m (fun k => F k t)) (F m) := rfl
          have hdist : seriesMul (seriesAdd (fun t => sumInt m (fun k => F k t)) (F m)) c i
              = seriesMul (fun t => sumInt m (fun k => F k t)) c i + seriesMul (F m) c i := by
            rw [seriesMul_comm, seriesMul_add, seriesMul_comm c, seriesMul_comm c]; rfl
          rw [hadd, hdist, ihm]; rfl
      have hmul_scale : ∀ (s : Int) (x y : Nat → Int) (i : Nat),
          seriesMul (fun t => s * x t) y i = s * seriesMul x y i := by
        intro s x y i; unfold seriesMul
        rw [← sumInt_mul_left_int]
        apply sumInt_congr; intro j _; rw [Int.mul_assoc]
      funext i
      change seriesMul (ringRpow seriesOne seriesMul (seriesAdd a b) n) (seriesAdd a b) i = _
      rw [ih, seriesMul_add]
      change seriesMul (fun t => sumInt (n + 1) _) a i + seriesMul (fun t => sumInt (n + 1) _) b i = _
      rw [hmul_sum, hmul_sum]
      -- Combine via Pascal's identity exactly as in `int_add_pow`!
      have hA :
          sumInt (n + 1) (fun k => seriesMul (fun t => (choose n k : Int) * seriesMul (ringRpow seriesOne seriesMul a k) (ringRpow seriesOne seriesMul b (n - k)) t) a i)
          = sumInt n (fun k => (choose n k : Int) * seriesMul (ringRpow seriesOne seriesMul a (k + 1)) (ringRpow seriesOne seriesMul b (n - k)) i)
            + ringRpow seriesOne seriesMul a (n + 1) i := by
        have htop : sumInt (n + 1) (fun k => seriesMul (fun t => (choose n k : Int) * seriesMul (ringRpow seriesOne seriesMul a k) (ringRpow seriesOne seriesMul b (n - k)) t) a i)
            = sumInt n (fun k => seriesMul (fun t => (choose n k : Int) * seriesMul (ringRpow seriesOne seriesMul a k) (ringRpow seriesOne seriesMul b (n - k)) t) a i)
              + seriesMul (fun t => (choose n n : Int) * seriesMul (ringRpow seriesOne seriesMul a n) (ringRpow seriesOne seriesMul b (n - n)) t) a i := rfl
        rw [htop, choose_self, Nat.sub_self, hmul_scale]
        have hright : ((1 : Nat) : Int) * seriesMul (seriesMul (ringRpow seriesOne seriesMul a n) (ringRpow seriesOne seriesMul b 0)) a i
            = ringRpow seriesOne seriesMul a (n + 1) i := by
          change (1 : Int) * seriesMul (seriesMul (ringRpow seriesOne seriesMul a n) seriesOne) a i = _
          rw [Int.one_mul, seriesMul_comm _ seriesOne, seriesOne_mul]; rfl
        rw [hright]
        congr 1
        apply sumInt_congr; intro k _
        rw [hmul_scale]; congr 1
        rw [seriesMul_assoc, seriesMul_comm (ringRpow seriesOne seriesMul b (n - k)) a, ← seriesMul_assoc]; rfl
      have hB :
          sumInt (n + 1) (fun k => seriesMul (fun t => (choose n k : Int) * seriesMul (ringRpow seriesOne seriesMul a k) (ringRpow seriesOne seriesMul b (n - k)) t) b i)
          = ringRpow seriesOne seriesMul b (n + 1) i
            + sumInt n (fun k => (choose n (k + 1) : Int) * seriesMul (ringRpow seriesOne seriesMul a (k + 1)) (ringRpow seriesOne seriesMul b (n - k)) i) := by
        rw [sumInt_succ_shift, choose_zero_right, Nat.sub_zero, hmul_scale]
        have hbot : ((1 : Nat) : Int) * seriesMul (seriesMul (ringRpow seriesOne seriesMul a 0) (ringRpow seriesOne seriesMul b n)) b i
            = ringRpow seriesOne seriesMul b (n + 1) i := by
          change (1 : Int) * seriesMul (seriesMul seriesOne (ringRpow seriesOne seriesMul b n)) b i = _
          rw [Int.one_mul, seriesOne_mul]; rfl
        rw [hbot]
        congr 1
        apply sumInt_congr; intro k hk
        rw [hmul_scale]; congr 1
        rw [seriesMul_assoc]
        have hsub : (n - (k + 1)) + 1 = n - k := by omega
        have hbpow : seriesMul (ringRpow seriesOne seriesMul b (n - (k + 1))) b = ringRpow seriesOne seriesMul b (n - k) := by
          rw [← hsub]; rfl
        rw [hbpow]
      have hRHS :
          sumInt (n + 2) (fun k => (choose (n + 1) k : Int) * seriesMul (ringRpow seriesOne seriesMul a k) (ringRpow seriesOne seriesMul b (n + 1 - k)) i)
          = ringRpow seriesOne seriesMul b (n + 1) i
            + sumInt n (fun k => (choose (n + 1) (k + 1) : Int) * seriesMul (ringRpow seriesOne seriesMul a (k + 1)) (ringRpow seriesOne seriesMul b (n - k)) i)
            + ringRpow seriesOne seriesMul a (n + 1) i := by
        have htop : sumInt (n + 2) (fun k => (choose (n + 1) k : Int) * seriesMul (ringRpow seriesOne seriesMul a k) (ringRpow seriesOne seriesMul b (n + 1 - k)) i)
            = sumInt (n + 1) (fun k => (choose (n + 1) k : Int) * seriesMul (ringRpow seriesOne seriesMul a k) (ringRpow seriesOne seriesMul b (n + 1 - k)) i)
              + (choose (n + 1) (n + 1) : Int) * seriesMul (ringRpow seriesOne seriesMul a (n + 1)) (ringRpow seriesOne seriesMul b (n + 1 - (n + 1))) i := rfl
        rw [htop, choose_self, Nat.sub_self]
        have htop_r : ((1 : Nat) : Int) * seriesMul (ringRpow seriesOne seriesMul a (n + 1)) (ringRpow seriesOne seriesMul b 0) i
            = ringRpow seriesOne seriesMul a (n + 1) i := by
          change (1 : Int) * seriesMul (ringRpow seriesOne seriesMul a (n + 1)) seriesOne i = _
          rw [Int.one_mul, seriesMul_comm _ seriesOne, seriesOne_mul]
        rw [htop_r, sumInt_succ_shift, choose_zero_right, Nat.sub_zero]
        have hbot_r : ((1 : Nat) : Int) * seriesMul (ringRpow seriesOne seriesMul a 0) (ringRpow seriesOne seriesMul b (n + 1)) i
            = ringRpow seriesOne seriesMul b (n + 1) i := by
          change (1 : Int) * seriesMul seriesOne (ringRpow seriesOne seriesMul b (n + 1)) i = _
          rw [Int.one_mul, seriesOne_mul]
        rw [hbot_r]
        congr 1; congr 1
        apply sumInt_congr; intro k _; rw [Nat.succ_sub_succ_eq_sub]
      rw [hA, hB, hRHS]
      have hmid :
          sumInt n (fun k => (choose n k : Int) * seriesMul (ringRpow seriesOne seriesMul a (k + 1)) (ringRpow seriesOne seriesMul b (n - k)) i)
          + sumInt n (fun k => (choose n (k + 1) : Int) * seriesMul (ringRpow seriesOne seriesMul a (k + 1)) (ringRpow seriesOne seriesMul b (n - k)) i)
          = sumInt n (fun k => (choose (n + 1) (k + 1) : Int) * seriesMul (ringRpow seriesOne seriesMul a (k + 1)) (ringRpow seriesOne seriesMul b (n - k)) i) := by
        rw [← sumInt_add]
        apply sumInt_congr; intro k _
        change _ = (((choose n k + choose n (k + 1) : Nat) : Int)) * _
        rw [Int.natCast_add, Int.add_mul]
      omega
  intro i
  rw [hbinom u v p]
  have hp2 := hp.1
  have hsplit :
      sumInt (p + 1) (fun k => (choose p k : Int) * seriesMul (ringRpow seriesOne seriesMul u k) (ringRpow seriesOne seriesMul v (p - k)) i)
      = ringRpow seriesOne seriesMul v p i
        + sumInt (p - 1) (fun j => (choose p (j + 1) : Int) * seriesMul (ringRpow seriesOne seriesMul u (j + 1)) (ringRpow seriesOne seriesMul v (p - (j + 1))) i)
        + ringRpow seriesOne seriesMul u p i := by
    have htop : sumInt (p + 1) (fun k => (choose p k : Int) * seriesMul (ringRpow seriesOne seriesMul u k) (ringRpow seriesOne seriesMul v (p - k)) i)
        = sumInt p (fun k => (choose p k : Int) * seriesMul (ringRpow seriesOne seriesMul u k) (ringRpow seriesOne seriesMul v (p - k)) i)
          + (choose p p : Int) * seriesMul (ringRpow seriesOne seriesMul u p) (ringRpow seriesOne seriesMul v (p - p)) i := rfl
    rw [htop, choose_self, Nat.sub_self]
    have htop_r : ((1 : Nat) : Int) * seriesMul (ringRpow seriesOne seriesMul u p) (ringRpow seriesOne seriesMul v 0) i
        = ringRpow seriesOne seriesMul u p i := by
      change (1 : Int) * seriesMul (ringRpow seriesOne seriesMul u p) seriesOne i = _
      rw [Int.one_mul, seriesMul_comm _ seriesOne, seriesOne_mul]
    rw [htop_r]
    have hp_eq : p = (p - 1) + 1 := by omega
    have hs : sumInt p (fun k => (choose p k : Int) * seriesMul (ringRpow seriesOne seriesMul u k) (ringRpow seriesOne seriesMul v (p - k)) i)
        = sumInt ((p - 1) + 1) (fun k => (choose p k : Int) * seriesMul (ringRpow seriesOne seriesMul u k) (ringRpow seriesOne seriesMul v (p - k)) i) :=
      congrArg (fun m => sumInt m _) hp_eq
    rw [hs, sumInt_succ_shift, choose_zero_right, Nat.sub_zero]
    have hbot_r : ((1 : Nat) : Int) * seriesMul (ringRpow seriesOne seriesMul u 0) (ringRpow seriesOne seriesMul v p) i
        = ringRpow seriesOne seriesMul v p i := by
      change (1 : Int) * seriesMul seriesOne (ringRpow seriesOne seriesMul v p) i = _
      rw [Int.one_mul, seriesOne_mul]
    rw [hbot_r]
  dsimp only
  rw [hsplit]
  have heq :
      (ringRpow seriesOne seriesMul v p i
       + sumInt (p - 1) (fun j => (choose p (j + 1) : Int) * seriesMul (ringRpow seriesOne seriesMul u (j + 1)) (ringRpow seriesOne seriesMul v (p - (j + 1))) i)
       + ringRpow seriesOne seriesMul u p i)
      - seriesAdd (ringRpow seriesOne seriesMul u p) (ringRpow seriesOne seriesMul v p) i
      = sumInt (p - 1) (fun j => (choose p (j + 1) : Int) * seriesMul (ringRpow seriesOne seriesMul u (j + 1)) (ringRpow seriesOne seriesMul v (p - (j + 1))) i) := by
    unfold seriesAdd; omega
  rw [heq]
  have hdvd_sum : ∀ (m : Nat) (F : Nat → Int), (∀ j, j < m → (p : Int) ∣ F j) → (p : Int) ∣ sumInt m F := by
    intro m F hF; induction m with
    | zero => exact Int.dvd_zero _
    | succ m ihm => exact Int.dvd_add (ihm (fun j hj => hF j (by omega))) (hF m (by omega))
  apply hdvd_sum
  intro j hj
  have hdvd : (p : Int) ∣ (choose p (j + 1) : Int) :=
    Int.natCast_dvd_natCast.mpr (prime_dvd_choose hp (k := j + 1) (by omega) (by omega))
  exact Int.dvd_mul_of_dvd_left hdvd

/-- Theorem 11A (Infinite-Dimensional Polynomial/Power-Series `FrobLiftRing` `Z[[X]]` with `φ(f)(X) = f(X^p)`):
    For EVERY prime `p`, `Z[[X]] = Nat -> Int` (containing `Z[X]`) with `φ(f)(X) = f(X^p)` is a
    genuine `p`-torsion-free `FrobLiftRing` with non-trivial `φ(X) = X^p ≠ X`! -/
def seriesZFrobLiftRing (p : Nat) (hp : IsPrime p) : FrobLiftRing (Nat → Int) p where
  zero := seriesZero
  one := seriesOne
  add := seriesAdd
  neg := seriesNeg
  mul := seriesMul
  add_assoc := fun a b c => by funext n; exact Int.add_assoc _ _ _
  add_comm := fun a b => by funext n; exact Int.add_comm _ _
  zero_add := fun a => by funext n; exact Int.zero_add _
  add_left_neg := fun a => by funext n; exact Int.add_left_neg _
  mul_assoc := seriesMul_assoc
  mul_comm := seriesMul_comm
  one_mul := seriesOne_mul
  mul_add := seriesMul_add
  phi := seriesPhi p
  phi_zero := by funext n; unfold seriesPhi seriesZero; split <;> rfl
  phi_one := by
    funext n; unfold seriesPhi seriesOne
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases hm : n % p = 0
      · have hdiv_ne0 : n / p ≠ 0 := by
          intro hq
          have hdm := Nat.div_add_mod n p
          rw [hq, hm] at hdm; omega
        simp [h0, hm, hdiv_ne0]
      · simp [h0, hm]
  phi_add := by
    intro a b; funext n; unfold seriesPhi seriesAdd
    by_cases hm : n % p = 0 <;> simp [hm]
  phi_neg := by
    intro a; funext n; unfold seriesPhi seriesNeg
    by_cases hm : n % p = 0 <;> simp [hm]
  phi_mul := seriesPhi_mul hp
  p_torsion_free := by
    intro f g h
    funext n
    have hn := congrFun h n
    rw [series_nsmul_eq, series_nsmul_eq] at hn
    exact Int.eq_of_mul_eq_mul_left (by have := hp.1; omega) hn
  phi_lift := by
    intro f
    have hp_pos : 0 < p := hp.pos
    -- Prove `∀ N i, p ∣ (seriesPhi p (seriesTrunc N f) i - (seriesTrunc N f)^p i)` by induction on `N`!
    have htrunc_dvd : ∀ (N : Nat) (i : Nat),
        (p : Int) ∣ (seriesPhi p (seriesTrunc N f) i - ringRpow seriesOne seriesMul (seriesTrunc N f) p i) := by
      intro N
      induction N with
      | zero =>
        intro i
        have h0 : seriesTrunc 0 f = seriesZero := by funext t; unfold seriesTrunc seriesZero; simp
        rw [h0]
        have hphi0 : seriesPhi p seriesZero i = 0 := by unfold seriesPhi seriesZero; split <;> rfl
        have hrp0 : ringRpow seriesOne seriesMul seriesZero p i = 0 := by
          obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
          rw [hm]; change seriesMul (ringRpow seriesOne seriesMul seriesZero m) seriesZero i = 0
          unfold seriesMul seriesZero; simp only [Int.mul_zero]; exact sumInt_zero_fn (i + 1)
        rw [hphi0, hrp0]; simp
      | succ N ih =>
        intro i
        have hsplit : seriesTrunc (N + 1) f = seriesAdd (seriesTrunc N f) (seriesMonom N (f N)) := by
          funext t; unfold seriesTrunc seriesAdd seriesMonom
          by_cases hlt : t < N
          · have hlt1 : t < N + 1 := by omega
            have hne : t ≠ N := by omega
            simp [hlt, hlt1, hne]
          · by_cases heq : t = N
            · subst heq; simp
            · have hge : ¬ (t < N + 1) := by omega
              simp [hlt, heq, hge]
        rw [hsplit]
        have hphi_add : seriesPhi p (seriesAdd (seriesTrunc N f) (seriesMonom N (f N))) i
            = seriesPhi p (seriesTrunc N f) i + seriesPhi p (seriesMonom N (f N)) i := by
          unfold seriesPhi seriesAdd; by_cases hm : i % p = 0 <;> simp [hm]
        have hmonom_dvd : (p : Int) ∣ (seriesPhi p (seriesMonom N (f N)) i
                                       - ringRpow seriesOne seriesMul (seriesMonom N (f N)) p i) := by
          rw [seriesRpow_monom]
          unfold seriesPhi seriesMonom
          by_cases hm : i % p = 0
          · simp only [hm, ↓reduceIte]
            rcases Nat.dvd_of_mod_eq_zero hm with ⟨q, hq⟩
            have hdiv : i / p = q := by rw [hq, Nat.mul_div_right q hp_pos]
            rw [hdiv]
            by_cases hqN : q = N
            · have hi_eq : i = N * p := by rw [hq, hqN, Nat.mul_comm]
              simp only [hqN, hi_eq, ↓reduceIte]
              have hf := fermat_int hp (f N)
              have : f N - f N ^ p = -(f N ^ p - f N) := by omega
              rw [this]; exact Int.dvd_neg.mpr hf
            · have hi_ne : i ≠ N * p := by
                intro heq; rw [heq, Nat.mul_comm] at hq
                have : q = N := Nat.eq_of_mul_eq_mul_left hp_pos hq.symm
                exact hqN this
              simp [hqN, hi_ne]
          · have hi_ne : i ≠ N * p := by
              intro heq; have : i % p = 0 := by rw [heq, Nat.mul_mod_left]
              exact hm this
            simp [hm, hi_ne]
        have hfr := series_freshman_dream hp (seriesTrunc N f) (seriesMonom N (f N)) i
        have hcomb := Int.dvd_sub (Int.dvd_add (ih i) hmonom_dvd) hfr
        have heq :
            ((seriesPhi p (seriesTrunc N f) i - ringRpow seriesOne seriesMul (seriesTrunc N f) p i)
             + (seriesPhi p (seriesMonom N (f N)) i - ringRpow seriesOne seriesMul (seriesMonom N (f N)) p i))
            - (ringRpow seriesOne seriesMul (seriesAdd (seriesTrunc N f) (seriesMonom N (f N))) p i
               - seriesAdd (ringRpow seriesOne seriesMul (seriesTrunc N f) p)
                           (ringRpow seriesOne seriesMul (seriesMonom N (f N)) p) i)
            = seriesPhi p (seriesAdd (seriesTrunc N f) (seriesMonom N (f N))) i
              - ringRpow seriesOne seriesMul (seriesAdd (seriesTrunc N f) (seriesMonom N (f N))) p i := by
          rw [hphi_add]; unfold seriesAdd; omega
        rw [heq] at hcomb
        exact hcomb
    -- For each `n`, agree with `seriesTrunc (n + 1) f` on all indices `≤ n`!
    have hcoeff_dvd : ∀ n : Nat, (p : Int) ∣ (seriesPhi p f n - ringRpow seriesOne seriesMul f p n) := by
      intro n
      have hagree : ∀ i ≤ n, seriesTrunc (n + 1) f i = f i := by
        intro i hi; unfold seriesTrunc; simp [show i < n + 1 by omega]
      have hrp_eq : ringRpow seriesOne seriesMul (seriesTrunc (n + 1) f) p n
          = ringRpow seriesOne seriesMul f p n :=
        seriesRpow_congr_upto hagree p n (Nat.le_refl n)
      have hphi_eq : seriesPhi p (seriesTrunc (n + 1) f) n = seriesPhi p f n := by
        unfold seriesPhi seriesTrunc
        by_cases hm : n % p = 0
        · simp only [hm, ↓reduceIte]
          have hlt : n / p < n + 1 := by
            have := Nat.div_le_self n p; omega
          simp [hlt]
        · simp [hm]
      rw [← hphi_eq, ← hrp_eq]
      exact htrunc_dvd (n + 1) n
    refine ⟨fun n => (seriesPhi p f n - ringRpow seriesOne seriesMul f p n) / (p : Int), ?_⟩
    funext n
    change seriesPhi p f n = ringRpow seriesOne seriesMul f p n
      + ringNsmul seriesZero seriesAdd p (fun n => (seriesPhi p f n - ringRpow seriesOne seriesMul f p n) / (p : Int)) n
    rw [series_nsmul_eq, Int.mul_ediv_cancel' (hcoeff_dvd n)]
    omega

theorem seriesZFrobLiftRing_phi_nontrivial (p : Nat) (hp : IsPrime p) :
    (seriesZFrobLiftRing p hp).phi seriesX ≠ seriesX := by
  intro h
  have h1 := congrFun h 1
  change (if 1 % p = 0 then seriesX (1 / p) else 0) = (1 : Int) at h1
  have hm : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt hp.1]; omega
  simp [hm] at h1

theorem seriesZ_general_dwork_witness (p : Nat) (hp : IsPrime p) :
    ∀ a : Nat → (Nat → Int),
      (seriesZFrobLiftRing p hp).GeneralDworkFilter ((seriesZFrobLiftRing p hp).rGhostMap a) :=
  ((seriesZFrobLiftRing p hp).general_dwork_lemma hp).1

/-! ### Part B: Arbitrary-Length Torsion Lift `W_{p,n}(F_p) ≃ Z/p^nZ` & Inverse System -/

/-- Length-`n` `p`-typical Witt vectors over `F_p`: `W_{p,n}(F_p) = Fin n -> Fin p`. -/
def WittNFp (p n : Nat) : Type := Fin n → Fin p

/-- Recursive ghost / Teichmuller sum `w_{n-1}(a) = ∑_{j=0}^{n-1} p^j * a_j^{p^{n-1-j}}`. -/
def wittNGhostNat (p : Nat) : ∀ n : Nat, WittNFp p n → Nat
  | 0, _ => 0
  | 1, a => (a ⟨0, by omega⟩).val
  | n + 2, a =>
      (a ⟨0, by omega⟩).val ^ (p ^ (n + 1))
      + p * wittNGhostNat p (n + 1) (fun j => a ⟨j.val + 1, by omega⟩)

/-- Canonical Teichmuller map `Θ_n : W_{p,n}(F_p) -> Z/p^nZ` (`w_{n-1}(a) mod p^n`). -/
def wittNTheta {p n : Nat} (hp : IsPrime p) (a : WittNFp p n) : Fin (p ^ n) :=
  ⟨wittNGhostNat p n a % (p ^ n), Nat.mod_lt _ (Nat.pow_pos hp.pos)⟩

/-- Helper: `p ∣ (r^(p^k) - r)` in `Int` by iterated Fermat's Little Theorem! -/
theorem fermat_iter_int {p : Nat} (hp : IsPrime p) (r : Nat) :
    ∀ k : Nat, (p : Int) ∣ ((r : Int) ^ (p ^ k) - (r : Int)) := by
  intro k; induction k with
  | zero => simp [Nat.pow_zero, Int.pow_one]
  | succ k ih =>
    rw [Nat.pow_succ, Int.pow_mul]
    have h1 := fermat_int hp ((r : Int) ^ (p ^ k))
    have hsum := Int.dvd_add h1 ih
    have heq : (((r : Int) ^ (p ^ k)) ^ p - (r : Int) ^ (p ^ k)) + ((r : Int) ^ (p ^ k) - (r : Int))
        = ((r : Int) ^ (p ^ k)) ^ p - (r : Int) := by omega
    rw [heq] at hsum; exact hsum

/-- Iterated LTE congruence on Teichmuller powers:
    `p^(k + 1) ∣ (r^(p^(k + 1)) - r^(p^k))` for every prime `p`, `r : Nat`, `k : Nat`! -/
theorem teichmuller_pow_lte {p : Nat} (hp : IsPrime p) (r : Nat) :
    ∀ k : Nat, (p : Int) ^ (k + 1) ∣ ((r : Int) ^ (p ^ (k + 1)) - (r : Int) ^ (p ^ k)) := by
  intro k; induction k with
  | zero =>
    simpa [Nat.pow_zero, Nat.pow_one, Int.pow_one] using fermat_nat hp r
  | succ k ih =>
    have hstep := prime_pow_lift_congr hp (by omega) ih
    rw [← Int.pow_mul, ← Int.pow_mul, ← Nat.pow_succ, ← Nat.pow_succ] at hstep
    exact hstep

/-- Constructive inverse `Θ_n^{-1} : Z/p^nZ -> W_{p,n}(F_p)` by Hensel/Teichmuller peeling! -/
def wittNThetaInv {p : Nat} (hp : IsPrime p) : ∀ n : Nat, Fin (p ^ n) → WittNFp p n
  | 0, _ => fun j => absurd j.isLt (by omega)
  | 1, m => fun _ => ⟨m.val % p, Nat.mod_lt _ hp.pos⟩
  | n + 2, m =>
      let r : Nat := m.val % p
      let diff : Int := (m.val : Int) - (r : Int) ^ (p ^ (n + 1))
      let q : Int := diff / (p : Int)
      let modN : Nat := p ^ (n + 1)
      let qMod : Nat := (((q % (modN : Int)) + (modN : Int)) % (modN : Int)).toNat % modN
      let tail : WittNFp p (n + 1) := wittNThetaInv hp (n + 1) ⟨qMod, Nat.mod_lt _ (Nat.pow_pos hp.pos)⟩
      fun j =>
        if h0 : j.val = 0 then ⟨r, Nat.mod_lt _ hp.pos⟩
        else tail ⟨j.val - 1, by omega⟩

/-- Theorem 11B.1 (Constructive Bijection `W_{p,n}(F_p) ≃ Z/p^nZ` for ALL `p` and ALL `n ≥ 1`):
    `wittNTheta` and `wittNThetaInv` are exact two-sided mutual inverses! -/
theorem wittN_theta_bijection {p : Nat} (hp : IsPrime p) :
    ∀ n : Nat,
      (∀ m : Fin (p ^ n), wittNTheta hp (wittNThetaInv hp n m) = m) ∧
      (∀ a : WittNFp p n, wittNThetaInv hp n (wittNTheta hp a) = a) := by
  have hp_pos : 0 < p := hp.pos
  intro n
  induction n with
  | zero =>
    constructor
    · intro m; apply Fin.ext; have := m.isLt; simp at this; simp [wittNTheta, wittNGhostNat]; omega
    · intro a; funext j; exact absurd j.isLt (by omega)
  | succ n ih =>
    cases n with
    | zero =>
      -- `n + 1 = 1`
      constructor
      · intro m; apply Fin.ext
        change ((m.val % p) % (p ^ 1)) = m.val
        have hm : m.val < p := by simpa [Nat.pow_one] using m.isLt
        rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt m.isLt]
      · intro a; funext j
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hj0
        apply Fin.ext
        change (((a ⟨0, by omega⟩).val % (p ^ 1)) % p) = (a ⟨0, by omega⟩).val
        rw [Nat.pow_one, Nat.mod_eq_of_lt (a ⟨0, by omega⟩).isLt, Nat.mod_eq_of_lt (a ⟨0, by omega⟩).isLt]
    | succ k =>
      -- `n + 1 = k + 2`; IH gives bijection at `k + 1`!
      rcases ih with ⟨ihR, ihL⟩
      have hmodN_pos : 0 < p ^ (k + 1) := Nat.pow_pos hp_pos
      have hpow_split : p ^ (k + 2) = p * p ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      constructor
      · -- Right inverse: `wittNTheta (wittNThetaInv (k + 2) m) = m`
        intro m
        apply Fin.ext
        let modN := p ^ (k + 1)
        let q := ((m.val : Int) - ((m.val % p : Nat) : Int) ^ (p ^ (k + 1))) / (p : Int)
        let qMod := (((q % (modN : Int)) + (modN : Int)) % (modN : Int)).toNat % modN
        change (wittNGhostNat p (k + 2) (wittNThetaInv hp (k + 2) m)) % (p ^ (k + 2)) = m.val
        have hstep_val :
            wittNGhostNat p (k + 2) (wittNThetaInv hp (k + 2) m)
            = (m.val % p) ^ (p ^ (k + 1)) + p * wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) := by
          change (wittNThetaInv hp (k + 2) m ⟨0, by omega⟩).val ^ (p ^ (k + 1))
            + p * wittNGhostNat p (k + 1) (fun j => wittNThetaInv hp (k + 2) m ⟨j.val + 1, by omega⟩) = _
          have hhead : (wittNThetaInv hp (k + 2) m ⟨0, by omega⟩).val = m.val % p := rfl
          have htail : (fun j : Fin (k + 1) => wittNThetaInv hp (k + 2) m ⟨j.val + 1, by omega⟩)
              = wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩ := by
            funext j
            show (if h0 : j.val + 1 = 0 then (⟨m.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p)
                  else wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩ ⟨j.val + 1 - 1, by omega⟩) = _
            simp
          rw [hhead, htail]
        rw [hstep_val]
        -- Use `ihR` to evaluate `wittNGhostNat p (k + 1) (wittNThetaInv ...) % p^(k+1)`!
        have hih := congrArg Fin.val (ihR ⟨qMod, Nat.mod_lt _ hmodN_pos⟩)
        change wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) % modN = qMod at hih
        conv => rhs; rw [← Nat.mod_eq_of_lt m.isLt]
        apply nat_mod_eq_of_int_dvd
        conv => lhs; rw [hpow_split, Int.natCast_mul]
        -- Show `p ∣ (m - (m % p)^(p^(k+1)))` via `fermat_iter_int`!
        have hdiv_diff : (p : Int) ∣ ((m.val : Int) - ((m.val % p : Nat) : Int) ^ (p ^ (k + 1))) := by
          have h1 : (p : Int) ∣ ((m.val : Int) - ((m.val % p : Nat) : Int)) := by
            have hd := int_dvd_mod_sub p m.val
            have : (m.val : Int) - ((m.val % p : Nat) : Int) = -(((m.val % p : Nat) : Int) - (m.val : Int)) := by omega
            rw [this]; exact Int.dvd_neg.mpr hd
          have h2 : (p : Int) ∣ (((m.val % p : Nat) : Int) - ((m.val % p : Nat) : Int) ^ (p ^ (k + 1))) := by
            have hf := fermat_iter_int hp (m.val % p) (k + 1)
            have : ((m.val % p : Nat) : Int) - ((m.val % p : Nat) : Int) ^ (p ^ (k + 1))
                = -(((m.val % p : Nat) : Int) ^ (p ^ (k + 1)) - ((m.val % p : Nat) : Int)) := by omega
            rw [this]; exact Int.dvd_neg.mpr hf
          have hs := Int.dvd_add h1 h2
          have heq : ((m.val : Int) - ((m.val % p : Nat) : Int))
                     + (((m.val % p : Nat) : Int) - ((m.val % p : Nat) : Int) ^ (p ^ (k + 1)))
              = (m.val : Int) - ((m.val % p : Nat) : Int) ^ (p ^ (k + 1)) := by omega
          rw [heq] at hs; exact hs
        have hq_spec : (p : Int) * q = (m.val : Int) - ((m.val % p : Nat) : Int) ^ (p ^ (k + 1)) :=
          Int.mul_ediv_cancel' hdiv_diff
        -- Show `modN ∣ (wittNGhostNat ... - q)`!
        have hw_qMod : (modN : Int) ∣
            ((wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) : Int) - (qMod : Int)) := by
          have hcast_ih : (qMod : Int)
              = ((wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) % modN : Nat) : Int) :=
            congrArg Nat.cast hih.symm
          rw [hcast_ih]
          have hd := int_dvd_mod_sub modN (wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩))
          have : (wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) : Int)
                 - ((wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) % modN : Nat) : Int)
              = -(((wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) % modN : Nat) : Int)
                  - (wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) : Int)) := by omega
          rw [this]; exact Int.dvd_neg.mpr hd
        have hqMod_q : (modN : Int) ∣ ((qMod : Int) - q) := by
          have hnn : 0 ≤ (q % (modN : Int) + (modN : Int)) % (modN : Int) :=
            Int.emod_nonneg _ (by omega)
          have hlt : (q % (modN : Int) + (modN : Int)) % (modN : Int) < (modN : Int) :=
            Int.emod_lt_of_pos _ (by omega)
          have hto : (((q % (modN : Int) + (modN : Int)) % (modN : Int)).toNat : Int)
              = (q % (modN : Int) + (modN : Int)) % (modN : Int) := Int.toNat_of_nonneg hnn
          have hnoop : qMod = ((q % (modN : Int) + (modN : Int)) % (modN : Int)).toNat :=
            Nat.mod_eq_of_lt (by omega)
          rw [hnoop, hto]
          have hqp : (q % (modN : Int) + (modN : Int)) % (modN : Int) = q % (modN : Int) := by
            have h1 : q % (modN : Int) + (modN : Int) = q % (modN : Int) + (modN : Int) * 1 := by rw [Int.mul_one]
            rw [h1, Int.add_mul_emod_self_left, Int.emod_emod]
          rw [hqp]
          refine ⟨-(q / (modN : Int)), ?_⟩
          have hdm := Int.mul_ediv_add_emod q (modN : Int)
          rw [Int.mul_neg]; omega
        have hw_q : (modN : Int) ∣
            ((wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) : Int) - q) := by
          have hs := Int.dvd_add hw_qMod hqMod_q
          have heq : ((wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) : Int) - (qMod : Int))
                     + ((qMod : Int) - q)
              = (wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) : Int) - q := by omega
          rw [heq] at hs; exact hs
        have hmul := Int.mul_dvd_mul_left (p : Int) hw_q
        rw [Int.mul_sub, hq_spec] at hmul
        have hfinal :
            (p : Int) * (wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) : Int)
            - ((m.val : Int) - ((m.val % p : Nat) : Int) ^ (p ^ (k + 1)))
            = (((m.val % p) ^ (p ^ (k + 1)) + p * wittNGhostNat p (k + 1) (wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩) : Nat) : Int)
              - (m.val : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; omega
        rw [hfinal] at hmul
        exact hmul
      · -- Left inverse: `wittNThetaInv (k + 2) (wittNTheta a) = a`
        intro a
        let a0 := a ⟨0, by omega⟩
        let aTail : WittNFp p (k + 1) := fun j => a ⟨j.val + 1, by omega⟩
        let modN := p ^ (k + 1)
        let W := wittNGhostNat p (k + 2) a
        have hW_def : W = a0.val ^ (p ^ (k + 1)) + p * wittNGhostNat p (k + 1) aTail := rfl
        -- Step 1: `(W % p^(k+2)) % p = a0.val`!
        have hr_eq : (W % p ^ (k + 2)) % p = a0.val := by
          rw [hpow_split, Nat.mod_mul_right_mod, hW_def, Nat.add_mul_mod_self_left]
          have hf := fermat_iter_int hp a0.val (k + 1)
          have hmeq : a0.val ^ (p ^ (k + 1)) % p = a0.val % p :=
            nat_mod_eq_of_int_dvd (by simpa [Int.natCast_pow] using hf)
          rw [hmeq, Nat.mod_eq_of_lt a0.isLt]
        -- Step 2: `qMod = wittNGhostNat p (k + 1) aTail % p^(k+1)`!
        let q := (((W % p ^ (k + 2) : Nat) : Int) - (((W % p ^ (k + 2)) % p : Nat) : Int) ^ (p ^ (k + 1))) / (p : Int)
        let qMod := (((q % (modN : Int)) + (modN : Int)) % (modN : Int)).toNat % modN
        have hqMod_eq : qMod = wittNGhostNat p (k + 1) aTail % modN := by
          have hq_val : q = (wittNGhostNat p (k + 1) aTail : Int) - (modN : Int) * ((W / p ^ (k + 2) : Nat) : Int) := by
            change (((W % p ^ (k + 2) : Nat) : Int) - (((W % p ^ (k + 2)) % p : Nat) : Int) ^ (p ^ (k + 1))) / (p : Int) = _
            rw [hr_eq]
            have hdm : p * modN * (W / p ^ (k + 2)) + W % p ^ (k + 2) = W := by
              have h1 := Nat.div_add_mod W (p ^ (k + 2))
              have h2 : p * modN = p ^ (k + 2) := hpow_split.symm
              rw [h2]; exact h1
            have hcast : ((p * modN * (W / p ^ (k + 2)) + W % p ^ (k + 2) : Nat) : Int)
                = ((a0.val ^ (p ^ (k + 1)) + p * wittNGhostNat p (k + 1) aTail : Nat) : Int) :=
              congrArg Nat.cast (hdm.trans hW_def)
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hcast
            have hdiff : ((W % p ^ (k + 2) : Nat) : Int) - (a0.val : Int) ^ (p ^ (k + 1))
                = (p : Int) * ((wittNGhostNat p (k + 1) aTail : Int) - (modN : Int) * ((W / p ^ (k + 2) : Nat) : Int)) := by
              rw [Int.mul_sub, ← Int.mul_assoc]; omega
            rw [hdiff, Int.mul_ediv_cancel_left _ (by omega : (p : Int) ≠ 0)]
          have hq_modN : q % (modN : Int) = ((wittNGhostNat p (k + 1) aTail % modN : Nat) : Int) := by
            rw [hq_val]
            have hsub : (wittNGhostNat p (k + 1) aTail : Int) - (modN : Int) * ((W / p ^ (k + 2) : Nat) : Int)
                = (wittNGhostNat p (k + 1) aTail : Int) + (modN : Int) * (-((W / p ^ (k + 2) : Nat) : Int)) := by
              rw [Int.mul_neg]; omega
            rw [hsub, Int.add_mul_emod_self_left, ← Int.natCast_emod]
          change (((q % (modN : Int) + (modN : Int)) % (modN : Int)).toNat % modN) = _
          rw [hq_modN]
          have hadd1 : (((wittNGhostNat p (k + 1) aTail % modN : Nat) : Int) + (modN : Int)) % (modN : Int)
              = ((wittNGhostNat p (k + 1) aTail % modN : Nat) : Int) := by
            have h1 : ((wittNGhostNat p (k + 1) aTail % modN : Nat) : Int) + (modN : Int)
                = ((wittNGhostNat p (k + 1) aTail % modN : Nat) : Int) + (modN : Int) * 1 := by rw [Int.mul_one]
            rw [h1, Int.add_mul_emod_self_left, ← Int.natCast_emod, Nat.mod_mod]
          rw [hadd1, Int.toNat_natCast, Nat.mod_mod]
        funext j
        unfold wittNThetaInv wittNTheta
        dsimp only
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceDIte]
          apply Fin.ext
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq]; exact hr_eq
        · simp only [hj0, ↓reduceDIte]
          have hfin_eq : (⟨qMod, Nat.mod_lt _ hmodN_pos⟩ : Fin (p ^ (k + 1))) = wittNTheta hp aTail :=
            Fin.ext hqMod_eq
          change wittNThetaInv hp (k + 1) ⟨qMod, Nat.mod_lt _ hmodN_pos⟩ ⟨j.val - 1, by omega⟩ = a j
          rw [hfin_eq, ihL aTail]
          have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin (k + 2)) = j := Fin.ext (by dsimp only; omega)
          change a ⟨j.val - 1 + 1, by omega⟩ = a j
          rw [hj_eq]

/-- Ring operations on arbitrary-length `W_{p,n}(F_p)` transported along the constructive
    Teichmuller bijection `Θ_n : W_{p,n}(F_p) ≃ Z/p^nZ`. -/
def WittNFp.zero {p n : Nat} (hp : IsPrime p) : WittNFp p n :=
  wittNThetaInv hp n ⟨0, Nat.pow_pos hp.pos⟩

def WittNFp.one {p n : Nat} (hp : IsPrime p) : WittNFp p n :=
  wittNThetaInv hp n ⟨1 % (p ^ n), Nat.mod_lt 1 (Nat.pow_pos hp.pos)⟩

def WittNFp.add {p n : Nat} (hp : IsPrime p) (a b : WittNFp p n) : WittNFp p n :=
  wittNThetaInv hp n ⟨((wittNTheta hp a).val + (wittNTheta hp b).val) % (p ^ n), Nat.mod_lt _ (Nat.pow_pos hp.pos)⟩

def WittNFp.neg {p n : Nat} (hp : IsPrime p) (a : WittNFp p n) : WittNFp p n :=
  wittNThetaInv hp n ⟨(p ^ n - (wittNTheta hp a).val) % (p ^ n), Nat.mod_lt _ (Nat.pow_pos hp.pos)⟩

def WittNFp.mul {p n : Nat} (hp : IsPrime p) (a b : WittNFp p n) : WittNFp p n :=
  wittNThetaInv hp n ⟨((wittNTheta hp a).val * (wittNTheta hp b).val) % (p ^ n), Nat.mod_lt _ (Nat.pow_pos hp.pos)⟩

/-- Theorem 11B.2 (Full Commutative Unital Ring Isomorphism `W_{p,n}(F_p) ≃ Z/p^nZ`):
    For EVERY prime `p` (incl. `p = 2`) and EVERY length `n ≥ 1`, `W_{p,n}(F_p)` is a
    commutative unital ring and `Θ_n` is a bijective unital ring isomorphism onto `Z/p^nZ`! -/
theorem wittN_Fp_iso_ZMod_p_pow {p n : Nat} (hp : IsPrime p) :
    let add := WittNFp.add (n := n) hp
    let mul := WittNFp.mul (n := n) hp
    let neg := WittNFp.neg (n := n) hp
    let zero := WittNFp.zero (n := n) hp
    let one := WittNFp.one (n := n) hp
    -- Bijective unital ring isomorphism onto `Z/p^nZ`
    ((wittNTheta hp zero).val = 0) ∧
    ((wittNTheta hp one).val = 1 % (p ^ n)) ∧
    (∀ a b, (wittNTheta hp (add a b)).val = ((wittNTheta hp a).val + (wittNTheta hp b).val) % (p ^ n)) ∧
    (∀ a b, (wittNTheta hp (mul a b)).val = ((wittNTheta hp a).val * (wittNTheta hp b).val) % (p ^ n)) ∧
    -- Full commutative unital ring laws on `W_{p,n}(F_p)`
    (∀ a b c, add (add a b) c = add a (add b c)) ∧
    (∀ a b, add a b = add b a) ∧
    (∀ a, add zero a = a) ∧
    (∀ a, add (neg a) a = zero) ∧
    (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a b, mul a b = mul b a) ∧
    (∀ a, mul one a = a) ∧
    (∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) := by
  rcases wittN_theta_bijection hp n with ⟨hR, hL⟩
  have hinj : ∀ x y : WittNFp p n, (wittNTheta hp x).val = (wittNTheta hp y).val → x = y := by
    intro x y h; rw [← hL x, ← hL y, Fin.ext h]
  have h0 : (wittNTheta hp (WittNFp.zero (n := n) hp)).val = 0 := by
    unfold WittNFp.zero; rw [hR]
  have h1 : (wittNTheta hp (WittNFp.one (n := n) hp)).val = 1 % (p ^ n) := by
    unfold WittNFp.one; rw [hR]
  have hadd : ∀ a b : WittNFp p n, (wittNTheta hp (WittNFp.add hp a b)).val
      = ((wittNTheta hp a).val + (wittNTheta hp b).val) % (p ^ n) := by
    intro a b; unfold WittNFp.add; rw [hR]
  have hmul : ∀ a b : WittNFp p n, (wittNTheta hp (WittNFp.mul hp a b)).val
      = ((wittNTheta hp a).val * (wittNTheta hp b).val) % (p ^ n) := by
    intro a b; unfold WittNFp.mul; rw [hR]
  refine ⟨h0, h1, hadd, hmul, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; apply hinj; simp only [hadd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  · intro a b; apply hinj; simp only [hadd, Nat.add_comm]
  · intro a; apply hinj; simp only [hadd, h0, Nat.zero_add, Nat.mod_eq_of_lt (wittNTheta hp a).isLt]
  · intro a; apply hinj
    rw [hadd, h0]; unfold WittNFp.neg; rw [hR]; dsimp only
    rw [Nat.mod_add_mod]
    have hlt := (wittNTheta hp a).isLt
    have hsum : p ^ n - (wittNTheta hp a).val + (wittNTheta hp a).val = p ^ n := by omega
    rw [hsum, Nat.mod_self]
  · intro a b c; apply hinj; simp only [hmul, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  · intro a b; apply hinj; simp only [hmul, Nat.mul_comm]
  · intro a; apply hinj
    simp only [hmul, h1, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (wittNTheta hp a).isLt]
  · intro a b c; apply hinj
    simp only [hmul, hadd, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

/-- Truncation map `π_n : W_{p,n+1}(F_p) -> W_{p,n}(F_p)` dropping the top Witt coordinate. -/
def wittNTrunc {p n : Nat} (a : WittNFp p (n + 1)) : WittNFp p n :=
  fun j => a ⟨j.val, by omega⟩

/-- Key inverse-system congruence: `w_n(a) ≡ w_{n-1}(π_n(a)) (mod p^n)` via iterated LTE! -/
theorem wittNGhostNat_trunc_congr {p : Nat} (hp : IsPrime p) :
    ∀ (n : Nat) (a : WittNFp p (n + 1)),
      ((p ^ n : Nat) : Int) ∣ ((wittNGhostNat p (n + 1) a : Int) - (wittNGhostNat p n (wittNTrunc a) : Int)) := by
  intro n
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    cases n with
    | zero =>
      -- `n + 1 = 1`: `a0^p + p*a1 - a0` is divisible by `p` via Fermat!
      change ((p ^ 1 : Nat) : Int) ∣ ((wittNGhostNat p 2 a : Int) - (wittNGhostNat p 1 (wittNTrunc a) : Int))
      have hw2 : wittNGhostNat p 2 a = (a ⟨0, by omega⟩).val ^ p + p * (a ⟨1, by omega⟩).val := by
        change (a ⟨0, by omega⟩).val ^ (p ^ 1) + p * (a ⟨1, by omega⟩).val = _
        rw [Nat.pow_one]
      have hw1 : wittNGhostNat p 1 (wittNTrunc a) = (a ⟨0, by omega⟩).val := rfl
      rw [hw2, hw1, Nat.pow_one]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      have hf := fermat_nat hp (a ⟨0, by omega⟩).val
      have hterm2 : (p : Int) ∣ ((p : Int) * ((a ⟨1, by omega⟩).val : Int)) := ⟨_, rfl⟩
      have hs := Int.dvd_add hf hterm2
      have heq : (((a ⟨0, by omega⟩).val : Int) ^ p - ((a ⟨0, by omega⟩).val : Int))
                 + (p : Int) * ((a ⟨1, by omega⟩).val : Int)
          = ((a ⟨0, by omega⟩).val : Int) ^ p + (p : Int) * ((a ⟨1, by omega⟩).val : Int)
            - ((a ⟨0, by omega⟩).val : Int) := by omega
      rw [heq] at hs; exact hs
    | succ k =>
      -- `n + 1 = k + 2`: combine `teichmuller_pow_lte` on `a_0` with `p * ih` on `aTail`!
      let aTail : WittNFp p (k + 2) := fun j => a ⟨j.val + 1, by omega⟩
      have htail_ih := ih aTail
      have htail_mul : ((p ^ (k + 2) : Nat) : Int) ∣
          ((p : Int) * (wittNGhostNat p (k + 2) aTail : Int)
           - (p : Int) * (wittNGhostNat p (k + 1) (wittNTrunc aTail) : Int)) := by
        rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul, ← Int.mul_sub]
        exact Int.mul_dvd_mul_left (p : Int) htail_ih
      have ha0_lte : ((p ^ (k + 2) : Nat) : Int) ∣
          (((a ⟨0, by omega⟩).val : Int) ^ (p ^ (k + 2)) - ((a ⟨0, by omega⟩).val : Int) ^ (p ^ (k + 1))) := by
        rw [Int.natCast_pow]
        exact teichmuller_pow_lte hp (a ⟨0, by omega⟩).val (k + 1)
      have hcomb := Int.dvd_add ha0_lte htail_mul
      have htrunc_tail : (fun j : Fin (k + 1) => wittNTrunc a ⟨j.val + 1, by omega⟩) = wittNTrunc aTail := rfl
      have heq :
          (((a ⟨0, by omega⟩).val : Int) ^ (p ^ (k + 2)) - ((a ⟨0, by omega⟩).val : Int) ^ (p ^ (k + 1)))
          + ((p : Int) * (wittNGhostNat p (k + 2) aTail : Int)
             - (p : Int) * (wittNGhostNat p (k + 1) (wittNTrunc aTail) : Int))
          = (wittNGhostNat p (k + 3) a : Int) - (wittNGhostNat p (k + 2) (wittNTrunc a) : Int) := by
        change _ = ((((a ⟨0, by omega⟩).val ^ (p ^ (k + 2)) + p * wittNGhostNat p (k + 2) aTail : Nat) : Int)
                    - (((a ⟨0, by omega⟩).val ^ (p ^ (k + 1)) + p * wittNGhostNat p (k + 1) (wittNTrunc aTail) : Nat) : Int))
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; omega
      rw [heq] at hcomb
      exact hcomb

/-- Theorem 11B.3 (Surjective Inverse-System Ring Homomorphism `W_{p,n+1}(F_p) ↠ W_{p,n}(F_p)`):
    For EVERY prime `p` and EVERY `n ≥ 1`, truncation `π_n : W_{p,n+1}(F_p) -> W_{p,n}(F_p)`
    commutes with `Z/p^{n+1}Z ↠ Z/p^nZ`, is a surjective unital ring homomorphism (`0, 1, +, *`),
    and generates the full `p`-adic inverse system whose limit is `Z_p`! -/
theorem wittN_trunc_is_surjective_ring_hom {p n : Nat} (hp : IsPrime p) :
    -- (1) Commutes with canonical reduction `Z/p^{n+1}Z ↠ Z/p^nZ`
    (∀ a : WittNFp p (n + 1), (wittNTheta hp (wittNTrunc a)).val = (wittNTheta hp a).val % (p ^ n)) ∧
    -- (2) Surjective onto `W_{p,n}(F_p)`
    (∀ b : WittNFp p n, ∃ a : WittNFp p (n + 1), wittNTrunc a = b) ∧
    -- (3) Unital ring homomorphism (`0, 1, +, *`)
    (wittNTrunc (WittNFp.zero (n := n + 1) hp) = WittNFp.zero (n := n) hp) ∧
    (wittNTrunc (WittNFp.one (n := n + 1) hp) = WittNFp.one (n := n) hp) ∧
    (∀ a b : WittNFp p (n + 1),
      wittNTrunc (WittNFp.add hp a b) = WittNFp.add hp (wittNTrunc a) (wittNTrunc b)) ∧
    (∀ a b : WittNFp p (n + 1),
      wittNTrunc (WittNFp.mul hp a b) = WittNFp.mul hp (wittNTrunc a) (wittNTrunc b)) := by
  have hcomm : ∀ a : WittNFp p (n + 1),
      (wittNTheta hp (wittNTrunc a)).val = (wittNTheta hp a).val % (p ^ n) := by
    intro a
    unfold wittNTheta; dsimp only
    have hmod_mod : (wittNGhostNat p (n + 1) a % p ^ (n + 1)) % (p ^ n)
        = wittNGhostNat p (n + 1) a % (p ^ n) := by
      rw [Nat.pow_succ]; exact Nat.mod_mul_right_mod _ _ p
    rw [hmod_mod]
    exact (nat_mod_eq_of_int_dvd (wittNGhostNat_trunc_congr hp n a)).symm
  rcases wittN_theta_bijection hp n with ⟨_, hLn⟩
  have hinj : ∀ x y : WittNFp p n, (wittNTheta hp x).val = (wittNTheta hp y).val → x = y := by
    intro x y h; rw [← hLn x, ← hLn y, Fin.ext h]
  rcases wittN_Fp_iso_ZMod_p_pow (n := n) hp with ⟨h0n, h1n, haddn, hmuln, _⟩
  rcases wittN_Fp_iso_ZMod_p_pow (n := n + 1) hp with ⟨h0s, h1s, hadds, hmuls, _⟩
  have hmod_pow : ∀ x : Nat, (x % p ^ (n + 1)) % (p ^ n) = x % (p ^ n) := by
    intro x; rw [Nat.pow_succ]; exact Nat.mod_mul_right_mod x (p ^ n) p
  refine ⟨hcomm, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    refine ⟨fun j => if hlt : j.val < n then b ⟨j.val, hlt⟩ else ⟨0, hp.pos⟩, ?_⟩
    funext j; unfold wittNTrunc; simp [j.isLt]
  · apply hinj; rw [hcomm, h0s, h0n, Nat.zero_mod]
  · apply hinj; rw [hcomm, h1s, h1n, hmod_pow]
  · intro a b; apply hinj
    rw [hcomm, hadds, haddn, hcomm a, hcomm b, hmod_pow, Nat.mod_add_mod, Nat.add_mod_mod]
  · intro a b; apply hinj
    rw [hcomm, hmuls, hmuln, hcomm a, hcomm b, hmod_pow, Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- Verschiebung unit vector `V^k(1)` in `W_{p,n}(F_p)`: `1` in coordinate `k`, `0` elsewhere. -/
def wittNVerschiebungOne {p n : Nat} (hp : IsPrime p) (k : Nat) : WittNFp p n :=
  fun j => if j.val = k then ⟨1 % p, Nat.mod_lt 1 hp.pos⟩ else ⟨0, hp.pos⟩

/-- Theorem 11B.4 (Exact Mixed-Characteristic Lift `p^k • 1_W = V^k(1) ≠ 0_W` and `p^n • 1_W = 0_W`):
    For EVERY prime `p` (incl. `p = 2`), EVERY length `n ≥ 1`, and EVERY `k < n`:
    repeated Witt addition of `1_W` in `W_{p,n}(F_p)` produces the exact Verschiebung unit vector
    `V^k(1) ≠ 0_W` at `p^k`, and annihilates at `p^n`! -/
theorem wittN_Fp_mixed_char_verschiebung {p n : Nat} (hp : IsPrime p) (_hn : 1 ≤ n) :
    let zero := WittNFp.zero (n := n) hp
    let one := WittNFp.one (n := n) hp
    let add := WittNFp.add (n := n) hp
    (∀ k : Nat, k < n →
      ringNsmul zero add (p ^ k) one = wittNVerschiebungOne hp k ∧
      wittNVerschiebungOne (n := n) hp k ≠ zero) ∧
    ringNsmul zero add (p ^ n) one = zero := by
  rcases wittN_theta_bijection hp n with ⟨_, hLn⟩
  have hinj : ∀ x y : WittNFp p n, (wittNTheta hp x).val = (wittNTheta hp y).val → x = y := by
    intro x y h; rw [← hLn x, ← hLn y, Fin.ext h]
  rcases wittN_Fp_iso_ZMod_p_pow (n := n) hp with ⟨h0, h1, hadd, _⟩
  have hns : ∀ m : Nat, (wittNTheta hp (ringNsmul (WittNFp.zero (n := n) hp) (WittNFp.add (n := n) hp) m (WittNFp.one (n := n) hp))).val
      = m % (p ^ n) := by
    intro m; induction m with
    | zero => simp [ringNsmul, h0]
    | succ m ih =>
      change (wittNTheta hp (WittNFp.add (n := n) hp (ringNsmul (WittNFp.zero (n := n) hp) (WittNFp.add (n := n) hp) m (WittNFp.one (n := n) hp)) (WittNFp.one (n := n) hp))).val = _
      rw [hadd, ih, h1, Nat.mod_add_mod, Nat.add_mod_mod]
  -- Evaluate `wittNGhostNat p m (wittNVerschiebungOne hp k) = p ^ k` for `k < m`!
  have hghost_vk : ∀ (m k : Nat), k < m → wittNGhostNat p m (wittNVerschiebungOne hp k) = p ^ k := by
    intro m; induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      cases m with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; unfold wittNGhostNat wittNVerschiebungOne
        simp [Nat.mod_eq_of_lt hp.1]
      | succ d =>
        unfold wittNGhostNat
        cases k with
        | zero =>
          have hhead : (wittNVerschiebungOne (n := d + 2) hp 0 ⟨0, by omega⟩).val = 1 := by
            unfold wittNVerschiebungOne; simp [Nat.mod_eq_of_lt hp.1]
          have htail0 : ∀ (t : Nat) (f : WittNFp p t), (∀ j, (f j).val = 0) → wittNGhostNat p t f = 0 := by
            intro t; induction t with
            | zero => intro _ _; rfl
            | succ t iht =>
              cases t with
              | zero => intro f hf; exact hf ⟨0, by omega⟩
              | succ u =>
                intro f hf; unfold wittNGhostNat
                have h0f := hf ⟨0, by omega⟩
                have hpow0 : (f ⟨0, by omega⟩).val ^ (p ^ (u + 1)) = 0 := by
                  rw [h0f]; exact Nat.zero_pow (Nat.pow_pos hp.pos)
                rw [hpow0, iht (fun j => f ⟨j.val + 1, by omega⟩) (fun j => hf _)]
                simp
          have hz : wittNGhostNat p (d + 1) (fun j => wittNVerschiebungOne (n := d + 2) hp 0 ⟨j.val + 1, by omega⟩) = 0 :=
            htail0 _ _ (fun j => by unfold wittNVerschiebungOne; simp)
          rw [hhead, hz]; simp
        | succ k' =>
          have hhead : (wittNVerschiebungOne (n := d + 2) hp (k' + 1) ⟨0, by omega⟩).val = 0 := by
            unfold wittNVerschiebungOne; simp
          have hpow0 : 0 ^ (p ^ (d + 1)) = 0 := Nat.zero_pow (Nat.pow_pos hp.pos)
          have htail_eq : (fun j : Fin (d + 1) => wittNVerschiebungOne (n := d + 2) hp (k' + 1) ⟨j.val + 1, by omega⟩)
              = wittNVerschiebungOne (n := d + 1) hp k' := by
            funext j; unfold wittNVerschiebungOne
            by_cases h : j.val = k' <;> simp [h]
          rw [hhead, hpow0, htail_eq, ih k' (by omega), Nat.zero_add, Nat.pow_succ, Nat.mul_comm]
  refine ⟨fun k hk => ?_, ?_⟩
  · have hpk_lt : p ^ k < p ^ n := by
      have hp1 := hp.1
      obtain ⟨d, hd⟩ : ∃ d, n = k + (d + 1) := ⟨n - k - 1, by omega⟩
      rw [hd, Nat.pow_add]
      have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hd_ge2 : 2 ≤ p ^ (d + 1) := by
        rw [Nat.pow_succ]
        have : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
        have := Nat.mul_le_mul this hp1
        omega
      have := Nat.mul_le_mul_left (p ^ k) hd_ge2
      omega
    refine ⟨?_, ?_⟩
    · apply hinj
      rw [hns (p ^ k)]
      unfold wittNTheta; dsimp only
      rw [hghost_vk n k hk]
    · intro heq
      have hv := congrArg (fun a => (wittNTheta hp a).val) heq
      rw [h0] at hv
      unfold wittNTheta at hv; dsimp only at hv
      rw [hghost_vk n k hk, Nat.mod_eq_of_lt hpk_lt] at hv
      have := Nat.pow_pos hp.pos (n := k)
      omega
  · apply hinj; rw [hns (p ^ n), Nat.mod_self, h0]

/-- Equivalence between `Witt2Fp p` (Theorem 6B) and `WittNFp p 2` (Theorem 11B). -/
def witt2ToWittN2 {p : Nat} (a : Witt2Fp p) : WittNFp p 2 :=
  fun j => if j.val = 0 then a.x0 else a.x1

/-- Theorem 11B.5 (Exact Compatibility with Theorem 6B at `n = 2`):
    `witt2ToWittN2` is a ring isomorphism between the explicit carry-polynomial ring `Witt2Fp p`
    and the `n = 2` slice `WittNFp p 2` of the arbitrary-length inverse system! -/
theorem wittN_at_2_agrees_with_witt2 {p : Nat} (hp : IsPrime p) :
    (witt2ToWittN2 (Witt2Fp.zero hp) = WittNFp.zero (n := 2) hp) ∧
    (witt2ToWittN2 (Witt2Fp.one hp) = WittNFp.one (n := 2) hp) ∧
    (∀ a b : Witt2Fp p, witt2ToWittN2 (Witt2Fp.add hp a b) = WittNFp.add hp (witt2ToWittN2 a) (witt2ToWittN2 b)) ∧
    (∀ a b : Witt2Fp p, witt2ToWittN2 (Witt2Fp.mul hp a b) = WittNFp.mul hp (witt2ToWittN2 a) (witt2ToWittN2 b)) := by
  rcases wittN_theta_bijection hp 2 with ⟨_, hL2⟩
  have hinj : ∀ x y : WittNFp p 2, (wittNTheta hp x).val = (wittNTheta hp y).val → x = y := by
    intro x y h; rw [← hL2 x, ← hL2 y, Fin.ext h]
  have hp2_eq : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
  have htheta_eq : ∀ a : Witt2Fp p, (wittNTheta hp (witt2ToWittN2 a)).val = (witt2Theta hp a).val := by
    intro a; unfold wittNTheta witt2Theta wittNGhostNat witt2ToWittN2
    simp [wittNGhostNat, Nat.pow_one, hp2_eq]
  rcases witt2_Fp_iso_ZMod_p_sq hp with ⟨h0w2, h1w2, haddw2, hmulw2, _, _⟩
  rcases wittN_Fp_iso_ZMod_p_pow (n := 2) hp with ⟨h0n2, h1n2, haddn2, hmuln2, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hinj; rw [htheta_eq, h0w2, h0n2]
  · apply hinj; rw [htheta_eq, h1w2, h1n2, hp2_eq]
  · intro a b; apply hinj; rw [htheta_eq, haddw2, haddn2, htheta_eq a, htheta_eq b, hp2_eq]
  · intro a b; apply hinj; rw [htheta_eq, hmulw2, hmuln2, htheta_eq a, htheta_eq b, hp2_eq]

end RuliadShtuka
