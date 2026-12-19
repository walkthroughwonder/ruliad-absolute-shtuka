# From Multiway Arithmetic Histories in the Ruliad to Absolute Shtuka Data over $\overline{\mathrm{Spec}(\mathbb{Z})}$: Uniqueness, Four Sharp Obstructions, and the Exact Diophantine Rigidity Gate

**Date:** December 19, 2026 (Release `v1.1.1` — Scope-Precision & Audited Revision)  
**Repository:** `https://github.com/walkthroughwonder/ruliad-absolute-shtuka`  
**Formal Verification:** Lean 4.37.1 (`lean/`, zero external dependencies, **74 flagship theorems verified uncached** across 14 Lean files against strict allowlist `{propext, Classical.choice, Quot.sound}`, 0 warnings, 0 `sorry`, 0 custom axioms, 0 escape hatches)  
**Computational Audit:** Python 3 ([verify_ruliad_shtuka.py](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/scripts/verify_ruliad_shtuka.py), [audit_results.json](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/audit_results.json) — zero skipped primes, explicit $p = 2$ audit, real $\mathbb{F}_p[t]$ polynomial Mason–Stothers, exhaustive $W_{p,n}(\mathbb{F}_p) \cong \mathbb{Z}/p^n\mathbb{Z}$ & $\mathbb{Z}[[X]]$ checks, Joyal $\delta$-ring/prism checks, Ostrowski checks, signed linear-combo No-Go & Frey–Szpiro checks)  
**Adversarial Audit:** [ADVERSARIAL_AUDIT.md](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/ADVERSARIAL_AUDIT.md)

---

## Abstract

We analyze the exact mathematical map from unconstrained multiway arithmetic histories in the **ruliad** ($\mathcal{R}_{\mathrm{arith}}$) to **shtuka data over $\overline{\mathrm{Spec}(\mathbb{Z})}$** via **observer coarse-graining** ($\mathcal{Q}_{\mathcal{O}}$). Throughout, we maintain a strict, explicit boundary between **(A) theorems proved directly from scratch in Lean 4.37.1**, **(B) established theorems cited from the arithmetic-geometry literature**, and **(C) the open global rigidity frontier over $\overline{\mathrm{Spec}(\mathbb{Z})}$**.

We establish a sharp **three-part structural theorem**:

1. **Unconditional Uniqueness Across Observer Layers (O1)–(O4):**
   - **(O1) Modular Causal Invariance (Lean 4):** In `FrobeniusUniqueness.lean`, universal additive/multiplicative causal invariance modulo $p$ uniquely selects $d = p^k$ (`causalInvariantModP_iff_prime_pow`), minimal generator $\mathrm{Frob}_p(T) = T^p$ (`frobenius_unique_minimal_generator`), and full polynomial uniqueness `∃! k` (`poly_causal_invariant_mod_p_unique`). Directly in characteristic $0$, both monomial and full polynomial causal invariance force uniquely $P(T) = T$ (`char_zero_causal_invariant_unique_id`, `poly_causal_invariant_char_zero_unique`).
   - **(O2) Cross-Prime Confluence + Universal Cofree Coarse-Graining + Infinite-Dimensional $\mathbb{Z}[[X]]$ & Arbitrary-Length Torsion Lift $W_{p,n}(\mathbb{F}_p) \cong \mathbb{Z}/p^n\mathbb{Z}$ (Lean 4; Literature for general torsion right-adjointness):** In `BigWittDwork.lean`, $\mathbb{Z}$ carries a unique $\Lambda$-ring structure $\psi^p = \mathrm{id}_{\mathbb{Z}}$ (`int_ring_end_unique_id`) and exact Joyal–Buium $\delta_p$-operator $\delta_p(x) = (x - x^p)/p$ (`deltaP_mul`, `deltaP_add`, `deltaP_order_drop`). On unconstrained trajectories $\prod_{n \ge 1}\mathbb{Z}$, the **Generalized Dwork Bijection** $\Phi : \mathbb{Z}^{\mathbb{N}_{>0}} \xrightarrow{\sim} \mathrm{Dwork}(\mathbb{Z}) = W(\mathbb{Z})$ (`dworkFilter_unique_witt`), global Frobenius lift $\sigma_p(w) \equiv w^p \pmod{p\,\mathrm{Dwork}(\mathbb{Z})}$ (`dwork_sigma_lift_frobenius`), full unital ring homomorphism right-adjoint universal property over $\mathbb{Z}$ (`universal_witt_existence_and_uniqueness`), and explicit transport of the commutative ring and Frobenius laws back onto Witt coordinates (`witt_coords_comm_ring_and_frob`) are all machine-checked from scratch. In `UniversalWittTorsion.lean` and `PolyAndArbitraryWitt.lean`, we extend the $p$-typical Dwork Lemma to **any** $p$-torsion-free commutative ring $(R, \varphi)$ with Frobenius lift (`FrobLiftRing.general_dwork_lemma`, witnessed concretely by $\mathbb{Z}$, the dual ring $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$, and the **infinite-dimensional power-series ring $\mathbb{Z}[[X]]$** with $\varphi(f)(X) = f(X^p) \neq f(X)$), prove the explicit carry-polynomial isomorphism $W_{p,2}(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}$ (`witt2_Fp_iso_ZMod_p_sq`), and lift it to **arbitrary-length** $W_{p,n}(\mathbb{F}_p) \cong \mathbb{Z}/p^n\mathbb{Z}$ (via the constructive Hensel-peeling bijection $\Theta_n$ and $\Theta_n$-transported ring laws for $n \ge 3$, proved truncation-compatible via iterated LTE in `wittN_trunc_is_surjective_ring_hom`, Verschiebung-compatible $p^k \cdot 1_W = V^k(1) \neq 0_W$ in `wittN_Fp_mixed_char_verschiebung`, and identical to explicit carry-polynomial `Witt2Fp` at $n = 2$). Full categorical right-adjointness of $W : \mathbf{CRing} \to \mathbf{\Lambda\text{-}Ring}$ over arbitrary torsion rings is cited from Wilkerson (1982), Joyal (1985), and Borger (2009, Thm. 1.8).
   - **(O3) Local $p$-Typical Coarse-Graining, Joyal $\delta$-Rings & Derived Distinguished Pre-Prisms (Lean 4 algebraic/$\delta$-ring core + Bhatt–Scholze / Fargues literature):** In `LocalShtukaAndArchimedean.lean` and `DeltaRingPrisms.lean`, Lean machine-checks (i) the $p$-typical Witt/Dwork bijection and single-prime universal lifting $W_p(\mathbb{Z})$, (ii) **genuine Joyal $\delta$-rings (`DeltaRing A p`)** where $\varphi(x) := x^p + p \cdot \delta(x)$ is **derived** to be a unital ring endomorphism (`DeltaRing.phi_is_ring_end`, even with $p$-torsion), (iii) **derived Bhatt–Scholze distinguishedness** (`DeltaRing.distinguished_implies_bhatt_scholze_prism`: `IsUnit (δ(ξ)) ⇒ p·1 ∈ (ξ, φ(ξ))` — proved, not postulated!) yielding non-invariant legs $\varphi(\xi) \notin (\xi)$ whenever $p \cdot 1 \notin (\xi)$ (`DeltaRing.distinguished_leg_non_invariant`, plus the 0-axiom ideal-theoretic core `prism_leg_non_invariant`), and (iv) a concrete non-degenerate algebraic distinguished $\delta$-pair / pre-prism witness $(\mathbb{Z}[\varepsilon]/(\varepsilon^2), \xi = 2 + \varepsilon)$ at $p = 2$ (`dualInt_p2_nondegenerate_distinguished_prism`; its $2$-adic completion $\mathbb{Z}_2[\varepsilon]/(\varepsilon^2)$ is a Bhatt–Scholze prism; derived $(p, I)$-adic completeness is not formalized in Lean). Initiality of $(A_{\mathrm{inf}}(R), \ker\theta)$ in $(R)_\triangle$ and Fargues's bundle classification on $X_{FF}$ remain cited from Bhatt–Scholze (*Annals of Math.* 2022) and Fargues (2018).
   - **(O4) Full Ostrowski Classification on $\mathbb{Z}$ (Extending Uniquely to $\mathbb{Q}$) & Product-Formula Determination of $|\cdot|_\infty$ (Lean 4 Ostrowski + FTA core; Haar normalization cited):** In `Ostrowski.lean` and `LocalShtukaAndArchimedean.lean`, Lean proves **Ostrowski's theorem from scratch** (`AbsValOnInt.ostrowski_dichotomy`) for `AbsValOnInt` on $\mathbb{Z}$ over any Archimedean ordered field $K$: every nontrivial absolute value on $\mathbb{Z}$ (which extends uniquely to $\mathbb{Q}$ by $v(a/b) = v(a)/v(b)$) is either non-Archimedean ($v(n) = v(p)^{v_p(n)}$ for a unique prime $p$) or Archimedean ($1 < v(n) \le n$ with exact Dedekind-cut power comparison $m^b \le n^a \Rightarrow v(m)^b \le v(n)^a$ and strict $<$), and normalizing $v(2) = 2$ uniquely forces $v(x) = |x|_\infty$ (`AbsValOnInt.ostrowski_archimedean_unique_standard`, witnessed on scratch-built $\mathbb{Q}$ via `standardRatAbsVal_unique_witness`). Combined with Product-Formula FTA cancellation and triangle-inequality exclusion of $k \ge 2$, only Haar/Frobenius-degree normalization selecting $\alpha = 1$ among real exponents $\alpha \in (0, 1]$ (equivalently fixing $v(2) = 2$) is cited from standard literature.
2. **Real Unconditional Function-Field Benchmark over $k[t]$ and $\mathbb{F}_p[t]$ (Lean 4):** In [FunctionFieldMason.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/FunctionFieldMason.lean), we formalize **real univariate polynomials $k[t]$** over any field `FieldStruct k` (instantiated concretely for $\mathbb{F}_p$ via Fermat's Little Theorem), real formal derivative $d/dt$, proved Leibniz rule (`pDeriv_pMul`), char-$p$ Frobenius kernel `(f^p)' = 0` (`pDeriv_frob_eq_zero_mod_p`), real polynomial Euclidean division and constructive Bézout GCD, squarefree multiplicity bound (`pow_dvd_deriv_of_pow_succ_dvd`), and **Snyder's proof of the Mason–Stothers Theorem** (`mason_stothers_over_field`, `mason_stothers_over_Fp`): for coprime $a + b = c$ with $W(a, b) = ab' - a'b \neq 0$,
   $$\deg(c) + 1 \;\le\; \deg\bigl(a/\gcd(a, a')\bigr) + \deg\bigl(b/\gcd(b, b')\bigr) + \deg\bigl(c/\gcd(c, c')\bigr) \;\le\; \deg(\mathrm{rad}(abc)).$$
3. **Four Sharp Obstructions over $\mathrm{Spec}(\mathbb{Z})$ (including the Explicit $p = 2$ Discrepancy & $\mathrm{Frob}_2$-Pullback Resolution) and Rational-Divisor Equivalence at Gate (O5) (Lean 4):**
   In [ObstructionsAndGateO5.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/ObstructionsAndGateO5.lean), we prove:
   - **Obstruction I (Riemann–Hurwitz Arithmetic Contradiction):** $2g - 2 \neq p(2g - 2) + R$ for $g \ge 2, p \ge 2$; geometrically, flatness + **characteristic-$0$ generic-fiber separability** (which fails for purely inseparable $\mathrm{Frob}_p$ in char $p$) block literal Frobenius lifts on genus-$g \ge 2$ curves over $\mathbb{Z}_p$.
   - **Obstruction II (Diagonal Collapse vs. Witt Separation):** $\psi^p = \mathrm{id}$ on $\mathbb{Z}$, whereas $\sigma_p \neq \mathrm{id}$ on $W(\mathbb{Z}) = \mathrm{Dwork}(\mathbb{Z})$ for every prime $p$.
   - **Obstruction III (Profinite Blindness):** Any finite congruence modulus $M$ admits coprime $a + b = c$ solutions with arbitrarily large height $c > B$.
   - **Obstruction IV (Buium–Frobenius Arithmetic Wronskian — Odd $p$ Miracle, Explicit $p = 2$ Failure & $\mathrm{Frob}_2$-Pullback Fix, plus Exponential Carry Blowup):**
     - For every **odd prime $p$**, $\eta_p(a, b) = \frac{W_p(a, b)}{ab} = \frac{a^{p-1} - b^{p-1}}{p}$ satisfies the exact Mason–Stothers local valuation bounds `(KS-1)` at $p$ (`arithWronskian_local_miracle`).
     - At **$p = 2$**, naive $\eta_2(a, b) = (a - b)/2$ **FAILS** `(KS-1)` whenever $4 \mid c$ (since $v_2(a - b) = 1 \implies v_2(\eta_2) = 0 < v_2(c) - 1$; proved in `arithWronskian_p2_fails_KS1` and confirmed on 4/9 test triples). Passing to the **$\mathrm{Frob}_2$-pulled-back Wronskian** $\eta_2^{(2)}(a, b) := \frac{W_2(a^2, b^2)}{a^2 b^2} = \frac{a^2 - b^2}{2}$ **restores exact `(KS-1)` at $p = 2$** (`frob2_pullback_wronskian_matches_KS1`, verified on all 9/9 test triples).
     - Across all primes $p$, the additive carry obeys $C_p(a, b) \ge \sum_{j=1}^{p-1} a^j b^{p-j}$ (`carryP_lower_bound`), forcing $\log|\eta_p|_\infty \approx (p - 1)\log c$.
   - **Rational-Divisor Gluing Uniqueness, Gate (O5) $\Longleftrightarrow$ Effective $abc$ $\Longleftrightarrow$ Frey–Hellegouarch Modified Effective Szpiro, & Unconditional Frobenius-Orbit No-Go Theorems (`ObstructionsAndGateO5.lean`, `GateO5NoGo.lean`, `GateO5Deepening.lean`):** Any nonzero rational $\eta = N/D \in \mathbb{Q}^\times$ simultaneously obeying `(KS-1)` at all primes (odd-prime $\eta_p$ + evenized $\eta_2^{(2)}$) factors as $\eta = u \cdot c/\mathrm{rad}(abc)$ ($u \in \mathbb{Z} \setminus \{0\}$), uniquely up to $\pm 1$ at minimal norm, and existence of such an $\eta$ with sub-linear Archimedean height $|\eta|^q \le K^q c^r$ ($K \ge 1, 0 \le r < q$) is **strictly equivalent ($\Longleftrightarrow$)** to both effective $abc$ ($c^{q-r} \le K^q\mathrm{rad}(abc)^q$) and **Frey–Hellegouarch Modified Effective Szpiro** on the normalized invariants $(c_4(a, b) = a^2 + ab + b^2,\; \mathrm{rad}(abc))$ (`gate_O5_universal_iff_modified_effective_szpiro`, implying Frey–Hellegouarch Effective Szpiro on $\Delta_{\mathrm{Frey}} = (abc)^2$ via `gate_O5_implies_effective_szpiro`). Moreover, `GateO5NoGo.lean` and `GateO5Deepening.lean` prove **unconditionally** that $2^{2k-2}|a^{2k} - b^{2k}| \ge c^{2k-1}$, that EVERY single-prime iterated Frobenius log-Wronskian $\eta_{p,m}$, $\mathrm{Frob}_2$-pullback $\eta_2^{(2)}$, finite multi-prime product $\prod_{p \in S}\eta_p$, **and ANY non-empty finite signed $\mathbb{Z}$-linear combination $\sum_p c_p \eta_p$ of $m = 1$ odd-prime $\eta_p$ ($c_p \in \mathbb{Z} \setminus \{0\}$)** (`linear_combo_wronskian_violates_gate_O5`) strictly violate Gate (O5), and that $|\eta_p|$ exceeds any constant multiple $M|\eta|$ of any Gate (O5) rational gluing.

---

## 1. Architecture and Exact Verification Boundary

```
  Unconstrained Arithmetic Ruliad R_arith
  (All multiway histories, wild ghost trajectories ∏_{n ≥ 1} Z, arbitrary update maps T_p)
        │
        │  Q_{O1}: Prime-Modular Causal Invariance
        │          [LEAN 4: FrobeniusUniqueness.lean — Theorems 1A–1D]
        ▼
  Prime Frobenius Monoids ⟨Frob_p : x ↦ x^p⟩  (unique minimal generator at every p ∈ P)
        │
        │  Q_{O2}: Cross-Prime Confluence + Cofree Coarse-Graining + Infinite-Dim Z[[X]] & W_{p,n}(F_p)
        │          [LEAN 4: BigWittDwork.lean + UniversalWittTorsion.lean + PolyAndArbitraryWitt.lean]
        │          [LITERATURE for full torsion functor: Wilkerson 1982, Joyal 1985, Borger 2009]
        ▼
  Big Witt Comonad W(Z) = Dwork(Z) ⊂ ∏_{n ≥ 1} Z  with commuting Frobenii σ_p((w_n)) = (w_{pn})
  (Separates Γ_{σ_p} ≠ Δ; yields unique δ_p, odd-p η_p, Frob_2-pullback η_2^{(2)}, and inverse system W_{p,n}(F_p) ≃ Z/p^nZ)
        │
        │  Q_{O3}: Local p-Typical Coarse-Graining, Joyal δ-Rings & Derived Distinguished Pre-Prisms
        │          [LEAN 4: LocalShtukaAndArchimedean.lean + DeltaRingPrisms.lean]
        │          [LITERATURE: Bhatt-Scholze 2022 (completeness, A_inf); Fargues 2018 (X_{FF}, O(1))]
        ▼
  Local p-adic Shtuka Bases (A_inf(R), ker θ_p, X_{FF,p}) at every p ∈ P
        │
        │  Q_{O4}: Full Ostrowski Classification on Z (→ Q) + Product-Formula Determination of |·|_∞
        │          [LEAN 4: Ostrowski.lean (full Ostrowski + v(2)=2 rigidity) + LocalShtukaAndArchimedean.lean]
        │          [LITERATURE: Haar normalization selecting α = 1 among real α ∈ (0, 1]]
        ▼
  Coupled Local-Arakelov Arithmetic Data  ({X_{FF,p}}_{p ∈ P}, |·|_∞)
        │
        │  Q_{O5}: Global Gluing + Sub-Linear Arithmetic KS Distortion
        │          • Over F_p[t]: REAL SNYDER-MASON-STOTHERS PROVED IN LEAN 4 (FunctionFieldMason.lean)
        │          • Over Spec(Z): OPEN FRONTIER (rational-divisor IFF with effective abc AND Frey-Hellegouarch
        │                          Modified Effective Szpiro; unconditional single/iterated/product/m=1 signed
        │                          linear-combo No-Go proved in Lean 4; geometric gluing remains open)
        ▼
  Absolute Shtuka S_abs(Spec(Z)̄) forcing Effective Diophantine Bounds
```

---

## 2. Core Theorems (Axioms O1–O4)

### 2.1 Theorem 1 — Axiom (O1) Uniquely Forces Prime Frobenius ([FrobeniusUniqueness.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/FrobeniusUniqueness.lean))

1. **Monomial Classification (`causalInvariantModP_iff_prime_pow`):** For prime $p$ and $d \ge 1$, $p \mid \binom{d}{j}$ for all $1 \le j < d$ (i.e., $(x+y)^d = x^d + y^d$ in $\mathbb{F}_p[x, y]$) iff $d = p^k$ for some $k \in \mathbb{N}$.
2. **Minimal Generator (`frobenius_unique_minimal_generator`):** Among all $d > 1$ satisfying (O1), $d = p$ ($\mathrm{Frob}_p$) is the unique minimum.
3. **Full Polynomial Uniqueness with `∃! k` (`poly_causal_invariant_mod_p_unique`):** Every rule $P(T) = \sum c_i T^i$ over $\mathbb{F}_p$ satisfying the universal coefficient-comparison equations of $P(xy)=P(x)P(y)$, $P(x+y)=P(x)+P(y)$, $P(1)=1$ in $\mathbb{F}_p[x, y]$ is uniquely $P(T) = T^{p^k}$ for a **unique** $k \in \mathbb{N}$ (no degree bound assumed).
4. **Full Characteristic-$0$ Polynomial Rigidity (`char_zero_causal_invariant_unique_id`, `poly_causal_invariant_char_zero_unique`):** Over $\mathbb{Z}[x, y]$, both monomial and full polynomial causal invariance force uniquely $P(T) = T$ (`coeff 1 = 1`, `coeff i = 0` for $i \neq 1$).

### 2.2 Theorem 2 — Axiom (O2) Uniquely Forces $W(\mathbb{Z}) = \mathrm{Dwork}(\mathbb{Z})$ ([BigWittDwork.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/BigWittDwork.lean))

1. **Unique $\Lambda$-ring on $\mathbb{Z}$ (`int_ring_end_unique_id`) & Exact $\delta_p$-Calculus (`deltaP_mul`, `deltaP_add`, `deltaP_order_drop`):** $\psi^p = \mathrm{id}_{\mathbb{Z}}$ is unique; $\delta_p(x) = (x - x^p)/p$ obeys $\delta_p(ab) = a^p\delta_p(b) + b^p\delta_p(a) + p\delta_p(a)\delta_p(b)$, $\delta_p(a+b) = \delta_p(a) + \delta_p(b) - C_p(a,b)$, and $v_p(\delta_p(a)) = v_p(a) - 1$ for $v_p(a) \ge 2$.
2. **Generalized Dwork Bijection (`dworkFilter_unique_witt`) & Global Frobenius Lift (`dwork_sigma_lift_frobenius`):** The ghost map $\Phi(a)_n = \sum_{d \mid n} d a_d^{n/d}$ restricts to an exact bijection $\mathbb{Z}^{\mathbb{N}_{>0}} \xrightarrow{\sim} \mathrm{Dwork}(\mathbb{Z}) = \{w : \forall p \text{ prime}, n \ge 1,\; p^{v_p(pn)} \mid (w_{pn} - w_n)\}$, which is a subring closed under commuting prime shifts $\sigma_p(w)_n = w_{pn}$ satisfying $\sigma_p(w) = w^p + p \cdot u$ with $u \in \mathrm{Dwork}(\mathbb{Z})$.
3. **Full Unital Ring Homomorphism Universal Property (`universal_witt_existence_and_uniqueness`):** For *any* commutative unital ring with commuting Frobenius lifts (`CausalFrobHistory B`, carrying full commutative ring axioms) and *any* scale-1 ring homomorphism $f : B \to \mathbb{Z}$, $\tilde{f}(b)_n = f(\psi^n(b))$ lands in $\mathrm{Dwork}(\mathbb{Z})$, preserves `0, 1, neg, add, mul`, intertwines $\psi^p$ with $\sigma_p$, satisfies $\tilde{f}(b)_1 = f(b)$, and is the **unique** Frobenius-equivariant lift of $f$.
4. **Ring & Frobenius Transport onto Witt Coordinates (`witt_coords_comm_ring_and_frob`):** All commutative unital ring laws (`wittZero`, `wittOne`, `wittAdd`, `wittNeg`, `wittMul`) and cross-prime Frobenius commutativity (`wittFrob`) are transported explicitly back to Witt coordinates `a : Nat → Int` via `ghostMap_injective`.

*(Literature scope: For arbitrary commutative rings with $\mathbb{Z}$-torsion, right-adjointness of $W : \mathbf{CRing} \to \mathbf{\Lambda\text{-}Ring}$ is established in Wilkerson 1982, Joyal 1985, and Borger 2009, Thm. 1.8.)*

### 2.3 Theorem 3 — Local $p$-Typical Witt & Prismatic Leg Core ([LocalShtukaAndArchimedean.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/LocalShtukaAndArchimedean.lean) & [DeltaRingPrisms.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/DeltaRingPrisms.lean))

- **Lean-verified:** (i) Local $p$-typical Witt/Dwork bijection and universal ghost lifting `pTypicalDwork_unique_witt`, `pTypical_universal_uniqueness`; (ii) the 0-axiom ideal-theoretic leg non-invariance lemma (`prism_leg_non_invariant`, `prism_phi_xi_ne_xi`); and (iii) in Section 8 (Theorem 8, `DeltaRingPrisms.lean`), genuine Joyal $\delta$-rings (`DeltaRing A p`) **deriving** both $\varphi$-homomorphism (`DeltaRing.phi_is_ring_end`) and Bhatt–Scholze distinguishedness `IsUnit (δ(ξ)) ⇒ p·1 ∈ (ξ, φ(ξ))` (`DeltaRing.distinguished_implies_bhatt_scholze_prism`), witnessed concretely by the algebraic distinguished $\delta$-pair / pre-prism $(\mathbb{Z}[\varepsilon]/(\varepsilon^2), 2 + \varepsilon)$ at $p = 2$ (whose $2$-adic completion is a Bhatt–Scholze prism; derived $(p, I)$-adic completeness is not formalized in Lean).
- **Literature-cited (not formalized in Lean):** Initiality of $(A_{\mathrm{inf}}(R), \ker\theta) = (W_p(R^\flat), (\xi))$ in $(R)_\triangle$ for perfectoid $R$ (**Bhatt–Scholze, *Annals of Math.* 2022, Thm. 3.10 & Lem. 4.8**), and Fargues's classification of vector bundles on the Fargues–Fontaine curve $X_{FF}$ singling out the canonical rank-1 degree-1 shtuka $\mathcal{O}(1)$ (**Fargues 2018; Fargues–Fontaine *Astérisque* 406**). Higher-rank $p$-adic shtukas form a moduli stack $\mathrm{Sht}_{G, b, \mu}$, not a single object.

### 2.4 Theorem 4 — Full Ostrowski Classification & Product-Formula Determination of $|\cdot|_\infty$ ([Ostrowski.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/Ostrowski.lean) & [LocalShtukaAndArchimedean.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/LocalShtukaAndArchimedean.lean))

- **Lean-verified:** Full zero-dependency **Ostrowski classification on $\mathbb{Z}/\mathbb{Q}$** (`AbsValOnInt.ostrowski_dichotomy`, `AbsValOnInt.ostrowski_archimedean_unique_standard`, `standardRatAbsVal_unique_witness` in Section 8, Theorem 9), plus Product-Formula FTA cancellation $N_\infty(a/b) = (a/b)^k$ (`archimedean_norm_parametric_pow`, `archimedean_norm_unique_from_product_formula`), triangle-inequality exclusion of every integer $k \ge 2$ (`triangle_ineq_rules_out_integer_pow_ge_two`), and signed rational triangle inequality at $k = 1$ (`signed_rat_triangle_ineq`).
- **Literature-cited (not formalized in Lean):** Local Haar / Frobenius-degree normalization ($\mu_p(p\mathbb{Z}_p)/\mu_p(\mathbb{Z}_p) = |\mathbb{F}_p|^{-1} = p^{-1}$) selecting real exponent $\alpha = 1$ among $\alpha \in (0, 1]$ (equivalently fixing $v(2) = 2$).

---

## 3. Real Unconditional Function-Field Benchmark ([FunctionFieldMason.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/FunctionFieldMason.lean))

To verify that our pipeline is non-vacuous in equicharacteristic $p$, `FunctionFieldMason.lean` formalizes **from first principles (zero postulates, zero external libraries)**:
- `FieldStruct k` and concrete prime field `fpField p hp` (with multiplicative inverse $a^{p-2} \bmod p$ proved from our `fermat_nat`),
- polynomial ring `k[t]` with Cauchy product, ring laws, and `isDeg_pMul`,
- formal derivative `pDeriv` with linearity, Leibniz rule `pDeriv_pMul`, power rule `pDeriv_pPow`, **Frobenius kernel theorem** `pDeriv_frob_eq_zero_mod_p` (`(f^p)' = 0` in $\mathbb{F}_p[t]$), and squarefree multiplicity lemma `pow_dvd_deriv_of_pow_succ_dvd` ($q^{m+1} \mid f \implies q^m \mid f'$),
- polynomial Euclidean division `poly_div_mod` and constructive Bézout GCD `poly_exists_gcd_bezout`,
- polynomial Wronskian $W(a, b) = ab' - a'b$ with `pWronskian_eq_ac` and `pWronskian_deg_le` ($\deg W + 1 \le \deg a + \deg b$),
- **Snyder–Mason–Stothers over any field `k` and over $\mathbb{F}_p[t]$** (`mason_stothers_over_field`, `mason_stothers_over_Fp` — retaining universal GCD maximality `IsPolyGcd` for `ga, gb, gc`, ruling out trivial unit witnesses):
  $$\deg(c) + 1 \;\le\; \deg\bigl(a/\gcd(a, a')\bigr) + \deg\bigl(b/\gcd(b, b')\bigr) + \deg\bigl(c/\gcd(c, c')\bigr).$$

Independent Python audit (`verify_ruliad_shtuka.py`) verifies both the separable-radical bound $\deg(c) \le \deg(\mathrm{rad}_{\mathrm{sep}}(abc)) - 1$ and the full squarefree radical bound $\deg(c) \le \deg(\mathrm{rad}(abc)) - 1$ across 5 nontrivial coprime triples in $\mathbb{F}_5[t]$ and $\mathbb{F}_7[t]$, plus the Frobenius-kernel counterexample $t^5 + 1 = (t+1)^5$ in $\mathbb{F}_5[t]$ where $W = 0$ and $\deg c = 5 > \deg\mathrm{rad}(abc) - 1 = 1$.

---

## 4. The Four Sharp Obstructions over $\mathrm{Spec}(\mathbb{Z})$ ([ObstructionsAndGateO5.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/ObstructionsAndGateO5.lean))

1. **Obstruction I (`obstruction_I_riemann_hurwitz_curve`):** Lean verifies the final arithmetic impossibility $2g - 2 \neq p(2g - 2) + R$ for $g \ge 2, p \ge 2$. Geometrically, for a smooth projective curve $X/\mathbb{Z}_p$ of genus $g \ge 2$, flatness preserves finite morphism degree from $\mathrm{Frob}_p$ ($\deg = p$) to the generic fiber $\Phi_K$, and **characteristic-$0$ separability** makes Riemann–Hurwitz apply to $\Phi_K$ — which is *precisely why* literal Frobenius lifts fail over $\mathbb{Z}_p$ while purely inseparable $\mathrm{Frob}_p$ succeeds over $\mathbb{F}_p$.
2. **Obstruction II (`obstruction_II_diagonal_collapse_vs_witt_separation`):** On $\mathbb{Z}$, $\psi^p = \mathrm{id}$ collapses $\Gamma_{\psi^p}$ onto $\Delta$; on $W(\mathbb{Z}) = \mathrm{Dwork}(\mathbb{Z})$, the Witt vector $a_p = 1$ ($a_d = 0, d \neq p$) gives $w_1 = 0, \sigma_p(w)_1 = w_p = p \neq 0$, strictly separating $\Gamma_{\sigma_p} \neq \Delta$ for every prime $p$.
3. **Obstruction III (`obstruction_III_profinite_blindness`):** For any coprime $a_0 + b_0 = c_0$, any finite modulus $M \ge 1$, and any $B \in \mathbb{N}$, $(a_0,\; b_0 + (B+1)Ma_0,\; c_0 + (B+1)Ma_0)$ matches $(a_0, b_0, c_0) \pmod M$ with $\gcd = 1$ and $c > B$.
4. **Obstruction IV — Odd-$p$ Local Miracle, Explicit $p = 2$ Failure & $\mathrm{Frob}_2$-Pullback Fix, and Carry Blowup:**
   - **Non-vanishing (`arithWronskian_ne_zero_of_ne`):** For all coprime positive $a + b = c$, $W_p(a, b) \neq 0$, $\eta_p(a, b) \neq 0$, and $\eta_2^{(2)}(a, b) \neq 0$ whenever $a \neq b$; the **sole** coprime positive exception is the degenerate triple $1 + 1 = 2$ (where $a = b = 1$ and $W_p = 0$).
   - **Odd primes $p$ (`arithWronskian_local_miracle`):** For $a \neq b$, $\eta_p(a, b) = \frac{W_p(a, b)}{ab} = \frac{a^{p-1} - b^{p-1}}{p} \neq 0$ matches `(KS-1)` at $p$ ($v_p = -1$ for $p \mid ab$, $v_p \ge v_p(c) - 1$ for $p \mid c$, $v_p \ge 0$ for $p \nmid abc$).
   - **Explicit $p = 2$ discrepancy (`arithWronskian_p2_fails_KS1`):** Because $p - 1 = 1$ is odd at $p = 2$, naive $\eta_2(a, b) = (a - b)/2$ **FAILS** `(KS-1)` whenever $4 \mid c$: $2 \mid (a - b)$ and $4 \nmid (a - b)$, so $v_2(\eta_2) = 0 < v_2(c) - 1$.
   - **$\mathrm{Frob}_2$-pullback resolution at $p = 2$ (`frob2_pullback_wronskian_matches_KS1`):** Pulling back along $\mathrm{Frob}_2(x) = x^2$ gives
     $$W_2^{(2)}(a, b) := W_2(a^2, b^2) = a^2 b^2 \cdot \frac{a^2 - b^2}{2}, \qquad \eta_2^{(2)}(a, b) := \frac{W_2(a^2, b^2)}{a^2 b^2} = \frac{a^2 - b^2}{2},$$
     which is nonzero for $a \neq b$ and satisfies `(KS-1)` at $p = 2$ for **every** coprime triple $a + b = c$ ($v_2 = -1$ if $2 \mid ab$, and $v_2 \ge v_2(c) > v_2(c) - 1$ if $2 \mid c$).
   - **Exponential Carry Blowup (`carryP_lower_bound`):** $C_p(a, b) \ge \sum_{j=1}^{p-1} a^j b^{p-j}$ for all $a, b \ge 1$ and primes $p$, causing $\log|\eta_p|_\infty \approx (p - 1)\log c$.

#### Computational Audit Across All 9 $abc$ Triples (Zero Skipped Primes, Explicit $p = 2$)

| Triple ($a + b = c$) | $q$ | $\log|\eta_{\min}|$ | $\log|\eta_3|$ ($\div \log c$) | $\log|\eta_5|$ ($\div \log c$) | Odd $p \mid abc$ Verified (Skipped) | Naive $\eta_2$ at $p=2$ | $\mathrm{Frob}_2$-Pullback $\eta_2^{(2)}$ |
|---|---:|---:|---:|---:|---|---|---|
| $1 + 8 = 9$ | 1.2263 | 0.4055 | 3.0445 (1.3856) | 6.7081 (3.0530) | `{3}` (0 skipped) | PASS ($v_2 = -1$) | PASS ($v_2 = -1$) |
| $1 + 48 = 49$ | 1.0412 | 0.1542 | 6.6434 (1.7070) | 13.8754 (3.5653) | `{3, 7}` (0 skipped) | PASS ($v_2 = -1$) | PASS ($v_2 = -1$) |
| $1 + 63 = 64$ | 1.1127 | 0.4212 | 7.1874 (1.7282) | 14.9631 (3.5979) | `{3, 7}` (0 skipped) | **FAIL** ($v_2=0 < 5$) | **PASS** ($v_2 = 6 \ge 5$) |
| $5 + 27 = 32$ | 1.0190 | 0.0645 | 5.4582 (1.5749) | 11.5727 (3.3392) | `{3, 5}` (0 skipped) | **FAIL** ($v_2=0 < 4$) | **PASS** ($v_2 = 5 \ge 4$) |
| $3 + 125 = 128$ | 1.4266 | 1.4508 | 8.5574 (1.7637) | 17.7038 (3.6487) | `{3, 5}` (0 skipped) | **FAIL** ($v_2=0 < 6$) | **PASS** ($v_2 = 7 \ge 6$) |
| de Weger: $1 + 2\cdot 3^7 = 5^4\cdot 7$ | 1.5679 | 3.0366 | 15.6683 (1.8689) | 31.9243 (3.8079) | `{3, 5, 7}` (0 skipped) | PASS ($v_2 = -1$) | PASS ($v_2 = -1$) |
| Reyssat: $2 + 3^{10}\cdot 109 = 23^5$ | 1.6299 | 6.0589 | 30.2563 (1.9299) | 61.1004 (3.8973) | `{3, 23, 109}` (0 skipped) | PASS ($v_2 = -1$) | PASS ($v_2 = -1$) |
| Nitaj-1: $13\cdot 19^6 + 2^{30}\cdot 5 = 3^{13}\cdot 11^2\cdot 31$ | 1.5270 | 7.7693 | 43.6960 (1.9410) | 88.0058 (3.9093) | `{3, 5, 11, 13, 19, 31}` (0 skipped) | PASS ($v_2 = -1$) | PASS ($v_2 = -1$) |
| Browkin–Brzeziński: $283 + 5^{11}\cdot 13^2 = 2^8\cdot 3^8\cdot 17^3$ | 1.5808 | 8.3889 | 44.5688 (1.9519) | 89.7254 (3.9295) | `{3, 5, 13, 17, 283}` (0 skipped) | **FAIL** ($v_2=0 < 7$) | **PASS** ($v_2 = 8 \ge 7$) |

---

## 5. Rational-Divisor Gluing Uniqueness & Gate (O5) Equivalence

Define `GluedKS1 a b c N D` for a nonzero rational $\eta = N/D \in \mathbb{Q}^\times$ as satisfying the local divisor inequalities of odd-prime $\eta_p$ and $\mathrm{Frob}_2$-pulled-back $\eta_2^{(2)}$ simultaneously at **every** prime $p \in \mathcal{P}$:
$$v_p(\eta) \ge \begin{cases} -1 & p \mid ab, \\ v_p(c) - 1 & p \mid c, \\ 0 & p \nmid abc. \end{cases}$$

- **Theorem 5A (`shtuka_minimal_gluing_unique_up_to_units`):** Every $\eta = N/D \in \mathbb{Q}^\times$ satisfying `GluedKS1` factors as $\eta = u \cdot c/\mathrm{rad}(abc)$ ($u \in \mathbb{Z} \setminus \{0\}$); minimal norm $|\eta| = c/\mathrm{rad}(abc)$ holds iff $u = \pm 1$.
- **Theorem 5B (`gate_O5_iff_effective_abc`, `gate_O5_universal_iff_effective_abc`):** For fixed $K \ge 1$ and rational distortion $\varepsilon = r/q \in [0, 1)$, uniform existence of a rational section $\eta(a,b,c) \in \mathbb{Q}^\times$ obeying `GluedKS1` and $|\eta|^q \le K^q c^r$ for all coprime positive triples $a + b = c$ is **logically equivalent ($\Longleftrightarrow$)** to the uniform effective $abc$ inequality $c^{q - r} \le K^q\,\mathrm{rad}(abc)^q$.

**Exact Scope Note:** Theorems 5A–5B are clean rational-number divisor/divisibility equivalences (not a Lean formalization of Fargues–Fontaine curves $\{X_{FF, p}\}$). Geometrically, realizing Gate (O5) over $\overline{\mathrm{Spec}(\mathbb{Z})}$ — gluing the infinitely many local fibers $\{X_{FF, p}\}_{p \in \mathcal{P}}$ with $\infty$ via an arithmetic Kodaira–Spencer class that collapses the prime-by-prime carry exponent $p - 1 \to \varepsilon$ — remains an open frontier in arithmetic geometry.

---

## 6. General $p$-Torsion-Free Dwork Lemma and Explicit Length-2 Torsion Lift $W_{p,2}(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}$ ([UniversalWittTorsion.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/UniversalWittTorsion.lean))

1. **Theorem 6A — General $p$-Typical Dwork Lemma over ANY $p$-Torsion-Free Ring $(R, \varphi)$ (`FrobLiftRing.ring_lte`, `FrobLiftRing.phi_rpow_prime_pow_congr`, `FrobLiftRing.general_dwork_lemma`):**
   For any commutative unital ring $R$ that is $p$-torsion-free and equipped with a Frobenius lift $\varphi : R \to R$ ($\varphi(x) \equiv x^p \pmod{pR}$), Lean proves:
   - general ring LTE: $p^r \mid (x - y) \implies p^{r+1} \mid (x^p - y^p)$ ($r \ge 1$),
   - general Frobenius-power congruence: $p^{k+1} \mid (\varphi(x^{p^k}) - x^{p^{k+1}})$,
   - full $p$-typical Dwork bijection: a ghost sequence $w : \mathbb{N} \to R$ arises from a unique Witt sequence $a : \mathbb{N} \to R$ iff $p^{k+1} \mid (w_{k+1} - \varphi(w_k))$ for all $k$, and this filter is closed under $+$, $-$, and $\cdot$.
   - Two concrete non-vacuous witnesses are constructed and verified in `VerifyAxioms.lean`: `intFrobLiftRing` ($\mathbb{Z}$, $\varphi = \mathrm{id}$, via `intFrobLiftRing_dwork_witness`) and `dualIntFrobLiftRing` ($\mathbb{Z}[\varepsilon]/(\varepsilon^2)$, $\varphi(a + b\varepsilon) = a$, proving `dualIntFrobLiftRing_phi_nontrivial` with $\varphi \neq \mathrm{id}$). *(Scope note: applying Theorem 6A to multivariable integer polynomial rings $\mathbb{Z}[X_0, \dots, Y_0, \dots]$ with $\varphi(X_i) = X_i^p$ gives Witt's integrality of universal Witt laws $S_k, P_k$ for all $k$; constructing the multivariable polynomial ring instance itself is standard algebra, not separately formalized in Lean.)*
2. **Theorem 6B & Corollary 6C — Explicit Torsion-Ring Witt Lift $W_{p,2}(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}$ (`witt2_Fp_iso_ZMod_p_sq`, `witt2_Fp_comm_ring`, `witt2_Fp_mixed_characteristic_lift`):**
   Over the characteristic-$p$ torsion field $\mathbb{F}_p$ (where $p = 0$ and the ghost map is non-injective), for **every prime $p$ (including $p = 2$)**:
   - Length-2 Witt addition $(a_0, a_1) +_W (b_0, b_1) = (a_0 + b_0,\; a_1 + b_1 - C_p(a_0, b_0)) \pmod p$ is governed by the exact observer carry polynomial $C_p$ from Theorem 2B, and multiplication $(a_0, a_1) \cdot_W (b_0, b_1) = (a_0 b_0,\; a_0 b_1 + b_0 a_1) \pmod p$ matches the general char-$p$ Witt product $(a_0 b_0,\; a_0^p b_1 + b_0^p a_1)$ on $\mathbb{F}_p$ because $x^p = x$ in $\mathbb{F}_p$.
   - The Teichmüller map $\Theta(x_0, x_1) = (x_0^p + p x_1) \bmod p^2$ is proved to be a **bijective unital ring isomorphism** $W_{p,2}(\mathbb{F}_p) \xrightarrow{\sim} \mathbb{Z}/p^2\mathbb{Z}$, transporting all 8 commutative unital ring laws directly onto $W_{p,2}(\mathbb{F}_p)$.
   - Repeated Witt addition of $1_W = (1, 0)$ obeys $p \cdot 1_W = (0, 1) \neq 0_W$ and $p^2 \cdot 1_W = 0_W$, demonstrating directly in Lean how the observer carry $C_p$ generates mixed-characteristic ramification out of characteristic $p$.
   - Exhaustively checked in Python across all $3{,}123$ ring pairs for $p \in \{2, 3, 5, 7\}$, all bijections/lifts for $p \in \{2, 3, 5, 7, 11\}$, and 9 $\varphi$-Dwork checks on $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$.

---

## 7. Unconditional Gate (O5) Blowup & Frobenius-Orbit No-Go Theorems ([GateO5NoGo.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/GateO5NoGo.lean))

Theorem 5B showed that Gate (O5) is equivalent to effective $abc$. `GateO5NoGo.lean` rules out **unconditionally** every local, iterated-Frobenius, and finite multi-prime multiplicative construction built from the observer arithmetic Wronskians:

1. **Theorem 7A — Universal Even-Power & Iterated-Frobenius Exponential Lower Bound (`even_pow_diff_exp_lower_bound`, `iterated_frob_wronskian_local_KS1`, `iterated_frob_wronskian_exp_lower_bound`):**
   For every positive $a \neq b$ with $a + b = c$ and every integer $k \ge 1$:
   $$2^{2k - 2}\,|a^{2k} - b^{2k}| \;\ge\; c^{2k - 1}.$$
   For every odd prime $p$ and Frobenius iterate $m \ge 1$, the iterated log-Wronskian $\eta_{p,m}(a, b) = (a^{p^m - 1} - b^{p^m - 1})/p$ satisfies **full 3-case local `(KS-1)` parity** with `arithWronskian_local_miracle` (simple pole $v_p = -1$ when $p \mid ab$, integrality $v_p \ge 0$ off $p \mid ab$, and zero of order $\ge v_p(c) - 1$ when $p \mid c$), yet its Archimedean magnitude blows up with exponent $p^m - 2$ growing exponentially in $m$:
   $$2^{p^m - 3}\,p\,|\eta_{p,m}(a, b)| \;\ge\; c^{p^m - 2}.$$
2. **Theorem 7B — Unconditional Single-Prime & $\mathrm{Frob}_2$-Pullback Gate (O5) No-Go (`iterated_frob_wronskian_violates_gate_O5`, `frob2_pullback_violates_gate_O5`):**
   For every odd prime $p$, every iterate $m \ge 1$, every $K \in \mathbb{N}$, and every sub-linear exponent $r/q < 1$ ($1 \le q, r < q$), there exists a coprime positive triple $a + b = c$ ($a \neq b, p \nmid ab$, so $\eta_{p,m} \in \mathbb{Z}$) strictly violating $|\eta_{p,m}|^q \le K^q c^r$. The identical unconditional failure holds for the $\mathrm{Frob}_2$-pullback $\eta_2^{(2)} = (a^2 - b^2)/2$.
3. **Theorem 7C — Multi-Prime Multiplicative Product No-Go (`multi_prime_product_exp_lower_bound`, `multi_prime_product_violates_gate_O5`):**
   Multiplying local Wronskians across any non-empty finite list $\mathrm{ps}$ of odd primes compounds the blowup exponent to $\sum_{p \in \mathrm{ps}}(p - 2)$ and unconditionally violates Gate (O5) for all $K \in \mathbb{N}, 1 \le q, r < q$.
4. **Theorem 7D — Unbounded Local-vs-Global Cancellation Gap (`local_wronskian_exceeds_any_gate_O5_gluing`):**
   For every odd prime $p$, every Gate (O5) triple $(K, q, r)$ with $r < q$, and every factor $M \in \mathbb{N}$, there exists a coprime triple $a + b = c$ ($p \nmid ab$) on which $M|N| < D|\eta_p(a, b)|$ for **every** rational $N/D$ satisfying Gate (O5). No constant-multiple rescaling of any local Frobenius-orbit Wronskian can ever realize Gate (O5): the sub-linear Archimedean cancellation required for effective Diophantine bounds over $\overline{\mathrm{Spec}(\mathbb{Z})}$ is genuinely non-local.

---

## 8. `v1.1.0`/`v1.1.1` Formalization Upgrades — Joyal $\delta$-Rings, Full Ostrowski, Linear-Combo No-Go & Frey–Szpiro, Infinite-Dimensional $\mathbb{Z}[[X]]$ & Arbitrary-Length $W_{p,n}(\mathbb{F}_p)$

Four zero-dependency Lean 4.37.1 modules add **19 new flagship theorems** (`74/74` total), closing the remaining algebraic/analytic gaps in Layers (O2)–(O4) and deepening Gate (O5):

1. **Theorem 8 — Layer (O3) Joyal $\delta$-Rings & Derived Distinguished Pre-Prisms ([DeltaRingPrisms.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/DeltaRingPrisms.lean)):**
   - Formalizes genuine Joyal $\delta$-rings (`DeltaRing A p`) using the universal integral carry `ringCarryP` ($\binom{p}{j+1}/p$).
   - **Derives** (`DeltaRing.phi_is_ring_end`) that $\varphi(x) := x^p + p \cdot \delta(x)$ is a unital ring endomorphism directly from the 4 Joyal $\delta$-axioms (even in the presence of $p$-torsion).
   - **Derives** (`DeltaRing.distinguished_implies_bhatt_scholze_prism`) Bhatt–Scholze's prism condition $p \cdot 1 \in (\xi, \varphi(\xi))$ from the $\delta$-unit condition $\mathrm{IsUnit}(\delta(\xi))$ (no longer postulated!), yielding `DeltaRing.distinguished_leg_non_invariant` ($\varphi(\xi) \notin (\xi) \land \varphi(\xi) \neq \xi$ whenever $p \cdot 1 \notin (\xi)$).
   - Constructs `FrobLiftRing.toDeltaRing` and verifies a concrete non-degenerate algebraic distinguished $\delta$-pair / pre-prism witness $(\mathbb{Z}[\varepsilon]/(\varepsilon^2), \xi = 2 + \varepsilon)$ at $p = 2$ (`dualInt_p2_nondegenerate_distinguished_prism`, with $\delta(\xi) = (-1, -2)$, inverse $(-1, 2)$, and $2 \notin (\xi)$). *(Scope note: derived $(p, I)$-adic completeness is not formalized in Lean; the $2$-adic completion $(\mathbb{Z}_2[\varepsilon]/(\varepsilon^2), (2+\varepsilon))$ is the corresponding Bhatt–Scholze prism.)*
2. **Theorem 9 — Layer (O4) Full Ostrowski Classification on $\mathbb{Z}$ (Extending Uniquely to $\mathbb{Q}$) & Archimedean Rigidity ([Ostrowski.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/Ostrowski.lean)):**
   - Zero-dependency `ArchOrderedField K`, quadratic Bernoulli engine (`bernoulli_quad`, `arch_pow_beats_linear`), and `AbsValOnInt F` (typed on $\mathbb{Z}$, extending uniquely to $\mathbb{Q}$ via $v(a/b) = v(a)/v(b)$).
   - Proves **Ostrowski's Theorem (`AbsValOnInt.ostrowski_dichotomy`)**: every nontrivial absolute value on $\mathbb{Z}$ is EITHER non-Archimedean (strong ultrametric inequality + unique prime $p$ with $0 < v(p) < 1$ and $v(n) = v(p)^{v_p(n)}$ for all $n > 0$) OR Archimedean ($1 < v(n) \le n$ for all $n \ge 2$ and exact Dedekind-cut power comparison $m^b \le n^a \Rightarrow v(m)^b \le v(n)^a$ and strict $<$ over any `ArchOrderedField K`).
   - Proves `AbsValOnInt.ostrowski_archimedean_unique_standard`: normalizing $v(2) = 2$ uniquely forces $v(x) = |x|_\infty$ for all $x \in \mathbb{Z}$, witnessed non-vacuously on scratch-built $\mathbb{Q}$ (`standardRatAbsVal_unique_witness`). *(Only Haar normalization fixing $\alpha = 1 \in (0, 1]$, i.e. $v(2) = 2$, remains cited.)*
3. **Theorem 10 — Gate (O5) Arbitrary Signed Linear-Combo No-Go & Frey–Hellegouarch Szpiro Equivalence ([GateO5Deepening.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/GateO5Deepening.lean)):**
   - **Signed Linear-Combo No-Go (`linear_combo_wronskian_violates_gate_O5`):** For ANY non-empty finite signed $\mathbb{Z}$-linear combination $L(a, b) = \sum_p c_p \eta_p(a, b)$ of $m = 1$ odd-prime log-Wronskians $\eta_p$ over pairwise-distinct odd primes with nonzero integer coefficients $c_p \in \mathbb{Z} \setminus \{0\}$, the largest prime $p_{\max}$ dominates asymptotically ($c \le p_{\max}|L(1, b)|$), ruling out additive cross-prime cancellation unconditionally for every $K \in \mathbb{N}$ and $r < q$.
   - **Frey–Hellegouarch $c_4$-Sandwich & Szpiro Equivalence (`frey_c4_sandwich`, `gate_O5_implies_effective_szpiro`, `gate_O5_universal_iff_modified_effective_szpiro`):** With normalized Frey–Hellegouarch invariants $c_4(a, b) = a^2 + ab + b^2$ and $\Delta_{\mathrm{Frey}} = (abc)^2$, proves exact $3c^2 \le 4c_4 \le 4c^2$, $c^6 \le 2^6 c_4^3$, and $\Delta_{\mathrm{Frey}} \le c^6$; deduces that Gate (O5) implies both Frey–Hellegouarch Effective Szpiro and Frey–Hellegouarch Modified Effective Szpiro (for $(c_4(a, b), \Delta_{\mathrm{Frey}}, \mathrm{rad}(abc))$), and is **strictly logically equivalent ($\Longleftrightarrow$)** to uniform **Frey–Hellegouarch Modified Effective Szpiro** ($K_S = K$ forward, $K = 2K_S$ backward; distinct from general minimal-discriminant/conductor Szpiro over all elliptic curves $E/\mathbb{Q}$).
4. **Theorem 11 — Layer (O2) Infinite-Dimensional $\mathbb{Z}[[X]]$ `FrobLiftRing` & Arbitrary-Length $W_{p,n}(\mathbb{F}_p) \cong \mathbb{Z}/p^n\mathbb{Z}$ ([PolyAndArbitraryWitt.lean](file:///Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/lean/RuliadShtuka/PolyAndArbitraryWitt.lean)):**
   - Constructs the infinite-dimensional formal power-series ring $\mathbb{Z}[[X]]$ (containing $\mathbb{Z}[X]$) with Cauchy product and non-trivial $\varphi(f)(X) = f(X^p) \neq f(X)$ as a full `FrobLiftRing` satisfying Theorem 6A's General $\varphi$-Dwork Lemma (`seriesZFrobLiftRing_phi_nontrivial`, `seriesZ_general_dwork_witness`).
   - Proves for **every prime $p$ (incl. $p = 2$)** and **every length $n \ge 1$**: constructive Hensel-peeling bijection `wittN_theta_bijection` ($\Theta_n : W_{p,n}(\mathbb{F}_p) \xrightarrow{\sim} \mathbb{Z}/p^n\mathbb{Z}$), commutative unital ring isomorphism `wittN_Fp_iso_ZMod_p_pow` (with ring laws for $n \ge 3$ defined via $\Theta_n$-transport rather than separately defined universal polynomials $S_k, P_k$), direct coordinate truncation as a surjective inverse-system ring homomorphism $\pi_n : W_{p,n+1}(\mathbb{F}_p) \twoheadrightarrow W_{p,n}(\mathbb{F}_p)$ proved via iterated LTE (`wittN_trunc_is_surjective_ring_hom`), exact Verschiebung mixed-characteristic lift $p^k \cdot 1_W = V^k(1) \neq 0_W$ and $p^n \cdot 1_W = 0_W$ (`wittN_Fp_mixed_char_verschiebung`), and exact $n = 2$ ring agreement with the explicit carry-polynomial ring `Witt2Fp` (`wittN_at_2_agrees_with_witt2`).
