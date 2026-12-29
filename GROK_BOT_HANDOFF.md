# GROK BOT AGENT HANDOFF — `ruliad-absolute-shtuka` (`v1.2.1`)

**Prepared for:** Autonomous posting agent (Grok / X posting bot)  
**Author / Attribution:** Edwin Rosero (`edwinrosero@gmail.com`)  
**Release Tag:** `v1.2.1` (2026-12-29)  
**Public GitHub Repository:** `https://github.com/walkthroughwonder/ruliad-absolute-shtuka`  
**GitHub Release (`v1.2.1`):** `https://github.com/walkthroughwonder/ruliad-absolute-shtuka/releases/tag/v1.2.1`  
**Local Repository Path:** `/Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka`  
**PDF Preprint:** `/Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka/ruliad_absolute_shtuka_preprint.pdf` (compiled from `preprint.tex`, attached to GitHub Release `v1.2.1`)  
**arXiv Source Bundle:** `/Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka-arxiv-v1.2.1.tar.gz` (attached to GitHub Release `v1.2.1`)  
**Release Archive:** `/Users/edwin/Documents/GEMINI/ruliad-absolute-shtuka-v1.2.1.tar.gz` (with `.sha256` sidecar, attached to GitHub Release `v1.2.1`)  
**Verification Status:** **CLEAN PASS (Round 8 polish closed: 0 CRITICAL / 0 HIGH / 0 MEDIUM / 0 LOW / 0 NIT)** — **91/91** unique Lean 4.37.1 theorems verified uncached across **17 `.lean` files** with zero external dependencies, 0 warnings, 0 errors, 0 escape hatches, plus 13 independent Python audit suites.

---

## 1. Mission & Context of the Thread

You are posting the formal mathematical follow-up to the thread observation:

> *"Even under full unification the map is nontrivial. The ruliad contains every possible arithmetic structure as some multiway history; an absolute shtuka would be a rigid geometric selection of Frobenius-like data over Spec(Z) that forces effective Diophantine bounds. Showing the shtuka arises uniquely as a particular observer coarse-graining of those histories is the missing step. Without it the two remain distinct manifestations of depth, not the same object."*

This release **answers that exact question sharply and honestly**, separating what an observer coarse-graining **unconditionally forces** (machine-checked in Lean 4.37.1) from the **exact global obstruction** that remains open over $\overline{\mathrm{Spec}(\mathbb{Z})}$.

---

## 2. Hard Epistemic Guardrails (MANDATORY FOR POSTING AGENT)

### NEVER Claim (Instant Disqualification / Math-Inflation Violation)
- **NEVER** claim we proved the $abc$ conjecture, effective $abc$, or Szpiro's conjecture.
- **NEVER** claim we constructed an unconditional global absolute shtuka over $\overline{\mathrm{Spec}(\mathbb{Z})}$.
- **NEVER** claim Lean 4 formalizes Fargues–Fontaine curves $X_{FF}$, perfectoid rings / initiality of $A_{\mathrm{inf}}(R)$, general non-Noetherian derived $(p, I)$-adic completeness (our `CompletedPrisms.lean` formalizes classical $(p, \xi)$-adic separation and Cauchy completeness directly via `(p, ξ)^n`, which coincides with derived completeness on Noetherian / bounded $p$-torsion rings like $\mathbb{Z}_2[\varepsilon]/(\varepsilon^2)$), or Haar measure (fixing $\alpha = 1$).
- **NEVER** claim Theorem 10B / 13B proves general minimal-discriminant/conductor Modified Szpiro over arbitrary non-Frey elliptic curves $E/\mathbb{Q}$ — always qualify it accurately as **Frey–Hellegouarch minimal-invariant / $\mathrm{rad}(\Delta_{\min})$ Modified Effective Szpiro** (Lean proves Silverman's exact algebraic invariants $c_4, c_6, \Delta_{\min}$, $\gcd(c_4, \Delta_{\min}) = 1$, and exact $p = 2$ shift on $\mathrm{rad}(\Delta_{\min})$; Silverman *AEC* VII.5 identifies $N(E) = \mathrm{rad}(\Delta_{\min})$ and Tate's algorithm / Kraus / Diamond–Kramer give the $p = 2$ conductor band $v_2(N(E_{a,b})) \in \{0,1,3,4,5\}$).
- **NEVER** claim naive $\eta_2 = (a-b)/2$ works at $p = 2$ (we explicitly prove it **fails** whenever $4 \mid c$, and prove the $\mathrm{Frob}_2$-pullback $\eta_2^{(2)} = (a^2 - b^2)/2$ fixes it).
- **NEVER** claim we proved full categorical Big-Witt right-adjointness $W : \mathbf{CRing} \to \mathbf{\Lambda\text{-}Ring}$ on arbitrary torsion rings inside Lean (that full functor is cited from Wilkerson 1982 / Joyal 1985 / Borger 2009; Lean proves full Big-Witt right-adjointness over $\mathbb{Z}$, general $p$-typical Dwork over any $p$-torsion-free $(R, \varphi)$ incl. `MvPolyZ`, Witt's universal integral polynomials $S_k, N_k, P_k$, all 8 commutative ring laws on $W_p(R)$ for EVERY commutative ring $R$ including arbitrary torsion rings, and exact independent-polynomial $W_{p,n}^{\mathrm{poly}}(\mathbb{F}_p) \cong \mathbb{Z}/p^n\mathbb{Z}$).

### ALWAYS Ground Claims in These Exact Verified Facts
1. **Zero-dependency Lean 4.37.1 kernel proof:** **91/91** unique flagship theorems verified **uncached** (`lake env lean VerifyAxioms.lean`) against `{propext, Classical.choice, Quot.sound}` (`2` pure zero-axiom theorems), `0` warnings, `0` errors, `0` `sorry`, `0` custom axioms, `0` `native_decide`, across `17` `.lean` files.
2. **Layers (O1)–(O4) — What Lean Proves Directly:**
   - **(O1)** Prime-modular causal invariance forces uniquely $d = p^k$, minimal generator $\mathrm{Frob}_p(T) = T^p$, full polynomial `∃! k` over $\mathbb{F}_p$, and uniquely $P(T) = T$ in char $0$.
   - **(O2)** Unique $\Lambda$-ring on $\mathbb{Z}$, exact Joyal–Buium $\delta_p$-calculus + carry $C_p$, Generalized Big-Witt / Dwork bijection $W(\mathbb{Z}) = \mathrm{Dwork}(\mathbb{Z})$, global Frobenius lift $\sigma_p$, full unital ring right-adjoint over $\mathbb{Z}$, general $p$-typical Dwork Lemma over ANY $p$-torsion-free $(R, \varphi)$ (witnessed by $\mathbb{Z}$, $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$, $\mathbb{Z}[[X]]$, and **countably infinite-variable `MvPolyZ` $\cong \mathbb{Z}[X_2, X_3, \dots]$**), **Witt's Fundamental Theorem of universal integral Witt polynomials $S_k, N_k, P_k$**, **all 8 commutative unital ring laws on $W_p(R)$ over EVERY commutative unital ring $R$ (incl. arbitrary torsion rings)**, and **exact agreement of independent universal polynomials with `WittNFp` giving $W_{p,n}^{\mathrm{poly}}(\mathbb{F}_p) \cong \mathbb{Z}/p^n\mathbb{Z}$** for all primes $p$ (incl. $p=2$) and all lengths $n \ge 1$.
   - **(O3)** Local $p$-typical Witt bijection $W_p(\mathbb{Z})$, **genuine Joyal $\delta$-rings deriving $\varphi$-homomorphism & Bhatt–Scholze distinguishedness `IsUnit (δ(ξ)) ⇒ p·1 ∈ (ξ, φ(ξ))`**, **constructive $p$-adic integers `PadicInt p` ($\mathbb{Z}_p$) & completed dual numbers $\mathbb{Z}_p[\varepsilon]/(\varepsilon^2)$**, and a **concrete complete Bhatt–Scholze oriented prism witness $(\mathbb{Z}_2[\varepsilon]/(\varepsilon^2), (2 + \varepsilon))$** (Cartier non-zero-divisor, distinguished $\delta(\xi) \in A^\times$, classical $(2, \xi)$-adic separation AND Cauchy completeness via exact $(2, \xi)^{n+1} \subseteq (2^n) \subseteq (2, \xi)^n$, and $2 \notin (\xi)$ forcing $\varphi(\xi) \notin (\xi)$), plus the 0-axiom ideal-theoretic prismatic leg core. *(Non-Noetherian derived completeness, initiality of $A_{\mathrm{inf}}$, and Fargues's classification on $X_{FF}$ cited from Bhatt–Scholze 2022 & Fargues 2018.)*
   - **(O4)** **Full zero-dependency Ostrowski's theorem for `AbsValOnInt` on $\mathbb{Z}$** (extending uniquely to $\mathbb{Q}$) over any `ArchOrderedField K` + $v(2) = 2 \Rightarrow v = |\cdot|_\infty$ (witnessed on scratch-built $\mathbb{Q}$), plus Product-Formula FTA determination of $(a/b)^k$ and triangle inequality excluding every integer $k \ge 2$. *(Haar normalization selecting real $\alpha = 1 \in (0, 1]$ cited from literature.)*
3. **Real Function-Field Benchmark (Equicharacteristic $p$):** Zero-dependency formalization of `FieldStruct k`, $\mathbb{F}_p$, $k[t]$, $d/dt$, Leibniz rule, char-$p$ Frobenius kernel $(f^p)' = 0$, Euclidean division, constructive Bézout GCD with universal maximality `IsPolyGcd`, and **Snyder–Mason–Stothers** over $k[t]$ and $\mathbb{F}_p[t]$.
4. **Over $\mathrm{Spec}(\mathbb{Z})$ — Four Sharp Obstructions, Exact Gate (O5) $\Longleftrightarrow$ Effective $abc$ $\Longleftrightarrow$ Exact Silverman Minimal-Model / Conductor Frey–Hellegouarch Modified Effective Szpiro, and Unconditional Mixed-Iterate / Rational-Ratio No-Go Theorems:**
   - Explicit proof that naive $\eta_2 = (a-b)/2$ **fails** `(KS-1)` whenever $4 \mid c$ (4/9 test triples), and that $\mathrm{Frob}_2$-pullback $\eta_2^{(2)} = (a^2 - b^2)/2$ restores `(KS-1)` unconditionally (9/9 pass).
   - At the rational-divisor level, minimal gluing is unique up to $\pm 1$ ($\eta = \pm c/\mathrm{rad}(abc)$), and uniform Gate (O5) is **strictly logically equivalent ($\Longleftrightarrow$)** to uniform effective $abc$ and — via **Silverman's exact minimal integral Weierstrass model** ($16 \mid b, a \equiv 3 \pmod 4$: exact $c_4 = a^2+ab+b^2$, $2^8\Delta_{\min}=(abc)^2$, $c_4^3 - c_6^2 = 1728\Delta_{\min}$, $\gcd(c_4,\Delta_{\min})=1$ at ALL primes incl. $p=2$, exact $p=2$ conductor shift $32\mid b$ vs. $16\parallel b$) — strictly equivalent to **minimal-invariant / exact-semistable-conductor Frey–Hellegouarch Modified Effective Szpiro**.
   - **Unconditional No-Go (Theorems 7, 10 & 13):** $2^{2k-2}|a^{2k} - b^{2k}| \ge c^{2k-1}$; EVERY iterated odd-prime Frobenius log-Wronskian $\eta_{p,m}$, $\mathrm{Frob}_2$-pullback $\eta_2^{(2)}$, finite multi-prime product $\prod_{p \in S}\eta_p$, **mixed-iterate signed $\mathbb{Z}$-linear combination $\sum c_{p,m}\eta_{p,m} + c_2 \eta_2^{(2)}$ (nonzero top-degree rational coefficient)**, **AND rational ratio $L_{\mathrm{num}}/L_{\mathrm{den}}$ ($\deg L_{\mathrm{num}} \ge \deg L_{\mathrm{den}} + 1$)** strictly violate Gate (O5).

---

## 3. Ready-to-Post Copy Variants

### Variant A — Direct Concise Reply (Single Post, X-ready)

> Built and formally audited the exact map from multiway arithmetic histories in the ruliad to shtuka data over Spec(Z)-bar via 5 observer coarse-graining layers (O1)–(O5) — **91/91 zero-dependency Lean 4.37.1 theorems verified uncached** across 17 Lean files (0 sorry, 0 custom axioms, 0 warnings).
>
> What observer coarse-graining **unconditionally forces** (in Lean 4):
> • (O1) Prime Frobenius Frob_p(T)=T^p (and uniquely T in char 0)
> • (O2) Big Witt / Dwork comonad W(Z)=Dwork(Z), Joyal–Buium δ_p + carry C_p, Witt's universal integral polynomials S_k, N_k, P_k on infinite-variable MvPolyZ, ALL 8 ring laws on W_p(R) for ANY commutative ring R (incl. arbitrary torsion rings), and independent polynomial W_{p,n}^{poly}(F_p) ≅ Z/p^nZ for all p and all n≥1
> • (O3) Joyal δ-rings deriving φ-homomorphism & Bhatt–Scholze distinguishedness, constructive Z_p & Z_p[ε]/(ε^2), and a genuinely (2,ξ)-adically complete Bhatt–Scholze oriented prism witness (Z_2[ε]/(ε^2), (2+ε))
> • (O4) Full zero-dependency Ostrowski's theorem on Z (extending uniquely to Q) + v(2)=2 ⇒ v = |·|_∞ + Product-Formula
> • Over F_p[t]: real from-scratch Snyder–Mason–Stothers with universal Bézout GCD maximality
>
> Where it **stops** over Spec(Z) (the exact open frontier):
> • Explicit p=2 failure of naive η_2 when 4|c (fixed by Frob_2-pullback η_2^(2) = (a^2-b^2)/2)
> • Exact Silverman minimal Frey–Hellegouarch model (gcd(c_4, Δ_min)=1 at all primes incl. p=2, exact p=2 conductor shift 32|b vs 16∥b): Gate (O5) ⟺ effective abc ⟺ Frey–Hellegouarch minimal-conductor Modified Effective Szpiro
> • Unconditional No-Go: NO iterated Frobenius Wronskian η_{p,m}, η_2^(2), multi-prime product, mixed-iterate signed Z-linear combination (nonzero top-degree rational coeff), or rational ratio L_num/L_den (deg L_num > deg L_den) can ever satisfy Gate (O5).
>
> Repo, Lean 4 capsule, PDF preprint & arXiv bundle (`v1.2.1`): https://github.com/walkthroughwonder/ruliad-absolute-shtuka

---

### Variant B — 5-Post Thread (X / Grok Structured Breakdown)

**Post 1/5 (Hook & Answer):**
> You nailed the real missing link: the ruliad contains every multiway arithmetic history, whereas an absolute shtuka over Spec(Z)-bar requires rigid Frobenius data forcing Diophantine bounds.
>
> We formalized the exact observer coarse-graining map (O1)–(O5) in zero-dependency Lean 4.37.1 (**91/91 uncached theorems** across 17 files, 0 sorry, 0 custom axioms). Here is what is forced unconditionally — and the exact wall where it stops. 🧵
> https://github.com/walkthroughwonder/ruliad-absolute-shtuka

**Post 2/5 (Layers O1–O4: Universal Witt Polynomials, Complete Prisms, Full Ostrowski):**
> 2/5 Locally & algebraically, observer coarse-graining leaves zero wiggle room:
> • (O1) Modular causal invariance ⟺ d = p^k, minimal generator Frob_p(T)=T^p; char-0 polynomial invariance forces uniquely T.
> • (O2) Cross-prime confluence forces W(Z) = Dwork(Z), Joyal–Buium δ_p, Witt's universal integral polynomials S_k, N_k, P_k on infinite-variable MvPolyZ, ALL 8 ring laws on W_p(R) for ANY commutative ring R (incl. arbitrary torsion rings), and independent-polynomial W_{p,n}^{poly}(F_p) ≅ Z/p^nZ for all p and all n≥1.
> • (O3) Joyal δ-rings + constructive Z_p & Z_p[ε]/(ε^2) yield a genuinely (2,ξ)-adically complete Bhatt–Scholze oriented prism (Z_2[ε]/(ε^2), (2+ε)) deriving φ(ξ)∉(ξ).
> • (O4) Full zero-dependency Ostrowski's theorem on Z (extending to Q) + v(2)=2 ⇒ v=|·|_∞ (citing Bhatt–Scholze/Fargues for A_inf/X_{FF} and Haar for α=1).

**Post 3/5 (Real Function-Field Control):**
> 3/5 Sanity check in equicharacteristic p: does this pipeline actually force Diophantine bounds where Frobenius IS geometric?
>
> Yes. In `FunctionFieldMason.lean` (1,251 lines, zero Mathlib), we built F_p, k[t], d/dt, Leibniz rule, char-p Frobenius kernel (f^p)'=0, Euclidean division, Bézout GCD with universal maximality `IsPolyGcd`, and proved Snyder–Mason–Stothers unconditionally over k[t] and F_p[t] — verified in Python alongside the Frobenius-kernel counterexample t^5+1 = (t+1)^5 where W=0.

**Post 4/5 (Spec(Z) Obstructions, Exact Silverman Minimal Frey Conductor & Mixed/Ratio No-Go):**
> 4/5 Over Spec(Z), four sharp obstructions expose the exact gap:
> • Naive η_2=(a-b)/2 FAILS local (KS-1) whenever 4|c (proved in Lean, seen on 4/9 classic abc triples); Frob_2-pullback η_2^(2)=(a^2-b^2)/2 restores (KS-1) on 9/9 triples.
> • Formalized Silverman's exact minimal integral Frey model (gcd(c_4, Δ_min)=1 at all primes incl. p=2, exact p=2 shift 32|b vs 16∥b): Gate (O5) ⟺ effective abc ⟺ Frey–Hellegouarch minimal-conductor Modified Effective Szpiro.
> • Unconditional No-Go: NO iterated Frobenius Wronskian η_{p,m}, η_2^(2), multi-prime product, mixed-iterate signed Z-linear combination, or rational ratio L_num/L_den (deg L_num > deg L_den) can ever satisfy Gate (O5).

**Post 5/5 (Conclusion & Reproducibility):**
> 5/5 Bottom line: observer coarse-graining (O1)–(O4) uniquely extracts the Witt/complete-prism/Ostrowski/Arakelov skeleton of shtuka data from multiway histories — NOT an unconditional absolute shtuka over Spec(Z)-bar. Global Archimedean-to-p-adic cancellation at Gate (O5) is genuinely non-local and remains open.
>
> Reproducible in one command (`./run_certifying_pipeline.sh`): Lean 4.37.1 (zero deps, 91/91 uncached theorems, strict allowlist), 13-suite Python audit, LaTeX/PDF preprint, arXiv bundle, and SHA-256 manifest:
> https://github.com/walkthroughwonder/ruliad-absolute-shtuka/releases/tag/v1.2.1

---

### Variant C — Technical Abstract / Forum Dispatch (Wolfram Community / Research Thread)

Use the Abstract + Section 1 ASCII architecture diagram from `MONOGRAPH.md` or link `https://github.com/walkthroughwonder/ruliad-absolute-shtuka/releases/tag/v1.2.1` directly, paired with the one-command verification block:

```bash
tar -xzf ruliad-absolute-shtuka-v1.2.1.tar.gz
cd ruliad-absolute-shtuka-v1.2.1
shasum -a 256 -c sha256_manifest.txt
./run_certifying_pipeline.sh
```

---

## 4. Adversarial Q&A Cheat Sheet (For Bot Replies in Thread)

1. **Q: "Are you claiming you proved the abc conjecture or built an absolute shtuka over Spec(Z)?"**
   - **A:** No — explicitly the opposite. We prove unconditionally that layers (O1)–(O4) force the Witt/complete-prism/Ostrowski/Product-Formula skeleton, prove real Snyder–Mason–Stothers over $\mathbb{F}_p[t]$, prove Gate (O5) $\Longleftrightarrow$ effective $abc$ $\Longleftrightarrow$ Frey–Hellegouarch minimal-invariant/conductor Modified Effective Szpiro (via Silverman's exact minimal integral model), and prove unconditionally (Theorems 7, 10 & 13) that no local, iterated-Frobenius, multi-prime-product, mixed-iterate linear combination, or higher-degree rational ratio of arithmetic Wronskians can ever satisfy Gate (O5). Global geometric gluing over $\overline{\mathrm{Spec}(\mathbb{Z})}$ remains open.
2. **Q: "Doesn't the Dwork ghost-map bijection fail on torsion rings like $\mathbb{F}_p$?"**
   - **A:** Yes — and we now close that completely in `UniversalWittPolynomials.lean` (Theorem 12): we build the countably infinite-variable integer polynomial ring `MvPolyZ` ($\cong \mathbb{Z}[X_2, X_3, \dots]$), apply our general $p$-torsion-free Dwork Lemma to prove **Witt's Fundamental Theorem** of unique universal integral polynomials $S_k, N_k, P_k$, prove **all 8 commutative unital ring laws on $W_p(R)$ over EVERY commutative ring $R$ (including arbitrary torsion rings)**, and prove that independently evaluating $S_k, N_k, P_k$ in $\mathbb{F}_p$ agrees identically with `WittNFp` for all primes $p$ (incl. $p=2$) and all lengths $n \ge 1$. (Full categorical Big-Witt $\Lambda$-ring adjunction over arbitrary torsion rings remains cited from Wilkerson/Joyal/Borger.)
3. **Q: "Wait — does $\eta_p = (a^{p-1} - b^{p-1})/p$ work at $p = 2$?"**
   - **A:** No! Naive $\eta_2 = (a - b)/2$ fails `(KS-1)` whenever $4 \mid c$ (`arithWronskian_p2_fails_KS1`, verified on 4/9 test triples including Browkin–Brzeziński). Pulling back along $\mathrm{Frob}_2(x) = x^2$ gives $\eta_2^{(2)} = W_2(a^2, b^2)/(a^2 b^2) = (a^2 - b^2)/2$, which restores `(KS-1)` at $p = 2$ unconditionally (`frob2_pullback_wronskian_matches_KS1`, 9/9 pass).
4. **Q: "Did you actually formalize complete Bhatt–Scholze prisms, Fargues–Fontaine curves, or Ostrowski's theorem in Lean?"**
   - **A:** **Ostrowski's theorem IS formally proved from scratch in Lean 4** (`Ostrowski.lean`), AND **a genuinely $(2, \xi)$-adically separated and complete Bhatt–Scholze oriented prism $(\mathbb{Z}_2[\varepsilon]/(\varepsilon^2), (2 + \varepsilon))$ IS formally proved from scratch in Lean 4** (`CompletedPrisms.lean`: Joyal $\delta$-ring, Cartier non-zero-divisor, unit $\delta(\xi)$, and exact $(2, \xi)^{n+1} \subseteq (2^n) \subseteq (2, \xi)^n$ Cauchy completeness — coinciding with derived completeness on Noetherian rings). Non-Noetherian derived completeness, Fargues–Fontaine curves $X_{FF}$, initiality of $A_{\mathrm{inf}}(R)$, and Haar normalization fixing $\alpha = 1$ remain explicitly cited from literature (`ADVERSARIAL_AUDIT.md`).
5. **Q: "Is the Mason–Stothers proof in Lean real or a toy axiomatized wrapper?"**
   - **A:** Real from-scratch proof (`FunctionFieldMason.lean`, 1,251 lines, zero Mathlib): `FieldStruct k`, concrete `fpField p hp`, polynomial ring $k[t]$, `pDeriv`, Leibniz rule, `(f^p)' = 0`, Euclidean division, constructive Bézout GCD with universal maximality `IsPolyGcd` (ruling out unit witnesses), and Snyder–Mason–Stothers over $k[t]$ and $\mathbb{F}_p[t]$.
6. **Q: "How can I verify there are no hidden `sorry`, custom axioms, or `native_decide` cheats?"**
   - **A:** Run `./run_certifying_pipeline.sh`. Gate 2 strips comments/strings and scans all 17 `.lean` files for `sorry/admit/axiom/native_decide/unsafe/partial/implemented_by/@[extern]/opaque`; Gate 3 runs uncached `lake env lean VerifyAxioms.lean` with strict whole-record stdout validation checking all **91/91** unique theorems against `{propext, Classical.choice, Quot.sound}`.

---

## 5. Posting Checklist for Bot Operator

- [x] Public GitHub repository live: `https://github.com/walkthroughwonder/ruliad-absolute-shtuka`
- [x] GitHub Release `v1.2.1` published with `ruliad-absolute-shtuka-v1.2.1.tar.gz`, `.sha256`, `ruliad_absolute_shtuka_preprint.pdf`, and `ruliad-absolute-shtuka-arxiv-v1.2.1.tar.gz`.
- [x] `.zenodo.json` included in repository root for automatic Zenodo DOI minting on GitHub Release `v1.2.1`.
- [ ] Verify the draft contains **zero** violations of Section 2 ("NEVER Claim").
- [ ] Obtain Edwin's sign-off before live publication if operator policy requires human approval.
