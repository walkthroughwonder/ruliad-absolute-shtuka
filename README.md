# Ruliad Observer Coarse-Graining → Absolute Shtuka Data over $\overline{\mathrm{Spec}(\mathbb{Z})}$

A **zero-dependency Lean 4.37.1** formalization and independent Python computational audit mapping unconstrained multiway arithmetic histories in the ruliad ($\mathcal{R}_{\mathrm{arith}}$) through observer coarse-graining layers **(O1)–(O5)** to Witt/prismatic/Arakelov shtuka data, establishing:

1. **Unconditional Uniqueness Across Observer Layers (O1)–(O4):** prime Frobenius uniqueness & char-$0$ polynomial rigidity, unique $\Lambda$-ring & Joyal–Buium $\delta_p$-calculus on $\mathbb{Z}$, the Generalized Big-Witt and $p$-typical Dwork Lemma bijections (over $\mathbb{Z}$, over *any* $p$-torsion-free Frobenius-lift ring $(R, \varphi)$, witnessed on $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$, $\mathbb{Z}[[X]]$, and **countably infinite-variable `MvPolyZ` $\cong \mathbb{Z}[X_2, X_3, X_5, \dots]$**), **Witt's Fundamental Theorem of universal integral Witt polynomials $S_k, N_k, P_k$**, **all 8 commutative unital ring laws on $W_p(R)$ over ANY commutative unital ring $R$ (incl. arbitrary torsion rings)**, **independent universal-polynomial ring isomorphism $W_{p,n}^{\mathrm{poly}}(\mathbb{F}_p) \cong \mathbb{Z}/p^n\mathbb{Z}$** for all primes $p$ (incl. $p=2$) and all lengths $n \ge 1$, **genuine Joyal $\delta$-rings + constructive $\mathbb{Z}_p$ & $\mathbb{Z}_p[\varepsilon]/(\varepsilon^2)$ + concrete complete Bhatt–Scholze oriented prism $(\mathbb{Z}_2[\varepsilon]/(\varepsilon^2), (2 + \varepsilon))$** (Cartier non-zero-divisor, distinguished $\delta(\xi) \in A^\times$, classical $(2,\xi)$-adic separation AND completeness via $(2,\xi)^{n+1} \subseteq (2^n) \subseteq (2,\xi)^n$, and $2 \notin (\xi)$), and **full Ostrowski classification for `AbsValOnInt` on $\mathbb{Z}$** (extending uniquely to $\mathbb{Q}$) + Product-Formula/triangle-inequality determination of $|\cdot|_\infty$.
2. **Real Unconditional Function-Field Benchmark (`FunctionFieldMason.lean`):** from-scratch formalization of `FieldStruct k`, $\mathbb{F}_p$, polynomial ring $k[t]$, formal derivative $d/dt$, Leibniz rule, char-$p$ Frobenius kernel $(f^p)' = 0$, Euclidean division, constructive Bézout GCD with universal maximality `IsPolyGcd`, and **Snyder–Mason–Stothers** over any field $k$ and $\mathbb{F}_p[t]$.
3. **Four Sharp Obstructions over $\mathrm{Spec}(\mathbb{Z})$, Exact Gate (O5) $\Longleftrightarrow$ Effective $abc$ $\Longleftrightarrow$ Exact Silverman Minimal-Model / Conductor Frey–Hellegouarch Modified Effective Szpiro, and Unconditional Mixed-Iterate / Rational-Ratio No-Go Theorems (`ObstructionsAndGateO5.lean`, `GateO5NoGo.lean`, `GateO5Deepening.lean`, `MixedNoGoAndConductor.lean`):** including explicit proof of the naive $p = 2$ failure (`4 | c`) and its $\mathrm{Frob}_2$-pullback resolution, rational-divisor gluing uniqueness up to $\pm 1$, **exact Silverman minimal integral Frey–Hellegouarch model** ($c_4 = a^2+ab+b^2$, $2^8\Delta_{\min}=(abc)^2$, $c_4^3-c_6^2=1728\Delta_{\min}$, $\gcd(c_4,\Delta_{\min})=1$ at ALL primes incl. $p=2$, exact $p=2$ conductor shift $32\mid b$ vs. $16\parallel b$), universal exponential lower bound $2^{2k-2}|a^{2k}-b^{2k}| \ge c^{2k-1}$, and unconditional proof that no single-prime iterated Frobenius log-Wronskian $\eta_{p,m}$, $\mathrm{Frob}_2$-pullback $\eta_2^{(2)}$, finite multi-prime product $\prod_{p \in S}\eta_p$, **mixed-iterate signed $\mathbb{Z}$-linear combination $\sum c_{p,m}\eta_{p,m} + c_2 \eta_2^{(2)}$ (nonzero top-degree rational coefficient)**, **or rational ratio $L_{\mathrm{num}}/L_{\mathrm{den}}$ ($\deg L_{\mathrm{num}} \ge \deg L_{\mathrm{den}} + 1$)** can ever satisfy Gate (O5).

> **Epistemic Discipline:** This repository strictly separates **(A)** theorems machine-checked from scratch in Lean 4.37.1 (**91/91 flagship theorems**, zero external dependencies across 17 Lean files), **(B)** established literature theorems (Wilkerson/Joyal/Borger full Big-Witt torsion $\Lambda$-adjunction, Bhatt–Scholze non-Noetherian derived completeness & $A_{\mathrm{inf}}$ initiality, Fargues $X_{FF}$ classification, Haar normalization fixing $\alpha = 1$, general non-Frey elliptic-curve Szpiro), and **(C)** the open global geometric gluing frontier at Gate (O5) over $\overline{\mathrm{Spec}(\mathbb{Z})}$. See [ADVERSARIAL_AUDIT.md](ADVERSARIAL_AUDIT.md) for the full zero-inflation inventory.

---

## Quickstart: Run Full 4-Gate Certification

Requires Lean 4.37.1 (`~/.elan/bin/lake`, `~/.elan/bin/lean`) and Python 3 (standard library only).

```bash
./run_certifying_pipeline.sh
```

The certifying pipeline enforces 4 strict gates:
1. **Clean Library Build:** `lake build RuliadShtuka` (zero external dependencies, 0 errors, 0 warnings).
2. **Comment/String-Aware Escape-Hatch Scan:** scans all 17 `.lean` files and fails on any occurrence of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `@[extern]`, or `opaque`.
3. **Uncached Kernel Axiom Allowlist Audit:** runs `lake env lean VerifyAxioms.lean` uncached, validates every non-empty stdout record strictly (zero stray lines, zero duplicates, zero diagnostics), enforces every theorem's axioms `⊆ {propext, Classical.choice, Quot.sound}`, and verifies exact unique count **`91/91`**.
4. **Independent Python Verification Suite:** runs `python3 scripts/verify_ruliad_shtuka.py` (generating `audit_results.json`) across **13 independent suites**: zero skipped primes on all 9 $abc$ triples, real $\mathbb{F}_5[t]/\mathbb{F}_7[t]$ Mason–Stothers, exhaustive $W_{p,2}(\mathbb{F}_p)$ & arbitrary-length $W_{p,n}(\mathbb{F}_p)$, **symbolic universal Witt polynomials $S_k, N_k, P_k$ + 576 torsion-ring laws on $\mathbb{Z}/4\mathbb{Z}, \mathbb{Z}/6\mathbb{Z}$ + 1,418 exact `WittNFp` agreements**, Joyal $\delta$-rings & **16-bit $2$-adic complete prism Cauchy convergence**, Ostrowski & dyadic Dedekind cuts, **mixed-iterate & rational-ratio Gate (O5) No-Go**, and **9 exact Silverman minimal Frey–Hellegouarch models** ($16\parallel b$ & $32\mid b$).

Verify file integrity at any time with:

```bash
shasum -a 256 -c sha256_manifest.txt
```

---

## Repository Layout

| Path | Role |
|---|---|
| `ruliad_absolute_shtuka_preprint.pdf` | AMS/arXiv-style PDF preprint compiled cleanly from `preprint.tex` (`v1.2.1`) |
| `preprint.tex` | Standalone LaTeX manuscript source for the preprint (arXiv-ready) |
| `.zenodo.json` | Zenodo archive metadata for automatic DOI minting on GitHub Release `v1.2.1` |
| `MONOGRAPH.md` | Full mathematical monograph with explicit Lean-proved vs. literature-cited vs. open-frontier boundaries |
| `ADVERSARIAL_AUDIT.md` | Complete 8-round adversarial remediation log and zero-inflation theorem inventory (`91/91` theorems) |
| `GROK_BOT_HANDOFF.md` | Guardrailed posting handoff, copy variants, and adversarial Q&A sheet for the Grok posting agent |
| `LICENSE` / `CITATION.cff` | MIT License (2026 Edwin Rosero) and CFF citation metadata (`v1.2.1`) |
| `run_certifying_pipeline.sh` | 4-gate uncached Lean 4.37.1 + Python certification script |
| `lean/RuliadShtuka/PrimeArith.lean` | Zero-dependency prime arithmetic, Euclid's lemma, FTA, `padicVal`, Fermat's Little Theorem, LTE |
| `lean/RuliadShtuka/FrobeniusUniqueness.lean` | Theorem 1: Axiom (O1) modular causal invariance $\iff d = p^k$, minimal generator $p$, `∃! k`, char-0 polynomial rigidity |
| `lean/RuliadShtuka/BigWittDwork.lean` | Theorem 2: Unique $\Lambda$-ring on $\mathbb{Z}$, $\delta_p$-calculus, Big-Witt Dwork bijection, $\sigma_p$, full unital ring right-adjoint & Witt-coordinate ring transport |
| `lean/RuliadShtuka/LocalShtukaAndArchimedean.lean` | Theorems 3–4: Zero-axiom prismatic leg lemma, $p$-typical $W_p(\mathbb{Z})$, parametric Product-Formula & triangle inequality |
| `lean/RuliadShtuka/FunctionFieldMason.lean` | Real zero-dependency Snyder–Mason–Stothers over any `FieldStruct k` and $\mathbb{F}_p[t]$ with universal `IsPolyGcd` maximality |
| `lean/RuliadShtuka/ObstructionsAndGateO5.lean` | Obstructions I–IV (incl. non-vanishing, naive $p=2$ failure & $\mathrm{Frob}_2$-pullback fix) and Theorem 5 (Gate O5 $\Longleftrightarrow$ effective $abc$) |
| `lean/RuliadShtuka/UniversalWittTorsion.lean` | Theorem 6: General $p$-typical Dwork Lemma over any $p$-torsion-free `FrobLiftRing (R, phi)` (witnessed by $\mathbb{Z}$ and $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$) + explicit torsion-ring lift $W_{p,2}(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}$ |
| `lean/RuliadShtuka/GateO5NoGo.lean` | Theorem 7: Universal even-power bound, iterated-Frobenius local `(KS-1)` & exponential blowup, single/$\mathrm{Frob}_2$/multi-prime Gate O5 No-Go, and unbounded local-vs-global cancellation gap |
| `lean/RuliadShtuka/DeltaRingPrisms.lean` | Theorem 8 (Layer O3): Genuine Joyal $\delta$-rings deriving $\varphi$-homomorphism & Bhatt–Scholze distinguishedness `IsUnit (δ(ξ)) ⇒ p·1 ∈ (ξ, φ(ξ))` + concrete algebraic pre-prism witness $(\mathbb{Z}[\varepsilon]/(\varepsilon^2), 2+\varepsilon)$ at $p=2$ |
| `lean/RuliadShtuka/Ostrowski.lean` | Theorem 9 (Layer O4): Full zero-dependency Ostrowski classification for `AbsValOnInt` on $\mathbb{Z}$ (extending uniquely to $\mathbb{Q}$) + $v(2)=2 \Rightarrow v = |\cdot|_\infty$ witnessed on scratch-built $\mathbb{Q}$ |
| `lean/RuliadShtuka/GateO5Deepening.lean` | Theorem 10 (Gate O5): Arbitrary finite signed $\mathbb{Z}$-linear combination No-Go ($m=1$ odd-prime $\eta_p$) + exact Frey–Hellegouarch $c_4$-sandwich & uniform Gate O5 $\Longleftrightarrow$ Frey–Hellegouarch Modified Effective Szpiro |
| `lean/RuliadShtuka/PolyAndArbitraryWitt.lean` | Theorem 11 (Layer O2): Infinite-dimensional $\mathbb{Z}[[X]]$ `FrobLiftRing` with $\varphi(f)(X) = f(X^p)$ + arbitrary-length inverse system $W_{p,n}(\mathbb{F}_p) \cong \mathbb{Z}/p^n\mathbb{Z}$ (LTE truncation homs, Verschiebung $p^k \cdot 1_W = V^k(1)$, $n=2$ agreement with `Witt2Fp`) |
| `lean/RuliadShtuka/UniversalWittPolynomials.lean` | Theorem 12 (Layer O2): Countably infinite-variable `MvPolyZ` $\cong \mathbb{Z}[X_2,X_3,\dots]$ as `FrobLiftRing`, Witt's universal integral polynomials $S_k, N_k, P_k$, all 8 ring laws on $W_p(R)$ for ANY commutative ring $R$, & exact agreement with `WittNFp` for all $p$ and all $n \ge 1$ |
| `lean/RuliadShtuka/MixedNoGoAndConductor.lean` | Theorem 13 (Gate O5): Mixed-iterate linear-combination & rational-ratio Gate (O5) No-Go + exact Silverman minimal integral Frey–Hellegouarch model ($\gcd(c_4,\Delta_{\min})=1$), exact $p=2$ conductor shift, & minimal-conductor Szpiro equivalence |
| `lean/RuliadShtuka/CompletedPrisms.lean` | Theorem 14 (Layer O3): Constructive `PadicInt p` ($\mathbb{Z}_p$), completed `DualPadicInt p` ($\mathbb{Z}_p[\varepsilon]/(\varepsilon^2)$), & concrete complete Bhatt–Scholze oriented prism $(\mathbb{Z}_2[\varepsilon]/(\varepsilon^2), (2+\varepsilon))$ |
| `lean/VerifyAxioms.lean` | Uncached `#print axioms` target for all 91 flagship theorems |
| `scripts/verify_ruliad_shtuka.py` | Independent Python computational audit suite (stdlib only) |
| `audit_results.json` | Machine-generated JSON certification output from `verify_ruliad_shtuka.py` |
| `sha256_manifest.txt` | SHA-256 cryptographic manifest of all repository source, script, and documentation files |
