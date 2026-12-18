# Ruliad Observer Coarse-Graining → Absolute Shtuka Data over $\overline{\mathrm{Spec}(\mathbb{Z})}$

A **zero-dependency Lean 4.37.1** formalization and independent Python computational audit mapping unconstrained multiway arithmetic histories in the ruliad ($\mathcal{R}_{\mathrm{arith}}$) through observer coarse-graining layers **(O1)–(O5)** to Witt/prismatic/Arakelov shtuka data, establishing:

1. **Unconditional Uniqueness Across Observer Layers (O1)–(O4):** prime Frobenius uniqueness & char-$0$ polynomial rigidity, unique $\Lambda$-ring & Joyal–Buium $\delta_p$-calculus on $\mathbb{Z}$, the Generalized Big-Witt and $p$-typical Dwork Lemma bijections (over $\mathbb{Z}$ and over *any* $p$-torsion-free Frobenius-lift ring $(R, \varphi)$), explicit torsion-ring length-2 Witt isomorphism $W_{p,2}(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}$ governed by the observer carry $C_p$, the zero-axiom ideal-theoretic prismatic leg lemma, and Product-Formula/triangle-inequality determination of $|\cdot|_\infty$.
2. **Real Unconditional Function-Field Benchmark (`FunctionFieldMason.lean`):** from-scratch formalization of `FieldStruct k`, $\mathbb{F}_p$, polynomial ring $k[t]$, formal derivative $d/dt$, Leibniz rule, char-$p$ Frobenius kernel $(f^p)' = 0$, Euclidean division, constructive Bézout GCD with universal maximality `IsPolyGcd`, and **Snyder–Mason–Stothers** over any field $k$ and $\mathbb{F}_p[t]$.
3. **Four Sharp Obstructions over $\mathrm{Spec}(\mathbb{Z})$, Exact Gate (O5) $\Longleftrightarrow$ Effective $abc$ Equivalence, and Unconditional Frobenius-Orbit No-Go Theorems (`ObstructionsAndGateO5.lean`, `GateO5NoGo.lean`):** including explicit proof of the naive $p = 2$ failure (`4 | c`) and its $\mathrm{Frob}_2$-pullback resolution, rational-divisor gluing uniqueness up to $\pm 1$, universal exponential lower bound $2^{2k-2}|a^{2k}-b^{2k}| \ge c^{2k-1}$, and unconditional proof that no single-prime iterated Frobenius log-Wronskian $\eta_{p,m}$, $\mathrm{Frob}_2$-pullback $\eta_2^{(2)}$, finite multi-prime product $\prod_{p \in S}\eta_p$, or constant rescaling thereof can ever satisfy Gate (O5).

> **Epistemic Discipline:** This repository strictly separates **(A)** theorems machine-checked from scratch in Lean 4.37.1 (**55/55 flagship theorems**, zero external dependencies), **(B)** established literature theorems (Wilkerson/Joyal/Borger torsion right-adjointness, Bhatt–Scholze prismatic initiality, Fargues $X_{FF}$ classification, Ostrowski/Haar), and **(C)** the open global geometric gluing frontier at Gate (O5) over $\overline{\mathrm{Spec}(\mathbb{Z})}$. See [ADVERSARIAL_AUDIT.md](ADVERSARIAL_AUDIT.md) for the full zero-inflation inventory.

---

## Quickstart: Run Full 4-Gate Certification

Requires Lean 4.37.1 (`~/.elan/bin/lake`, `~/.elan/bin/lean`) and Python 3 (standard library only).

```bash
./run_certifying_pipeline.sh
```

The certifying pipeline enforces 4 strict gates:
1. **Clean Library Build:** `lake build RuliadShtuka` (zero external dependencies, 0 errors, 0 warnings).
2. **Comment/String-Aware Escape-Hatch Scan:** scans all 10 `.lean` files and fails on any occurrence of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `@[extern]`, or `opaque`.
3. **Uncached Kernel Axiom Allowlist Audit:** runs `lake env lean VerifyAxioms.lean` uncached, validates every non-empty stdout record strictly (zero stray lines, zero duplicates, zero diagnostics), enforces every theorem's axioms `⊆ {propext, Classical.choice, Quot.sound}`, and verifies exact unique count **`55/55`**.
4. **Independent Python Verification Suite:** runs `python3 scripts/verify_ruliad_shtuka.py` (generating `audit_results.json`) with zero skipped primes across all 9 $abc$ triples (including `p = 283` on Browkin–Brzeziński and explicit naive vs. $\mathrm{Frob}_2$-pullback $p = 2$ checks), real $\mathbb{F}_5[t]/\mathbb{F}_7[t]$ Mason–Stothers, exhaustive $W_{p,2}(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}$ checks across 3,123 pairs, and constructive Gate (O5) No-Go witnesses.

Verify file integrity at any time with:

```bash
shasum -a 256 -c sha256_manifest.txt
```

---

## Repository Layout

| Path | Role |
|---|---|
| `ruliad_absolute_shtuka_preprint.pdf` | 6-page AMS/arXiv-style PDF preprint compiled cleanly from `preprint.tex` |
| `preprint.tex` | Standalone LaTeX manuscript source for the preprint |
| `MONOGRAPH.md` | Full mathematical monograph with explicit Lean-proved vs. literature-cited vs. open-frontier boundaries |
| `ADVERSARIAL_AUDIT.md` | Complete 4-round adversarial remediation log and zero-inflation theorem inventory |
| `GROK_BOT_HANDOFF.md` | Guardrailed posting handoff, copy variants, and adversarial Q&A sheet for the Grok posting agent |
| `LICENSE` / `CITATION.cff` | MIT License (2026 Edwin Rosero) and CFF citation metadata (`v1.0.0`) |
| `run_certifying_pipeline.sh` | 4-gate uncached Lean 4.37.1 + Python certification script |
| `lean/RuliadShtuka/PrimeArith.lean` | Zero-dependency prime arithmetic, Euclid's lemma, FTA, `padicVal`, Fermat's Little Theorem, LTE |
| `lean/RuliadShtuka/FrobeniusUniqueness.lean` | Theorem 1: Axiom (O1) modular causal invariance $\iff d = p^k$, minimal generator $p$, `∃! k`, char-0 polynomial rigidity |
| `lean/RuliadShtuka/BigWittDwork.lean` | Theorem 2: Unique $\Lambda$-ring on $\mathbb{Z}$, $\delta_p$-calculus, Big-Witt Dwork bijection, $\sigma_p$, full unital ring right-adjoint & Witt-coordinate ring transport |
| `lean/RuliadShtuka/LocalShtukaAndArchimedean.lean` | Theorems 3–4: Zero-axiom prismatic leg lemma, $p$-typical $W_p(\mathbb{Z})$, parametric Product-Formula & triangle inequality |
| `lean/RuliadShtuka/FunctionFieldMason.lean` | Real zero-dependency Snyder–Mason–Stothers over any `FieldStruct k` and $\mathbb{F}_p[t]$ with universal `IsPolyGcd` maximality |
| `lean/RuliadShtuka/ObstructionsAndGateO5.lean` | Obstructions I–IV (incl. non-vanishing, naive $p=2$ failure & $\mathrm{Frob}_2$-pullback fix) and Theorem 5 (Gate O5 $\Longleftrightarrow$ effective $abc$) |
| `lean/RuliadShtuka/UniversalWittTorsion.lean` | Theorem 6: General $p$-typical Dwork Lemma over any $p$-torsion-free `FrobLiftRing (R, phi)` (witnessed by $\mathbb{Z}$ and $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$) + explicit torsion-ring lift $W_{p,2}(\mathbb{F}_p) \cong \mathbb{Z}/p^2\mathbb{Z}$ |
| `lean/RuliadShtuka/GateO5NoGo.lean` | Theorem 7: Universal even-power bound, iterated-Frobenius local `(KS-1)` & exponential blowup, single/$\mathrm{Frob}_2$/multi-prime Gate O5 No-Go, and unbounded local-vs-global cancellation gap |
| `lean/VerifyAxioms.lean` | Uncached `#print axioms` target for all 55 flagship theorems |
| `scripts/verify_ruliad_shtuka.py` | Independent Python computational audit suite (stdlib only) |
| `audit_results.json` | Machine-generated JSON certification output from `verify_ruliad_shtuka.py` |
| `sha256_manifest.txt` | SHA-256 cryptographic manifest of all repository source, script, and documentation files |
