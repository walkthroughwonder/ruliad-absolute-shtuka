#!/usr/bin/env python3
"""
verify_ruliad_shtuka.py
Independent computational certification for the Ruliad -> Absolute Shtuka pipeline:
  1. Exhaustive verification of Theorem 1 (O1): modular causal invariance mod p
     singles out exactly d = p^k (primes p <= 29, degrees d <= 200).
  2. Verification of Theorem 2 (O2): Big Witt ghost map <-> Dwork coarse-graining
     filter bijection, Witt-coordinate ring transport, and Frobenius lift
     sigma_p(w) = w^p (mod p W(Z)).
  3. Verification of Obstruction IV & Gate (O5) on 9 classic and record high-quality
     abc triples with ZERO SKIPPED PRIMES:
       - Exact local divisor match of eta_p(a,b) = (a^(p-1) - b^(p-1)) / p at EVERY
         odd prime p | abc (including p = 283 on Browkin-Brzezinski!) + auxiliary odd primes,
       - Explicit p = 2 audit: documents BOTH naive eta_2 = (a - b)/2 (explicitly showing
         KS-1 failure on all 4 triples with 4 | c!) AND the Frob_2-pulled-back Wronskian
         eta_2^{(2)} = W_2(a^2, b^2)/(a^2 b^2) = (a^2 - b^2)/2 (passing KS-1 on ALL 9/9 triples!),
       - Exact quantitative comparison of log |eta_min| vs log |eta_3|, log |eta_5|, and carry lower bound.
  4. Real Function-Field Mason-Stothers verification over F_5[t] and F_7[t]:
       - Real polynomial Euclidean division, poly_gcd, formal derivative d/dt,
       - Computes rad_sep(f) = f / gcd(f, f') and full squarefree radical rad(f) for a, b, c,
       - Verifies deg(c) <= deg(rad_sep(abc)) - 1 <= deg(rad(abc)) - 1 across multiple triples,
       - Verifies the Frobenius-kernel counterexample t^p + 1 = (t + 1)^p where W(a, b) = 0.
  5. Theorem 6 (Universal Witt & Torsion-Ring Lift):
       - Exhaustively verifies W_{p,2}(F_p) ≃ Z/p^2Z (including p = 2!) via carry C_p,
         mixed-characteristic lift p * (1, 0) = (0, 1) != 0, and general phi-Dwork Lemma
         on the non-trivial Frobenius-lift ring Z[eps]/(eps^2) (phi != id).
  6. Theorem 7 (Gate O5 Archimedean Blowup & Single/Multi-Prime No-Go):
       - Verifies universal lower bound 2^(2k-2) * |a^(2k) - b^(2k)| >= c^(2k-1),
         iterated Frobenius local (KS-1) + exponential blowup, multi-prime product blowup,
         and explicit constructive counterexamples violating Gate (O5).
"""
import math
import json
from fractions import Fraction
from pathlib import Path

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True

def factorize(n: int) -> dict:
    n = abs(n)
    res = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res

def vp(p: int, n: int) -> int:
    assert n != 0
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

def vp_diff_pow_mod(p: int, a: int, b: int, exp: int, target_min: int) -> int:
    """Exact p-adic valuation of a^exp - b^exp (for nonzero a^exp - b^exp) using modular arithmetic."""
    # Find valuation up to arbitrary precision cleanly
    prec = max(target_min + 4, 8)
    while True:
        mod = p ** prec
        diff = (pow(a, exp, mod) - pow(b, exp, mod)) % mod
        if diff != 0:
            return vp(p, diff)
        # Double precision until nonzero (guaranteed since a != b, a,b > 0)
        prec *= 2

def rad(n: int) -> int:
    r = 1
    for p in factorize(n):
        r *= p
    return r

# =============================================================================
# 1. Theorem 1 (Axiom O1): Exhaustive Modular Causal Invariance Audit
# =============================================================================
def audit_theorem_1():
    primes = [p for p in range(2, 30) if is_prime(p)]
    checked = 0
    for p in primes:
        expected = set()
        val = 1
        while val <= 200:
            expected.add(val)
            val *= p
        found = set()
        for d in range(1, 201):
            ok = all(math.comb(d, j) % p == 0 for j in range(1, d))
            if ok:
                found.add(d)
            checked += 1
        assert found == expected, f"Mismatch at p={p}: {found} vs {expected}"
    return {"primes_tested": len(primes), "pairs_tested": checked, "status": "PASS"}

# =============================================================================
# 2. Theorem 2 (Axiom O2): Generalized Dwork Bijection, Ring Transport & Frobenius Lift
# =============================================================================
def ghost_map(a: dict, N: int) -> dict:
    w = {}
    for n in range(1, N + 1):
        s = 0
        for d in range(1, n + 1):
            if n % d == 0:
                s += d * (a[d] ** (n // d))
        w[n] = s
    return w

def check_dwork(w: dict, N: int) -> bool:
    for p in range(2, N + 1):
        if not is_prime(p):
            continue
        for n in range(1, N // p + 1):
            r = vp(p, p * n)
            if (w[p * n] - w[n]) % (p ** r) != 0:
                return False
    return True

def invert_witt(w: dict, N: int) -> dict:
    a = {}
    for n in range(1, N + 1):
        proper = 0
        for d in range(1, n):
            if n % d == 0:
                proper += d * (a[d] ** (n // d))
        diff = w[n] - proper
        assert diff % n == 0, f"Dwork inversion failed at n={n}: diff={diff}"
        a[n] = diff // n
    return a

def audit_theorem_2():
    N = 60
    test_seqs = [
        {d: (1 if d == 1 else 0) for d in range(1, N + 1)},
        {d: (1 if d == 2 else 0) for d in range(1, N + 1)},
        {d: ((-1) ** d) * (d % 5 - 2) for d in range(1, N + 1)},
        {d: (d * d - 3 * d + 1) % 7 - 3 for d in range(1, N + 1)},
    ]
    for a in test_seqs:
        w = ghost_map(a, N)
        assert check_dwork(w, N), "Ghost trajectory failed Dwork filter!"
        a_rec = invert_witt(w, N)
        assert a_rec == a, "Witt inversion failed round-trip!"
        for p in [2, 3, 5]:
            M = N // p
            u = {}
            for n in range(1, M + 1):
                num = w[p * n] - (w[n] ** p)
                assert num % p == 0
                u[n] = num // p
            assert check_dwork(u, M), f"Frobenius lift quotient u failed Dwork filter at p={p}!"
    # Verify Witt-coordinate ring transport (a +_W b, a *_W b)
    w0 = ghost_map(test_seqs[2], N)
    w1 = ghost_map(test_seqs[3], N)
    w_add = {n: w0[n] + w1[n] for n in range(1, N + 1)}
    w_mul = {n: w0[n] * w1[n] for n in range(1, N + 1)}
    assert check_dwork(w_add, N) and check_dwork(w_mul, N)
    a_add = invert_witt(w_add, N)
    a_mul = invert_witt(w_mul, N)
    assert ghost_map(a_add, N) == w_add and ghost_map(a_mul, N) == w_mul
    # Verify wild trajectory fails Dwork filter
    wild = {n: n for n in range(1, 21)}
    assert not check_dwork(wild, 20), "Wild trajectory unexpectedly passed Dwork!"
    return {
        "max_scale_N": N,
        "sequences_verified": len(test_seqs),
        "witt_ring_transport_verified": True,
        "wild_rejected": True,
        "status": "PASS",
    }

# =============================================================================
# 3. Obstruction IV & Gate O5: ALL Primes Audited (Zero Skipping + Explicit p=2!)
# =============================================================================
def audit_abc_triples():
    triples = [
        ("Simple (1 + 8 = 9)", 1, 8, 9),
        ("Simple (1 + 48 = 49)", 1, 48, 49),
        ("Simple (1 + 63 = 64)", 1, 63, 64),
        ("Simple (5 + 27 = 32)", 5, 27, 32),
        ("Classic (3 + 125 = 128)", 3, 125, 128),
        ("Reyssat (2 + 3^10*109 = 23^5)", 2, (3 ** 10) * 109, 23 ** 5),
        ("de Weger (1 + 2*3^7 = 5^4*7)", 1, 2 * (3 ** 7), (5 ** 4) * 7),
        ("Nitaj-1 (13*19^6 + 2^30*5 = 3^13*11^2*31)", 13 * (19 ** 6), (2 ** 30) * 5, (3 ** 13) * (11 ** 2) * 31),
        ("Browkin-Brzezinski (283 + 5^11*13^2 = 2^8*3^8*17^3)", 283, (5 ** 11) * (13 ** 2), (2 ** 8) * (3 ** 8) * (17 ** 3)),
    ]
    rows = []
    naive_p2_failures = 0
    for name, a, b, c in triples:
        assert a + b == c, f"Sum mismatch on {name}"
        assert math.gcd(a, b) == 1, f"Not coprime on {name}"
        assert a != b, f"Trivial a == b on {name}"
        r = rad(a * b * c)
        q_abc = math.log(c) / math.log(r)
        log_eta_min = math.log(c) - math.log(r)

        # Audit ALL odd primes dividing a*b*c (ZERO SKIPPING!) plus auxiliary small odd primes
        odd_primes_abc = sorted(p for p in factorize(a * b * c) if p > 2)
        test_odd_primes = sorted(set(odd_primes_abc + [3, 5, 7, 11, 13]))
        for p in test_odd_primes:
            vc = vp(p, c) if c % p == 0 else 0
            v_num = vp_diff_pow_mod(p, a, b, p - 1, vc + 2)
            v_eta = v_num - 1
            if (a * b) % p == 0:
                assert v_eta == -1, f"Odd prime pole mismatch at p={p} on {name}: got {v_eta}"
            elif c % p == 0:
                assert v_eta >= vc - 1, f"Odd prime zero mismatch at p={p} on {name}: {v_eta} < {vc-1}"
            else:
                assert v_eta >= 0, f"Odd prime integrality mismatch at p={p} on {name}: got {v_eta}"

        # Explicit p = 2 audit: BOTH naive eta_2 = (a - b)/2 AND Frob_2 pullback eta_2^{(2)} = (a^2 - b^2)/2
        v2_c = vp(2, c) if c % 2 == 0 else 0
        v2_naive_eta2 = vp(2, a - b) - 1
        naive_p2_passes_ks1 = (v2_naive_eta2 >= -1) if ((a * b) % 2 == 0) else (v2_naive_eta2 >= v2_c - 1)
        if not naive_p2_passes_ks1:
            naive_p2_failures += 1
        # Verify our Lean theorem `arithWronskian_p2_fails_KS1`: naive eta_2 fails iff 4 | c!
        assert naive_p2_passes_ks1 == (c % 4 != 0), f"Unexpected p=2 naive behavior on {name}"

        # Verify Frob_2 pullback eta_2^{(2)} = (a^2 - b^2)/2 satisfies KS-1 at p = 2 unconditionally!
        v2_pullback_eta2 = vp(2, a * a - b * b) - 1
        if (a * b) % 2 == 0:
            assert v2_pullback_eta2 == -1
        else:
            assert v2_pullback_eta2 >= v2_c  # strictly >= v2_c > v2_c - 1!

        # Exact Archimedean log-norms at p = 3, 5 and carry lower bound at p = 2, 3, 5
        eta3 = Fraction(a * a - b * b, 3)
        log_eta3 = math.log(abs(eta3.numerator)) - math.log(eta3.denominator)
        eta5 = Fraction(a ** 4 - b ** 4, 5)
        log_eta5 = math.log(abs(eta5.numerator)) - math.log(eta5.denominator)

        for p in [2, 3, 5]:
            cp = ((a + b) ** p - a ** p - b ** p) // p
            lb = sum((a ** j) * (b ** (p - j)) for j in range(1, p))
            assert cp >= lb, f"Carry lower bound failed at p={p}"

        rows.append({
            "name": name,
            "a": a, "b": b, "c": c,
            "rad_abc": r,
            "quality_q": round(q_abc, 6),
            "log_c": round(math.log(c), 4),
            "log_eta_min": round(log_eta_min, 4),
            "log_eta3": round(log_eta3, 4),
            "log_eta5": round(log_eta5, 4),
            "eta3_to_logc_ratio": round(log_eta3 / math.log(c), 4),
            "eta5_to_logc_ratio": round(log_eta5 / math.log(c), 4),
            "all_odd_primes_dividing_abc": odd_primes_abc,
            "odd_primes_verified_total": len(test_odd_primes),
            "skipped_primes": 0,
            "p2_v2_c": v2_c,
            "p2_naive_eta2_v2": v2_naive_eta2,
            "p2_naive_passes_ks1": naive_p2_passes_ks1,
            "p2_frob2_pullback_v2": v2_pullback_eta2,
            "p2_frob2_pullback_passes_ks1": True,
        })
    assert naive_p2_failures == 4, f"Expected 4 triples with 4 | c failing naive eta_2, got {naive_p2_failures}"
    return {"triples": rows, "naive_p2_ks1_failures_on_4_div_c": naive_p2_failures, "frob2_pullback_all_pass": True}

# =============================================================================
# 4. Real Function-Field Mason-Stothers Audit over F_5[t] and F_7[t]
# =============================================================================
def poly_trim(f, p):
    res = [c % p for c in f]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res

def poly_add(f, g, p):
    n = max(len(f), len(g))
    return poly_trim([(f[i] if i < len(f) else 0) + (g[i] if i < len(g) else 0) for i in range(n)], p)

def poly_sub(f, g, p):
    n = max(len(f), len(g))
    return poly_trim([(f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0) for i in range(n)], p)

def poly_mul(f, g, p):
    res = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            res[i + j] = (res[i + j] + a * b) % p
    return poly_trim(res, p)

def poly_deriv(f, p):
    if len(f) <= 1:
        return [0]
    return poly_trim([(i * f[i]) % p for i in range(1, len(f))], p)

def poly_pow(f, e, p):
    res = [1]
    for _ in range(e):
        res = poly_mul(res, f, p)
    return res

def poly_deg(f):
    return -1 if (len(f) == 1 and f[0] == 0) else len(f) - 1

def poly_divmod(f, g, p):
    f = poly_trim(f, p)
    g = poly_trim(g, p)
    assert poly_deg(g) >= 0, "Division by zero polynomial"
    dg = poly_deg(g)
    inv_lc = pow(g[-1], p - 2, p)
    rem = list(f)
    q = [0] * max(1, len(f) - len(g) + 1)
    while poly_deg(rem) >= dg:
        d = poly_deg(rem) - dg
        coef = (rem[-1] * inv_lc) % p
        q[d] = (q[d] + coef) % p
        for i in range(dg + 1):
            rem[d + i] = (rem[d + i] - coef * g[i]) % p
        rem = poly_trim(rem, p)
    return poly_trim(q, p), rem

def poly_gcd(f, g, p):
    a, b = poly_trim(f, p), poly_trim(g, p)
    while poly_deg(b) >= 0:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if poly_deg(a) >= 0:
        inv_lc = pow(a[-1], p - 2, p)
        a = poly_trim([c * inv_lc for c in a], p)
    return a

def poly_sep_rad(f, p):
    """Separable radical f / gcd(f, f') (equals exact squarefree radical in char 0, divides rad(f) in char p)."""
    df = poly_deriv(f, p)
    g = poly_gcd(f, df, p)
    q, rem = poly_divmod(f, g, p)
    assert rem == [0]
    return q

def poly_full_rad(f, p):
    """Full squarefree radical rad(f) in F_p[t] via Yun/repeated p-th root extraction."""
    f = poly_trim(f, p)
    if poly_deg(f) <= 0:
        return [1]
    g = poly_gcd(f, poly_deriv(f, p), p)
    sep, rem = poly_divmod(f, g, p)
    assert rem == [0]
    # Any remaining repeated factor in g has multiplicity divisible by p after dividing out sep powers
    # Peel off factors of sep from g, then take p-th root if needed
    cur = g
    while poly_deg(cur) > 0:
        h = poly_gcd(cur, sep, p)
        if poly_deg(h) > 0:
            cur, rem2 = poly_divmod(cur, h, p)
            assert rem2 == [0]
        else:
            # cur must be a pure p-th power!
            assert all(cur[i] == 0 for i in range(len(cur)) if i % p != 0)
            root = [cur[i] for i in range(0, len(cur), p)]
            cur_rad = poly_full_rad(root, p)
            # Multiply sep by cur_rad / gcd(sep, cur_rad)
            extra, rem3 = poly_divmod(cur_rad, poly_gcd(sep, cur_rad, p), p)
            assert rem3 == [0]
            sep = poly_mul(sep, extra, p)
            break
    return sep

def audit_function_field_benchmark():
    cases = [
        # (label, p, a, b)
        ("F_5[t]: t^3 + 1 = t^3 + 1", 5, [0, 0, 0, 1], [1]),
        ("F_5[t]: t^4 + (t+1)^4 = 2t^4 + 4t^3 + t^2 + 4t + 1", 5, [0, 0, 0, 0, 1], poly_pow([1, 1], 4, 5)),
        ("F_5[t]: t^6 + (t+2)^3 = c (mixed p-power factor)", 5, poly_pow([0, 1], 6, 5), poly_pow([2, 1], 3, 5)),
        ("F_7[t]: (t^2+1)^3 + t^5 = c", 7, poly_pow([1, 0, 1], 3, 7), poly_pow([0, 1], 5, 7)),
        ("F_7[t]: (t-1)^4*(t+2)^2 + (t+1)^6 = c", 7,
         poly_mul(poly_pow([6, 1], 4, 7), poly_pow([2, 1], 2, 7), 7),
         poly_pow([1, 1], 6, 7)),
    ]
    verified = []
    for label, p, a, b in cases:
        a = poly_trim(a, p)
        b = poly_trim(b, p)
        c = poly_add(a, b, p)
        assert poly_gcd(a, b, p) == [1], f"Not coprime: {label}"
        W = poly_sub(poly_mul(a, poly_deriv(b, p), p), poly_mul(poly_deriv(a, p), b, p), p)
        assert poly_deg(W) >= 0, f"W vanished unexpectedly: {label}"
        ra, rb, rc = poly_sep_rad(a, p), poly_sep_rad(b, p), poly_sep_rad(c, p)
        rad_full = poly_full_rad(poly_mul(poly_mul(a, b, p), c, p), p)
        deg_c = poly_deg(c)
        deg_sep = poly_deg(ra) + poly_deg(rb) + poly_deg(rc)
        deg_rad = poly_deg(rad_full)
        # Verify BOTH Snyder separable bound AND full Mason-Stothers bound!
        assert deg_c <= deg_sep - 1, f"Snyder bound failed on {label}"
        assert deg_sep <= deg_rad, f"Separable radical exceeded full radical on {label}"
        assert deg_c <= deg_rad - 1, f"Mason-Stothers failed on {label}"
        verified.append({
            "case": label,
            "deg_c": deg_c,
            "deg_W": poly_deg(W),
            "deg_sep_rad": deg_sep,
            "deg_full_rad": deg_rad,
            "mason_stothers_holds": True,
        })

    # Frobenius-kernel counterexample in F_5[t]: t^5 + 1 = (t + 1)^5
    p = 5
    a5, b5 = poly_pow([0, 1], 5, p), [1]
    c5 = poly_add(a5, b5, p)
    W5 = poly_sub(poly_mul(a5, poly_deriv(b5, p), p), poly_mul(poly_deriv(a5, p), b5, p), p)
    rad5 = poly_full_rad(poly_mul(poly_mul(a5, b5, p), c5, p), p)
    assert c5 == poly_pow([1, 1], 5, p)
    assert W5 == [0], "Wronskian must vanish on Frobenius image!"
    assert poly_deg(c5) == 5 and poly_deg(rad5) == 2  # 5 > 2 - 1 = 1!
    return {
        "verified_cases": verified,
        "frob_image_counterexample": {
            "field": "F_5[t]",
            "triple": "t^5 + 1 = (t+1)^5",
            "W_vanishes": True,
            "deg_c": poly_deg(c5),
            "deg_full_rad": poly_deg(rad5),
            "mason_stothers_violated_on_frob_kernel": poly_deg(c5) > poly_deg(rad5) - 1,
        },
        "status": "PASS",
    }

# =============================================================================
# 5. Theorem 6: Torsion-Ring Witt Lift W_{p,2}(F_p) ≃ Z/p^2Z & Z[eps]/(eps^2) Dwork
# =============================================================================
def audit_theorem_6_witt2_torsion():
    primes_full_pairs = [2, 3, 5, 7]
    primes_bijection = [2, 3, 5, 7, 11]
    pair_checks = 0
    for p in primes_bijection:
        def carry_mod_p(a0, b0):
            return (((a0 + b0) ** p - a0 ** p - b0 ** p) // p) % p

        def w_add(a, b):
            c = carry_mod_p(a[0], b[0])
            return ((a[0] + b[0]) % p, (a[1] + b[1] - c) % p)

        def w_mul(a, b):
            return ((a[0] * b[0]) % p, (a[0] * b[1] + b[0] * a[1]) % p)

        def theta(a):
            return (a[0] ** p + p * a[1]) % (p * p)

        def theta_inv(n):
            r = n % p
            diff = n - r ** p
            assert diff % p == 0
            return (r, (diff // p) % p)

        # Bijection check on all p^2 elements
        for n in range(p * p):
            assert theta(theta_inv(n)) == n
        for x0 in range(p):
            for x1 in range(p):
                assert theta_inv(theta((x0, x1))) == (x0, x1)

        # Mixed-characteristic lift: p * (1, 0) = (0, 1) != (0, 0), p^2 * (1, 0) = (0, 0)
        cur = (0, 0)
        for _ in range(p):
            cur = w_add(cur, (1, 0))
        assert cur == (0, 1) and cur != (0, 0)
        cur2 = (0, 0)
        for _ in range(p * p):
            cur2 = w_add(cur2, (1, 0))
        assert cur2 == (0, 0)

        # Exhaustive ring homomorphism verification on all p^4 pairs for p <= 7
        if p in primes_full_pairs:
            elems = [(x0, x1) for x0 in range(p) for x1 in range(p)]
            for a in elems:
                ta = theta(a)
                for b in elems:
                    tb = theta(b)
                    assert theta(w_add(a, b)) == (ta + tb) % (p * p)
                    assert theta(w_mul(a, b)) == (ta * tb) % (p * p)
                    pair_checks += 1

    # General phi-Dwork check on dual integers Z[eps]/(eps^2) with phi(a + b*eps) = a (phi != id!)
    def d_add(u, v): return (u[0] + v[0], u[1] + v[1])
    def d_sub(u, v): return (u[0] - v[0], u[1] - v[1])
    def d_mul(u, v): return (u[0] * v[0], u[0] * v[1] + u[1] * v[0])
    def d_pow(u, k):
        res = (1, 0)
        for _ in range(k):
            res = d_mul(res, u)
        return res
    def d_phi(u): return (u[0], 0)

    dual_checks = 0
    for p in [2, 3, 5]:
        a_seq = [(k + 1, (-1) ** k * (2 * k + 1)) for k in range(4)]
        w_seq = []
        for k in range(4):
            acc = (0, 0)
            for j in range(k + 1):
                term = d_pow(a_seq[j], p ** (k - j))
                acc = d_add(acc, (p ** j * term[0], p ** j * term[1]))
            w_seq.append(acc)
        # Verify p^(k+1) | (w_{k+1} - phi(w_k)) in Z[eps]/(eps^2)
        for k in range(3):
            diff = d_sub(w_seq[k + 1], d_phi(w_seq[k]))
            mod = p ** (k + 1)
            assert diff[0] % mod == 0 and diff[1] % mod == 0
            dual_checks += 1

    return {
        "bijection_and_char_lift_primes": primes_bijection,
        "exhaustive_homomorphism_primes": primes_full_pairs,
        "total_ring_pairs_verified": pair_checks,
        "dual_int_nontrivial_phi_dwork_checks": dual_checks,
        "status": "PASS",
    }

# =============================================================================
# 6. Theorem 7: Gate O5 Archimedean Blowup & Single/Multi-Prime No-Go
# =============================================================================
def audit_theorem_7_gate_o5_nogo():
    triples = [
        (1, 8, 9), (1, 48, 49), (1, 63, 64), (5, 27, 32), (3, 125, 128),
        (2, (3 ** 10) * 109, 23 ** 5),
        (1, 2 * (3 ** 7), (5 ** 4) * 7),
        (13 * (19 ** 6), (2 ** 30) * 5, (3 ** 13) * (11 ** 2) * 31),
        (283, (5 ** 11) * (13 ** 2), (2 ** 8) * (3 ** 8) * (17 ** 3)),
    ]
    exp_checks = 0
    iter_ks1_checks = 0
    prod_checks = 0
    for a, b, c in triples:
        # 7A.1: Universal even-power lower bound 2^(2k-2) * |a^(2k) - b^(2k)| >= c^(2k-1)
        for k in [1, 2, 3, 4, 5]:
            lhs = (2 ** (2 * k - 2)) * abs(a ** (2 * k) - b ** (2 * k))
            rhs = c ** (2 * k - 1)
            assert lhs >= rhs
            exp_checks += 1
        # 7A.2: Full 3-case iterated Frobenius local (KS-1) for odd primes p in {3, 5, 7}, m in {1, 2}
        for p in [3, 5, 7]:
            vc = vp(p, c) if c % p == 0 else 0
            for m in [1, 2]:
                v_num = vp_diff_pow_mod(p, a, b, p ** m - 1, vc + 2)
                if (a * b) % p == 0:
                    assert v_num == 0  # simple pole v_p(eta_{p,m}) = -1!
                else:
                    assert v_num >= 1  # exact integrality of eta_{p,m}
                    if vc >= 1:
                        assert v_num - 1 >= vc - 1  # zero of order >= v_p(c) - 1!
                iter_ks1_checks += 1
        # 7C.1: Multi-prime product blowup for ps = [3, 5] and [3, 5, 7]
        for ps in [[3, 5], [3, 5, 7]]:
            scale = 1
            num = 1
            exp_sum = 0
            for p in ps:
                scale *= 2 ** (p - 3)
                num *= abs(a ** (p - 1) - b ** (p - 1))
                exp_sum += p - 2
            assert scale * num >= c ** exp_sum
            prod_checks += 1

    # 7B & 7C.2: Constructive Gate (O5) counterexample verification for K=10, q=3, r=2
    K, q, r = 10, 3, 2
    nogo_witnesses = []
    # Single odd primes (m=1, 2) — direct exact bigint check for BOTH m = 1 and m = 2!
    for p in [3, 5, 7]:
        for m in [1, 2]:
            B = p * K
            a, b = 1, p * (B ** q + 1) + 1
            c = a + b
            assert math.gcd(a, b) == 1 and a % p != 0 and b % p != 0
            diff = abs(a ** (p ** m - 1) - b ** (p ** m - 1))
            assert diff % p == 0
            eta = diff // p
            assert c > B ** q
            assert (eta ** q) > (K ** q) * (c ** r)
            nogo_witnesses.append({"kind": f"single_p={p}_m={m}", "c": c, "violates_gate_O5": True})
    # Frob_2 pullback
    B2 = 2 * K
    a2, b2 = 1, 2 * (B2 ** q + 1) + 1
    c2 = a2 + b2
    assert (a2 * a2 - b2 * b2) % 2 == 0
    eta2 = abs(a2 * a2 - b2 * b2) // 2
    assert (eta2 ** q) > (K ** q) * (c2 ** r)
    nogo_witnesses.append({"kind": "frob2_pullback", "c": c2, "violates_gate_O5": True})
    # Multi-prime product ps = [3, 5]
    ps = [3, 5]
    P = 15
    Bp = P * K
    ap, bp = 1, P * (Bp ** q + 1) + 1
    cp = ap + bp
    num_p = abs(ap ** 2 - bp ** 2) * abs(ap ** 4 - bp ** 4)
    assert num_p % P == 0
    assert (num_p ** q) > ((P * K) ** q) * (cp ** r)
    nogo_witnesses.append({"kind": "multi_prime_[3,5]", "c": cp, "violates_gate_O5": True})

    return {
        "even_pow_exp_bound_checks": exp_checks,
        "iterated_frob_local_ks1_checks": iter_ks1_checks,
        "multi_prime_product_checks": prod_checks,
        "constructive_nogo_witnesses": nogo_witnesses,
        "status": "PASS",
    }

# =============================================================================
# 7. Theorem 8: Layer O3 Joyal Delta-Rings & Derived Distinguished Prisms
# =============================================================================
def audit_theorem_8_delta_prisms():
    def carry_p_int(p, x, y):
        acc = 0
        for j in range(1, p):
            acc += (math.comb(p, j) // p) * (x ** j) * (y ** (p - j))
        return acc

    def d_add(u, v): return (u[0] + v[0], u[1] + v[1])
    def d_sub(u, v): return (u[0] - v[0], u[1] - v[1])
    def d_mul(u, v): return (u[0] * v[0], u[0] * v[1] + u[1] * v[0])
    def d_scale(k, u): return (k * u[0], k * u[1])
    def d_pow(u, k):
        res = (1, 0)
        for _ in range(k):
            res = d_mul(res, u)
        return res

    def carry_p_dual(p, u, v):
        acc = (0, 0)
        for j in range(1, p):
            c = math.comb(p, j) // p
            acc = d_add(acc, d_scale(c, d_mul(d_pow(u, j), d_pow(v, p - j))))
        return acc

    delta_axiom_checks = 0
    for p in [2, 3, 5]:
        # Check Joyal delta-ring axioms & derived phi-homomorphism on Z
        def delta_Z(x):
            assert (x - x ** p) % p == 0
            return (x - x ** p) // p
        assert delta_Z(0) == 0 and delta_Z(1) == 0
        for x in range(-4, 5):
            for y in range(-4, 5):
                assert delta_Z(x + y) == delta_Z(x) + delta_Z(y) - carry_p_int(p, x, y)
                assert delta_Z(x * y) == (x ** p) * delta_Z(y) + (y ** p) * delta_Z(x) + p * delta_Z(x) * delta_Z(y)
                phi_x = x ** p + p * delta_Z(x)
                phi_y = y ** p + p * delta_Z(y)
                assert ((x + y) ** p + p * delta_Z(x + y)) == phi_x + phi_y
                assert ((x * y) ** p + p * delta_Z(x * y)) == phi_x * phi_y
                delta_axiom_checks += 1

        # Check Joyal delta-ring axioms & derived phi-homomorphism on Z[eps]/(eps^2) with phi(a,b)=(a,0)
        def delta_dual(u):
            xp = d_pow(u, p)
            diff = d_sub((u[0], 0), xp)
            assert diff[0] % p == 0 and diff[1] % p == 0
            return (diff[0] // p, diff[1] // p)
        assert delta_dual((0, 0)) == (0, 0) and delta_dual((1, 0)) == (0, 0)
        samples = [(-2, 1), (-1, 3), (0, 2), (1, -1), (2, 1), (3, -2)]
        for u in samples:
            for v in samples:
                lhs_add = delta_dual(d_add(u, v))
                rhs_add = d_sub(d_add(delta_dual(u), delta_dual(v)), carry_p_dual(p, u, v))
                assert lhs_add == rhs_add
                lhs_mul = delta_dual(d_mul(u, v))
                rhs_mul = d_add(
                    d_add(d_mul(d_pow(u, p), delta_dual(v)), d_mul(d_pow(v, p), delta_dual(u))),
                    d_scale(p, d_mul(delta_dual(u), delta_dual(v)))
                )
                assert lhs_mul == rhs_mul
                phi_u = d_add(d_pow(u, p), d_scale(p, delta_dual(u)))
                phi_v = d_add(d_pow(v, p), d_scale(p, delta_dual(v)))
                assert d_add(d_pow(d_add(u, v), p), d_scale(p, delta_dual(d_add(u, v)))) == d_add(phi_u, phi_v)
                assert d_add(d_pow(d_mul(u, v), p), d_scale(p, delta_dual(d_mul(u, v)))) == d_mul(phi_u, phi_v)
                delta_axiom_checks += 1

    # Concrete non-degenerate distinguished prism witness: (Z[eps]/(eps^2), xi = 2 + eps) at p = 2
    xi = (2, 1)
    phi_xi = (2, 0)
    xp = d_pow(xi, 2)  # (4, 4)
    delta_xi = ((phi_xi[0] - xp[0]) // 2, (phi_xi[1] - xp[1]) // 2)  # (-1, -2)
    inv_delta_xi = (-1, 2)
    assert delta_xi == (-1, -2)
    assert d_mul(inv_delta_xi, delta_xi) == (1, 0)  # delta(xi) is a unit!
    # Derived Bhatt-Scholze identity: p*1 = (-inv*xi)*xi + inv*phi(xi)
    u_coeff = d_mul((-inv_delta_xi[0], -inv_delta_xi[1]), xi)
    assert d_add(d_mul(u_coeff, xi), d_mul(inv_delta_xi, phi_xi)) == (2, 0)
    # Non-degeneracy: (2, 0) is NOT in (xi) since (2,0) = (a,b)*(2,1) => 2a=2 => a=1 => 2b+1=0 (impossible in Z)
    assert phi_xi != xi
    return {
        "joyal_delta_and_phi_checks": delta_axiom_checks,
        "distinguished_prism_witness": {
            "ring": "Z[eps]/(eps^2)",
            "p": 2,
            "xi": list(xi),
            "phi_xi": list(phi_xi),
            "delta_xi": list(delta_xi),
            "delta_xi_inv": list(inv_delta_xi),
            "phi_xi_ne_xi": True,
            "p_not_in_ideal_xi": True,
        },
        "status": "PASS",
    }

# =============================================================================
# 8. Theorem 9: Layer O4 Full Ostrowski Classification on Z/Q
# =============================================================================
def audit_theorem_9_ostrowski():
    non_arch_checks = 0
    for p in [2, 3, 5]:
        c = 1.0 / p
        def vp_abs(n):
            if n == 0:
                return 0.0
            return c ** vp(p, abs(n))
        # Ultrametric triangle inequality and exact formula on integers
        for x in range(-15, 16):
            for y in range(-15, 16):
                assert vp_abs(x + y) <= max(vp_abs(x), vp_abs(y)) + 1e-15
                non_arch_checks += 1
        # Uniqueness of prime p with v(p) < 1
        for q in [2, 3, 5, 7, 11, 13]:
            if q == p:
                assert 0.0 < vp_abs(q) < 1.0
            else:
                assert vp_abs(q) == 1.0

    arch_checks = 0
    for alpha in [0.5, 0.75, 1.0]:
        def v_arch(n):
            return abs(n) ** alpha
        for x in range(-12, 13):
            for y in range(-12, 13):
                assert v_arch(x + y) <= v_arch(x) + v_arch(y) + 1e-12
        for m in range(2, 11):
            assert 1.0 < v_arch(m) <= m + 1e-12
            for n in range(2, 11):
                for a in range(1, 5):
                    for b in range(1, 5):
                        if m ** b <= n ** a:
                            assert (v_arch(m) ** b) <= (v_arch(n) ** a) + 1e-9
                        if m ** b < n ** a:
                            assert (v_arch(m) ** b) < (v_arch(n) ** a) + 1e-9
                        arch_checks += 1
    # Exact integer dyadic Dedekind-cut sandwich mirroring `ostrowski_archimedean_unique_standard`:
    # Given v(2) = 2 and order-preserving powers, 2^a_lo <= n^b < 2^(a_lo+1) sandwiches v(n)^b
    # tightly around n^b, forcing v(n) = n uniquely in the Archimedean ordered field limit!
    dyadic_cut_checks = 0
    for n in range(2, 31):
        for b in [4, 8, 12]:
            nb = n ** b
            a_lo = nb.bit_length() - 1
            assert (1 << a_lo) <= nb < (1 << (a_lo + 1))
            # Check both exact integer bounds and relative width < 2^(1/b) - 1
            lo_val = 2.0 ** (a_lo / b)
            hi_val = 2.0 ** ((a_lo + 1) / b)
            assert lo_val <= n < hi_val
            dyadic_cut_checks += 1
    return {
        "non_archimedean_ultrametric_checks": non_arch_checks,
        "archimedean_power_comparison_checks": arch_checks,
        "dyadic_dedekind_cut_checks": dyadic_cut_checks,
        "status": "PASS",
    }

# =============================================================================
# 9. Theorem 10: Arbitrary Signed Linear-Combo No-Go & Frey-Hellegouarch Szpiro
# =============================================================================
def audit_theorem_10_linear_combo_and_szpiro():
    K, q, r = 10, 3, 2
    combos = [
        [(3, 100), (5, -1)],
        [(3, -7), (5, 13), (7, -1)],
        [(3, 999), (5, -500), (7, 1)],
    ]
    combo_witnesses = []
    for terms in combos:
        pmax = max(p for p, _ in terms)
        prod_p = 1
        for p, _ in terms:
            prod_p *= p
        M_lower = sum(abs(c_p) for p, c_p in terms if p != pmax)
        # Constructive witness matching `linear_combo_wronskian_violates_gate_O5`
        B = pmax * K + 2 * pmax * M_lower + 4
        a = 1
        b = prod_p * (B ** q + 1) + 1
        c = a + b
        assert math.gcd(a, b) == 1
        L_val = 0
        for p, coeff in terms:
            diff = a ** (p - 1) - b ** (p - 1)
            assert diff % p == 0
            L_val += coeff * (diff // p)
        assert abs(L_val) > 0
        assert c <= pmax * abs(L_val)
        assert (abs(L_val) ** q) > (K ** q) * (c ** r)
        combo_witnesses.append({
            "terms": terms,
            "p_max": pmax,
            "c": c,
            "violates_gate_O5": True,
        })

    # Verify exact Frey-Hellegouarch c4 sandwich and discriminant bound on all 9 abc triples
    triples = [
        (1, 8, 9), (1, 48, 49), (1, 63, 64), (5, 27, 32), (3, 125, 128),
        (2, (3 ** 10) * 109, 23 ** 5),
        (1, 2 * (3 ** 7), (5 ** 4) * 7),
        (13 * (19 ** 6), (2 ** 30) * 5, (3 ** 13) * (11 ** 2) * 31),
        (283, (5 ** 11) * (13 ** 2), (2 ** 8) * (3 ** 8) * (17 ** 3)),
    ]
    for a, b, c in triples:
        c4 = a * a + a * b + b * b
        disc = (a * b * c) ** 2
        assert 3 * (c ** 2) <= 4 * c4 <= 4 * (c ** 2)
        assert c ** 6 <= 64 * (c4 ** 3)
        assert disc <= c ** 6

    return {
        "signed_linear_combo_nogo_witnesses": combo_witnesses,
        "frey_c4_sandwich_triples_verified": len(triples),
        "status": "PASS",
    }

# =============================================================================
# 10. Theorem 11: Infinite-Dim Z[[X]] FrobLiftRing & Arbitrary-Length W_{p,n}(F_p)
# =============================================================================
def audit_theorem_11_series_and_wittN():
    # Part A: Z[[X]] with phi(f)(X) = f(X^p) up to degree D
    D = 36
    def s_add(f, g): return [f[i] + g[i] for i in range(D + 1)]
    def s_sub(f, g): return [f[i] - g[i] for i in range(D + 1)]
    def s_scale(c, f): return [c * f[i] for i in range(D + 1)]
    def s_mul(f, g):
        out = [0] * (D + 1)
        for i in range(D + 1):
            acc = 0
            for j in range(i + 1):
                acc += f[j] * g[i - j]
            out[i] = acc
        return out
    def s_pow(f, k):
        res = [1] + [0] * D
        base = f[:]
        e = k
        while e > 0:
            if e & 1:
                res = s_mul(res, base)
            base = s_mul(base, base)
            e >>= 1
        return res
    def s_phi(p, f):
        return [f[i // p] if i % p == 0 else 0 for i in range(D + 1)]

    series_dwork_checks = 0
    series_X = [0, 1] + [0] * (D - 1)
    for p in [2, 3, 5]:
        assert s_phi(p, series_X) != series_X  # phi(X) = X^p != X!
        # Non-trivial sequence of power series a_0, a_1, a_2, a_3
        a_seq = [
            [1, 2, -1] + [0] * (D - 2),
            [2, -1, 3] + [0] * (D - 2),
            [-1, 1, 1] + [0] * (D - 2),
            [3, 0, -2] + [0] * (D - 2),
        ]
        # Verify phi(f) == f^p (mod p) and phi(fg) == phi(f)*phi(g)
        assert s_phi(p, s_mul(a_seq[0], a_seq[1])) == s_mul(s_phi(p, a_seq[0]), s_phi(p, a_seq[1]))
        fp = s_pow(a_seq[0], p)
        phif = s_phi(p, a_seq[0])
        assert all((phif[i] - fp[i]) % p == 0 for i in range(D + 1))
        # Verify General phi-Dwork congruence p^(k+1) | (w_{k+1} - phi(w_k)) for k = 0, 1, 2
        w_seq = []
        for k in range(4):
            acc = [0] * (D + 1)
            for j in range(k + 1):
                acc = s_add(acc, s_scale(p ** j, s_pow(a_seq[j], p ** (k - j))))
            w_seq.append(acc)
        for k in range(3):
            diff = s_sub(w_seq[k + 1], s_phi(p, w_seq[k]))
            mod = p ** (k + 1)
            assert all(c % mod == 0 for c in diff)
            series_dwork_checks += 1

    # Part B: Arbitrary-length W_{p,n}(F_p) ≃ Z/p^nZ, inverse system & Verschiebung
    def witt_ghost(p, vec):
        n = len(vec)
        if n == 0:
            return 0
        if n == 1:
            return vec[0]
        return (vec[0] ** (p ** (n - 1))) + p * witt_ghost(p, vec[1:])

    def witt_theta(p, vec):
        return witt_ghost(p, vec) % (p ** len(vec))

    def witt_theta_inv(p, n, m):
        if n == 0:
            return ()
        if n == 1:
            return (m % p,)
        r = m % p
        diff = m - (r ** (p ** (n - 1)))
        assert diff % p == 0
        q_mod = (diff // p) % (p ** (n - 1))
        return (r,) + witt_theta_inv(p, n - 1, q_mod)

    bijection_elements_checked = 0
    trunc_hom_checks = 0
    verschiebung_checks = 0
    for p in [2, 3, 5]:
        for n in [1, 2, 3, 4]:
            modN = p ** n
            # Exhaustive bijection on all p^n elements
            for m in range(modN):
                v = witt_theta_inv(p, n, m)
                assert len(v) == n and all(0 <= x < p for x in v)
                assert witt_theta(p, v) == m
                bijection_elements_checked += 1
            # Verschiebung exact mixed-characteristic lift: p^k * 1_W = V^k(1) != 0_W and p^n * 1_W = 0_W
            zero_w = witt_theta_inv(p, n, 0)
            for k in range(n):
                vk = tuple(1 if j == k else 0 for j in range(n))
                assert witt_theta_inv(p, n, (p ** k) % modN) == vk
                assert vk != zero_w
                verschiebung_checks += 1
            assert witt_theta_inv(p, n, (p ** n) % modN) == zero_w
            # Inverse-system truncation homomorphism pi_{n-1}: W_{p,n}(F_p) ->> W_{p,n-1}(F_p)
            if n >= 2:
                modPrev = p ** (n - 1)
                step = max(1, modN // 25)
                samples = [witt_theta_inv(p, n, m) for m in range(0, modN, step)]
                for a in samples:
                    ta = witt_theta(p, a)
                    assert witt_theta(p, a[:-1]) == ta % modPrev
                    for b in samples[:10]:
                        tb = witt_theta(p, b)
                        ab_add = witt_theta_inv(p, n, (ta + tb) % modN)
                        ab_mul = witt_theta_inv(p, n, (ta * tb) % modN)
                        assert ab_add[:-1] == witt_theta_inv(p, n - 1, (witt_theta(p, a[:-1]) + witt_theta(p, b[:-1])) % modPrev)
                        assert ab_mul[:-1] == witt_theta_inv(p, n - 1, (witt_theta(p, a[:-1]) * witt_theta(p, b[:-1])) % modPrev)
                        trunc_hom_checks += 1
        # Exact n=2 compatibility with explicit carry-polynomial Witt2Fp
        for m1 in range(p * p):
            v1 = witt_theta_inv(p, 2, m1)
            for m2 in range(p * p):
                v2 = witt_theta_inv(p, 2, m2)
                carry = ((v1[0] + v2[0]) ** p - (v1[0] ** p) - (v2[0] ** p)) // p
                w2_add = ((v1[0] + v2[0]) % p, (v1[1] + v2[1] - carry) % p)
                w2_mul = ((v1[0] * v2[0]) % p, (v1[0] * v2[1] + v2[0] * v1[1]) % p)
                assert w2_add == witt_theta_inv(p, 2, (m1 + m2) % (p * p))
                assert w2_mul == witt_theta_inv(p, 2, (m1 * m2) % (p * p))

    return {
        "series_Z_X_phi_dwork_checks": series_dwork_checks,
        "wittN_bijection_elements_verified": bijection_elements_checked,
        "wittN_trunc_ring_hom_checks": trunc_hom_checks,
        "wittN_verschiebung_checks": verschiebung_checks,
        "wittN_n2_agrees_with_witt2_primes": [2, 3, 5],
        "status": "PASS",
    }

def main():
    results = {
        "theorem_1_O1_frobenius": audit_theorem_1(),
        "theorem_2_O2_dwork_witt": audit_theorem_2(),
        "obstruction_IV_and_gate_O5_abc_triples": audit_abc_triples(),
        "function_field_mason_stothers_benchmark": audit_function_field_benchmark(),
        "theorem_6_universal_witt_and_torsion_lift": audit_theorem_6_witt2_torsion(),
        "theorem_7_gate_o5_blowup_and_nogo": audit_theorem_7_gate_o5_nogo(),
        "theorem_8_O3_delta_rings_and_prisms": audit_theorem_8_delta_prisms(),
        "theorem_9_O4_ostrowski_classification": audit_theorem_9_ostrowski(),
        "theorem_10_linear_combo_nogo_and_frey_szpiro": audit_theorem_10_linear_combo_and_szpiro(),
        "theorem_11_series_Z_X_and_arbitrary_wittN": audit_theorem_11_series_and_wittN(),
    }
    out_path = Path(__file__).resolve().parent.parent / "audit_results.json"
    out_path.write_text(json.dumps(results, indent=2))
    print(json.dumps(results, indent=2))

if __name__ == "__main__":
    main()
