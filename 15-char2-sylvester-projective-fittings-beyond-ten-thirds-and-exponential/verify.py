#!/usr/bin/env python3
"""Exact verification of every finite claim in the accompanying paper.

Usage:   python3 -B -W error verify.py

Pure Python 3 standard library.  All arithmetic is exact: integers,
fractions.Fraction, and finite fields.  An abstract-syntax-tree audit at the
start rejects float and complex literals, true division with the slash
operator, the names float and complex, negative constant exponents, and every
attribute of the math module other than comb, gcd and isqrt.
"""

import ast
import sys
import time
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

# ---------------------------------------------------------------------------
# 0. Zero-float self-audit
# ---------------------------------------------------------------------------

ALLOWED_IMPORTS = {'ast', 'sys', 'time', 'fractions', 'itertools', 'math'}
ALLOWED_MATH = {'comb', 'gcd', 'isqrt'}
BANNED_NAMES = {'float', 'complex', 'eval', 'exec', 'compile', '__import__'}
EXACT_CONSTANT_TYPES = (int, str, bytes, bool, type(None))


def zero_float_violations(source):
    """Return a list of violations of the exact-arithmetic policy."""
    bad = []
    tree = ast.parse(source)
    for node in ast.walk(tree):
        line = getattr(node, 'lineno', 0)
        if isinstance(node, ast.Constant):
            if not isinstance(node.value, EXACT_CONSTANT_TYPES):
                bad.append((line, 'non-exact literal'))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append((line, 'true division'))
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            bad.append((line, 'true division'))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            right = node.right
            if isinstance(right, ast.UnaryOp) and isinstance(right.op, ast.USub):
                bad.append((line, 'negative exponent'))
        elif isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            bad.append((line, 'banned name ' + node.id))
        elif isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name) and node.value.id == 'math':
                if node.attr not in ALLOWED_MATH:
                    bad.append((line, 'math.' + node.attr))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split('.')[0] not in ALLOWED_IMPORTS:
                    bad.append((line, 'import ' + alias.name))
        elif isinstance(node, ast.ImportFrom):
            module = (node.module or '').split('.')[0]
            if module not in ALLOWED_IMPORTS:
                bad.append((line, 'import from ' + module))
            if module == 'math':
                for alias in node.names:
                    if alias.name not in ALLOWED_MATH:
                        bad.append((line, 'math.' + alias.name))
    return bad


def self_audit():
    with open(__file__, 'r', encoding='utf-8') as handle:
        source = handle.read()
    violations = zero_float_violations(source)
    assert not violations, violations
    # Negative controls: each snippet must be rejected.
    controls = ['x = 0' + '.5', 'y = 1 ' + '/ 2', 'z = 1e' + '-3', 'w = 2j',
                'import ma' + 'th\nv = math.s' + 'qrt(2)', 'u = flo' + 'at(3)',
                'from math import lo' + 'g', 't = 2 ** -1', 'import num' + 'py',
                's = 1\ns /= 2']
    for snippet in controls:
        assert zero_float_violations(snippet), snippet
    print('[audit] zero-float AST audit passed; %d negative controls rejected'
          % len(controls))


# ---------------------------------------------------------------------------
# Small exact helpers
# ---------------------------------------------------------------------------

def frac(a, b=1):
    return Fraction(a, b)


def poly_mul_trunc(p, q, n):
    """Product of integer coefficient lists, truncated below degree n."""
    out = [0] * min(n, len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0 or i >= n:
            continue
        for j, b in enumerate(q):
            if i + j >= n:
                break
            out[i + j] += a * b
    return out


def poly_pow_trunc(p, e, n):
    out = [1]
    for _ in range(e):
        out = poly_mul_trunc(out, p, n)
    return out


def coeff(p, i):
    return p[i] if 0 <= i < len(p) else 0


def exp_lower(x, terms):
    """Lower bound for exp(x), x >= 0 rational: partial sum of the series."""
    total = Fraction(0)
    term = Fraction(1)
    for k in range(terms + 1):
        if k:
            term = Fraction(term * x, k)
        total += term
    return total


def log_lower(w):
    """Rational lower bound for the natural logarithm of a positive rational w.

    With u = (w-1)/(w+1), log w = 2(u + u^3/3 + ...), and the tail after the
    u^9 term has absolute value at most |u|^11/(11(1-u^2)).
    """
    w = Fraction(w)
    assert w > 0
    u = Fraction(w - 1, w + 1)
    head = sum(Fraction(u ** i, i) for i in (1, 3, 5, 7, 9))
    tail = Fraction(abs(u) ** 11, 11 * (1 - u * u))
    return 2 * (head - tail)


# ---------------------------------------------------------------------------
# Exponential section: the integer mask, finite range and analytic tail
# ---------------------------------------------------------------------------

C_EXP = (0, 1, 3, 6, 10, 15, 21)
G_EXP = (0, 1, 3, 4, 8, 9, 11)
C_POLY = [1 if i in C_EXP else 0 for i in range(22)]
G_POLY = [1 if i in G_EXP else 0 for i in range(12)]
Q_C = {0: 1, 1: -1}                    # 1 - z
Q_G = {0: 1, 1: -1, 5: -1, 6: 1}       # (1 - z)(1 - z^5)


def band_a(D):
    """Least power of two a (1 allowed) with a >= 93(D-3)/250."""
    a = 1
    while 250 * a < 93 * (D - 3):
        a *= 2
    return a


class Window:
    """Top coefficients of F^D and of P = F^D/Q at a fixed target index h.

    f[j] = [z^j]F^D and P[j] = [z^j]F^D/Q are stored for j in
    [h-k+1, h] and [h-k-l+1, h] respectively (k = deg F, l = deg Q).
    The step D -> D+1 first extends both windows k places downward using
    the derivative identity sum_u (j-(D+1)u) f_{j-u} = 0 and f = QP, then
    multiplies by F.  Every division is exact and is checked.
    """

    def __init__(self, exps, q, h, D0):
        self.exps = exps
        self.q = q
        self.k = max(exps)
        self.l = max(q)
        self.h = h
        self.D = D0
        k, l = self.k, self.l
        assert (D0 + 1) * k > h
        f = [0] * (h + 1)
        f[0] = 1
        for j in range(1, h + 1):
            s = 0
            for u in exps:
                if u and j - u >= 0:
                    s += (j - (D0 + 1) * u) * f[j - u]
            assert s % j == 0
            f[j] = -s // j
        P = [0] * (h + 1)
        for j in range(h + 1):
            s = f[j]
            for v, qv in q.items():
                if v and j - v >= 0:
                    s -= qv * P[j - v]
            P[j] = s
        self.f = {j: (f[j] if j >= 0 else 0) for j in range(h - k + 1, h + 1)}
        self.P = {j: (P[j] if j >= 0 else 0)
                  for j in range(h - k - l + 1, h + 1)}

    def step(self):
        k, l, h, D = self.k, self.l, self.h, self.D
        f, P, exps, q = self.f, self.P, self.exps, self.q
        ql = q[l]
        for j in range(h, h - k, -1):
            lo = j - k
            if lo < 0:
                f[lo] = 0
            else:
                s = 0
                for u in exps:
                    if u != k:
                        s += (j - (D + 1) * u) * f[j - u]
                den = j - (D + 1) * k
                assert den != 0 and s % den == 0
                f[lo] = -s // den
            low = j - k - l
            if low < 0:
                P[low] = 0
            else:
                s = f[lo]
                for v, qv in q.items():
                    if v != l:
                        s -= qv * P[lo - v]
                assert s % ql == 0
                P[low] = s // ql
        nf = {}
        for j in range(h - k + 1, h + 1):
            nf[j] = sum(f[j - u] for u in exps)
        nP = {}
        for j in range(h - k - l + 1, h + 1):
            nP[j] = sum(P[j - u] for u in exps)
        self.f, self.P, self.D = nf, nP, D + 1


def mask_terms_direct(D, a):
    """Interior count, boundary pieces and U_D(a) by direct multiplication."""
    n = 2 * a + 1
    powers = [[1]]
    for _ in range(D):
        powers.append(poly_mul_trunc(powers[-1], C_POLY, n))
    interior = sum(coeff(powers[D], j) for j in range(2 * a))
    pieces = [sum(coeff(powers[e], 2 * a - u) for u in (3, 10, 21))
              for e in range(D + 1)]
    g = poly_pow_trunc(G_POLY, D, a)

    def W(m):
        return 1 + (1 if m >= 2 else 0) + m // 5

    U = sum(W(a - h) * coeff(g, h) for h in range(a))
    return interior, pieces, U


def check_window_against_direct():
    for a in (1, 2, 4, 8, 16, 32, 64):
        for D in range(max(1, (2 * a - 1) // 21), 32):
            interior, pieces, U = mask_terms_direct(D, a)
            h = 2 * a - 1
            if (h // 21 + 1) * 21 > h and D >= h // 21:
                w = Window(C_EXP, Q_C, h, h // 21)
                while w.D < D:
                    w.step()
                assert w.P[h] == interior
                assert sum(w.f[2 * a - u] for u in (3, 10, 21)) == pieces[D]
            hg = a - 1
            if hg >= 0:
                wg = Window(G_EXP, Q_G, hg, hg // 11)
                while wg.D < D:
                    wg.step()
                Pg = wg.P
                val = sum(sgn * Pg.get(hg - s, 0) for s, sgn in
                          ((0, 1), (1, 1), (4, 1), (5, -1), (6, -1)))
                assert val == U, (a, D, val, U)


def mask_support_table():
    """The local Newton expansion and its weight bound (Section 10).

    Elements of F2[t]/(t^16) are integers whose bit d is the coefficient of
    t^d.  Since (1+t)^16 = 1 + t^16, the power H^m with H = 1+t depends only on
    m modulo 16, also for negative m.
    """
    width = 16
    full = (1 << width) - 1

    def mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a = (a << 1) & full
        return out

    def hpow(m):
        out = 1
        for _ in range(m % width):
            out = mul(out, 3)
        return out
    assert mul(hpow(5), hpow(-5)) == 1 and hpow(16) == 1
    S = [sum(1 << ((h & -h).bit_length() - 1) for h in range(1, k + 1))
         for k in range(7)]
    assert S == [0, 1, 3, 4, 8, 9, 11]
    # Newton coefficients: X^j = sum_k beta[k][j] N_k(X), N_k = prod_{h<k}(X - q^h)
    beta = [[0] * 7 for _ in range(7)]
    beta[0][0] = 1
    for j in range(6):
        for k in range(7):
            beta[k][j + 1] = mul(hpow(-k), beta[k][j]) ^ (beta[k - 1][j] if k else 0)

    def newton(k, i):
        out = 1
        for h in range(k):
            out = mul(out, hpow(-i) ^ hpow(-h))
        return out
    # the expansion of q^(ij) in the Newton basis, and the local identity
    for i in range(7):
        for j in range(7):
            assert hpow(-i * j) == \
                sum_xor(mul(beta[k][j], newton(k, i)) for k in range(7))
            assert hpow((i - 3) * (i - j)) == sum_xor(
                mul(mul(hpow(i * i - 3 * i), newton(k, i)), mul(beta[k][j], hpow(3 * j)))
                for k in range(7))
    R = {}
    T = {}
    for k in range(7):
        for i in range(7):
            N = newton(k, i)
            if i < k:
                assert N == 0
            assert N & ((1 << S[k]) - 1) == 0          # order at least S_k
            # R_k(i) = H^(i^2-3i) t^(-S_k) N_k(q^i), known modulo t^(16-S_k)
            R[k, i] = mul(hpow(i * i - 3 * i), N >> S[k])
        for j in range(7):
            T[k, j] = mul(beta[k][j], hpow(3 * j))
    assert 16 - S[6] >= 5

    def basis_coefficients(values):
        # coefficient of f_u(i) = binom(i, u) mod 2 in a function on {0..6}
        return [sum(comb(u, i) * values[i] for i in range(u + 1)) % 2
                for u in range(7)]
    worst = []
    for d in range(5):
        w = None
        for k in range(7):
            for side in (R, T):
                values = [(side[k, i] >> d) & 1 for i in range(7)]
                for u, c in enumerate(basis_coefficients(values)):
                    if c:
                        w = S[u] - S[k] if w is None else max(w, S[u] - S[k])
        worst.append(w)
    assert worst == [0, 2, 5, 7, 8]
    assert all(worst[d] <= (5 * d) // 2 for d in range(5))
    assert S[6] - S[0] <= (5 * 5) // 2
    # the counting identity n - ceil(2n/5) - ceil(2(n-1)/5) = floor(n/5)
    for n in range(1, 200):
        assert n - (-(-2 * n // 5)) - (-(-2 * (n - 1) // 5)) == n // 5

    def W(n):
        return 1 + (1 if n >= 2 else 0) + n // 5
    # sum_{n>=1} W(n) z^(n-1) = (1 + z + z^4 - z^5 - z^6)/((1-z)(1-z^5)):
    # multiply the coefficient list by (1-z)(1-z^5) and compare
    w = [W(n) for n in range(1, 201)]
    num = [w[i] - (w[i - 1] if i >= 1 else 0) - (w[i - 5] if i >= 5 else 0)
           + (w[i - 6] if i >= 6 else 0) for i in range(200)]
    assert num[:7] == [1, 1, 0, 0, 1, -1, -1] and not any(num[7:])
    assert all(W(n) <= n for n in range(1, 201))
    print('[exponential] local Newton expansion verified; weight excess by '
          'degree 0..4 is %s <= floor(5d/2)' % worst)


def sum_xor(values):
    out = 0
    for v in values:
        out ^= v
    return out


def f2_rank_ints(rows):
    basis = {}
    for v in rows:
        while v:
            top = v.bit_length() - 1
            if top in basis:
                v ^= basis[top]
            else:
                basis[top] = v
                break
    return len(basis)


def mask_small_cases():
    """The triangular mask, built explicitly for small D and a."""
    letters = (-3, -2, -1, 0, 1, 2, 3)
    cost = {u: 2 * u * u - u for u in letters}
    assert sorted(cost.values()) == list(C_EXP)

    def coefficient(e, a):
        # [t^(a-1)] (1+t)^e in F2[[t]], computed directly modulo t^a
        full = (1 << a) - 1
        base = 3 if e >= 0 else full          # 1+t or its inverse sum t^k
        out = 1
        for _ in range(abs(e)):
            prod = 0
            x, y = out, base
            while y:
                if y & 1:
                    prod ^= x
                y >>= 1
                x = (x << 1) & full
            out = prod
        return (out >> (a - 1)) & 1
    for a in (1, 2, 4, 8, 16):
        for delta in range(-40, 41):
            assert coefficient(delta - 1, a) == (1 if delta % a == 0 else 0)
    for D, a, m in ((1, 1, 1), (2, 2, 2), (2, 4, 2), (3, 4, 3), (4, 4, 4),
                    (2, 8, 2), (3, 8, 3), (5, 4, 5)):
        words = []
        for x in product(letters, repeat=D):
            w = sum(cost[u] for u in x)
            first = next((i for i, u in enumerate(x) if u), None)
            if w < 2 * a or (w == 2 * a and first is not None and first < m
                             and x[first] < 0):
                words.append(x)

        def bval(x):
            return sum(u * (u - 1) // 2 for u in x)
        words.sort(key=lambda x: (bval(x), x))
        interior, pieces, U = mask_terms_direct(D, a)
        E = sum(pieces[D - i] for i in range(1, m + 1))
        assert len(words) == interior + E
        rows = []
        for iy, y in enumerate(words):
            row = 0
            for ix, x in enumerate(words):
                s = sum(u * u for u in x)
                delta = s - sum(u * v for u, v in zip(x, y))
                # point (s - a, x) and normal (1, -y): pairing = delta - a
                assert any((c % 3) for c in (s - a,) + x)
                K = 1 if delta % a == 0 else 0
                if iy <= ix:
                    assert 0 <= delta < 2 * a
                    if K:
                        assert iy == ix or (delta - a) % 3 == 0
                    if iy == ix:
                        assert delta == 0 and (-a) % 3 != 0
                row |= K << ix
            rows.append(row)
        assert f2_rank_ints(rows) <= U, (D, a)
    print('[exponential] mask coefficient rule, triangularity and separation '
          'rank <= U_D(a) verified on small cases')


def finite_range():
    """Bound (1) of the mask theorem for 1 <= D <= 4095 and the subsequence."""
    check_window_against_direct()
    # power-of-two rule and consecutive coverage
    ends = {}
    a = 1
    prev_end = 0
    while a <= 2048:
        end = min(4095, (250 * a) // 93 + 3)
        assert all(band_a(D) == a for D in range(prev_end + 1, end + 1))
        ends[a] = (prev_end + 1, end)
        prev_end = end
        a *= 2
    assert prev_end == 4095
    SCALE = 1 << 160
    c_main = Fraction(1134311, 10 ** 6)
    c_sub = Fraction(1129536, 10 ** 6)
    # X[D] >= SCALE * c_main * (1309/1000)^D, by upward rounding
    bound_main = {}
    x = -((-SCALE * c_main.numerator) // c_main.denominator)
    for D in range(0, 4096):
        if D:
            x = -((-x * 1309) // 1000)
        bound_main[D] = x
    floors = {}
    tight = {}
    records = {}
    sub_targets = {(19 * (1 << e)) // 10: (1 << e) for e in range(12)}
    sub_records = {}
    for a, (D1, D2) in ends.items():
        Ds = set(range(D1, D2 + 1))
        Ds |= {D for D, aa in sub_targets.items() if aa == a}
        if a <= 64:
            for D in sorted(Ds):
                interior, pieces, U = mask_terms_direct(D, a)
                m = min(6, D)
                E = sum(pieces[D - i] for i in range(1, m + 1))
                records[(D, a)] = (E + interior, U)
            continue
        h = 2 * a - 1
        hg = a - 1
        wc = Window(C_EXP, Q_C, h, h // 21)
        wg = Window(G_EXP, Q_G, hg, hg // 11)
        while wg.D < wc.D:
            wg.step()
        while wc.D < wg.D:
            wc.step()
        pieces = {}
        Dmax = max(Ds)
        Dmin = min(Ds)
        assert wc.D <= Dmin - 6
        while wc.D <= Dmax:
            D = wc.D
            pieces[D] = wc.f[2 * a - 3] + wc.f[2 * a - 10] + wc.f[2 * a - 21]
            if D in Ds:
                E = sum(pieces[D - i] for i in range(1, 7))
                Pg = wg.P
                U = (Pg[hg] + Pg[hg - 1] + Pg[hg - 4] - Pg[hg - 5] - Pg[hg - 6])
                records[(D, a)] = (E + wc.P[h], U)
            wc.step()
            wg.step()
    for D in range(1, 4096):
        num, den = records[(D, band_a(D))]
        assert num > 0 and den > 0
        assert num * SCALE >= bound_main[D] * den, D
    # exact floors and the tight point of the finite bound
    for D, value in ((20, 296), (40, 65971), (80, 3375397333),
                     (160, 8991279811820944187)):
        num, den = records[(D, band_a(D))]
        assert num // den == value
    num, den = records[(90, band_a(90))]
    assert (10 ** 6 * num * 1000 ** 90) // (den * 1309 ** 90) == 1134311
    # subsequence D = floor(19a/10)
    for D, a in sub_targets.items():
        num, den = records[(D, a)]
        assert 10 ** 6 * num * 250 ** D >= 1129536 * den * 329 ** D, D
    num, den = records[(243, 128)]
    assert (10 ** 6 * num * 250 ** 243) // (den * 329 ** 243) == 1129536
    # the band rule agrees with the subsequence choice except at D = 3, 7
    assert [D for D, a in sub_targets.items() if band_a(D) != a] == [3, 7]
    print('[exponential] finite range 1 <= D <= 4095: ratio >= 1.134311 * '
          '1.309^D (tight at D = 90); subsequence ratio >= 1.129536 * 1.316^D')


def poly_eval(exps, t):
    return sum(t ** k for k in exps)


def poly_mean(exps, t):
    return Fraction(sum(k * t ** k for k in exps), poly_eval(exps, t))


def moment_bounds_interval(exps, lo, hi):
    """Bounds for probabilities, variance and fourth central moment of the
    tilted law p_k = t^k/F(t) for t in [lo, hi]."""
    F_lo, F_hi = poly_eval(exps, lo), poly_eval(exps, hi)
    p_lo = {k: Fraction(lo ** k, F_hi) for k in exps}
    p_hi = {k: Fraction(hi ** k, F_lo) for k in exps}
    m_lo, m_hi = poly_mean(exps, lo), poly_mean(exps, hi)
    assert m_lo <= m_hi
    v_lo = Fraction(0)
    v_hi = Fraction(0)
    k_hi = Fraction(0)
    for k in exps:
        if m_lo <= k <= m_hi:
            dmin = Fraction(0)
        else:
            dmin = min(abs(k - m_lo), abs(k - m_hi))
        dmax = max(abs(k - m_lo), abs(k - m_hi))
        v_lo += p_lo[k] * dmin ** 2
        v_hi += p_hi[k] * dmax ** 2
        k_hi += p_hi[k] * dmax ** 4
    return p_lo, v_lo, v_hi, k_hi


def moment_exact(exps, t):
    F = poly_eval(exps, t)
    p = {k: Fraction(t ** k, F) for k in exps}
    m = sum(k * p[k] for k in exps)
    v = sum(p[k] * (k - m) ** 2 for k in exps)
    kappa = sum(p[k] * (k - m) ** 4 for k in exps)
    return p, v, kappa


def check_moment_conditions(p_lo, v_lo, v_hi, k_hi):
    assert Fraction(2, 5) <= v_lo and v_hi <= 6
    assert k_hi <= 84 * v_lo and k_hi <= 20 * v_lo ** 2
    assert p_lo[0] * p_lo[1] >= Fraction(3, 25)
    assert p_lo[0] * p_lo[3] >= Fraction(9, 500)


def analytic_constants():
    """The rational inequalities used in the local limit estimates."""
    pi_hi = Fraction(22, 7)
    pi_lo = Fraction(3)
    D0 = 4096
    c = 1 - Fraction(2 * 84 + 6 * 6, 24 * 49)
    assert c * (D0 - 1) >= Fraction(4, 5) * D0          # c(D-1)/(2D) >= 2/5
    assert Fraction(20, 36) <= Fraction(9, 16)          # sqrt(20)/6 <= 3/4
    # (3/8) sqrt(pi) (5/2)^(5/2) < 8
    assert Fraction(9, 64) * pi_hi * Fraction(5, 2) ** 5 < 64
    # main integral: (3/(4 sqrt D))(25/8) + 8/(8D) < 38/1000 with sqrt D >= 64
    assert Fraction(3, 4 * 64) * Fraction(25, 8) + Fraction(8, 8 * D0) \
        < Fraction(38, 1000)
    # tail: pi sqrt(6D) exp(-28D/10000) < 9/1000 at D = 4096
    e_lower = exp_lower(Fraction(28 * D0, 10000), 39)
    assert e_lower > 91000
    assert pi_hi ** 2 * 6 * D0 < (Fraction(9, 1000) * 91000) ** 2
    assert 2 * D0 * 28 > 10000          # derivative of log is negative there
    # Gaussian tail: R/7 >= 5 and exp(-25/2)/5 < 1/1000
    assert Fraction(2, 5) * D0 >= 35 ** 2
    assert Fraction(Fraction(25, 2) ** 3, 6) > 200
    # I = sqrt(pi/2) > 6/5, 0.048 <= 0.04 I and the lower estimate
    assert Fraction(pi_lo, 2) > Fraction(36, 25)
    I_lo = Fraction(6, 5)
    assert Fraction(48, 1000) <= Fraction(4, 100) * I_lo
    assert I_lo * (Fraction(6, 100) - Fraction(72, D0)) >= Fraction(48, 1000)
    # the tail pairs: (3/25) d(1/7) + (9/500) d(3/7) >= 28/10000 and
    # (3/25) d(3/4) >= 28/10000, with d(w) = w^2/2 - w^4/24
    def d(w):
        return Fraction(w * w, 2) - Fraction(w ** 4, 24)
    assert Fraction(3, 25) * d(Fraction(1, 7)) + \
        Fraction(9, 500) * d(Fraction(3, 7)) >= Fraction(28, 10000)
    assert Fraction(3, 25) * d(Fraction(3, 4)) >= Fraction(28, 10000)
    assert 9 * 3 <= 7 * 22 and Fraction(9, 4) <= 3   # 3t <= pi on [1/7,3/4]


def analytic_tail():
    analytic_constants()
    lam = Fraction(1309, 1000)
    xs = [Fraction(j, 1000) for j in range(500, 751)]
    mu_V = [2 * poly_mean(G_EXP, x * x) for x in xs]
    intervals = list(range(562, 733, 2))
    assert len(intervals) == 86
    assert poly_mean(C_EXP, Fraction(562, 1000)) <= Fraction(93, 125)
    assert poly_mean(C_EXP, Fraction(734, 1000)) >= Fraction(186, 125)
    worst_B = None
    worst_asq = None
    for i in intervals:
        lo, hi = Fraction(i, 1000), Fraction(i + 2, 1000)
        b_lo, b_hi = poly_mean(C_EXP, lo), poly_mean(C_EXP, hi)
        target = Fraction(b_lo + b_hi, 2)
        best = min(range(len(xs)), key=lambda t: (abs(mu_V[t] - target), t))
        x = xs[best]
        z = x * x
        p_lo, v_lo, v_hi, k_hi = moment_bounds_interval(C_EXP, lo, hi)
        check_moment_conditions(p_lo, v_lo, v_hi, k_hi)
        assert v_lo > 1
        pg, vg, kg = moment_exact(G_EXP, z)
        check_moment_conditions(pg, vg, vg, kg)
        V = poly_eval(G_EXP, z)
        for y, b in ((lo, b_lo), (hi, b_hi)):
            B = log_lower(Fraction(poly_eval(C_EXP, y), lam * V)) + \
                b * log_lower(Fraction(x, y))
            assert B >= Fraction(138, 10 ** 6), (i, y)
            worst_B = B if worst_B is None else min(worst_B, B)
        s12 = sum(lo ** j for j in range(1, 13))
        asq = Fraction(Fraction(47, 52) * s12 * (1 - z) ** 2, z) ** 2 * \
            Fraction(vg, v_hi)
        assert asq >= Fraction(1, 3), i
        worst_asq = asq if worst_asq is None else min(worst_asq, asq)
    assert (10 ** 6 * worst_asq.numerator) // worst_asq.denominator == 336396
    u = Fraction(138 * 4096, 10 ** 6)
    assert sum(Fraction(u ** k, [1, 1, 2, 6, 24, 120][k])
               for k in range(6)) ** 2 > 3
    # subsequence D = floor(19a/10) >= 4096
    lam = Fraction(329, 250)
    lo, hi = Fraction(653, 1000), Fraction(655, 1000)
    x = Fraction(654, 1000)
    z = x * x
    b_min = Fraction(20, 19)
    b_max = Fraction(1, Fraction(19, 20) - Fraction(1, 1024))
    assert poly_mean(C_EXP, lo) <= b_min and poly_mean(C_EXP, hi) >= b_max
    p_lo, v_lo, v_hi, k_hi = moment_bounds_interval(C_EXP, lo, hi)
    check_moment_conditions(p_lo, v_lo, v_hi, k_hi)
    assert v_lo > 1
    pg, vg, kg = moment_exact(G_EXP, z)
    check_moment_conditions(pg, vg, vg, kg)
    V = poly_eval(G_EXP, z)
    for y in (lo, hi):
        b = poly_mean(C_EXP, y)
        B = log_lower(Fraction(poly_eval(C_EXP, y), lam * V)) + \
            b * log_lower(Fraction(x, y))
        assert B >= Fraction(8, 10 ** 6)
    s12 = sum(lo ** j for j in range(1, 13))
    asq = Fraction(Fraction(47, 52) * s12 * (1 - z) ** 2, z) ** 2 * \
        Fraction(vg, v_hi)
    assert asq * (1 + Fraction(8 * 4096, 10 ** 6)) ** 2 >= Fraction(9, 16)
    # a power of two with floor(19a/10) >= 4096 is at least 4096
    assert (19 * 2048) // 10 < 4096 and (19 * 4096) // 10 == 7782
    W_plus = Fraction(z + z * z, 1 - z) + Fraction(z ** 5, (1 - z) * (1 - z ** 5))
    C_hi = poly_eval(C_EXP, hi)
    extra = sum(Fraction(lo ** 3, C_hi ** k) for k in range(1, 7))
    for k in range(1, 7):
        assert abs(3 - k * b_max) <= 12 and abs(3 - k * b_min) <= 12
        assert 7782 - k >= 4096
    sq = Fraction(vg, v_hi) * Fraction(
        Fraction(47, 52) * (1 + Fraction(8 * 7782, 10 ** 6)) * (s12 + extra),
        W_plus) ** 2
    assert (10 ** 6 * sq.numerator) // sq.denominator == 1109921
    assert sq > 1
    print('[exponential] 86 analytic intervals: B >= 138e-6, A^2 >= 0.336396; '
          'subsequence interval: squared prefactor >= 1.109921')


# ---------------------------------------------------------------------------
# Exact linear algebra over F4 = {0, 1, t, t^2}, t^2 = t + 1
# ---------------------------------------------------------------------------
# A vector is a packed integer: coordinate i occupies bits 2i (the
# coefficient of 1) and 2i+1 (the coefficient of t).  Addition is XOR.

F4_LOW = ((1 << 4800) - 1) // 3
F4_INV = (0, 1, 3, 2)


def f4_scale(c, v):
    if c == 0:
        return 0
    if c == 1:
        return v
    lo = v & F4_LOW
    hi = (v >> 1) & F4_LOW
    if c == 2:
        return hi | ((lo ^ hi) << 1)
    return (lo ^ hi) | (lo << 1)


def f4_mul(a, b):
    return f4_scale(a, b)


def cf(v, i):
    return (v >> (2 * i)) & 3


def pack(entries):
    return sum(x << (2 * i) for i, x in enumerate(entries))


def lowest(v):
    return ((v & -v).bit_length() - 1) >> 1


class Echelon:
    """Reduced row echelon basis over F4 with pivots at lowest coordinates."""

    def __init__(self, rows=()):
        self.piv = {}
        for row in rows:
            self.insert(row)

    def reduce(self, v):
        for i, u in self.piv.items():
            c = cf(v, i)
            if c:
                v ^= f4_scale(c, u)
        return v

    def insert(self, v):
        v = self.reduce(v)
        if not v:
            return False
        j = lowest(v)
        v = f4_scale(F4_INV[cf(v, j)], v)
        for i, u in list(self.piv.items()):
            c = cf(u, j)
            if c:
                self.piv[i] = u ^ f4_scale(c, v)
        self.piv[j] = v
        return True

    def __len__(self):
        return len(self.piv)

    def basis(self):
        return list(self.piv.values())


def f4_dot(a, b):
    """Bilinear pairing sum_i a_i b_i (no conjugation)."""
    z = 0
    while a:
        i = lowest(a)
        z ^= f4_mul(cf(a, i), cf(b, i))
        a ^= cf(a, i) << (2 * i)
    return z


def f4_null(rows, n):
    """Basis of {x in F4^n : f4_dot(row, x) = 0 for all rows}."""
    E = Echelon(rows)
    assert all(j < n for j in E.piv)
    out = []
    for j in range(n):
        if j not in E.piv:
            x = 1 << (2 * j)
            for i, u in E.piv.items():
                c = cf(u, j)
                if c:
                    x |= c << (2 * i)
            out.append(x)
    return out


def f4_combo(coeffs, vectors):
    z = 0
    for i, v in enumerate(vectors):
        c = cf(coeffs, i)
        if c:
            z ^= f4_scale(c, v)
    return z


# ---------------------------------------------------------------------------
# The projective plane PG(2,3)
# ---------------------------------------------------------------------------

def norm3(v):
    z = tuple(x % 3 for x in v)
    c = next(x for x in z if x)
    return tuple(x * c % 3 for x in z)


PTS = [v for v in product(range(3), repeat=3) if any(v) and norm3(v) == v]
NPT = len(PTS)
INC = [[sum(a * b for a, b in zip(p, L)) % 3 == 0 for L in PTS] for p in PTS]
ON = [[p for p in range(NPT) if INC[p][L]] for L in range(NPT)]
OFF = [[p for p in range(NPT) if not INC[p][L]] for L in range(NPT)]
INCIDENT = [(p, L) for p in range(NPT) for L in range(NPT) if INC[p][L]]
OPPOSITE = [(p, L) for p in range(NPT) for L in range(NPT) if not INC[p][L]]


def meet(L, M):
    (p,) = [p for p in ON[L] if INC[p][M]]
    return p


def join(p, q):
    return meet(p, q)     # incidence is symmetric, so points and lines agree


RAYS = ((1, 0), (0, 1), (1, 1), (1, 2))
AFF = list(product(range(3), repeat=2))


def chart_points(L, center):
    """Chart with infinity L and center: list [center, center+v_i (i=1..4),
    center-v_i, infinity points v_i], in the fixed frame of the paper."""
    a, b = (PTS[j] for j in ON[L][:2])
    c = PTS[OFF[L][0]]
    for x, y in AFF:
        o = tuple(x * u + y * v + w for u, v, w in zip(a, b, c))
        if PTS.index(norm3(o)) == center:
            break
    else:
        raise AssertionError('center not affine')
    out = [center]
    for sg in (1, -1):
        for u, v in RAYS:
            out.append(PTS.index(norm3(tuple(oo + sg * (u * aa + v * bb)
                                             for oo, aa, bb in zip(o, a, b)))))
    for u, v in RAYS:
        out.append(PTS.index(norm3(tuple(u * aa + v * bb for aa, bb in zip(a, b)))))
    assert sorted(out) == list(range(NPT))
    return out


def det2(u, v):
    return (u[0] * v[1] - u[1] * v[0]) % 3


def eps(i, j):
    return 1 if det2(RAYS[i], RAYS[j]) == 2 else 0


ROOTS = (2, 3)       # t and t^2


def chart_labels(t):
    """Formal labels in F4^5 for the 13 local points of a chart."""
    e = [1 << (2 * j) for j in range(5)]
    tt = t ^ 1                                    # the other root, t^2
    d1 = pack((t, 0, 1, tt, t))
    d2 = pack((0, t, 0, tt, 1))
    ds = [d1, d2, f4_scale(t, d1 ^ d2), d1 ^ f4_scale(t, d2)]
    c = [1, 0, tt, t]
    for i in range(4):
        lifts = []
        for j, k in combinations([u for u in range(4) if u != i], 2):
            v = e[j + 1] ^ e[k + 1] ^ (e[0] if eps(i, j) ^ eps(i, k) else 0)
            lifts.append(f4_scale(c[j] ^ c[k], v))
        diffs = {u ^ v for u, v in combinations(lifts, 2)}
        assert diffs == {f4_scale(s, ds[i]) for s in (1, 2, 3)}
    return e + [v ^ e[0] for v in e[1:]] + ds


LABELS = {t: chart_labels(t) for t in ROOTS}


def chart(L, center, t):
    """Labels indexed by projective point for the chart (L, center, root t)."""
    pts = chart_points(L, center)
    out = [0] * NPT
    for k, q in enumerate(pts):
        out[q] = LABELS[t][k]
    return out


def check_plane_basics():
    assert NPT == 13 and all(len(ON[L]) == 4 for L in range(NPT))
    assert len(INCIDENT) == 52 and len(OPPOSITE) == 117
    for p, q in combinations(range(NPT), 2):
        assert sum(INC[p][L] and INC[q][L] for L in range(NPT)) == 1
    # determinant table: index f with p_{f;jk} = T_j + T_k, and the
    # identity p_{i;jk} + p_{l;jk} = I
    table = []
    for j, k in combinations(range(4), 2):
        i, l = [u for u in range(4) if u not in (j, k)]
        assert (eps(i, j) ^ eps(i, k) ^ eps(l, j) ^ eps(l, k)) == 1
        f = [u for u in (i, l) if eps(u, j) == eps(u, k)]
        assert len(f) == 1
        table.append(f[0] + 1)
    assert table == [4, 2, 2, 1, 3, 2]
    assert all(table.count(v) % 2 == 1 for v in range(1, 5))
    # Of the two remaining directions one is v_j + v_k, the other v_j - v_k
    for j, k in combinations(range(4), 2):
        s = norm2((RAYS[j][0] + RAYS[k][0], RAYS[j][1] + RAYS[k][1]))
        d = norm2((RAYS[j][0] - RAYS[k][0], RAYS[j][1] - RAYS[k][1]))
        assert sorted([s, d]) == sorted(RAYS[u] for u in range(4) if u not in (j, k))
    # the line graph of K4: eight triangles span its seven-dimensional
    # cycle space over F2, with the single relation given by their total
    edges = list(combinations(range(4), 2))
    gedges = [(a, b) for a, b in combinations(range(6), 2)
              if set(edges[a]) & set(edges[b])]
    assert len(gedges) == 12
    tri = []
    for a, b, c in combinations(range(6), 3):
        if all((x, y) in gedges for x, y in ((a, b), (a, c), (b, c))):
            tri.append(sum(1 << gedges.index(e) for e in ((a, b), (a, c), (b, c))))
    assert len(tri) == 8
    assert f2_rank(tri) == 7 == len(gedges) - 6 + 1
    print('[plane] PG(2,3): 52 incidences, 117 oppositions; determinant table '
          '(4,2,2,1,3,2); eight triangles of rank 7')


def norm2(v):
    z = (v[0] % 3, v[1] % 3)
    c = next(x for x in z if x)
    return (z[0] * c % 3, z[1] * c % 3)


def f2_rank(rows):
    piv = {}
    for r in rows:
        while r:
            b = r.bit_length()
            if b not in piv:
                piv[b] = r
                break
            r ^= piv[b]
    return len(piv)


def check_frame_changes():
    """Each of the 48 linear frame changes carries the labels of one root to
    the labels of exactly one root: equality at the nine affine points and
    proportionality at the four infinity points."""
    offsets = [(0, 0, 1)] + [(s * x, s * y, 1) for s in (1, -1) for x, y in RAYS] \
        + [(x, y, 0) for x, y in RAYS]

    def nrm(v):
        z = tuple(x % 3 for x in v)
        c = next(x for x in z if x)
        return tuple(x * c % 3 for x in z)
    index = {nrm(v): i for i, v in enumerate(offsets)}
    count = 0
    swaps = 0
    for a, b, c, d in product(range(3), repeat=4):
        detS = (a * d - b * c) % 3
        if detS == 0:
            continue
        perm = [index[nrm((a * x + b * y, c * x + d * y, z))] for x, y, z in offsets]
        for t in ROOTS:
            matches = []
            for u in ROOTS:
                target = [LABELS[u][i] for i in perm]
                images = [f4_combo(v, target[:5]) for v in LABELS[t]]
                ok = images[:9] == target[:9] and \
                    all(len(Echelon([x, y])) == 1 for x, y in zip(images[9:], target[9:]))
                if ok:
                    assert len(Echelon(target[:5])) == 5
                    matches.append(u)
            assert len(matches) == 1
            if matches[0] != t:
                swaps += 1
                assert detS == 2
            else:
                assert detS == 1
            count += 1
    assert count == 96 and swaps == 48
    print('[plane] 48 frame changes x 2 roots: labels carried to labels; '
          'determinant -1 exchanges the roots')


# ---------------------------------------------------------------------------
# Nine primal charts at a common center tested by dual cells
# ---------------------------------------------------------------------------

NINE_N = 90          # formal primal coordinates: 9 infinities x 2 roots x 5


def nine_chart_model():
    """Formal labels of the eighteen primal five-spaces at center 0 and the
    space Z of gluing relations (all evaluate to zero)."""
    infinities = OFF[0]                      # the nine lines missing point 0
    assert len(infinities) == 9
    blocks = [chart(L, 0, t) for L in infinities for t in ROOTS]

    def ev(i, p):        # sum of the two root labels of chart i at point p
        return (blocks[2 * i][p] | (blocks[2 * i + 1][p] << 10)) << (20 * i)
    glues = [ev(0, 0) ^ ev(i, 0) for i in range(1, 9)]
    for p in range(1, NPT):
        line = join(0, p)
        for d in ON[line]:
            if d in (0, p):
                continue
            idx = [infinities.index(L) for L in ON[d] if L != line]
            assert len(idx) == 3
            glues.extend([ev(idx[0], p) ^ ev(idx[1], p),
                          ev(idx[0], p) ^ ev(idx[2], p)])
    assert len(glues) == 56
    Z = Echelon(glues)
    assert len(Z) == 32
    return blocks, Z.basis()


def cell_tables(blocks, glues, b, c):
    """Span over both dual roots of all pairing tables (C u_m)_m, where C is
    a 90 x 5 matrix over F4 with v^T C u_m = 0 for every primal label v at
    a point p on the line m, and w^T C = 0 for every gluing relation w."""
    result = Echelon()
    for t in ROOTS:
        dual = chart(b, c, t)
        basis = []
        for i, A in enumerate(blocks):
            eqs = [sum(f4_scale(cf(dual[m], j), A[p]) << (10 * j) for j in range(5))
                   for p, m in INCIDENT]
            for mat in f4_null(eqs, 25):
                basis.append(tuple(((mat >> (10 * j)) & 1023) << (10 * i)
                                   for j in range(5)))
        eqs = [pack(f4_dot(u, v[j]) for v in basis) for u in glues for j in range(5)]
        for coeff in f4_null(eqs, len(basis)):
            C = [f4_combo(coeff, col) for col in zip(*basis)]
            assert all(f4_dot(u, w) == 0 for u in glues for w in C)
            table = [f4_combo(dual[m], C) for m in range(NPT)]
            result.insert(sum(v << (2 * m * NINE_N) for m, v in enumerate(table)))
    return result.basis()


def column(T, m):
    return (T >> (2 * NINE_N * m)) & ((1 << (2 * NINE_N)) - 1)


def project_triple(T, J):
    a, b, c = (column(T, m) for m in J)
    assert a ^ b == c          # the three evaluations on a dual ray sum to zero
    return a | (b << (2 * NINE_N))


def restrict(vectors, subspace, J):
    """Basis of {x in span(vectors) : P_J x in span(P_J subspace)}."""
    shift = 4 * NINE_N
    E = Echelon([project_triple(w, J) for w in subspace] +
                [project_triple(x, J) | (x << shift) for x in vectors])
    return [v >> shift for k, v in E.piv.items() if k >= 2 * NINE_N]


def nine_infinities():
    blocks, glues = nine_chart_model()
    T = {(b, c): cell_tables(blocks, glues, b, c) for b, c in OPPOSITE}
    dims = sorted(len(v) for v in T.values())
    assert dims.count(8) == 108 and dims.count(20) == 9
    assert OFF[0][0] == 0 and len(T[0, 0]) == 20
    assert chart(0, 0, 2)[0] == chart(0, 0, 3)[0] == 1      # e_0 at the center
    rows = [(1, 4, 2, 3, 5, 6), (4, 1, 5, 6, 2, 3), (7, 10, 8, 9, 11, 12)]
    for p, N, a, b, y, z in rows:
        assert set(ON[p]) == {0, y, z, N} and set(ON[N]) == {p, 0, a, b}
        assert meet(0, N) == p and INC[0][N]
    assert len({N for _, N, *_ in rows}) == 3 and all(INC[0][N] for _, N, *_ in rows)

    def annihilates(T0):
        return all(cf(w, 0) == cf(w, 5) for w in T0)
    assert annihilates(T[0, 0])
    passed = 0
    for first in rows:
        _, _, a, b, y, z = first
        J = [0, y, z]
        aux = restrict(T[0, 0], T[a, z] + T[b, y], J)
        assert len(aux) == 14
        for second in rows:
            if second == first:
                continue
            _, _, ta, tb, ty, tz = second
            Jt = [0, ty, tz]
            terminal = restrict(T[ta, ty], aux + T[ta, tz], Jt)
            assert len(terminal) == 6 and annihilates(terminal)
            passed += 1
    assert passed == 6
    print('[plane] nine infinities: 56 glues of rank 32; 117 cell table spaces '
          '(108 of dimension 8, 9 of dimension 20); six chains 20 -> 14, 8 -> 6 '
          'annihilate the center at line 0')


def cap_closure():
    """Independence of the eight Hesse spaces at a point o off four lines in
    general position (the cap inequality 4f <= r)."""
    caps = [PTS.index(v) for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))]
    o = PTS.index((1, 1, 2))
    assert all(not INC[o][L] for L in caps)
    # no three of the four lines are concurrent
    assert all(sum(INC[p][L] for L in caps) <= 2 for p in range(NPT))
    assert [p for p in range(NPT) if all(not INC[p][L] for L in caps)] == \
        [PTS.index(v) for v in ((1, 1, 2), (1, 2, 1), (1, 2, 2))]
    n = 40
    G = {p: [] for p in range(NPT)}
    Z = Echelon()
    origin_sum = 0
    for j, L in enumerate(caps):
        pts = chart_points(L, o)
        for k, t in enumerate(ROOTS):
            shift = 10 * (2 * j + k)
            labels = LABELS[t]
            for idx in range(9):                      # affine labels only
                G[pts[idx]].append(labels[idx] << shift)
            Z.insert(labels[9] << shift)              # d_1
            Z.insert(labels[10] << shift)             # d_2
            origin_sum ^= labels[0] << shift
    Z.insert(origin_sum)
    seq = [len(Z)]
    while len(Z) < n:
        extra = []
        for M in range(NPT):
            W = Echelon(Z.basis() + [v for q in ON[M] for v in G[q]])
            for p in OFF[M]:
                # G_p intersected with W: vectors of G_p reducing to zero mod W
                E = Echelon([W.reduce(v) | (v << (2 * n)) for v in G[p]])
                extra.extend(v >> (2 * n) for k, v in E.piv.items() if k >= n)
        before = len(Z)
        for v in extra:
            Z.insert(v)
        assert len(Z) > before
        seq.append(len(Z))
    print('[plane] cap closure dimensions', seq, '-> the eight Hesse spaces are '
          'independent at o')
    return seq


def check_binary_corner():
    """The three parity identities of the binary corner argument."""
    assert ON[0] == [1, 4, 7, 10]

    def third(a, b, c):
        line = join(a, b)
        assert INC[c][line] and len({a, b, c}) == 3
        (rest,) = [x for x in ON[line] if x not in (a, b, c)]
        return rest
    # affine decompositions at center 0 with infinity 0
    for a, b in ((2, 3), (5, 6), (8, 9), (11, 12)):
        assert not INC[a][0] and not INC[b][0] and INC[third(0, a, b)][0]

    def transported(o, inf, x, v, u, other):
        assert all(not INC[p][inf] for p in (o, x, v))
        assert not INC[v][join(o, x)]
        assert third(o, x, other) == meet(join(o, x), inf)
        assert u == meet(join(x, v), inf)
    transported(0, 0, 8, 11, 1, 9)          # the primal transported test
    transported(12, 8, 1, 2, 3, 9)          # its dual copy inside test 2
    assert INC[1][5] and INC[9][5] and INC[12][5] and not INC[11][5]
    assert not INC[8][12]
    triples = ((2, 4, 12), (1, 9, 12), (7, 5, 12))
    missing = [third(*tr) for tr in triples]
    assert missing == [8, 6, 3] and all(INC[8][m] for m in missing)
    assert third(1, 2, 3) == 0 and INC[0][1]
    # test 3: raw dual tetrahedron with center 7 and infinity 4 versus the
    # dual K with center 12 and infinity 8, on the dual triple {7,5,12}
    # whose omitted line is 3; both infinities 8 and 4 lie on line 3
    assert INC[8][3] and INC[4][3] and 8 != 4
    common = meet(7, 5)
    assert INC[common][12] and common not in (8, 4)
    assert INC[third(7, 8, 9)][4]
    assert not INC[7][4] and not INC[12][8]
    # formal verification of the identities: primal generators
    # g0, g2, g5, g8, g12 (bits 0..4) and the relations
    # g2+g3 = g5+g6 = g8+g9 = g11+g12 = g0, g1 = g8 + g11
    g = {0: 1, 2: 2, 3: 3, 5: 4, 6: 5, 8: 8, 9: 9, 12: 16, 11: 17, 1: 25}
    assert g[2] ^ g[3] == g[5] ^ g[6] == g[8] ^ g[9] == g[11] ^ g[12] == g[0]
    assert g[1] == g[8] ^ g[11]
    rows = (
        ({2: 1, 4: 2, 12: 3},
         ((0, 4), (9, 2), (12, 12), (11, 2), (1, 4))),
        ({1: 1, 9: 2, 12: 3, 2: 4, 3: 5},
         ((0, 1), (2, 3), (2, 9), (3, 2), (3, 12), (8, 3), (9, 2), (9, 9))),
        ({7: 1, 5: 2, 12: 3, 8: 4, 9: 5},
         ((0, 7), (5, 9), (5, 12), (6, 8), (6, 5), (8, 8), (9, 9), (9, 5))),
    )
    for (f, terms), triple in zip(rows, triples):
        assert f[triple[0]] ^ f[triple[1]] ^ f[triple[2]] == 0
        if len(f) == 5:
            extra = [m for m in f if m not in triple]
            assert f[triple[0]] ^ f[extra[0]] ^ f[extra[1]] == 0
            assert INC[meet(triple[0], extra[0])][extra[1]]
        assert all(INC[i][m] for i, m in terms)

        def tensor(i, m):
            return sum(f[m] << (3 * j) for j in range(5) if (g[i] >> j) & 1)
        total = 0
        for i, m in terms:
            total ^= tensor(i, m)
        assert total == tensor(8, 12)
    # the corner kernel at colour 1 of the chart (0,0): the colour-1 lift on
    # edge 34 uses the affine points x+v_3 = 8 and x-v_4 = 11, both on the
    # positive parallel of direction 1, and its projection is the corner
    pts = chart_points(0, 0)
    assert pts[3] == 8 and pts[8] == 11 and pts[9] == 1
    assert eps(0, 2) == 0 and eps(0, 3) == 1
    assert join(8, 11) == 6 and INC[1][6] and not INC[0][6]
    # dual raw tetrahedra used in the second and third dual tests:
    # centre line 1 with infinity point 1, and centre line 7 with infinity 4
    def dual_rays(centre, inf):
        out = {}
        for p in ON[centre]:
            lines = [L for L in range(NPT) if INC[p][L] and L != centre]
            through_inf = join(p, inf)
            out[p] = sorted(L for L in lines if L != through_inf)
        return out
    assert not INC[1][1] and not INC[4][7] and not INC[8][12]
    r11, r74, r128 = dual_rays(1, 1), dual_rays(7, 4), dual_rays(12, 8)
    assert r11[5] == [9, 12] and r11[4] == [2, 3]
    assert r74[12] == [5, 12] and r74[10] == [8, 9]
    assert r128[3] == [2, 4] and r128[5] == [1, 9] and r128[12] == [5, 7]
    # two-centre configurations in the dual plane for tests 2 and 3
    assert set(ON[6]) >= {1, 8, 5} and meet(1, 9) == 5 and INC[5][12]
    assert set(ON[3]) >= {4, 8, 12} and meet(7, 5) == 12
    print('[plane] binary corner: three parity identities of lengths 5, 8, 8 '
          'and all incidences verified')


def check_two_center():
    """Combinatorics of the two-center lemma for all 1872 ordered choices."""
    count = 0
    for N in range(NPT):
        for x, y, z in permutations(ON[N], 3):
            (b,) = [w for w in ON[N] if w not in (x, y, z)]
            for L, M in permutations([K for K in ON[b] if K != N], 2):
                # chart with infinity L and center x
                pts = chart_points(L, x)
                rays_used = 0
                for k in range(1, 5):
                    p, pprime = pts[k], pts[k + 4]
                    if INC[p][N]:
                        assert {p, pprime} == {y, z}
                        continue
                    # M is a noncentral parallel of N: it meets the ray once
                    assert INC[p][M] != INC[pprime][M]
                    if INC[p][M]:
                        p, pprime = pprime, p
                    line_yp = join(y, p)
                    (pdd,) = [w for w in ON[line_yp]
                              if w not in (y, p) and not INC[w][M]]
                    assert INC[pdd][L]
                    lz = join(z, pprime)
                    assert INC[pdd][lz] and not INC[p][lz]
                    rays_used += 1
                assert rays_used == 3
                count += 1
    assert count == 1872
    print('[plane] two-center lemma: 1872 ordered configurations verified')


def check_ray_test():
    """For every affine x != 0 and c' off the line through 0 and x, with
    v = -x - c' and u the infinity point of the line xc', the line through
    -x and -v contains u and misses v."""
    pts = [p for p in product(range(3), repeat=2)]

    def neg(p):
        return ((-p[0]) % 3, (-p[1]) % 3)

    def add(p, q):
        return ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)

    def direction(p, q):
        return norm2(((q[0] - p[0]) % 3, (q[1] - p[1]) % 3))
    count = 0
    for x in pts:
        if x == (0, 0):
            continue
        line0x = {(0, 0), x, neg(x)}
        for c in pts:
            if c in line0x:
                continue
            v = neg(add(x, c))
            assert v not in (x, c) and direction(x, c) == direction(x, v)
            u = direction(x, c)
            assert direction(neg(x), neg(v)) == u
            par = {neg(x), neg(v), add(neg(v), add(neg(v), x))}
            assert len(par) == 3 and v not in par
            count += 1
    assert count == 48
    print('[plane] ray test configuration verified for 48 choices')


def check_affine_cover():
    """The order of adding the twelve affine lines in the cover bound."""
    pts = list(product(range(3), repeat=2))
    lines = set()
    for p, q in combinations(pts, 2):
        d = ((q[0] - p[0]) % 3, (q[1] - p[1]) % 3)
        lines.add(frozenset(((p[0] + s * d[0]) % 3, (p[1] + s * d[1]) % 3)
                            for s in range(3)))
    lines = list(lines)
    assert len(lines) == 12
    for x, y in permutations(pts, 2):
        xy = next(L for L in lines if x in L and y in L)
        (w,) = [u for u in xy if u not in (x, y)]
        present = [L for L in lines if x in L or y in L]
        assert len(present) == 7
        missing = [L for L in lines if L not in present]
        parallels = [L for L in missing if not (L & xy)]
        through_w = [L for L in missing if w in L]
        assert len(parallels) == 2 and len(through_w) == 3
        for first in parallels:
            S = list(present)
            assert any(sum(1 for L in S if u in L) >= 2 for u in first)
            S.append(first)
            for L in through_w:
                assert any(sum(1 for K in S if u in K) >= 3 for u in L)
            for L in through_w:
                S.append(L)
            (last,) = [L for L in parallels if L != first]
            assert any(sum(1 for K in S if u in K) >= 3 for u in last)
    print('[plane] affine cover order verified for all 72 ordered pairs')


def check_parallel_class():
    pts = list(product(range(3), repeat=2))
    names = '258 147 678 246 156 345 237 138 012 036 057 048'.split()
    L = {i + 1: {pts[int(ch)] for ch in s} for i, s in enumerate(names)}
    for i in L:
        a, b, c = sorted(L[i])
        assert ((a[0] + b[0] + c[0]) % 3, (a[1] + b[1] + c[1]) % 3) == (0, 0)
    assert len({frozenset(v) for v in L.values()}) == 12

    def concurrent(lines, point):
        return all(pts[point] in L[i] for i in lines)
    assert not (L[3] & L[6]) and not (L[3] & L[9]) and not (L[6] & L[9])
    assert concurrent((3, 5, 10), 6) and concurrent((3, 8, 12), 8)
    assert concurrent((6, 10, 8), 3) and concurrent((6, 12, 2), 4)
    U = {p: {i for i in L if pts[p] in L[i]} for p in range(9)}
    assert {2, 8, 9} <= U[1] and {5, 8, 9} <= U[1] and {9, 12, 10} <= U[0]
    assert 12 in U[0] and 10 in U[0] and 8 in U[1] and 9 in U[0] & U[1]
    assert concurrent((5, 2), 1) and concurrent((8, 9), 1) and concurrent((10, 12), 0)
    print('[plane] parallel-class lifting configuration verified')


# ---------------------------------------------------------------------------
# Exact linear certificates
# ---------------------------------------------------------------------------

class Lin:
    """A linear form with rational coefficients over named variables."""

    def __init__(self, terms=None):
        self.t = {k: Fraction(v) for k, v in (terms or {}).items() if v}

    def __add__(self, other):
        out = dict(self.t)
        for k, v in other.t.items():
            out[k] = out.get(k, 0) + v
        return Lin(out)

    def __sub__(self, other):
        return self + other.scale(-1)

    def scale(self, c):
        return Lin({k: v * c for k, v in self.t.items()})

    def __rmul__(self, c):
        return self.scale(c)

    def __eq__(self, other):
        return (self - other).t == {}

    def value(self, point):
        return sum(v * point[k] for k, v in self.t.items())


def V(name):
    return Lin({name: 1})


def combine(rows, multipliers):
    total = Lin()
    for name, m in multipliers.items():
        assert Fraction(m) >= 0, name
        total = total + rows[name].scale(Fraction(m))
    return total


def plane_certificate():
    # Names of the statistics of Sections 4-8: H = h_D, al = alpha,
    # rho = kappa (three concurrent labels), p = varpi (parallel class);
    # r, d, q, s, k, h, f, e, T keep their names in the paper.
    r, d, q, H, s, al, rho, k = (V(x) for x in ('r', 'd', 'q', 'H', 's', 'al', 'rho', 'k'))
    h, f, p, e, T = (V(x) for x in ('h', 'f', 'p', 'e', 'T'))
    eps, eta, sig, t = 3 * q - r, d - q, s - 2 * q, r - T
    delta, lam = r - q - 2 * h, r - s - h
    rows = {
        'triple': eta,
        'tetra': H - 3 * r + 8 * q,
        'domain': r - s - H,
        'cross': s - q - H,
        'clean': h - H + 8 * eta,
        'complement': delta,
        'test': k - H + q - al,
        'pencil': al + 2 * eps - 3 * rho,
        'corner': rho + 9 * eta + 3 * delta - k,
        'joint': rho + 9 * lam + 12 * delta - t,
        'shorter': rho + 9 * lam + 9 * delta - t,
        'cover': 9 * s - 12 * q + 5 * al - 2 * e - 2 * T,
        'parallel': p - 3 * q + 3 * e + 6 * al + 4 * sig,
        'direction': r - p - h + f,
        'cap': r - 4 * f,
        'top': H - h,
        'binarycorner': rho + eta + 2 * (s - q - H) - k,
    }
    lam_row = rows['domain'] + rows['top']
    assert lam_row == lam
    # X = s - q - H satisfies delta - X = lambda + (H - h) >= 0
    assert delta - (s - q - H) == lam + (H - h)
    # (R11) is the sharper binary corner bound plus nonnegative quantities
    assert rows['corner'] == rows['binarycorner'] + 8 * rows['triple'] + \
        rows['complement'] + 2 * rows['domain'] + 4 * rows['top']

    flat9 = {'tetra': Fraction(4889, 5), 'domain': Fraction(7, 5),
             'cross': Fraction(197, 5), 'clean': 850, 'test': 87, 'pencil': 33,
             'corner': 87, 'shorter': 12, 'cover': 6, 'parallel': 4,
             'direction': 4, 'cap': 1}
    assert combine(rows, flat9) == 2528 * (3 * d - r) - d
    # the chain of the elimination, C = 9 and C = 12
    st = dict(rows)

    def step(name, expr, **mult):
        assert combine(st, mult) == expr, name
        st[name] = expr
    step('eps', eps, tetra=Fraction(2, 5), domain=Fraction(1, 5), cross=Fraction(1, 5))
    step('sig', sig + 3 * eps, tetra=1, cross=1)
    step('hlow', h - q + 3 * eps + 8 * eta, tetra=1, clean=1)
    step('defect', 5 * eps + 16 * eta - delta, hlow=2)
    step('lower', k - al + 3 * eps, test=1, tetra=1)
    step('angle', 56 * eps + 171 * eta - 2 * al, lower=3, corner=3, pencil=1, defect=9)
    for C, key in ((12, 'joint'), (9, 'shorter')):
        step('overlap%d' % C, 2 * rho + 38 * eps - 9 * sig + 5 * al + 144 * eta
             + 2 * C * delta - 2 * e, cover=1, hlow=18, **{key: 2})
        step('q1_%d' % C, 7 * eps + 32 * eta + 12 * e + 24 * al + 16 * sig - q,
             hlow=4, direction=4, cap=1, parallel=4)
        step('q2_%d' % C, 235 * eps + 896 * eta - 38 * sig + 54 * al + 12 * rho
             + 12 * C * delta - q, **{'q1_%d' % C: 1, 'overlap%d' % C: 6})
        step('q3_%d' % C, 357 * eps + 896 * eta + 58 * al + 12 * C * delta - q,
             **{'q2_%d' % C: 1, 'sig': 38, 'pencil': 4})
        step('q4_%d' % C, (1981 + 60 * C) * eps + (5855 + 192 * C) * eta - q,
             **{'q3_%d' % C: 1, 'angle': 29, 'defect': 12 * C})
    bound9, bound12 = 1952 + 64 * 9, 1952 + 64 * 12
    assert (bound9, bound12) == (2528, 2720)
    step('final9', bound9 * (3 * d - r) - d, q4_9=1, eps=4 * 9 - 29)
    step('final12', bound12 * (3 * d - r) - d, q4_12=1, eps=4 * 12 - 29)
    # rank ratios
    n9 = Fraction(3 * 7583 + 2528, 7583)
    n12 = Fraction(3 * 8159 + 2720, 8159)
    assert n9 == Fraction(25277, 7583) == Fraction(10, 3) + Fraction(1, 22749)
    assert n12 == Fraction(27197, 8159) == Fraction(10, 3) + Fraction(1, 24477)
    # the point showing that 25277/7583 is best possible for the twelve
    # inequalities; it also satisfies (R0), delta >= 0 and the C = 12 row
    pt = dict(zip(('r', 'd', 'q', 'H', 's', 'al', 'rho', 'k', 'h', 'f', 'p', 'e', 'T'),
                  (454980, 151680, 151660, 151660, 303320, 1710, 570, 1710,
                   151500, 113745, 417225, 9165, 450090)))
    original = ('triple', 'tetra', 'domain', 'cross', 'clean', 'complement', 'test',
                'pencil', 'corner', 'joint', 'shorter', 'cover', 'parallel',
                'direction', 'cap')
    assert all(rows[x].value(pt) >= 0 for x in original)
    assert Fraction(3 * pt['r'] + pt['d'], pt['r']) == Fraction(25277, 7583)
    # integer consequences: minimal ranks for small block sizes
    ceil = [-((-25277 * b) // 7583) for b in (1, 2, 3, 4, 5, 6, 9)]
    assert ceil == [4, 7, 11, 14, 17, 21, 31]
    assert 6 * 25277 - 20 * 7583 == 2
    print('[certificate] 7583 n >= 25277 r and 8159 n >= 27197 r verified exactly; '
          'block size 6 forces rank >= 21')


def pg33_certificate():
    r, q, n, al, be, sg, eta, tau, pi0 = (V(x) for x in
                                          ('r', 'q', 'n', 'al', 'be', 'sg', 'eta', 'tau', 'pi0'))
    z = r - 2 * q + al
    rows = {
        'seven': 19 * q - 9 * r + 4 * be - 6 * sg,
        'three_z': 4 * be + 2 * sg - 2 * eta - 3 * z,
        'pair': 2 * be - z - sg,
        'eta': eta,
        'outside': eta - sg + 3 * (al - be),
        'parallel': pi0 - 4 * be + 4 * al - 2 * tau + sg,
        'triangle': tau - r + 4 * q - 4 * al,
        'separation': n - 14 * r + 25 * q - 12 * pi0,
        'span': n - 4 * r - 2 * q,
    }
    st = dict(rows)

    def step(name, expr, **mult):
        assert combine(st, mult) == expr, name
        st[name] = expr
    step('beta', 16 * be - 18 * r + 37 * q - 9 * al, seven=1, three_z=3, eta=6)
    step('zbound', 6 * al - 2 * be - 3 * z, three_z=1, outside=2)
    step('alpha', 15 * al - 42 * r + 85 * q, beta=1, zbound=8)
    step('pi6', 6 * pi0 - 21 * r + 67 * q - 24 * al - 20 * be, parallel=6,
         seven=1, triangle=12)
    step('pi24', 24 * pi0 - 174 * r + 453 * q - 141 * al, pi6=4, beta=5)
    step('pi30', 30 * pi0 - 711 * r + 1565 * q, pi24=Fraction(5, 4),
         alpha=Fraction(141 * 5, 15 * 4))
    step('n5', 5 * n - 1492 * r + 3255 * q, separation=5, pi30=2)
    step('final', 3265 * n - 16004 * r, n5=2, span=3255)
    assert Fraction(16004, 3265) > Fraction(490168, 100000)
    assert Fraction(16004, 3265) < Fraction(490169, 100000)
    # optimality of 16004/3265 for these nine inequalities: an explicit point
    names = ['r', 'q', 'n', 'al', 'be', 'sg', 'eta', 'tau', 'pi0']
    tight = ['seven', 'three_z', 'eta', 'outside', 'parallel', 'triangle',
             'separation', 'span']
    A = [[rows[x].t.get(v, Fraction(0)) for v in names] for x in tight]
    A.append([Fraction(1)] + [Fraction(0)] * 8)
    rhs = [Fraction(0)] * 8 + [Fraction(3265)]
    sol = solve_exact(A, rhs)
    pt = dict(zip(names, sol))
    assert all(rows[x].value(pt) >= 0 for x in rows)
    assert pt['n'] == 16004 and pt['r'] == 3265
    # the same point scaled by 6, as printed in the paper
    ipt = dict(zip(names, (19590, 8832, 96024, 4804, 4317, 1461, 0, 3478, 3547)))
    assert all(ipt[v] == 6 * pt[v] for v in names)
    assert all(rows[x].value(ipt) >= 0 for x in rows)
    assert rows['pair'].value(ipt) > 0
    assert all(rows[x].value(ipt) == 0 for x in tight)
    print('[certificate] PG(3,3): 3265 n >= 16004 r, optimal for its nine inputs;'
          ' 16004/3265 > 4.90168')


def solve_exact(A, b):
    n = len(A[0])
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    assert len(M) == n
    for col in range(n):
        piv = next(i for i in range(col, n) if M[i][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = Fraction(1, M[col][col])
        M[col] = [x * inv for x in M[col]]
        for i in range(n):
            if i != col and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [x - fac * y for x, y in zip(M[i], M[col])]
    return [M[i][n] for i in range(n)]


def pg33_geometry():
    """Incidence facts of PG(3,3) used in Section 9 and Corollary F."""
    def nrm(v):
        v = tuple(x % 3 for x in v)
        lead = next(x for x in v if x)
        return tuple((x * lead) % 3 for x in v)

    def add(*vs):
        return tuple(sum(c) % 3 for c in zip(*vs))

    def sub(u, v):
        return tuple((a - b) % 3 for a, b in zip(u, v))

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v)) % 3

    def rank3(vecs):
        rows = [[x % 3 for x in v] for v in vecs]
        rk = 0
        for c in range(len(rows[0])):
            piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
            if piv is None:
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            inv = rows[rk][c]
            rows[rk] = [(x * inv) % 3 for x in rows[rk]]
            for i in range(len(rows)):
                if i != rk and rows[i][c]:
                    f = rows[i][c]
                    rows[i] = [(x - f * y) % 3 for x, y in zip(rows[i], rows[rk])]
            rk += 1
        return rk

    def line(u, v):
        return {nrm(u), nrm(v), nrm(add(u, v)), nrm(sub(u, v))}
    pts = [v for v in product(range(3), repeat=4) if any(v) and nrm(v) == v]
    assert len(pts) == 40

    def planes_through(vecs):
        return [H for H in pts if all(dot(H, v) == 0 for v in vecs)]
    # the displaced triangle
    e1, e2, e3 = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)
    g = add(e1, e2, e3)
    d, e, f = add(e1, e2), add(e1, e3), add(e2, e3)
    for c, cd, base in ((e3, d, e3), (e2, e, e2), (e1, f, e1)):
        assert line(c, cd) == {nrm(c), nrm(cd), nrm(g), nrm(add(g, base))}
    quad = [g, add(g, e3), add(g, e2), add(g, e1)]
    assert rank3(quad) == 3 and all(rank3(t) == 3 for t in combinations(quad, 3))
    assert rank3([d, e, f]) == 3
    assert line(d, e3) != line(e1, e2) and nrm(d) in line(e1, e2)
    assert any(dot(H, e1) for H in planes_through([e2, e3]))
    assert any(dot(H, e2) for H in planes_through([e1, e3]))
    # charts: G = [e0], M = {x0 = 0}
    G = (1, 0, 0, 0)
    dirs = [v for v in pts if v[0] == 0]
    assert len(dirs) == 13
    Mn = (1, 0, 0, 0)
    mlines = {frozenset(line(u, v)) for u, v in combinations(dirs, 2)}
    assert len(mlines) == 13

    def through(b):
        hs = planes_through(list(b))
        assert len(hs) == 4 and Mn in hs
        central = [H for H in hs if dot(H, G) == 0]
        assert len(central) == 1
        return central[0], [H for H in hs if H != Mn and H != central[0]]
    for b in mlines:
        cen, other = through(b)
        assert rank3([Mn, cen] + other[:1]) == 2           # collinear dual points
        for c in mlines:
            if c != b:
                assert rank3([Mn, cen, through(c)[0]]) == 3
    for m in dirs:
        lines_m = [b for b in mlines if m in b]
        assert len(lines_m) == 4
        for b, c, dd in permutations(lines_m, 3):
            cb, cc, cd = through(b)[0], through(c)[0], through(dd)[0]
            assert rank3([cb, cc, cd]) == 2 and rank3([cb, cc, cd, Mn]) == 3
            for bp in through(b)[1]:
                four = [Mn, cc, cd, bp]
                assert rank3(four) == 3
                assert all(rank3(t) == 3 for t in combinations(four, 3))
    # edges: for directions j, k with v_j - v_k representing m and a line
    # c through m other than jk, the points g+v_j, g+v_k lie on a common
    # non-central plane through c, and g-v_j, g-v_k on the other one
    count = 0
    for vj, vk in permutations(dirs, 2):
        for sj, sk in product((1, 2), repeat=2):
            uj = tuple((sj * x) % 3 for x in vj)
            uk = tuple((sk * x) % 3 for x in vk)
            m = nrm(sub(uj, uk))
            b = frozenset(line(vj, vk))
            for c in mlines:
                if m in c and c != b:
                    cen, other = through(c)
                    plus = [H for H in other if dot(H, add(G, uj)) == 0]
                    minus = [H for H in other if dot(H, sub(G, uj)) == 0]
                    assert len(plus) == 1 and len(minus) == 1 and plus != minus
                    assert dot(plus[0], add(G, uk)) == 0
                    assert dot(minus[0], sub(G, uk)) == 0
                    count += 1
    assert count == 13 * 12 * 4 * 3
    # normalized representatives on a line of directions
    for b in mlines:
        for i in b:
            w = next(x for x in b if x != i)
            reps = [add(tuple((al * x) % 3 for x in i), w) for al in range(3)]
            assert {nrm(v) for v in reps} == set(b) - {i}
            assert add(*reps) == (0, 0, 0, 0)
            assert all(nrm(sub(u, v)) == i for u, v in permutations(reps, 2))
    # separation: planes missing a = [e0] are s = h(u) for the 27 forms h
    assert len([H for H in pts if dot(H, G)]) == 27
    forms = list(product(range(3), repeat=3))
    pp = [v for v in product(range(3), repeat=3) if any(v) and
          next(x for x in v if x) == 1]
    for u in pp:
        vals = [sum(a * b for a, b in zip(h, u)) % 3 for h in forms]
        assert vals.count(0) == 9 and vals.count(1) == 9
        for w in pp:
            if w != u:
                for s0 in range(3):
                    assert sum(1 for h in forms
                               if sum(a * b for a, b in zip(h, u)) % 3 in (0, 1)
                               and sum(a * b for a, b in zip(h, w)) % 3 == s0) == 6
    # Corollary F: the block-diagonal sub-pattern of PG(D,3)
    plane = [v for v in product(range(3), repeat=3) if any(v) and
             next(x for x in v if x) == 1]
    for D in (3, 4, 5):
        unit = [tuple(1 if t == i else 0 for t in range(D + 1)) for i in range(3, D + 1)]
        cols = [p + (0,) * (D - 2) for p in plane] + unit
        rows = [L + (0,) * (D - 2) for L in plane] + unit
        for i, L in enumerate(rows):
            for j, x in enumerate(cols):
                opp = sum(a * b for a, b in zip(L, x)) % 3 != 0
                if i < 13 and j < 13:
                    assert opp == (sum(a * b for a, b in zip(plane[i], plane[j])) % 3 != 0)
                else:
                    assert opp == (i == j)
    assert Fraction(25277, 7583) > 3
    print('[PG(3,3)] displaced triangle, chart planes, edge planes, separation '
          'counts and the Corollary F sub-pattern verified')


def pg33_matrices():
    pts = [v for v in product(range(3), repeat=4) if any(v) and
           next(x for x in v if x) == 1]
    assert len(pts) == 40
    chi = (0, 1, -1)
    Q = [[chi[sum(a * b for a, b in zip(x, y)) % 3] for y in pts] for x in pts]
    N = [[abs(v) for v in row] for row in Q]
    for i in range(40):
        for j in range(40):
            gq = sum(Q[i][k] * Q[j][k] for k in range(40))
            gn = sum(N[i][k] * N[j][k] for k in range(40))
            assert gq == (27 if i == j else 0)
            assert gn == (27 if i == j else 18)
            # over F2, N N^T = I, so N is invertible there
            assert gn % 2 == (1 if i == j else 0)
    print('[PG(3,3)] Q Q^T = 27 I_40 and N N^T = 9 I + 18 J verified')


def f64_mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 67               # z^6 = z + 1
    return out


def size_two_rank_seven():
    """A fitting of PG(2,3) with 2 x 2 blocks of total rank 7 over F64."""
    inv = [0] + [next(y for y in range(1, 64) if f64_mul(x, y) == 1)
                 for x in range(1, 64)]
    w = 58
    assert f64_mul(w, w) == 59 and f64_mul(w, 59) == 1
    omega = (1, 58, 59)
    X = [[[25, 16], [2, 3]], [[54, 14], [55, 44]], [[5, 22], [53, 31]]]
    S = [[0, 0], [49, 26], [26, 43]]
    Y = [[25, 3], [7, 54], [31, 52]]
    Zm = [[[0, 1], [9, 0]], [[25, 2], [0, 31]], [[43, 4], [23, 55]]]
    U = [[1, 1], [0, 53], [2, 45]]
    weights = [0, 1, 0, 1, 0, 1, 2]

    def twist(row, u):
        return [f64_mul(v, omega[(i * u) % 3]) for v, i in zip(row, weights)]

    def diag(i, x):
        return [x if i == j else 0 for j in range(2)]
    points = {(1, 0, 0): [diag(i, 1) + [0] * 5 for i in range(2)]}
    lines = {(0, 0, 1): [[0] * 4 + diag(i, 1) + [0] for i in range(2)]}
    for j in range(3):
        points[(j, 1, 0)] = [diag(i, omega[j]) + diag(i, 1) + [0] * 3 for i in range(2)]
        lines[(0, 1, -j % 3)] = [[0] * 2 + diag(i, 1) + diag(i, S[j][i]) + [0]
                                 for i in range(2)]
        for u in range(3):
            points[(u, j, 1)] = [twist(X[j][i] + diag(i, S[j][i]) + diag(i, 1)
                                       + [Y[j][i]], u) for i in range(2)]
            lines[(1, -j % 3, -u % 3)] = [twist(diag(i, 1) + diag(i, omega[j])
                                                + Zm[j][i] + [U[j][i]], -u % 3)
                                          for i in range(2)]
    assert len(points) == len(lines) == 13

    def dot(a, b):
        z = 0
        for x, y in zip(a, b):
            z ^= f64_mul(x, y)
        return z

    def rank(rows):
        rows = [list(r) for r in rows]
        rk = 0
        ncol = len(rows[0])
        for c in range(ncol):
            pr = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
            if pr is None:
                continue
            rows[rk], rows[pr] = rows[pr], rows[rk]
            iv = inv[rows[rk][c]]
            rows[rk] = [f64_mul(iv, x) for x in rows[rk]]
            for i in range(len(rows)):
                if i != rk and rows[i][c]:
                    fac = rows[i][c]
                    rows[i] = [x ^ f64_mul(fac, y) for x, y in zip(rows[i], rows[rk])]
            rk += 1
        return rk
    full = []
    zero = invertible = 0
    for L, lrows in lines.items():
        for lr in lrows:
            full.append([dot(lr, pr) for pv in points.values() for pr in pv])
        for P, prows in points.items():
            block = [[dot(lr, pr) for pr in prows] for lr in lrows]
            if sum(a * b for a, b in zip(L, P)) % 3 == 0:
                assert block == [[0, 0], [0, 0]]
                zero += 1
            else:
                det = f64_mul(block[0][0], block[1][1]) ^ f64_mul(block[0][1], block[1][0])
                assert det != 0
                invertible += 1
    assert (zero, invertible) == (52, 117)
    assert rank(full) == 7
    # F4 = {0, 1, w, w^2} inside F64 and F64 has degree 3 over it
    assert {f64_mul(x, x) ^ x for x in (0, 1)} == {0} and f64_mul(w, w) ^ w == 1
    print('[plane] size-two rank-seven fitting over F64: 52 zero blocks, 117 '
          'invertible blocks, rank 7; restriction of scalars to F4 gives size 6, rank 21')


def main():
    start = time.time()
    self_audit()
    check_plane_basics()
    check_frame_changes()
    nine_infinities()
    cap_closure()
    check_binary_corner()
    check_two_center()
    check_ray_test()
    check_affine_cover()
    check_parallel_class()
    plane_certificate()
    size_two_rank_seven()
    pg33_certificate()
    pg33_geometry()
    pg33_matrices()
    mask_support_table()
    mask_small_cases()
    t0 = time.time()
    finite_range()
    t1 = time.time()
    analytic_tail()
    t2 = time.time()
    print('timing: finite %ds, analytic %ds' % (int(t1 - t0), int(t2 - t1)))
    print('ALL CHECKS PASSED in %d s' % int(time.time() - start))
    return 0


if __name__ == '__main__':
    sys.exit(main())
