#!/usr/bin/env python3
"""Exact verification script accompanying the paper

    Oblivious Deterministic Linear-Size Fixed-Wire Compilation
    for 3-CNF Below 0.26k and General CNF Length

Run with
    python3 -B -W error verify.py

Pure standard library.  The script uses no floating-point arithmetic at all:
every number is an int or a fractions.Fraction, and every power of two at a
rational exponent is enclosed by certified fixed-point interval arithmetic
(alternating exponential series with directed rounding and a certified
enclosure of ln 2).  Section 0 parses this file and refuses to run if it finds
a float literal, a reference to the name `float`, a true division operator, or
an import of a floating-point module.

Sections (numbering follows the paper):
  0  self-audit of the source (zero-float policy)
  1  certified powers of two; literature constants and headline comparisons
  2  framework constants: covering lists, router, expander parameters
  3  Boolean identities behind every deterministic reduction
  4  Theorem A: weights, interface, degree 3, degree 4, degree 5, degree >= 6
  5  monotone functions on four boundary bits (degree-four closure)
  6  Theorem C: interface and all 197 branching vectors
  7  Theorem B: general CNF (endpoint, low degree, cubic, degree five)
  8  live end-to-end fixed-wire compiler suite (160 formulas, truth tables)
"""

import ast
import sys
import time
from fractions import Fraction as F
from itertools import combinations, permutations, product

RESULTS = []


def section(title):
    def wrap(fn):
        RESULTS.append((title, fn))
        return fn
    return wrap


def fdiv(x, y):
    """Exact quotient of two rationals without the true-division operator."""
    x, y = F(x), F(y)
    assert y != 0
    return F(x.numerator * y.denominator, x.denominator * y.numerator)


# ---------------------------------------------------------------------------
# Section 0: zero-float self-audit
# ---------------------------------------------------------------------------

FORBIDDEN_MODULES = {"math", "cmath", "decimal", "random", "statistics",
                     "numpy", "scipy", "fractions_float"}
FORBIDDEN_ATTRS = {"log", "log2", "log10", "log1p", "sqrt", "exp", "expm1",
                   "fsum", "pow", "isqrt_float", "hypot"}


def self_audit():
    with open(__file__, encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source)
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                bad.append(("float literal", node.lineno))
        elif isinstance(node, ast.Name):
            if node.id in ("float", "complex"):
                bad.append(("float name", node.lineno))
        elif isinstance(node, ast.Attribute):
            if node.attr in FORBIDDEN_ATTRS:
                bad.append(("float math attribute", node.lineno))
        elif isinstance(node, ast.BinOp) and type(node.op).__name__ == "Div":
            bad.append(("true division", node.lineno))
        elif isinstance(node, ast.AugAssign) and type(node.op).__name__ == "Div":
            bad.append(("true division", node.lineno))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_MODULES:
                    bad.append(("forbidden import", node.lineno))
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in FORBIDDEN_MODULES:
                bad.append(("forbidden import", node.lineno))
    assert not bad, bad
    return "0 float literals, 0 float names, 0 true divisions, 0 float-module imports"


# ---------------------------------------------------------------------------
# Section 1: certified powers of two
# ---------------------------------------------------------------------------

PREC = 200
ONE = 1 << PREC


def _ln2_fixed():
    # ln 2 = sum_{k>=1} 1/(k 2^k); the tail after N terms is below 2^-N.
    n_terms = PREC + 20
    s = F(0)
    for k in range(1, n_terms + 1):
        s += F(1, k << k)
    lo = (s.numerator << PREC) // s.denominator
    hi_frac = s + F(1, 1 << n_terms)
    hi = -((-(hi_frac.numerator << PREC)) // hi_frac.denominator)
    assert lo < hi
    return lo, hi


LN2_LO, LN2_HI = _ln2_fixed()
N_SERIES = 72  # even; terms z^k/k! with z < 1 are below 2^-PREC long before this


def _exp_neg_upper(z):
    """Upper bound (fixed point) for exp(-z/ONE), 0 <= z < ONE."""
    total = ONE
    term_hi, term_lo = ONE, ONE
    for k in range(1, N_SERIES + 1):
        term_hi = -((-(term_hi * z)) // (k * ONE))
        term_lo = (term_lo * z) // (k * ONE)
        if k % 2:
            total -= term_lo
        else:
            total += term_hi
    return total


def _exp_neg_lower(z):
    """Lower bound (fixed point) for exp(-z/ONE), 0 <= z < ONE."""
    total = ONE
    term_hi, term_lo = ONE, ONE
    for k in range(1, N_SERIES + 2):
        term_hi = -((-(term_hi * z)) // (k * ONE))
        term_lo = (term_lo * z) // (k * ONE)
        if k % 2:
            total -= term_hi
        else:
            total += term_lo
    return total


def pow2_neg(x):
    """Certified enclosure (lo, hi) of 2^(-x) for rational x >= 0."""
    x = F(x)
    assert x >= 0
    n = x.numerator // x.denominator
    f = x - n
    a, b = f.numerator, f.denominator
    z_lo = (a * LN2_LO) // b
    z_hi = -((-(a * LN2_HI)) // b)
    assert 0 <= z_lo <= z_hi < ONE
    e_hi = _exp_neg_upper(z_lo)
    e_lo = _exp_neg_lower(z_hi)
    assert 0 < e_lo <= e_hi
    return F(e_lo, ONE << n), F(e_hi, ONE << n)


def pow2(x):
    """Certified enclosure (lo, hi) of 2^x for any rational x."""
    x = F(x)
    if x <= 0:
        return pow2_neg(-x)
    lo, hi = pow2_neg(x)
    return fdiv(1, hi), fdiv(1, lo)


def kraft(vec):
    """Return (lo, hi, exact) for sum_i 2^(-s_i); exact is a Fraction if all s_i are integers."""
    vec = [F(s) for s in vec]
    assert all(s >= 0 for s in vec)
    if all(s.denominator == 1 for s in vec):
        val = sum((F(1, 1 << s.numerator) for s in vec), F(0))
        return val, val, val
    lo = hi = F(0)
    for s in vec:
        a, b = pow2_neg(s)
        lo += a
        hi += b
    return lo, hi, None


def kraft_ok(vec):
    lo, hi, exact = kraft(vec)
    if exact is not None:
        return exact <= 1
    if hi <= 1:
        return True
    if lo > 1:
        return False
    raise AssertionError(("undecided Kraft sum", vec))


def kraft_upper(vec):
    return kraft(vec)[1]


def dec(x, digits=6, up=True):
    """Decimal string of a Fraction rounded up (or down) at the given digits."""
    x = F(x)
    scale = 10 ** digits
    if up:
        v = -((-(x.numerator * scale)) // x.denominator)
    else:
        v = (x.numerator * scale) // x.denominator
    sign = "-" if v < 0 else ""
    v = abs(v)
    return "%s%d.%0*d" % (sign, v // scale, digits, v % scale)


def pow2_lt(x, c):
    """Certify 2^x < c for rationals x, c."""
    return pow2(x)[1] < F(c)


def pow2_gt(x, c):
    """Certify 2^x > c for rationals x, c."""
    return pow2(x)[0] > F(c)


@section("1. certified powers of two, literature constants and headline comparisons")
def check_constants():
    # sanity of the enclosure machinery against exact dyadic values
    for k in range(0, 6):
        lo, hi = pow2_neg(k)
        assert lo <= F(1, 1 << k) <= hi and hi - lo < F(1, 1 << 150)
    lo, hi = pow2(F(1, 2))
    assert lo * lo < 2 < hi * hi
    # Peng--Xiao 1.0638^L specialized to 3-CNF: 1.0638^3 and 3 log2(1.0638)
    b3 = F(10638, 10000) ** 3
    assert b3 == F(1203871014072, 10 ** 12)
    assert pow2_lt(F(26768, 100000), b3) and pow2_gt(F(26769, 100000), b3)
    assert pow2_lt(F(1003, 3747), b3) and pow2_gt(F(2657, 9926), b3)
    # Theorem A: 3r = 13059/50000 = 0.26118; eps = 1/150000 gives exactly 0.2612
    r1 = F(4353, 50000)
    assert 3 * r1 == F(26118, 100000)
    assert 3 * (r1 + F(1, 150000)) == F(2612, 10000)
    assert pow2_lt(F(2612, 10000), F(11985, 10000))           # 2^0.2612 < 1.1985
    assert pow2_lt(F(8706, 100000), F(106221, 100000))        # 2^0.08706 < 1.06221
    assert pow2_gt(F(8706, 100000), F(10622, 10000))          # 2^0.08706 > 1.0622
    assert pow2_gt(3 * r1, F(1198, 1000)) and pow2_lt(3 * r1, F(11985, 10000))
    assert 3 * r1 < F(26768, 100000)
    # Theorem C: R = 17299/200000, 3R = 0.259485 < 0.25949 = 3(R + 1/600000)
    R = F(17299, 200000)
    assert 3 * R == F(51897, 200000) and 3 * (R + F(1, 600000)) == F(25949, 100000)
    assert pow2_lt(F(25949, 100000), F(11971, 10000))         # 2^0.25949 < 1.1971
    assert pow2_lt(F(25949, 300000), F(10618, 10000))         # 2^(0.25949/3) < 1.0618
    assert F(1156, 100) < fdiv(1, R) < F(1157, 100)
    # Theorem B: r_t = 703/8040 per literal, 703/2680 per clause at width three
    rt = F(703, 8040)
    assert pow2_gt(rt, F(1062481566, 10 ** 9)) and pow2_lt(rt, F(1062481567, 10 ** 9))
    assert pow2_gt(rt, F(106248, 100000))                     # NOTE: 2^(703/8040) > 1.06248
    assert pow2_lt(rt, F(1062482, 10 ** 6))                   # but < 1.062482 < 1.0638
    assert 3 * rt == F(703, 2680)
    assert pow2_gt(3 * rt, F(1199400461, 10 ** 9)) and pow2_lt(3 * rt, F(1199400462, 10 ** 9))
    assert F(703, 2680) < F(26768, 100000)
    # Literature bases (time bounds as printed)
    assert pow2_gt(F(926, 10000), F(10662, 10000)) and pow2_lt(F(926, 10000), F(10663, 10000))
    assert pow2_gt(F(911, 10000), F(10651, 10000)) and pow2_lt(F(911, 10000), F(10652, 10000))
    assert pow2_gt(F(30897, 100000), F(12388, 10000)) and pow2_lt(F(30897, 100000), F(1239, 1000))
    assert pow2_gt(F(10299, 100000), F(10739, 10000)) and pow2_lt(F(10299, 100000), F(10740, 10000))
    for base in (F(10646, 10000), F(10641, 10000), F(10638, 10000)):
        assert pow2_lt(rt, base) and pow2_lt(r1, base) and pow2_lt(R, base)
    # degree-regular caveat: 1.1238^((d-2)n) at d = 4, n = 3k/4 equals 1.1238^(3k/2),
    # and 2^(0.2525k) < 1.1238^(3k/2) < 2^(0.2526k)
    assert pow2_lt(F(5050, 10000), F(11238, 10000) ** 3)
    assert pow2_gt(F(5052, 10000), F(11238, 10000) ** 3)
    # Liu (ICALP 2018) 1.32793^n at all-degree-five, n = 3k/5: exponent below 0.2456k
    assert F(132793, 100000) ** 3 < pow2(5 * F(2456, 10000))[0]
    return "ln2 enclosure width 2^-%d; all headline and literature comparisons certified" % (PREC - 2)


# ---------------------------------------------------------------------------
# Section 2: framework constants
# ---------------------------------------------------------------------------

@section("2. covering lists, active-position router and expander constants")
def check_framework():
    # (1 - 2^-j)^(2^j) <= 1/2: exact for small j; general j by the binomial theorem
    for j in range(1, 13):
        n = 1 << j
        assert F(n - 1, n) ** n <= F(1, 2)
        assert (1 + F(1, n - 1)) ** n >= 1 + F(n, n - 1) >= 2
    # zig-zag norm recursion: lambda^2 + 2 lambda/8 + (lambda/8)^2 <= lambda for lambda = 2^-b, b >= 1
    for b in range(1, 65):
        lam = F(1, 1 << b)
        assert lam * lam + 2 * lam * F(1, 8) + (lam * F(1, 8)) ** 2 <= lam
    # random Cayley base graph: d^4 * 20! d^-10 (8/lambda)^20 = 20! 8^20 2^-28b < 1 from b = 5 on
    fact20 = 1
    for i in range(2, 21):
        fact20 *= i
    assert fact20 * 8 ** 20 >= 1 << (28 * 4)
    for b in range(5, 40):
        d = 1 << (8 * b)
        assert d ** 4 * fact20 * (8 << b) ** 20 < d ** 10
        assert fact20 * 8 ** 20 < 1 << (28 * b)
    # Hall load: for w <= 2 lambda N, D (w^2/(4N) + lambda w/2) <= lambda D w
    for (N, lam) in ((F(1024), F(1, 8)), (F(4096), F(1, 16))):
        w = 1
        while w <= 2 * lam * N:
            assert w * w * fdiv(1, 4 * N) + lam * w * F(1, 2) <= lam * w
            w += 1
    # index bits per vertex and the resulting rate 4 lambda (16 b + 1) -> 0
    rates = [F(4 * (16 * b + 1), 1 << b) for b in range(1, 40)]
    assert all(x > y for x, y in zip(rates[5:], rates[6:]))
    assert rates[19] < F(1, 800)
    # greedy covering lists: every product of successful subsets with mass >= 2^-j
    # is hit by a list of length <= (qB+1) 2^j (exhaustive on small menus)
    menus = [
        [(F(1, 2), F(1, 4), F(1, 4)), (F(2, 5), F(2, 5), F(1, 5))],
        [(F(1, 3), F(1, 3), F(1, 3)), (F(57, 100), F(43, 100))],
        [(F(1, 2), F(1, 2)), (F(63, 100), F(37, 100)), (F(1, 4), F(3, 4))],
    ]
    lists_built = 0
    for dists in menus:
        q = max(len(dd) for dd in dists)
        B = len(dists)
        subsets = []
        for dd in dists:
            subs = []
            for mask in range(1, 1 << len(dd)):
                S = tuple(i for i in range(len(dd)) if mask >> i & 1)
                subs.append((S, sum((dd[i] for i in S), F(0))))
            subsets.append(subs)
        tuples = list(product(*[range(len(dd)) for dd in dists]))
        for j in range(0, 5):
            fam = []
            for combo in product(*subsets):
                mass = F(1)
                for _, pm in combo:
                    mass *= pm
                if mass * (1 << j) >= 1:
                    fam.append(tuple(S for S, _ in combo))
            remaining = list(fam)
            chosen = []
            while remaining:
                best = max(tuples, key=lambda tp: sum(
                    all(tp[i] in prod_[i] for i in range(B)) for prod_ in remaining))
                hit = [pr for pr in remaining if all(best[i] in pr[i] for i in range(B))]
                # the best tuple hits at least the average fraction 2^-j
                assert len(hit) * (1 << j) >= len(remaining)
                remaining = [pr for pr in remaining if pr not in hit]
                chosen.append(best)
            assert len(chosen) <= (q * B + 1) << j
            lists_built += 1
    return "covering bound verified on %d exhaustive list constructions" % lists_built


# ---------------------------------------------------------------------------
# Section 3: Boolean identities behind the deterministic reductions
# ---------------------------------------------------------------------------

def _sat(clauses, asg):
    """clauses: list of lists of (name, sign); asg: dict name->0/1."""
    return all(any(asg[nm] == sg for nm, sg in cl) for cl in clauses)


def _exists(names, pred):
    return any(pred(dict(zip(names, bits))) for bits in product((0, 1), repeat=len(names)))


@section("3. Boolean identities for cleanups, projections, merges and transfers")
def check_identities():
    count = 0

    def all_asg(names):
        for bits in product((0, 1), repeat=len(names)):
            yield dict(zip(names, bits))

    # (a) degree-two resolution: exists x [(x v A)(~x v B)] == (A v B)
    for A, B in product((0, 1), repeat=2):
        assert any((x or A) and ((not x) or B) for x in (0, 1)) == bool(A or B)
        count += 1
    # (b) binary subsumption / literal deletion: (a v b)(a v ~b v c) == (a v b)(a v c)
    for a, b, c in product((0, 1), repeat=3):
        assert bool((a or b) and (a or (not b) or c)) == bool((a or b) and (a or c))
        count += 1
    # (c) singleton-sign binary substitution a = ~b: exists a [(a v b) & AND_i (~a v T_i)] == AND_i (b v T_i)
    for m in range(0, 4):
        for b, *T in product((0, 1), repeat=m + 1):
            lhs = any((a or b) and all((not a) or ti for ti in T) for a in (0, 1))
            assert lhs == all(b or ti for ti in T)
            count += 1
    # (d) cubic singleton cleanups (y singleton sign, ~y twice)
    for y, a, U, V, W in product((0, 1), repeat=5):
        old = (y or a or U) and ((not y) or a or V) and ((not y) or W)
        new = (y or a or U) and ((not y) or V) and ((not y) or W)
        if old and not new:      # repair: y := 0 (a is true)
            assert a and (0 or a or U) and (1 or V) and (1 or W)
        if new:
            assert old
        count += 1
    for a, U, V, W in product((0, 1), repeat=4):
        lhs = any((y or a or U) and ((not y) or (not a) or V) and ((not y) or W) for y in (0, 1))
        assert lhs == bool(a or U or W)
        count += 1
    # (e) repeated signed pair factoring:
    #     exists z [(a v b v z)(~z v U)(~z v V)] == (a v b v U)(a v b v V)
    for a, b, U, V in product((0, 1), repeat=4):
        lhs = any((a or b or z) and ((not z) or U) and ((not z) or V) for z in (0, 1))
        assert lhs == bool((a or b or U) and (a or b or V))
        count += 1
    # (f) quartic transfer: x v a, x v b, a v c and ~x v ~a v z  ==>  b v c v z;
    #     repair of a solution of the new system by flipping x or a to false
    for x, a, b, c, z in product((0, 1), repeat=5):
        base = (x or a) and (x or b) and (a or c)
        old = base and ((not x) or (not a) or z)
        new = base and (b or c or z)
        if old:
            assert new
        if new and not old:
            assert x and a and not z and (b or c)
            ok_x = b and (0 or a) and (0 or b)            # x := 0 keeps x v a, x v b
            ok_a = c and (x or 0) and (0 or c)            # a := 0 keeps x v a, a v c
            assert ok_x or ok_a
        count += 1
    # (g) three-binary quartic: x v a, x v b, ~x v c, F = c v tail
    for x, a, b, c in product((0, 1), repeat=4):
        base = (x or a) and (x or b) and ((not x) or c)
        if base:
            assert (a or c) and (b or c)                   # resolvents a v c, b v c
        for tail in ((("a", 0),), (("b", 0),), (("a", 0), ("b", 0))):
            asg = {"a": a, "b": b}
            Fc = c or any(asg[nm] == sg for nm, sg in tail)
            if base and Fc:
                assert c == 1                                # c = 1 is forced
        count += 1
    # (h) triangle projection: exists a,b [(a v b)(~a v A)(~b v B)] == A v B
    for A, B in product((0, 1), repeat=2):
        lhs = any((a or b) and ((not a) or A) and ((not b) or B) for a, b in product((0, 1), repeat=2))
        assert lhs == bool(A or B)
        count += 1
    # (i) cubic group elimination: exists x [(x v a v B)(x v C)(~x v ~y v ~z)(y v a)]
    #     == (~z v a v B)(~y v ~z v C)(y v a)
    for y, z, a, B, C in product((0, 1), repeat=5):
        lhs = any((x or a or B) and (x or C) and ((not x) or (not y) or (not z)) and (y or a)
                  for x in (0, 1))
        rhs = ((not z) or a or B) and ((not y) or (not z) or C) and (y or a)
        assert lhs == bool(rhs)
        count += 1
    # (j) mixed-clause resolution: exists y [(x v ~y v z)(y v a)(y v b)] == (x v z v a)(x v z v b)
    for x, z, a, b in product((0, 1), repeat=4):
        lhs = any((x or (not y) or z) and (y or a) and (y or b) for y in (0, 1))
        assert lhs == bool((x or z or a) and (x or z or b))
        count += 1
    # (k) AND-merge of two members with the same two positive binaries v_i v a, v_i v b
    for v1, v2, a, b, rest in product((0, 1), repeat=5):
        old = (v1 or a) and (v1 or b) and (v2 or a) and (v2 or b) and ((not v1) or (not v2) or rest)
        if old:
            m = v1 and v2
            assert (m or a) and (m or b) and ((not m) or (not m) or rest)
        count += 1
    # (l) pattern N = ~x v ~v v w, v v h, v v j, ~w v ~h v ~j: N may be replaced by ~v v w
    for x, v, w, h, j in product((0, 1), repeat=5):
        old = ((not x) or (not v) or w) and (v or h) and (v or j) and ((not w) or (not h) or (not j))
        if old and not ((not v) or w):
            if h and j:
                v2, w2 = 0, w                                 # v := 0 is harmless
            else:
                v2, w2 = v, 1                                 # w := 1 is harmless
            assert ((not v2) or w2) and (v2 or h) and (v2 or j) and ((not w2) or (not h) or (not j))
        count += 1
    # (m) monotone proxies: for monotone phi, exists z [phi(z, y2..) & (~z v y1)] == phi(y1, y2..)
    #     (checked for all 168 monotone functions in section 5)
    return "%d exhaustive identity instances" % count


# ---------------------------------------------------------------------------
# Section 4: Theorem A (3-CNF, u = 1/6, v = 1/3, r = 4353/50000)
# ---------------------------------------------------------------------------

C_SCALE = 300000000


def weights(u, v, r):
    def w(e):
        if e <= 2:
            return F(0)
        if e == 3:
            return F(u)
        if e == 4:
            return F(v)
        return e * F(r)
    return w


def interface_3cnf(u, v, r):
    """Interface conditions used by the cleanups, the framework and degrees 3, 4, >= 6."""
    w = weights(u, v, r)
    assert u >= F(1, 6) and v == 2 * u                      # degree three/four packages
    assert 2 * u <= 5 * r < 3 * u and r < u                  # degree-four transfers and merges
    assert (2 * r - u) * C_SCALE >= 2                        # signed-pair factoring pays a literal
    assert 65 * r > 1                                        # initial guesses of degree > 64
    for i in range(3, 65):
        assert w(i) <= i * r and w(i) - w(i - 1) >= r
        assert (C_SCALE * w(i)).denominator == 1
    for i, j in product(range(3, 6), repeat=2):              # singleton binary substitution
        assert w(i + j - 2) <= w(i) + w(j)
    # high degree (single pivot) hypotheses: u, v-u >= 3/20, v <= 4r, r >= 1683/20000 >= 1/12
    assert u >= F(3, 20) and v - u >= F(3, 20) and v <= 4 * r
    assert r >= F(1683, 20000) >= F(1, 12)


def unit_price_ok(drops, numerators, denom, unit_den=6):
    """Probabilities n_i/denom with (n_i/denom)^6 2^(s_i) >= 1 (one unit = 1/6 bit)."""
    assert sum(numerators) <= denom
    for s, n in zip(drops, numerators):
        assert n ** unit_den * (1 << s) >= denom ** unit_den, (drops, numerators)
    return True


def high_vectors(R0=F(1683, 20000)):
    """Degree >= 6 branching vectors (single pivot, forced partners)."""
    t, b = F(1, 12), F(1, 15)
    rows = []
    for i in range(8, 15):
        rows.append(("degree >= 7", (i * t, (28 - i) * t)))

    def D(a, B, C):
        return (6 + 2 * a - B + C) * t + b * (max(2 - B, C) if a == 1 else C)

    for a in (1, 2, 3):
        for B in range(a + 1):
            for C in range(7 - a):
                if (a, B, C) == (2, 0, 0):
                    rows.append(("degree 6, split 2-4 without binaries", (10 * R0, 14 * R0)))
                else:
                    rows.append(("degree 6 (a,b,c)=(%d,%d,%d)" % (a, B, C), (D(a, B, C), D(6 - a, C, B))))
    return rows


def five_vectors(u, v, r):
    """All degree-five branching vectors used in Theorem A (three-side outcome first)."""
    w = weights(u, v, r)
    W = 5 * r
    t = W - v
    dl = min(u, v - u) - t
    A, B = W + 4 * t, W + 6 * t

    def D(j, b, c):
        return W + (2 * j - b + c) * t + (max(2, c) if j == 1 else c) * dl

    def P(k, e):
        return W + (2 * k - 1) * t + (dl if e < 5 else 0)

    def Q(k, e):
        return W + (2 * (5 - k) + 1) * t + (dl if e == 3 else w(e) - 2 * t)

    rows = []
    for c in range(5):
        rows.append(("singleton c=%d" % c, (D(1, 0, c) + (dl if c == 0 else 0), D(4, c, 0))))
    for b in range(3):
        for c in range(4):
            if b + c == 0:
                continue
            m, n = D(2, b, c), D(3, c, b)
            tag = "binaries b=%d c=%d" % (b, c)
            if c > 0:
                rows += [(tag, (m + dl, n)), (tag, (m, n + dl))]
            elif b == 1:
                rows += [(tag + " cubic partner", (m + dl, n + dl)), (tag, (m, n + 2 * dl))]
            else:
                rows += [(tag + " cubic partner", (m + dl, n)), (tag, (m, n + 2 * dl))]
    for i in range(3):
        rows.append(("two defects i=%d" % i, (A + i * dl, B + (2 - i) * dl)))
    for vec in ((A + t + dl, B), (A + t, B + dl), (A + dl, B + t), (A, B + t + dl)):
        rows.append(("long clause and a defect", vec))
    rows.append(("case 1 binary simplification", (B + dl, A + t)))
    rows.append(("cases 2-3 binary simplification", (B, A + t + dl)))
    rows.append(("case 1 two binaries", (B + dl, A + W + 4 * t + 2 * dl, A + W + 6 * t + 2 * dl)))
    rows.append(("case 1 substitution e=3", (B + dl, A + u + W - w(6))))
    for k in (2, 3):
        for e in (3, 4, 5):
            g = u if e == 3 else t
            rows.append(("case 1 k=%d e=%d" % (k, e), (B + dl, A + P(k, e), A + Q(k, e) + g)))
    for k in (2, 3):
        for e in (4, 5):
            rows.append(("cases 2-3 k=%d e=%d" % (k, e), (B, A + dl + P(k, e), A + dl + Q(k, e) + t)))
    for k in (2, 3):
        for e in (4, 5):
            rows.append(("long two-side k=%d e=%d" % (k, e), (B, A + t + P(k, e), A + t + Q(k, e))))
    for e in (4, 5):
        rows.append(("case 4 k=3 e=%d" % e, (B, A + P(3, e), A + Q(3, e) + 2 * t)))
    for k, e, k2, e2 in product((2, 3), (4, 5), (2, 3), (4, 5)):
        rows.append(("case 4 switched (%d,%d|%d,%d)" % (k, e, k2, e2),
                     (A + P(k, e), A + Q(k, e) + 2 * t, B + P(k2, e2), B + Q(k2, e2) + 2 * t)))
    for k in (2, 3):
        for e in (4, 5):
            rows.append(("case 5 k=%d e=%d" % (k, e), (B + t, A + P(k, e), A + Q(k, e) + 2 * t)))
    rows.append(("case 6 first", (B + t, A + v + 6 * t + dl, A + 3 * v + t)))
    rows.append(("case 6 second", (B + t, A + v + 6 * t + 2 * dl, A + 3 * v)))
    return rows, dict(W=W, t=t, dl=dl, A=A, B=B, P=P, Q=Q)


TIGHT = {}


@section("4. Theorem A: interface, degree 3, degree 4, degree 5 and degree >= 6 certificates")
def check_theorem1():
    u, v, r = F(1, 6), F(1, 3), F(4353, 50000)
    interface_3cnf(u, v, r)
    w = weights(u, v, r)
    # ---- degree three (units of u >= 1/6 bit): explicit probabilities over 1000
    table3 = [((6, 6), (500, 500)), ((6, 7), (500, 500)), ((5, 8), (570, 430)),
              ((4, 9), (640, 360)), ((7, 11, 12), (450, 290, 260)),
              ((9, 9, 11), (355, 355, 290)), ((9, 10, 10), (360, 320, 320))]
    for drops, nums in table3:
        unit_price_ok(drops, nums, 1000)
    assert F(1, 2) ** 6 * 2 ** 6 == 1                       # triangle: mass 1/2, six drops
    assert F(1, 2) ** 6 * 2 ** 8 >= 1                       # four-cycle: fair bit, eight drops
    # triangle label mass: twelve labels, exhaustive over normalized witnesses
    mass_min = None
    for false_vertex in range(3):
        for false_mate in product((0, 1), repeat=3):       # which mate is false in the other groups
            good = F(0)
            for v1 in range(3):
                if v1 == false_vertex:
                    continue                               # first vertex must be true
                for v2 in range(3):
                    if v2 == v1:
                        continue
                    for mate in (0, 1):
                        if v2 == false_vertex:
                            ok = True                      # both mates of the false vertex are true
                        else:
                            ok = (mate != false_mate[v2])  # exactly one mate is false
                        if ok:
                            good += F(1, 12)
            mass_min = good if mass_min is None else min(mass_min, good)
    assert mass_min == F(1, 2)
    # ---- degree four (units of u): general prices and special rules
    table4 = [((6, 6), (1, 1), 2), ((4, 9), (63, 37), 100), ((5, 8), (57, 43), 100),
              ((6, 7), (1, 1), 2), ((7, 7), (1, 1), 2)]
    for drops, nums, den in table4:
        unit_price_ok(drops, nums, den)
    for a in range(1, 4):                                   # counts 2+2a-A+B and 2+2(4-a)-B+A
        for A_ in range(a + 1 if a >= 2 else 1):            # a singleton sign is never binary
            for B_ in range(5 - a if 4 - a >= 2 else 1):
                x, y = 2 + 2 * a - A_ + B_, 2 + 2 * (4 - a) - B_ + A_
                assert x + y == 12 and min(x, y) >= 4
    unit_price_ok((8,), (2,), 5)                            # triangle rule: mass 2/5 for 8 drops
    unit_price_ok((7,), (9,), 20)                           # mass 9/20 for 7 drops
    assert F(2, 5) + F(3, 5) * F(3, 4) <= 1 and F(3, 5) * F(3, 4) == F(9, 20)
    unit_price_ok((6,), (1,), 2)                            # closure: fair bit, six units
    # marks (units of u): cubic mark u, quartic mark u, double quartic 2u, assigned quartic 2u
    assert w(3) - w(2) == u and w(4) - w(3) == u and w(4) - w(2) == 2 * u
    # weight increase by one occurrence from a degree <= 5 variable costs at most one unit
    assert w(4) - w(3) <= u and w(5) - w(4) <= u and w(6) - w(5) <= u
    # ---- degree five
    rows, prm = five_vectors(u, v, r)
    W, t, dl, A, B = prm["W"], prm["t"], prm["dl"], prm["A"], prm["B"]
    assert W == F(4353, 10000) and t == F(3059, 30000) and dl == F(647, 10000)
    assert 0 < dl < t and W >= 4 * t
    # mark lemma
    assert W - v >= t and W - u >= 2 * t + dl                        # degree five: one/two marks
    assert v - u >= t + dl and v >= 2 * (t + dl) and u >= t + dl     # degrees four and three
    assert u >= t + dl and v >= t + 2 * dl and v >= 2 * t + 2 * dl and W >= 2 * t + 2 * dl
    assert v - 2 * r >= t and 2 * r >= t                             # substitution gains at e = 4, 5
    worst = []
    for tag, vec in rows:
        assert kraft_ok(vec), (tag, vec)
        worst.append((kraft_upper(vec), tag, vec))
    worst.sort(reverse=True)
    TIGHT["thm1-five"] = worst[:6]
    # the restriction e in {4,5} in cases 2-3 is load-bearing: e = 3 would fail
    P, Q = prm["P"], prm["Q"]
    for k in (2, 3):
        bad = (B, A + dl + P(k, 3), A + dl + Q(k, 3) + t)
        if k == 2:
            assert kraft(bad)[0] > 1
    # ---- degree >= 6 (valid for every r >= 1683/20000)
    hrows = high_vectors()
    hworst = []
    for tag, vec in hrows:
        assert kraft_ok(vec), (tag, vec)
        hworst.append((kraft_upper(vec), tag, vec))
    hworst.sort(reverse=True)
    TIGHT["high"] = hworst[:4]
    assert kraft((F(1), F(1)))[2] == 1                      # (a,b,c) = (3,0,0): exactly (1,1)
    t12 = F(1, 12)
    assert kraft((10 * t12, 14 * t12))[0] > 1               # the plain (10t,14t) fails ...
    assert kraft((10 * F(21, 250), 14 * F(21, 250)))[0] > 1  # ... and so would R = 21/250
    return ("%d degree-5 vectors (max Kraft %s), %d degree>=6 vectors (max %s)"
            % (len(rows), dec(worst[0][0], 7), len(hrows), dec(hworst[0][0], 7)))


# ---------------------------------------------------------------------------
# Section 5: monotone functions of four boundary bits (degree-four closure)
# ---------------------------------------------------------------------------

def _monotone_tables(nbits=4):
    pts = list(range(1 << nbits))
    tables = []
    for tab in range(1 << (1 << nbits)):
        ok = True
        for x in pts:
            if not tab >> x & 1:
                continue
            for i in range(nbits):
                y = x | (1 << i)
                if not tab >> y & 1:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            tables.append(tab)
    return tables


def _canonical_cnf(tab, nbits=4):
    """Inclusion-minimal positive clauses (bitmasks) implied by a nonzero monotone table."""
    ones = [x for x in range(1 << nbits) if tab >> x & 1]
    implied = [S for S in range(1, 1 << nbits) if all(x & S for x in ones)]
    return [S for S in implied if not any(T != S and T & S == T for T in implied)]


def _cnf_table(cnf, nbits=4):
    tab = 0
    for x in range(1 << nbits):
        if all(x & S for S in cnf):
            tab |= 1 << x
    return tab


def _multiplicities(cnf, nbits=4):
    return [sum(1 for S in cnf if S >> i & 1) for i in range(nbits)]


def _proxy_cost(cnf, nbits=4):
    return sum(max(0, m - 1) for m in _multiplicities(cnf, nbits))


@section("5. monotone functions on four boundary bits (closure projection)")
def check_monotone():
    tables = _monotone_tables()
    assert len(tables) == 168                                  # Dedekind number M(4)
    nonzero = [tb for tb in tables if tb]
    cnfs = {tb: _canonical_cnf(tb) for tb in nonzero}
    for tb, cnf in cnfs.items():
        assert _cnf_table(cnf) == tb                           # canonical CNF represents f
        assert max(_multiplicities(cnf) + [0]) <= 3            # proxies have degree <= 4
    read_once = [tb for tb in nonzero if max(_multiplicities(cnfs[tb]) + [0]) <= 1]
    assert len(read_once) == 52
    ro = set(read_once)
    exceptions = [tb for tb in nonzero
                  if not any((g | h) == tb for g in read_once for h in read_once if g in ro and h in ro)]
    assert len(exceptions) == 4
    for tb in exceptions:
        cnf = cnfs[tb]
        assert len(cnf) == 3 and all(bin(S).count("1") == 3 for S in cnf)
        assert _proxy_cost(cnf) == 5
    # at most three effective bits: canonical CNF costs at most three units
    for tb in nonzero:
        used = 0
        for S in cnfs[tb]:
            used |= S
        if bin(used).count("1") <= 3:
            assert _proxy_cost(cnfs[tb]) <= 3
    # one touched variable, four boundary clauses: hj v (H0 & Q) v (H1 & r), 32 tables, cost <= 4
    H_, J_, Q_, R_ = 0, 1, 2, 3

    def val(x, i):
        return x >> i & 1
    count32 = 0
    for H0, H1 in product(("1", "h", "j", "hj"), repeat=2):
        for Qs in ("q", "qr"):
            tab = 0
            for x in range(16):
                def hv(e):
                    return {"1": 1, "h": val(x, H_), "j": val(x, J_),
                            "hj": val(x, H_) & val(x, J_)}[e]
                qv = val(x, Q_) if Qs == "q" else val(x, Q_) & val(x, R_)
                f = (val(x, H_) & val(x, J_)) | (hv(H0) & qv) | (hv(H1) & val(x, R_))
                tab |= f << x
            assert tab in cnfs
            assert _proxy_cost(cnfs[tab]) <= 4
            count32 += 1
    assert count32 == 32
    # proxy lifting: replacing the uses of a multiply used input i by a fresh z with (~z v y_i)
    # preserves the projected function, for every nonzero monotone table
    for tb, cnf in cnfs.items():
        mult = _multiplicities(cnf)
        multi = [i for i in range(4) if mult[i] >= 2]
        for x in range(16):
            target = tb >> x & 1
            found = 0
            for zbits in range(1 << len(multi)):
                z = {i: zbits >> k & 1 for k, i in enumerate(multi)}
                if any(z[i] and not x >> i & 1 for i in multi):
                    continue                                     # clause ~z_i v y_i
                ok = True
                for S in cnf:
                    if not any((z[i] if i in z else x >> i & 1) for i in range(4) if S >> i & 1):
                        ok = False
                        break
                if ok:
                    found = 1
                    break
            assert found == target
    return "168 monotone tables; 52 read-once; 4 exceptions of cost 5; 32 special tables of cost <= 4"


# ---------------------------------------------------------------------------
# Section 6: Theorem C (R = 17299/200000): interface and the 197 vectors
# ---------------------------------------------------------------------------

def sharpened_vectors():
    u, v, R = F(1, 6), F(1, 3), F(17299, 200000)
    wt = weights(u, v, R)
    w = 5 * R
    t = w - v
    m = v - u
    d = m - t
    a, b = w + 6 * t, w + 4 * t
    rows = []

    def row(group, tag, *drops):
        rows.append((group, tag, tuple(drops)))

    # high (50): degree >= 6
    for tag, vec in high_vectors():
        row("high", tag, *vec)

    # ordinary (39)
    def D(j, i, l):
        return w + (2 * j - i + l) * t + (max(2, l) if j == 1 else l) * d

    for l in range(5):
        row("ordinary", "singleton l=%d" % l, D(1, 0, l) + d, D(4, l, 0))
    for i, l in product(range(3), range(4)):
        if i + l == 0:
            continue
        x0, y0 = D(2, i, l), D(3, l, i)
        extra = d if i + l == 1 else 0
        tag = "binaries i=%d l=%d" % (i, l)
        if i:
            row("ordinary", tag, x0 + (i if not l else 1) * d, y0 + extra)
            row("ordinary", tag, x0, y0 + v - m)
            if i == 2:
                row("ordinary", tag + " mixed", x0 + d, y0 + u - t + d)
                row("ordinary", tag + " mixed", x0 + 2 * d, y0 + u - t)
        else:
            row("ordinary", tag, x0 + extra, y0 + d)
            row("ordinary", tag, x0 + v - m, y0)
            if l >= 2:
                row("ordinary", tag + " mixed", x0 + u - t + d, y0 + d)
                row("ordinary", tag + " mixed", x0 + u - t, y0 + 2 * d)
    # many (2)
    row("many", "three defects", a + 3 * d, b)
    row("many", "long clause and a defect", a + t + d, b)

    def mark(e):
        return m if e < 5 else t

    def double(j, e, f):
        return w + mark(e) + wt(f) + (2 * j - 3 + int(f == 3)) * t

    def one(j, e, h):
        return (w + (2 * j - 2) * t + mark(e),
                w + (2 * (5 - j) - 1 + int(e == 3)) * t + wt(e) + h)

    # two (51)
    for i in range(3):
        x0, y0 = a + i * d, b + (2 - i) * d
        row("two", "i=%d simplification" % i, x0, y0 + d)
        for j, e in product((2, 3), (3, 4, 5)):
            if i == 0 and e == 3:
                continue
            bonus = 2 * d if e == 3 else (d if i > 0 else 0)
            o1, o2 = one(j, e, bonus)
            row("two", "i=%d j=%d e=%d" % (i, j, e), x0, y0 + o1, y0 + o2)
            if i:
                for f in (3, 4, 5):
                    if max(e, f) > 3:
                        row("two", "i=%d j=%d e=%d f=%d double" % (i, j, e, f),
                            x0, y0 + double(j, e, f), y0 + double(5 - j, f, e))
    # one (26)
    for kind in ("A", "B", "wide A", "wide B"):
        x0 = a + (d if kind == "A" else (t if kind == "wide A" else 0))
        y0 = b + (d if kind == "B" else (t if kind == "wide B" else 0))
        row("one", kind + " simplification", x0, y0 + t)
        for j, e in product((2, 3), (4, 5)):
            bonus = m if kind == "B" and e == 4 else 2 * t
            o1, o2 = one(j, e, bonus)
            row("one", "%s j=%d e=%d" % (kind, j, e), x0, y0 + o1, y0 + o2)
        if kind == "A":
            for e, f in product((4, 5), repeat=2):
                row("one", "A double e=%d f=%d" % (e, f), x0, y0 + double(2, e, f), y0 + double(3, f, e))
            o1, o2 = one(3, 3, 2 * t)
            row("one", "A j=3 e=3", x0, y0 + o1, y0 + o2)
            o1, o2 = one(3, 4, u)
            row("one", "A j=3 e=4 bonus u", x0, y0 + o1, y0 + o2)
    # perfect (18)
    for j1, e1, j2, e2 in product((2, 3), (4, 5), (2, 3), (4, 5)):
        x1, x2 = one(j1, e1, 2 * t)
        y1, y2 = one(j2, e2, 2 * t)
        row("perfect", "(%d,%d|%d,%d)" % (j1, e1, j2, e2), a + x1, a + x2, b + y1, b + y2)
    for e in (4, 5):
        y1, y2 = one(3, e, 4 * t)
        row("perfect", "contained e=%d" % e, a, b + y1, b + y2)
    # complements (11)
    cpl = [(a + 2 * d, b + d), (a + d, b + t),
           (a + d, b + v + m + 4 * t, b + 4 * v), (a + d, b + v + m + 4 * t, b + 3 * v + 3 * t),
           (a + d, b + v + 2 * m + 3 * t, b + 3 * v + m + t),
           (a + 2 * d, b + v + m + 4 * t, b + 3 * v + 2 * t), (a + 2 * d, b + v + m + 4 * t, b + 3 * v + u),
           (a + 2 * d, b + v + 2 * m + 3 * t, b + 3 * v + t),
           (a + t, b + v + m + 5 * t, b + 4 * v), (a + t, b + v + m + 5 * t, b + 3 * v + 2 * t),
           (a + t, b + v + 2 * m + 4 * t, b + 3 * v + t)]
    for k, vec in enumerate(cpl):
        row("complements", "complement %d" % (k + 1), *vec)
    return rows, dict(u=u, v=v, R=R, w=w, t=t, m=m, d=d, a=a, b=b)


@section("6. Theorem C: interface checks and all 197 sharpened branching vectors")
def check_theorem2():
    u, v, R = F(1, 6), F(1, 3), F(17299, 200000)
    interface_3cnf(u, v, R)
    assert v + 4 * u == 1                                     # tight balanced quartic price
    rows, prm = sharpened_vectors()
    t, m, d = prm["t"], prm["m"], prm["d"]
    assert prm["w"] == F(17299, 40000) and t == F(11897, 120000) and d == F(2701, 40000)
    assert m == u and d == u - t and 0 < d < t and prm["w"] >= 4 * t
    counts = {}
    worst = []
    for group, tag, vec in rows:
        assert kraft_ok(vec), (group, tag, vec)
        counts[group] = counts.get(group, 0) + 1
        worst.append((kraft_upper(vec), group, tag, vec))
    assert counts == {"high": 50, "ordinary": 39, "many": 2, "two": 51, "one": 26,
                      "perfect": 18, "complements": 11}
    assert len(rows) == 197
    # exactly one of the 197 vectors has Kraft sum 1: the fair coin (1, 1) at degree six
    at_one = [vec for group, tag, vec in rows if kraft_upper(vec) >= 1]
    assert at_one == [(F(1), F(1))] and kraft(at_one[0])[2] == 1
    # the degree-five rules of Theorem A are not sufficient at R: some of their
    # 76 vectors have a certified Kraft sum above one at the sharpened weights
    old_rows, _ = five_vectors(u, v, R)
    failing = [tag for tag, vec in old_rows if kraft(vec)[0] > 1]
    assert len(old_rows) == 76 and len(failing) >= 1
    TIGHT["thm2-old-five-failing"] = len(failing)
    worst.sort(reverse=True)
    TIGHT["thm2"] = worst[:10]
    pergroup = {}
    for kr, group, tag, vec in worst:
        if group not in pergroup:
            pergroup[group] = (kr, tag)
    TIGHT["thm2-groups"] = pergroup
    return ("197/197 vectors certified (%s); largest Kraft sum below 1 is %s; "
            "%d of the 76 Theorem-A degree-5 vectors fail at R" % (
                ", ".join("%s %d" % kv for kv in counts.items()),
                dec(max(x[0] for x in worst if x[0] < 1), 7), len(failing)))


# ---------------------------------------------------------------------------
# Section 7: Theorem B (general CNF at u* = 2860231/17161380, r* = 703/8040)
# ---------------------------------------------------------------------------

def weights_general(u, r):
    def w(e):
        if e <= 2:
            return F(0)
        if e <= 4:
            return (e - 2) * F(u)
        return e * F(r)
    return w


def general_high_vectors(u, r):
    """The 57 degree >= 5 vectors of the general-CNF analysis (three-side outcome first)."""
    w = weights_general(u, r)
    rows = [("degree >= 6 singleton binary", (7 * r, 16 * r + u))]
    for i in range(8, 13):
        rows.append(("degree >= 6 truncated i=%d" % i, (i * r, (24 - i) * r)))
    W = 5 * r
    t = W - 2 * u
    dl = u - t
    A, B = W + 4 * t, W + 6 * t

    def D(a, b, c):
        return W + (2 * a - b + c) * t + (max(2, c) if a == 1 else c) * dl

    def P(a, e):
        return W + (2 * a - 1) * t + (dl if e < 5 else 0)

    def Q(a, e):
        return W + (2 * (5 - a) + 1) * t + (dl if e == 3 else w(e) - 2 * t)

    for c in range(5):
        rows.append(("singleton c=%d" % c, (D(1, 0, c) + (t if c == 0 else 0), D(4, c, 0))))
    for b in range(3):
        for c in range(4):
            if b + c == 0:
                continue
            m, n = D(2, b, c), D(3, c, b)
            tag = "binaries b=%d c=%d" % (b, c)
            if c > 0:
                rows += [(tag, (m + dl, n)), (tag, (m, n + dl))]
            else:
                rows += [(tag + " low endpoint", (m + dl, n)), (tag + " five endpoint", (m, n + dl + t))]
    rows += [("long clause", (A + t, B)), ("long clause", (A, B + t))]
    for i in range(3):
        rows.append(("two defects i=%d" % i, (A + i * dl, B + (2 - i) * dl)))
    rows.append(("step 2 two binaries", (B + dl, A + W + 4 * t + 2 * dl, A + W + 6 * t + 2 * dl)))
    rows.append(("step 2 substitution", (B + dl, A + u - r)))
    for a in (2, 3):
        for e in (3, 4, 5):
            rows.append(("step 2 a=%d e=%d" % (a, e), (B + dl, A + P(a, e), A + Q(a, e) + t)))
    rows.append(("binary simplification", (A + t, B)))
    E = 2 * t - u
    for a in (2, 3):
        for e in (4, 5):
            rows.append(("step 3 a=%d e=%d" % (a, e),
                         (B, A + dl + P(a, e), A + dl + Q(a, e) - (E if a == 3 else 0))))
    for a in (2, 3):
        for e in (4, 5):
            rows.append(("step 4 a=%d e=%d" % (a, e), (B, A + dl + P(a, e), A + dl + Q(a, e))))
    for a in (2, 3):
        rows.append(("step 5 a=%d" % a, (B, A + W + (2 * a - 1) * t,
                                         A + W + (2 * (5 - a) + 1) * t + W - t + (dl if a == 2 else 0))))
    return rows, dict(W=W, t=t, dl=dl, A=A, B=B, E=E)


def min_numerators(drops, denom, unit_den=6):
    """Least integers n_i with (n_i/denom)^6 2^(s_i) >= 1 for integer unit drops s_i."""
    out = []
    for s in drops:
        lo, hi = 0, denom
        while lo < hi:
            mid = (lo + hi) // 2
            if mid ** unit_den * (1 << s) >= denom ** unit_den:
                hi = mid
            else:
                lo = mid + 1
        out.append(lo)
    return out


@section("7. Theorem B: endpoint arithmetic, low-degree prices, terminal cubic rule, 57 vectors")
def check_theorem3():
    uA, rA = F(1, 6), F(1019, 11654)
    uB, rB = F(1667, 10000), F(1749, 20000)
    tt = F(500, 286023)
    u, r = (1 - tt) * uA + tt * uB, (1 - tt) * rA + tt * rB
    assert u == F(2860231, 17161380) and r == F(703, 8040)
    assert u == F(1, 6) + fdiv(tt, 30000) and r == rA + tt * F(1423, 116540000)
    assert u - F(1, 6) == F(1, 17161380)
    w = weights_general(u, r)
    # weight bounds: w(i) <= min(u (i-2)_+, i r); monotone differences >= r
    for i in range(0, 200):
        assert w(i) <= u * max(0, i - 2) and w(i) <= i * r
    for i in range(3, 13):
        assert w(i) - w(i - 1) >= r
    assert 5 * r <= 3 * u and r < u and 2 * r - u > 0 and 13 * r > 1
    for i, j in product(range(3, 6), repeat=2):
        assert w(i + j - 2) <= w(i) + w(j)
    for i, j in product(range(3, 5), repeat=2):
        assert w(i + j - 4) <= w(i) + w(j)                       # complementary binaries
    assert w(5) - w(4) <= u                                      # raising a degree to five
    J = 34322760                                                 # = lcm of denominators
    assert J >= 10 ** 7 and (J * u).denominator == 1 and (J * r).denominator == 1
    assert J * (2 * r - u) >= 2                                   # C (2r - u) >= 2 in (4.1)
    assert 3 * r >= u                                            # w(i) >= u i / 3 for i >= 3
    # terminal cubic rule: K = ceil(2500/t) and 3 * 2^(K-1) < 2^((6K+3)u)
    K = -((-2500 * tt.denominator) // tt.numerator)
    assert K == 1430115 and (6 * K + 3) * u >= K + 1
    assert (6 * (K - 1) + 3) * u < K                              # K is the least value of this form
    assert 3 * 2 < 2 ** 3                                         # 3 * 2^(K-1) < 2^(K+1)
    # low-degree prices in units of u >= 1/6 (fixed explicit numerators)
    unit_tables = [
        ((4, 9), (63, 37), 100), ((5, 8), (57, 43), 100), ((6, 6), (1, 1), 2), ((6, 7), (1, 1), 2),
        ((4, 9), (630, 370), 1000), ((8, 10, 11), (397, 315, 288), 1000),
        ((5, 14, 14), (58, 21, 21), 100), ((7, 11, 12), (450, 290, 260), 1000),
        ((8, 8), (1, 1), 2), ((9, 9, 11), (71, 71, 58), 200), ((9, 10, 10), (9, 8, 8), 25),
        ((9, 9, 21, 21, 21), (27, 27, 7, 7, 7), 75),
        ((12, 12) + (30,) * 8 + (33,) * 8, (8, 8) + (1,) * 16, 32),
    ]
    for drops, nums, den in unit_tables:
        unit_price_ok(drops, nums, den)
    n5_11_17 = min_numerators((5, 11, 17), 1000)
    assert sum(n5_11_17) <= 1000
    unit_price_ok((5, 11, 17), n5_11_17, 1000)
    TIGHT["thm3-5-11-17"] = n5_11_17
    # every unit price is strict at u* > 1/6: p 2^(s/6) >= 1 implies p 2^(s u*) > 1 for s >= 1
    theta0 = 1 - fdiv(1, 6 * u)
    assert theta0 == F(1, 2860231) and theta0 > 0
    # long cycles: masses 2^(h-2k) for 6(2k-h) counts; trace identity and matching counts
    for k in range(1, 16):
        T = [[1, 2], [1, 0]]
        M = [[1, 0], [0, 1]]
        for _ in range(2 * k):
            M = [[M[0][0] * T[0][0] + M[0][1] * T[1][0], M[0][0] * T[0][1] + M[0][1] * T[1][1]],
                 [M[1][0] * T[0][0] + M[1][1] * T[1][0], M[1][0] * T[0][1] + M[1][1] * T[1][1]]]
        assert M[0][0] + M[1][1] == 4 ** k + 1
        assert F(4 ** k + 1 - 2 ** k, 4 ** k) < 1
    for k in range(2, 8):
        n = 2 * k
        bysize = {}
        weighted = 0
        for mask in range(1 << n):
            if any(mask >> i & 1 and mask >> ((i + 1) % n) & 1 for i in range(n)):
                continue
            h = bin(mask).count("1")
            bysize[h] = bysize.get(h, 0) + 1
            weighted += 2 ** h
        assert weighted == 4 ** k + 1
        for h, cnt in bysize.items():
            if h > 0:
                assert cnt * (n - h) == n * _binom(n - h, h)
        if k == 3:
            assert bysize[2] - 2 * _binom(3, 2) == 3 and bysize[3] == 2 and bysize[1] == 6
        if k == 4:
            assert bysize[2] - 2 * _binom(4, 2) == 8 and bysize[3] - 2 * _binom(4, 3) == 8
            assert bysize[4] == 2 and bysize[1] == 8
    # one-binary difference: (A and D) or f(B,C,D) has a monotone CNF using each letter <= 2 times
    mono3 = [tb for tb in _monotone_tables(3)]
    assert len(mono3) == 20
    for f3 in mono3:
        tab = 0
        for x in range(16):
            A_, B_, C_, D_ = x & 1, x >> 1 & 1, x >> 2 & 1, x >> 3 & 1
            val = (A_ & D_) | (f3 >> (B_ | C_ << 1 | D_ << 2) & 1)
            tab |= val << x
        if tab:
            cnf = _canonical_cnf(tab)
            assert max(_multiplicities(cnf)) <= 2
            assert all(S & 1 or S & 8 for S in cnf) and not any(S & 1 and S & 8 for S in cnf)
    # paired pivots: closure graphs (vertices = reached clauses, edges = satellites)
    _check_closure_graphs()
    # degree >= 5: the 57 vectors at the endpoint profile, strictly
    rows, prm = general_high_vectors(u, r)
    assert len(rows) == 57
    W, t, dl = prm["W"], prm["t"], prm["dl"]
    assert 0 < dl < t and t >= r and W - u == 2 * t + dl and 2 * dl >= t
    assert u >= t + dl and 2 * u >= 2 * t + 2 * dl and W >= 3 * t + 2 * dl      # assignment prices
    for e in (3, 4, 5, 6, 7, 12):                                                 # degree >= 6 marks
        for h in (1, 2):
            if e == 3 and h == 2:
                continue
            assert w(e) >= h * r + u - r
    worst = []
    for tag, vec in rows:
        lo, hi, exact = kraft(vec)
        assert hi < 1, (tag, vec)                                # strict slack
        worst.append((hi, tag))
    worst.sort(reverse=True)
    TIGHT["thm3-high"] = worst[:4]
    # the same 57 vectors also hold at the two segment endpoints (as stated in the text)
    for (uu, rr) in ((uA, rA), (uB, rB)):
        for tag, vec in general_high_vectors(uu, rr)[0]:
            assert kraft_ok(vec), (tag, vec)
    return ("u*=2860231/17161380, r*=703/8040, K=%d, J=%d; 57 vectors strict (max %s); "
            "unit prices strict with theta0=1/2860231" % (K, J, dec(worst[0][0], 7)))


def _binom(n, k):
    if k < 0 or k > n:
        return 0
    num = den = 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return num // den


def _check_closure_graphs():
    """Simple graphs used in the paired-pivot closure argument (degree four, general CNF)."""
    # Case without Q: at most 4 edges, connected, root degree >= 1, others >= 2, every edge has
    # exactly one negative endpoint, a negative endpoint needs degree >= 2 at the root and >= 3
    # elsewhere.  No such graph exists.
    # Case with Q: at most 5 edges, minimum degree >= 2, negative endpoints need degree >= 3.
    # Only K4 minus an edge survives, its two degree-two vertices carry only positive incidences.
    def graphs(nv, max_e):
        pairs = list(combinations(range(nv), 2))
        for ne in range(1, max_e + 1):
            for es in combinations(pairs, ne):
                deg = [0] * nv
                for a, b in es:
                    deg[a] += 1
                    deg[b] += 1
                if min(deg) == 0:
                    continue
                # connectivity
                seen, stack = {0}, [0]
                while stack:
                    x = stack.pop()
                    for a, b in es:
                        for p, q in ((a, b), (b, a)):
                            if p == x and q not in seen:
                                seen.add(q)
                                stack.append(q)
                if len(seen) == nv:
                    yield es, deg
    found_without_q = 0
    for nv in range(2, 6):
        for es, deg in graphs(nv, 4):
            root = 0
            if deg[root] < 1 or any(deg[x] < 2 for x in range(1, nv)):
                continue
            for orient in product((0, 1), repeat=len(es)):
                ok = True
                for (a, b), o in zip(es, orient):
                    neg = b if o else a
                    if deg[neg] < (2 if neg == root else 3):
                        ok = False
                        break
                if ok:
                    found_without_q += 1
    assert found_without_q == 0
    survivors = set()
    for nv in range(2, 7):
        for es, deg in graphs(nv, 5):
            if min(deg) < 2:
                continue
            for orient in product((0, 1), repeat=len(es)):
                if all(deg[b if o else a] >= 3 for (a, b), o in zip(es, orient)):
                    survivors.add((nv, len(es), tuple(sorted(deg))))
    assert survivors == {(4, 5, (2, 2, 3, 3))}


# ---------------------------------------------------------------------------
# Section 8: live end-to-end fixed-wire compiler suite
# ---------------------------------------------------------------------------
#
# A deliberately simple instance of the compilation scheme, executed for real:
#   * the wiring is computed from the clause *shape* only (which variables occur in
#     which clause); literal signs enter as constant gates on fixed wires;
#   * variables of degree above a cap DELTA are guessed in an initial round;
#   * the remaining variables are packed into rounds by a static colouring of the
#     primal graph (no two variables of a round share a clause);
#   * at each site a local table decides the value: forced by a unit clause, else
#     pure, else read the site's free input (the "label");
#   * the decoded assignment is checked against the original formula (soundness).
# The suite evaluates the gate list on *all* free-input words at once by
# bit-parallel truth tables, and compares bit for bit with a direct reference
# implementation.  It exercises fixed wiring, local tables, packing, witness
# repair and the final check; it does not exercise the exponent-saving rules.

class Circuit:
    def __init__(self):
        self.gates = []          # (op, a, b)

    def _add(self, op, a=-1, b=-1):
        self.gates.append((op, a, b))
        return len(self.gates) - 1

    def inp(self, i):
        return self._add("IN", i)

    def const(self, bit):
        return self._add("C1" if bit else "C0")

    def NOT(self, a):
        return self._add("NOT", a)

    def AND(self, a, b):
        return self._add("AND", a, b)

    def OR(self, a, b):
        return self._add("OR", a, b)

    def XOR(self, a, b):
        return self._add("XOR", a, b)

    def and_all(self, ws, one):
        if not ws:
            return one
        acc = ws[0]
        for x in ws[1:]:
            acc = self.AND(acc, x)
        return acc

    def or_all(self, ws, zero):
        if not ws:
            return zero
        acc = ws[0]
        for x in ws[1:]:
            acc = self.OR(acc, x)
        return acc

    def wiring(self):
        """The wiring with constant types forgotten (signs are data, not wiring)."""
        return [("C", -1, -1) if op in ("C0", "C1") else (op, a, b) for op, a, b in self.gates]

    def evaluate(self, input_tts, full):
        val = []
        for op, a, b in self.gates:
            if op == "IN":
                val.append(input_tts[a])
            elif op == "C0":
                val.append(0)
            elif op == "C1":
                val.append(full)
            elif op == "NOT":
                val.append(full ^ val[a])
            elif op == "AND":
                val.append(val[a] & val[b])
            elif op == "OR":
                val.append(val[a] | val[b])
            else:
                val.append(val[a] ^ val[b])
        return val


def _schedule(nvars, shape, delta):
    deg = [0] * nvars
    for cl in shape:
        for x in cl:
            deg[x] += 1
    rnd = [0] * nvars
    nbr = [set() for _ in range(nvars)]
    for cl in shape:
        for x in cl:
            nbr[x].update(y for y in cl if y != x)
    for x in range(nvars):
        if deg[x] > delta:
            rnd[x] = 0
            continue
        used = {rnd[y] for y in nbr[x] if y < x and deg[y] <= delta}
        c = 1
        while c in used:
            c += 1
        rnd[x] = c
    return rnd


def compile_fixed_wire(nvars, shape, signs, delta):
    """Return (circuit, value wires, accept wire). shape: tuples of distinct variables."""
    rnd = _schedule(nvars, shape, delta)
    C = Circuit()
    zero, one = C.const(0), C.const(1)
    z = [C.inp(x) for x in range(nvars)]
    sg = [[C.const(s) for s in sgn] for sgn in signs]           # sign constants (data)
    nsg = [[C.NOT(w) for w in row] for row in sg]
    lit_true = [[None] * len(cl) for cl in shape]
    lit_false = [[None] * len(cl) for cl in shape]
    occ = [[] for _ in range(nvars)]
    for j, cl in enumerate(shape):
        for p, x in enumerate(cl):
            occ[x].append((j, p))
    val = [None] * nvars

    def assign(x, vx):
        val[x] = vx
        for j, p in occ[x]:
            f = C.XOR(vx, sg[j][p])
            lit_false[j][p] = f
            lit_true[j][p] = C.NOT(f)

    for x in range(nvars):                                      # initial guesses
        if rnd[x] == 0:
            assign(x, z[x])
    for c in range(1, max(rnd + [0]) + 1):
        decided = []
        for x in range(nvars):
            if rnd[x] != c:
                continue
            fp, fn, pp, pn = [], [], [], []
            for j, p in occ[x]:
                others = [q for q in range(len(shape[j])) if q != p]
                if all(lit_false[j][q] is not None for q in others):
                    unit = C.and_all([lit_false[j][q] for q in others], one)
                    fp.append(C.AND(unit, sg[j][p]))
                    fn.append(C.AND(unit, nsg[j][p]))
                sat_o = C.or_all([lit_true[j][q] for q in others if lit_true[j][q] is not None], zero)
                pp.append(C.OR(sg[j][p], sat_o))
                pn.append(C.OR(nsg[j][p], sat_o))
            f_pos, f_neg = C.or_all(fp, zero), C.or_all(fn, zero)
            p_pos, p_neg = C.and_all(pp, one), C.and_all(pn, one)
            inner = C.OR(p_pos, C.AND(C.NOT(p_neg), z[x]))
            decided.append((x, C.OR(f_pos, C.AND(C.NOT(f_neg), inner))))
        for x, vx in decided:                                   # packed: no shared clause
            assign(x, vx)
    sats = [C.or_all(lit_true[j], zero) for j in range(len(shape))]
    acc = C.and_all(sats, one)
    return C, val, acc


def run_reference(nvars, shape, signs, zw, delta):
    rnd = _schedule(nvars, shape, delta)
    val = [None] * nvars
    for x in range(nvars):
        if rnd[x] == 0:
            val[x] = zw >> x & 1
    for c in range(1, max(rnd + [0]) + 1):
        decided = []
        for x in range(nvars):
            if rnd[x] != c:
                continue
            fpos = fneg = False
            ppos = pneg = True
            for cl, sgn in zip(shape, signs):
                if x not in cl:
                    continue
                p = cl.index(x)
                others = [(y, s) for q, (y, s) in enumerate(zip(cl, sgn)) if q != p]
                sat_o = any(val[y] is not None and val[y] == s for y, s in others)
                if all(val[y] is not None and val[y] != s for y, s in others):
                    if sgn[p]:
                        fpos = True
                    else:
                        fneg = True
                if not sgn[p] and not sat_o:
                    ppos = False
                if sgn[p] and not sat_o:
                    pneg = False
            if fpos:
                v = 1
            elif fneg:
                v = 0
            elif ppos:
                v = 1
            elif pneg:
                v = 0
            else:
                v = zw >> x & 1
            decided.append((x, v))
        for x, v in decided:
            val[x] = v
    acc = all(any(val[y] == s for y, s in zip(cl, sgn)) for cl, sgn in zip(shape, signs))
    return int(acc), val


class _LCG:
    def __init__(self, seed):
        self.s = seed

    def next(self, n):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.s >> 33) % n


def _random_formula(rng, nvars, nclauses):
    shape, signs = [], []
    for _ in range(nclauses):
        width = (1, 2, 3, 3, 3, 3)[rng.next(6)]
        width = min(width, nvars)
        vs = []
        while len(vs) < width:
            x = rng.next(nvars)
            if x not in vs:
                vs.append(x)
        shape.append(tuple(vs))
        signs.append(tuple(rng.next(2) for _ in vs))
    return shape, signs


def _structured_formulas():
    out = []
    full3 = [((0, 1, 2), tuple(b)) for b in product((0, 1), repeat=3)]
    out.append((3, [s for s, _ in full3], [g for _, g in full3]))              # unsatisfiable
    out.append((3, [s for s, _ in full3[:7]], [g for _, g in full3[:7]]))      # one model
    chain = [((0,), (1,))] + [((i, i + 1), (0, 1)) for i in range(5)] + [((5,), (0,))]
    out.append((6, [s for s, _ in chain], [g for _, g in chain]))              # implication chain, unsat
    chain2 = chain[:-1]
    out.append((6, [s for s, _ in chain2], [g for _, g in chain2]))            # implication chain, sat
    php = [((0, 1), (1, 1)), ((2, 3), (1, 1)), ((4, 5), (1, 1)),
           ((0, 2), (0, 0)), ((0, 4), (0, 0)), ((2, 4), (0, 0)),
           ((1, 3), (0, 0)), ((1, 5), (0, 0)), ((3, 5), (0, 0))]
    out.append((6, [s for s, _ in php], [g for _, g in php]))                  # 3 pigeons, 2 holes
    xor3 = [((0, 1, 2), b) for b in product((0, 1), repeat=3) if sum(b) % 2 == 1]
    out.append((3, [s for s, _ in xor3], [g for _, g in xor3]))                # parity constraint
    tri = [((0, 1), (1, 1)), ((1, 2), (1, 1)), ((0, 2), (1, 1)), ((0, 1, 2), (0, 0, 0))]
    out.append((3, [s for s, _ in tri], [g for _, g in tri]))
    pure = [((0, 1, 2), (1, 1, 0)), ((0, 3, 4), (1, 0, 1)), ((1, 3), (1, 1)), ((2, 4), (0, 0))]
    out.append((5, [s for s, _ in pure], [g for _, g in pure]))
    hub = [((0, i), (1, i % 2)) for i in range(1, 7)] + [((1, 2, 3), (0, 0, 1))]
    out.append((7, [s for s, _ in hub], [g for _, g in hub]))                  # high-degree hub
    hub2 = hub + [((0,), (0,))]
    out.append((7, [s for s, _ in hub2], [g for _, g in hub2]))
    return out


SIZE_CONSTANT = 32


@section("8. live end-to-end fixed-wire compiler suite (160 formulas, all free-input words)")
def check_live_compiler():
    delta = 4
    rng = _LCG(20261217)
    formulas = _structured_formulas()
    while len(formulas) < 160:
        nv = 2 + rng.next(6)
        nc = 1 + rng.next(3 * nv + 2)
        shape, signs = _random_formula(rng, nv, nc)
        formulas.append((nv, shape, signs))
    n_sat = n_unsat = 0
    worst_ratio = F(0)
    words_checked = 0
    for nv, shape, signs in formulas:
        L = sum(len(cl) for cl in shape)
        C, val, acc = compile_fixed_wire(nv, shape, signs, delta)
        assert len(C.gates) <= SIZE_CONSTANT * (L + 1)
        worst_ratio = max(worst_ratio, F(len(C.gates), L + 1))
        # obliviousness: flipping every sign changes no wire
        C2, _, _ = compile_fixed_wire(nv, shape, [tuple(1 - s for s in sg) for sg in signs], delta)
        assert C2.wiring() == C.wiring()
        N = 1 << nv
        full = (1 << N) - 1
        tts = [sum(1 << wd for wd in range(N) if wd >> x & 1) for x in range(nv)]
        wires = C.evaluate(tts, full)
        acc_tt = wires[acc]
        models = [wd for wd in range(N)
                  if all(any((wd >> y & 1) == s for y, s in zip(cl, sg)) for cl, sg in zip(shape, signs))]
        assert (acc_tt != 0) == bool(models)
        for wd in models:                                       # every model, read as labels, is accepted
            assert acc_tt >> wd & 1
        for wd in range(N):
            ref_acc, ref_val = run_reference(nv, shape, signs, wd, delta)
            assert (acc_tt >> wd & 1) == ref_acc                # bit-for-bit agreement
            dec_val = [wires[val[x]] >> wd & 1 for x in range(nv)]
            assert dec_val == ref_val
            if ref_acc:                                         # soundness of accepted words
                assert all(any(dec_val[y] == s for y, s in zip(cl, sg)) for cl, sg in zip(shape, signs))
            words_checked += 1
        if models:
            n_sat += 1
        else:
            n_unsat += 1
    assert len(formulas) == 160 and n_sat > 0 and n_unsat > 0
    # linear size on larger instances, with a few words checked against the reference
    big = 0
    for nv in (40, 80, 160, 320, 640):
        shape, signs = _random_formula(rng, nv, 4 * nv)
        L = sum(len(cl) for cl in shape)
        C, val, acc = compile_fixed_wire(nv, shape, signs, delta)
        assert len(C.gates) <= SIZE_CONSTANT * (L + 1)
        worst_ratio = max(worst_ratio, F(len(C.gates), L + 1))
        words = [sum((rng.next(2)) << x for x in range(nv)) for _ in range(8)]
        tts = [sum((wd >> x & 1) << i for i, wd in enumerate(words)) for x in range(nv)]
        wires = C.evaluate(tts, (1 << len(words)) - 1)
        for i, wd in enumerate(words):
            ref_acc, ref_val = run_reference(nv, shape, signs, wd, delta)
            assert (wires[acc] >> i & 1) == ref_acc
            assert [wires[val[x]] >> i & 1 for x in range(nv)] == ref_val
        big += 1
    return ("160 formulas (%d satisfiable, %d unsatisfiable), %d words bit-for-bit, "
            "%d large instances; max gates/(L+1) = %s <= %d"
            % (n_sat, n_unsat, words_checked, big, dec(worst_ratio, 2), SIZE_CONSTANT))


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    start = time.perf_counter_ns()
    print("Section 0. zero-float self-audit: %s" % self_audit())
    for title, fn in RESULTS:
        t0 = time.perf_counter_ns()
        msg = fn()
        ms = (time.perf_counter_ns() - t0) // 1000000
        print("Section %s: PASS (%d ms)\n    %s" % (title, ms, msg))
    labels = (("thm1-five", "Theorem A, degree 5"), ("high", "degree >= 6"),
              ("thm2", "Theorem C, all 197"), ("thm3-high", "Theorem B, degree >= 5"))
    for key, label in labels:
        rows = TIGHT[key]
        print("  tightest (%s): %s" % (label, "; ".join(
            "%s %s" % (r[1] if key != "thm2" else r[1] + "/" + r[2], dec(r[0], 7)) for r in rows[:4])))
    total_ms = (time.perf_counter_ns() - start) // 1000000
    print("ALL CHECKS PASSED in %d ms." % total_ms)
    return 0


if __name__ == "__main__":
    sys.exit(main())
