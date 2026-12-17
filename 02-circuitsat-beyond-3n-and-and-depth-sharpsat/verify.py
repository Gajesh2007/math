#!/usr/bin/env python3
"""Exact, float-free verification script for the paper

    Breaking the 3n Barrier for Unrestricted Full-B2 CircuitSAT and Exact
    Deterministic Poly-Space #SAT for Bounded and Growing AND-Depth

Run with:

    python3 -B -W error verify.py

Only the Python standard library is used.  Every quantity is an int or a
fractions.Fraction.  Before doing anything else the script parses its own
source and aborts if it contains a floating-point or complex literal, a call
to float() or complex(), the true-division operator, a negative literal
exponent, a Fraction built from a string, or an import of math, cmath,
random, decimal, statistics or numpy.  Random tests use a fixed integer
xorshift generator, so every run is identical.

Sections (numbers refer to the paper):
  1. Weights, the 28 branching vectors, dominations, uniform certificate (Sec. 3-5)
  2. Thresholds, root rule, transfer theorem and corollaries          (Sec. 1, 6)
  3. Boolean facts behind the cleanup rules and the knot-breaking lists (Sec. 4-5)
  4. Potential-tracking simulation of the counterexample windows       (Sec. 4-5)
  5. Exact counting for AND-depth d: cut-layer algorithm vs brute force (Sec. 7)
  6. 2-adic degree lemma, ball lemma, h_D certificates, black-box counter (Sec. 8)
  7. Mixed AND-depth two, pin-cover theorem, sharp barrier            (Sec. 9)
  8. Reed-Muller remark and the SETH construction                     (Sec. 7, 10)
"""

import ast
import itertools
import sys
import time
from fractions import Fraction as Fr

CHECKS = [0]


def check(cond, msg):
    if cond is not True:
        print("FAILED: " + msg)
        sys.exit(1)
    CHECKS[0] += 1


def exact(*vals):
    for v in vals:
        if type(v) not in (int, bool, Fr):
            print("FAILED: non-exact value %r" % (v,))
            sys.exit(1)


# ---------------------------------------------------------------------------
# 0. Self-audit of the source: zero floats
# ---------------------------------------------------------------------------

BANNED_MODULES = {"math", "cmath", "random", "decimal", "statistics", "numpy"}
BANNED_CALLS = {"float", "complex"}


def self_audit():
    with open(__file__, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    bad = []
    for node in ast.walk(tree):
        line = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            bad.append((line, "float or complex literal"))
        elif isinstance(node, ast.Call):
            f = node.func
            if isinstance(f, ast.Name) and f.id in BANNED_CALLS:
                bad.append((line, "call to " + f.id))
            if isinstance(f, ast.Name) and f.id in ("Fr", "Fraction"):
                for arg in node.args:
                    if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
                        bad.append((line, "Fraction built from a string"))
            if isinstance(f, ast.Attribute) and f.attr in ("perf_counter", "time", "monotonic"):
                bad.append((line, "float-valued clock"))
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            bad.append((line, "true division"))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_MODULES:
                    bad.append((line, "import " + alias.name))
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in BANNED_MODULES:
                bad.append((line, "import from " + str(node.module)))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            r = node.right
            if isinstance(r, ast.UnaryOp) and isinstance(r.op, ast.USub):
                bad.append((line, "negative literal exponent"))
    check(not bad, "self-audit found forbidden constructs: %r" % bad)
    return len(src.splitlines())


# ---------------------------------------------------------------------------
# Small integer utilities
# ---------------------------------------------------------------------------

MASK64 = (1 << 64) - 1


class Rng:
    """xorshift64 pseudo-random generator using integers only."""

    def __init__(self, seed):
        self.s = ((seed * 0x9E3779B97F4A7C15) + 0x632BE59BD9B4E019) & MASK64 or 1

    def next64(self):
        x = self.s
        x ^= (x << 13) & MASK64
        x ^= x >> 7
        x ^= (x << 17) & MASK64
        self.s = x
        return x

    def below(self, m):
        if m <= 1:
            return 0
        k = (m - 1).bit_length()
        while True:
            r = self.next64() >> (64 - k)
            if r < m:
                return r

    def bits(self, k):
        out = 0
        while k > 0:
            take = min(k, 64)
            out = (out << take) | (self.next64() >> (64 - take))
            k -= take
        return out

    def chance(self, num, den):
        return self.below(den) < num


def popcount(x):
    return bin(x).count("1")


def parity(x):
    return popcount(x) & 1


def bits_of(m):
    out, i = [], 0
    while m:
        if m & 1:
            out.append(i)
        m >>= 1
        i += 1
    return out


def fpow(x, k):
    """Exact power of a Fraction for any integer exponent."""
    x = Fr(x)
    if k >= 0:
        return x ** k
    return Fr(x.denominator, x.numerator) ** (0 - k)


def dec(q, digits):
    """Decimal expansion of a Fraction, truncated (for display only)."""
    q = Fr(q)
    sign = "-" if q < 0 else ""
    q = abs(q)
    scaled = q.numerator * 10 ** digits // q.denominator
    ip, fp = divmod(scaled, 10 ** digits)
    return "%s%d.%0*d" % (sign, ip, digits, fp)


def rounds_to(q, digits_int, digits):
    """True iff the Fraction q rounds to digits_int / 10^digits."""
    return abs(Fr(q) - Fr(digits_int, 10 ** digits)) <= Fr(1, 2 * 10 ** digits)


def log2_gap(q):
    """Integer k with 2^-k roughly equal to the positive Fraction q (display only)."""
    return q.denominator.bit_length() - q.numerator.bit_length()


# ---------------------------------------------------------------------------
# 1. Weights, the 28 branching vectors and the uniform certificate
# ---------------------------------------------------------------------------

A_W, E_W, TAU = Fr(2, 3), Fr(1, 7), Fr(10, 3)

# outcome (d, k0, ka, ke): d inputs eliminated, drop g = k0 + ka * a + ke * e
VECTORS = {
    1: [(1, 4, 0, 0), (1, 4, 0, 0)],
    2: [(1, 2, 0, 0), (1, 5, 0, 0)],
    3: [(1, 3, 0, 0), (1, 4, 0, 0)],
    4: [(1, 3, 1, 0), (1, 4, -1, 0)],
    5: [(1, 2, 0, 0), (1, 5, 0, 1)],
    6: [(1, 3, 0, 0), (1, 4, 0, 1)],
    7: [(1, 2, 0, 0), (1, 5, 0, 2)],
    8: [(1, 3, 0, 2), (1, 4, -1, 2)],
    9: [(1, 4, -1, 0), (1, 4, -1, 0)],
    10: [(1, 3, 0, 0), (1, 5, -2, 0)],
    11: [(1, 2, 0, 0), (1, 6, -2, 0)],
    12: [(1, 1, 0, 0), (1, 5, 1, 0)],
    13: [(1, 1, 1, 0), (1, 5, 0, 0)],
    14: [(1, 2, 0, 0), (1, 4, 1, 0)],
    15: [(1, 2, 1, 0), (1, 4, 0, 0)],
    16: [(1, 3, 0, 0), (1, 3, 1, 0)],
    17: [(1, 3, 0, 3), (1, 3, 0, 3)],
    18: [(1, 4, 0, 3), (2, 5, 0, 4), (2, 5, 0, 4)],
    19: [(1, 4, 0, 3), (2, 5, 0, 3), (2, 6, -1, 3)],
    20: [(1, 4, 0, 3), (2, 6, -1, 2), (2, 6, -1, 2)],
    21: [(1, 4, 0, 3), (2, 5, 0, 2), (2, 7, -2, 2)],
    22: [(2, 6, 0, 4), (2, 9, 0, 5), (2, 5, 0, 2), (2, 6, 0, 3)],
    23: [(1, 4, 0, 3), (2, 6, 0, 2), (2, 6, 0, 2)],
    24: [(1, 4, 0, 2), (2, 4, 0, 2), (2, 8, -1, 4)],
    25: [(1, 5, 0, 3), (2, 5, 0, 3), (2, 7, 0, 4)],
    26: [(1, 4, 0, 3), (2, 4, 0, 2), (2, 7, 0, 4)],
    27: [(1, 3, 0, 0), (1, 5, -2, 1)],
    28: [(1, 3, -1, 0), (1, 5, -1, 0)],
}

F_TABLE = {
    1: Fr(-2, 3), 2: Fr(-1, 6), 3: Fr(-1, 6), 4: Fr(-1, 6), 5: Fr(-5, 21),
    6: Fr(-5, 21), 7: Fr(-13, 42), 8: Fr(-5, 42), 9: Fr(0), 10: Fr(0),
    11: Fr(0), 12: Fr(0), 13: Fr(0), 14: Fr(0), 15: Fr(0), 16: Fr(0),
    17: Fr(-2, 21), 18: Fr(0), 19: Fr(-1, 84), 20: Fr(-1, 42), 21: Fr(-1, 42),
    22: Fr(-1, 3), 23: Fr(-5, 14), 24: Fr(-4, 21), 25: Fr(-27, 28),
    26: Fr(-5, 28), 27: Fr(-1, 14), 28: Fr(0),
}


def drop_of(o):
    return o[1] + o[2] * A_W + o[3] * E_W


def expo_of(o):
    """W = 70 d - 21 g, an integer for every outcome."""
    return 70 * o[0] - 21 * o[1] - 14 * o[2] - 3 * o[3]


def total_weight(vec):
    return sum(Fr(1, 2 ** o[0]) for o in vec)


def first_order(vec):
    return sum(Fr(1, 2 ** o[0]) * (TAU * o[0] - drop_of(o)) for o in vec)


def measure_consts(C):
    m = 600
    K = 4 * m * m
    P = 4 * C * K
    return m, K, P, Fr(P + 1, P), Fr(P * P + K, P * P)


def mass(vec, C):
    _, _, _, R, S = measure_consts(C)
    return sum(Fr(1, 2 ** o[0]) * fpow(R, expo_of(o)) * fpow(S, 0 - o[0]) for o in vec)


def dominates(vec, row):
    """vec dominates row: same eliminations, and drops at least as large (after sorting)."""
    def groups(v):
        g = {}
        for o in v:
            g.setdefault(o[0], []).append(drop_of(o))
        return {d: sorted(x) for d, x in g.items()}
    gv, gr = groups(vec), groups(row)
    if sorted(gv) != sorted(gr):
        return False
    for d in gv:
        if len(gv[d]) != len(gr[d]):
            return False
        if any(p < q for p, q in zip(gv[d], gr[d])):
            return False
    return True


def section_vectors():
    check(21 * A_W == 14 and 21 * E_W == 3 and 21 * TAU == 70, "common denominator 21")
    check(A_W + 2 * E_W == Fr(20, 21), "a + 2e = 20/21")
    check(5 * A_W < 4, "5a < 4")
    check(21 * (A_W + TAU) == 84, "21 (a + tau) = 84")
    check(sorted(VECTORS) == list(range(1, 29)), "exactly 28 vectors")
    seen, numeric, tight, all_w = set(), {}, [], []
    for num in sorted(VECTORS):
        vec = VECTORS[num]
        key = tuple(sorted(vec))
        check(key not in seen, "vector %d is distinct as a vector in (a, e)" % num)
        seen.add(key)
        numeric.setdefault(tuple(sorted((o[0], drop_of(o)) for o in vec)), []).append(num)
        check(total_weight(vec) == 1, "vector %d is full" % num)
        F = first_order(vec)
        exact(F)
        check(F == F_TABLE[num], "F value of vector %d" % num)
        check(F <= 0, "vector %d is first-order valid" % num)
        ws = [expo_of(o) for o in vec]
        for o, w in zip(vec, ws):
            check(Fr(w) == 70 * o[0] - 21 * drop_of(o), "W is 70d - 21g")
        check(sum(Fr(w, 2 ** o[0]) for o, w in zip(vec, ws)) == 21 * F, "sum 2^-d W = 21 F")
        check(max(ws) - min(ws) <= 600, "exponent range at most m")
        all_w.extend(ws)
        if F == 0:
            tight.append(num)
    coincide = sorted(v for v in numeric.values() if len(v) > 1)
    check(coincide == [[10, 16], [11, 14]], "at the chosen weights only rows 10 = 16 and 11 = 14 coincide")
    check(min(all_w) == -64 and max(all_w) == 50, "all W in [-64, 50]")
    check(tight == [9, 10, 11, 12, 13, 14, 15, 16, 18, 28], "exactly ten tight vectors")
    for num in list(range(1, 18)) + [27, 28]:
        vec = VECTORS[num]
        check([o[0] for o in vec] == [1, 1], "vector %d has shape (1,1)" % num)
        check((drop_of(vec[0]) + drop_of(vec[1]) >= Fr(20, 3)) == (first_order(vec) <= 0),
              "two-outcome criterion g1 + g2 >= 20/3")
    for num in (18, 19, 20, 21, 23, 24, 25, 26):
        vec = VECTORS[num]
        check([o[0] for o in vec] == [1, 2, 2], "vector %d has shape (1,2,2)" % num)
        check(2 * drop_of(vec[0]) + drop_of(vec[1]) + drop_of(vec[2]) >= 20,
              "three-outcome criterion 2g1 + g2 + g3 >= 20")
    check([o[0] for o in VECTORS[22]] == [2, 2, 2, 2], "vector 22 has four outcomes with d = 2")
    # vector 28: exponents (+21, -21), a multiset not shared by any other vector
    w28 = sorted(expo_of(o) for o in VECTORS[28])
    check(w28 == [-21, 21], "vector 28 has W = (+21, -21)")
    for num in VECTORS:
        if num != 28:
            check(sorted(expo_of(o) for o in VECTORS[num]) != w28, "W multiset of 28 is unique")
    # (4, 4 - 2a) has the exponent multiset {-14, +14} of vector 15
    v442 = [(1, 4, 0, 0), (1, 4, -2, 0)]
    check(sorted(expo_of(o) for o in v442) == [-14, 14], "(4, 4-2a) exponents")
    check(sorted(expo_of(o) for o in VECTORS[15]) == [-14, 14], "vector 15 exponents")
    check(first_order(v442) == 0, "(4, 4-2a) is tight")
    check(sorted(drop_of(o) for o in v442) == sorted(drop_of(o) for o in VECTORS[15]),
          "(4, 4-2a) coincides with row 15 at the chosen weights")
    # optimality of the weights (Remark on the LP)
    check(TAU == 4 - A_W and TAU == (6 + A_W) * Fr(1, 2), "tau = 4 - a = (6 + a)/2 at a = 2/3")
    check(TAU - 3 == Fr(7, 3) * E_W, "tau - 3 = 7e/3 at e = 1/7")
    a_, e_, t_ = A_W, E_W, TAU
    v18 = VECTORS[18]
    check(first_order(v18) == Fr(3, 2) * t_ - Fr(9, 2) - Fr(7, 2) * e_, "first-order form of 18")
    old = [(1, 3, 0, 0), (1, 4, -1, 0)]
    check(first_order(old) > 0, "the older vector (3, 4-a) fails at these weights")
    check((7 - a_) * Fr(1, 2) < TAU, "(3, 4-a) would force tau <= (7-a)/2 < 10/3")
    for bad in ([(1, 2, 0, 0), (1, 5, -1, 0)], [(1, 3, -1, 0), (1, 4, 0, 0)],
                [(1, 3, 1, 0), (1, 4, -2, 0)]):
        check(first_order(bad) > 0, "excluded vector fails, so it must not occur")
    return len(VECTORS), len(tight)


def section_dominations():
    """Each vector produced in Sections 4-5 dominates the cited row of Table 1."""
    claims = [
        ("Lem high-degree (a)", [(1, 4, 0, 0), (1, 4, 0, 0)], 1),
        ("Lem high-degree (b)", [(1, 3, 0, 3), (1, 3, 0, 3)], 17),
        ("Lem high-degree (c) XOR", [(1, 3, 0, 2), (1, 4, -1, 2)], 8),
        ("Lem high-degree (c) opposite", [(1, 4, -1, 0), (1, 4, -1, 0)], 9),
        ("Lem high-degree (c) together", [(1, 3, 0, 0), (1, 5, -2, 0)], 10),
        ("first AND, |U| >= 2", [(1, 2, 0, 0), (1, 5, 0, 2)], 7),
        ("first AND, |U| = 1, fo(A) >= 2", [(1, 2, 0, 0), (1, 5, 0, 1)], 5),
        ("first AND, |U| = 1, leaf earns a", [(1, 2, 0, 0), (1, 4, 1, 1)], 14),
        ("first AND, two single trees", [(1, 2, 0, 1), (1, 4, 1, 2)], 14),
        ("I.1 distinct successor", [(1, 2, 0, 0), (1, 5, 0, 1)], 5),
        ("I.1 acyclicity, fo(C) = 1", [(1, 2, 0, 0), (1, 4, 1, 1)], 14),
        ("I.2", [(1, 4, 0, 1), (1, 3, 0, 1)], 6),
        ("I.3 c_B = 1", [(1, 4, 0, 1), (1, 3, 0, 0)], 6),
        ("I.3 other successor", [(1, 2, 0, 0), (1, 5, 0, 1)], 5),
        ("I.3 remaining, extra a", [(1, 2, 0, 0), (1, 5, 0, 1)], 14),
        ("I.3 remaining, three on x = 1", [(1, 3, 0, 0), (1, 5, -1, 1)], 6),
        ("II.a", [(1, 3, 1, 0), (1, 3, 0, 0)], 16),
        ("II.b", [(1, 2, 0, 0), (1, 4, 1, 0)], 14),
        ("two XOR consumers, fo(A) >= 2", [(1, 2, 0, 1), (1, 5, 0, 2)], 2),
        ("two XOR consumers, C feeds J", [(1, 3, 0, 0), (1, 4, 0, 0)], 3),
        ("two XOR consumers, extra deletion", [(1, 2, 0, 0), (1, 5, 0, 0)], 2),
        ("two XOR consumers, fresh input earns a", [(1, 2, 0, 1), (1, 4, 1, 2)], 14),
        ("K in {B_i, C_i}", [(1, 4, 0, 0), (1, 4, 0, 0)], 1),
        ("(1a)", [(1, 4, 0, 0), (1, 4, 0, 0)], 1),
        ("(2a)", [(1, 2, 0, 0), (1, 5, 0, 0)], 2),
        ("(2c) zero controls", [(1, 2, 0, 0), (1, 7, 0, 0)], 2),
        ("conservative (2, 6-2a)", [(1, 2, 0, 0), (1, 6, -2, 0)], 11),
        ("conservative (3, 5-2a)", [(1, 3, 0, 0), (1, 5, -2, 0)], 10),
        ("conservative (3-a, 5-a)", [(1, 3, -1, 0), (1, 5, -1, 0)], 28),
        ("conservative (4-a, 4-a)", [(1, 4, -1, 0), (1, 4, -1, 0)], 9),
        ("conservative (3, 5+e-2a)", [(1, 3, 0, 0), (1, 5, -2, 1)], 27),
        ("conservative (3+a, 4-a)", [(1, 3, 1, 0), (1, 4, -1, 0)], 4),
    ]
    for name, vec, row in claims:
        check(dominates(vec, VECTORS[row]), "%s dominates row %d" % (name, row))
    # the private-input family (k0, k1 + a), k0 + k1 = 6
    rows = {1: 12, 2: 14, 3: 16, 4: 15, 5: 13}
    for k0 in range(0, 7):
        vec = [(1, k0, 0, 0), (1, 6 - k0, 1, 0)]
        check(first_order(vec) == 0, "private-input family is tight")
        ws = [expo_of(o) for o in vec]
        check(max(ws) - min(ws) <= 600, "private-input family has a small exponent range")
        if k0 in rows:
            check(dominates(vec, VECTORS[rows[k0]]), "private-input family is in Table 1")
    # failing double count when the second successor of B is the successor of A
    check(2 + Fr(94, 21) < Fr(20, 3), "(2, 94/21) fails")
    check(Fr(94, 21) == 5 + E_W - A_W, "94/21 = 5 + e - a")
    check(2 + 4 + E_W == Fr(43, 7) and Fr(43, 7) < Fr(20, 3), "(4+e, 2) sums to 43/7 < 20/3")
    return len(claims)


def section_certificates():
    # Lemma 3.1 (a): worst case is C = 4, since R and S decrease in C
    out = []
    for C in (4, 10 ** 9):
        m, K, P, R, S = measure_consts(C)
        check(K == 1440000 and P == 5760000 * C, "K and P")
        check(P >= 16 * K and 16 * K > 2 ** 24, "P >= 16K > 2^24")
        check(fpow(R, 84) < Fr(5, 4), "R^84 < 5/4")
        check(fpow(R, 210) < 2, "R^210 < 2")
        check(fpow(R, 434) < Fr(32, 31), "R^434 < 32/31")
        check(fpow(S, 5) < 2, "S^5 < 2")
        check(fpow(S, 5) <= 1 + Fr(10 * K, P * P), "S^5 <= 1 + 10K/P^2")
        check(fpow(R, 210) * fpow(S, 5) < 4, "terminal charge 2^-5 R^-210 S^-5 > 2^-7")
        check(Fr(1, 2) * fpow(R, 70) * fpow(S, 0 - 1) < 1, "deleting an unused input")
        check(Fr(31, 32) * fpow(R, 434) < 1, "saving moves: (31/32) R^434 < 1")
        check(2 * m * m < K, "K = 4 m^2 > 2 m^2")
        check((1 + Fr(2 * m * m, P * P)) < S, "(1 + 2m^2/P^2) / S < 1")
        check(Fr(C * K, P) == Fr(1, 4), "CK/P = 1/4, so S^(CP) < sum 4^-j < 2")
        worst = None
        for num in sorted(VECTORS):
            ms = mass(VECTORS[num], C)
            exact(ms)
            check(ms < 1, "exact mass of vector %d below 1 at C = %d" % (num, C))
            gap = 1 - ms
            if worst is None or gap < worst:
                worst = gap
        extra = mass([(1, 4, 0, 0), (1, 4, -2, 0)], C)
        check(extra < 1, "exact mass of (4, 4-2a) below 1")
        out.append((C, log2_gap(worst)))
    # binomial estimate R^V <= 1 + V/P + 2V^2/P^2 for 0 <= V <= 600 at C = 4
    _, K, P, R, _ = measure_consts(4)
    num, den = 1, 1
    for V in range(0, 601):
        if V:
            num *= P + 1
            den *= P
        check(num * P * P <= den * (P * P + V * P + 2 * V * V), "binomial estimate at V = %d" % V)
    check(8 ** 21 > 2 ** 7 * 5 ** 21, "(8/5)^21 > 2^7")
    check(2 * Fr(4, 5) >= Fr(8, 5), "2 R^-84 >= 8/5 follows from R^84 < 5/4")
    return out


# ---------------------------------------------------------------------------
# 2. Thresholds, root rule, transfer theorem
# ---------------------------------------------------------------------------

def threshold(mu):
    return (70 + 3 * Fr(mu)) * Fr(1, 24)


def section_thresholds():
    check(threshold(1) == Fr(73, 24), "mu = 1 gives 73/24")
    check(threshold(Fr(141172, 100000)) == Fr(1855879, 600000), "mu = 1.41172 gives 1855879/600000")
    check(threshold(2) == Fr(19, 6), "mu = 2 gives 19/6")
    expected = {2: Fr(149, 48), 3: Fr(49, 16), 4: Fr(1025, 336)}
    for d, val in expected.items():
        mu = Fr(2 ** d - 1, 2 ** d - 2)
        check(threshold(mu) == val, "depth-%d threshold" % d)
    check(mu_check(), "mu_d values 3/2, 7/6, 15/14")
    check(rounds_to(Fr(73, 24), 304167, 5), "73/24 ~ 3.04167")
    check(rounds_to(Fr(1855879, 600000), 309313, 5), "1855879/600000 ~ 3.09313")
    check(rounds_to(Fr(19, 6), 316667, 5), "19/6 ~ 3.16667")
    check(Fr(292, 97) == 3 + Fr(1, 97) and rounds_to(Fr(292, 97), 301031, 5), "292/97 = 3 + 1/97")
    check(Fr(73, 24) == 3 + Fr(1, 24), "73/24 = 3 + 1/24")
    check(708351 * 141172 < 10 ** 11, "gamma mu_0 < 1 for the deterministic hypothesis")
    # previous gate-count exponents: 1/0.4058 in (2.4642, 2.4643), 1/0.389667 in (2.5662, 2.5663)
    for gam, lo, hi in ((Fr(4058, 10000), Fr(24642, 10000), Fr(24643, 10000)),
                        (Fr(389667, 1000000), Fr(25662, 10000), Fr(25663, 10000))):
        check(lo * gam < 1 < hi * gam, "threshold of a 2^(gamma s) algorithm")
    # root rule: c = 3.04 needs C = 125 and gives eps = 1/(9 * 10^10)
    c = Fr(304, 100)
    C = 4
    while C * (73 - 24 * c) < 5:
        C += 1
    check(C == 125, "c = 3.04 admits C = 125 (smallest admissible)")
    check(5760000 * C * C == 9 * 10 ** 10, "eps = 1/(9 * 10^10)")
    rng = Rng(11)
    for _ in range(200):
        C = 4 + rng.below(10 ** 6)
        c = Fr(rng.below(73 * 1000), 24 * 1000)
        mu0 = 1 - Fr(1, C)
        check(C * (70 + 3 * mu0 - 24 * c) == C * (73 - 24 * c) - 3, "transfer condition, mu_0 = 1 - 1/C")
        mu0 = 2 - Fr(1, C)
        check(C * (70 + 3 * mu0 - 24 * c) == C * (76 - 24 * c) - 3, "transfer condition, mu_0 = 2 - 1/C")
        s, M, n = rng.below(10 ** 6), rng.below(10 ** 6), rng.below(10 ** 6)
        check(21 * (s + (s - M) * Fr(1, 7)) - 70 * n == 24 * s - 3 * M - 70 * n, "root bound identity")
    # saving projections: total weight at most 31/32 and at most five eliminations
    savings = {
        "(S1)": [1, 2], "(S2)": [5, 1], "knot lists (K1)-(K4)": [1, 2],
        "query with private successor": [1, 2], "B = C": [2, 2, 2], "C feeds B": [2, 2, 2],
        "four representatives on three inputs": [3, 3, 3, 3], "(1b)": [1, 2, 3],
        "(2c) eight assignments": [4] * 8,
    }
    for k in range(1, 5):
        savings["enumerate %d leaves" % k] = [k] * (2 ** k - 1) + [k + 1]
    for name, ds in savings.items():
        w = sum(Fr(1, 2 ** d) for d in ds)
        check(w <= Fr(31, 32) and max(ds) <= 5 and len(ds) <= 16, "saving projection %s" % name)
    check(sum(Fr(1, 2 ** d) for d in savings["(1b)"]) == Fr(7, 8), "(1b) has weight 7/8")
    check(sum(Fr(1, 2 ** d) for d in savings["(2c) eight assignments"]) == Fr(1, 2), "(2c) weight 1/2")
    return len(savings)


def mu_check():
    return [Fr(2 ** d - 1, 2 ** d - 2) for d in (2, 3, 4)] == [Fr(3, 2), Fr(7, 6), Fr(15, 14)]


# ---------------------------------------------------------------------------
# 3. Boolean facts: gate types, guarded rules, collapse, knot-breaking lists
# ---------------------------------------------------------------------------

def ev(tt, v0, v1):
    return (tt >> (2 * v0 + v1)) & 1


def tt_of(f):
    return sum(f(v0, v1) << (2 * v0 + v1) for v0 in (0, 1) for v1 in (0, 1))


def AND(n0=0, n1=0, no=0):
    return tt_of(lambda u, v: ((u ^ n0) & (v ^ n1)) ^ no)


def XOR(no=0):
    return tt_of(lambda u, v: u ^ v ^ no)


def gtype(tt):
    if popcount(tt) & 1:
        return "and"
    if tt in (6, 9):
        return "xor"
    return "deg"


DEG_TTS = tuple(t for t in range(16) if gtype(t) == "deg")


def swap_tt(tt):
    return tt_of(lambda u, v: ev(tt, v, u))


def neg_slot(tt, slot):
    return tt_of(lambda u, v: ev(tt, u ^ (1 if slot == 0 else 0), v ^ (1 if slot == 1 else 0)))


def section_gate_facts():
    kinds = [gtype(t) for t in range(16)]
    check(kinds.count("deg") == 6 and kinds.count("xor") == 2 and kinds.count("and") == 8,
          "6 degenerate, 2 XOR-type and 8 AND-type functions")
    for t in range(16):
        if gtype(t) != "and":
            continue
        reps = [(al, be, ga) for al in (0, 1) for be in (0, 1) for ga in (0, 1)
                if tt_of(lambda u, v: ((u ^ al) & (v ^ be)) ^ ga) == t]
        check(len(reps) == 1, "unique AND-type representation")
        al, be, ga = reps[0]
        check(all(ev(t, al, v) == ga for v in (0, 1)), "controlling value forces gamma")
        check(len({ev(t, al ^ 1, v) ^ v for v in (0, 1)}) == 1, "neutral value gives a signed copy")
    # escape lemma and guarded shared-parent rule: J'(p, u) = J(p, G(p, u))
    count = 0
    for gt in range(16):
        if gtype(gt) == "deg":
            continue
        for jt in range(16):
            if gtype(jt) == "deg":
                continue
            for slot in (0, 1):
                def jp(p, u, gt=gt, jt=jt, slot=slot):
                    g = ev(gt, p, u)
                    return ev(jt, g, p) if slot == 0 else ev(jt, p, g)
                jpt = tt_of(jp)
                check(gtype(jpt) != "xor", "J' is never XOR-type")
                if gtype(gt) == "and":
                    cp = [p for p in (0, 1) if ev(gt, p, 0) == ev(gt, p, 1)][0]
                    cu = [u for u in (0, 1) if ev(gt, 0, u) == ev(gt, 1, u)][0]
                    comp = tt_of(lambda p, u, cp=cp, cu=cu: (p ^ cp) & (1 ^ (u ^ cu)))
                    allowed = {0, 15, 12, 3, gt, 15 ^ gt, comp, 15 ^ comp}
                    check(jpt in allowed, "J' is constant, +-p, +-G or the companion +-G~")
                count += 1
    # three-gate collapse: both controlled together by K
    for kap in (0, 1):
        for b1, g1, b2, g2 in itertools.product((0, 1), repeat=4):
            for st in range(16):
                def F(k, x1, x2, kap=kap, b1=b1, g1=g1, b2=b2, g2=g2, st=st):
                    Gav = ((k ^ kap) & (x1 ^ b1)) ^ g1
                    Gbv = ((k ^ kap) & (x2 ^ b2)) ^ g2
                    return ev(st, Gav, Gbv)
                vals = {F(kap, x1, x2) for x1 in (0, 1) for x2 in (0, 1)}
                check(len(vals) == 1, "S is constant on K = kappa")
                c0 = F(kap, 0, 0)
                h = tt_of(lambda x1, x2: F(kap ^ 1, x1, x2) ^ c0)
                for k, x1, x2 in itertools.product((0, 1), repeat=3):
                    check(F(k, x1, x2) == c0 ^ ((k ^ kap) & ev(h, x1, x2)), "collapse identity")
                check(gtype(h) == gtype(st), "the new gate N has the type of S")
    # opposite controlling values: the multiplexer needs three gates
    reach = funcs_upto_two_gates()
    mux = vec3(lambda K, u1, u2: u1 if K else u2)
    check(mux not in reach, "MUX(K, u1, u2) is not computable with two gates")
    check(vec3(lambda K, u1, u2: (K & u1) | ((1 ^ K) & u2)) == mux, "Ga = K u1, Gb = ~K u2, S = OR gives the multiplexer")
    check(len(reach) < 256, "two gates do not compute every 3-input function")
    return count


def vec3(f):
    t = 0
    for K, u1, u2 in itertools.product((0, 1), repeat=3):
        if f(K, u1, u2):
            t |= 1 << (4 * K + 2 * u1 + u2)
    return t


def funcs_upto_two_gates():
    inp = [vec3(lambda K, a, b: K), vec3(lambda K, a, b: a), vec3(lambda K, a, b: b)]

    def gate(tt, p, q):
        return sum(ev(tt, (p >> i) & 1, (q >> i) & 1) << i for i in range(8))
    reach = {0, 255} | set(inp)
    for t1 in range(16):
        for p, q in itertools.product(inp, repeat=2):
            g1 = gate(t1, p, q)
            reach.add(g1)
            for t2 in range(16):
                for r, s in itertools.product(inp + [g1], repeat=2):
                    reach.add(gate(t2, r, s))
    return reach


_VARMASK = {}


def varmask(N, j):
    key = (N, j)
    if key not in _VARMASK:
        m = 0
        for i in range(1 << N):
            if (i >> j) & 1:
                m |= 1 << i
        _VARMASK[key] = m
    return _VARMASK[key]


def window_sound(win_inputs, ext_inputs, gates, outgoing, members):
    """Context-independent soundness of a list of partial assignments.

    For every assignment of the window inputs and of the opaque external signals,
    some member of the list, extended by a choice of the remaining window inputs
    and with the same external signals, must reproduce every outgoing signal.
    Bit-parallel over all 2^N assignments.
    """
    names = list(win_inputs) + list(ext_inputs)
    N = len(names)
    full = (1 << (1 << N)) - 1
    masks = {nm: varmask(N, j) for j, nm in enumerate(names)}
    for nm, tt, i0, i1 in gates:
        m0, m1 = masks[i0], masks[i1]
        r = 0
        for v0 in (0, 1):
            for v1 in (0, 1):
                if ev(tt, v0, v1):
                    r |= (m0 if v0 else full ^ m0) & (m1 if v1 else full ^ m1)
        masks[nm] = r
    listed = 0
    for mem in members:
        mm = full
        for nm, v in mem.items():
            mm &= masks[nm] if v else full ^ masks[nm]
        listed |= mm
    classes = [full]
    for o in outgoing:
        m = masks[o]
        new = []
        for cl in classes:
            p, q = cl & m, cl & (full ^ m)
            if p:
                new.append(p)
            if q:
                new.append(q)
        classes = new
    exts = []
    for bits in itertools.product((0, 1), repeat=len(ext_inputs)):
        mm = full
        for nm, v in zip(ext_inputs, bits):
            mm &= masks[nm] if v else full ^ masks[nm]
        exts.append(mm)
    for cl in classes:
        for em in exts:
            ce = cl & em
            if ce and not (ce & listed):
                return False
    return True


def pendants(gates, outs, parent, s, pols, variant, k):
    zs = []
    for i in range(k):
        nz, no = pols[i]
        si = (1 ^ s) if (variant == "controlled" and i == 0) else s
        gates.append(("P%d" % i, AND(si, nz, no), parent, "z%d" % i))
        outs.append("P%d" % i)
        zs.append("z%d" % i)
    return zs


def fam_k1(k, bp, ct, pols, variant=None):
    pB, qB, rB = bp
    gates = [("A", AND(), "x", "y"), ("B", AND(pB, qB, rB), "x", "w"), ("C", ct, "y", "v")]
    outs = ["A", "C"]
    zs = pendants(gates, outs, "B", 1 ^ rB, pols, variant, k)
    if variant == "shared" and k:
        gates.append(("Q", XOR(), "z0", "v"))
        outs.append("Q")
    if variant == "exposed":
        outs.append("B")
    return ["x", "y"] + zs, ["w", "v"], gates, outs, [{"y": 1}, {"y": 0, "x": pB}]


def fam_k2(k, bp, gc, pols, variant=None):
    pB, qB, rB = bp
    gates = [("A", AND(), "x", "y"), ("B", AND(pB, qB, rB), "x", "w"), ("C", XOR(gc), "y", "B")]
    outs = ["A", "C"]
    zs = pendants(gates, outs, "B", 1 ^ rB, pols, variant, k)
    if variant == "shared" and k:
        gates.append(("Q", XOR(), "z0", "w"))
        outs.append("Q")
    if variant == "exposed":
        outs.append("B")
    return ["x", "y"] + zs, ["w"], gates, outs, [{"x": 0}, {"x": 1, "y": 1}]


def fam_k3(k, bp, cp, pols, variant=None):
    pB, qB, rB = bp
    pC, qC, rC = cp
    gates = [("A", AND(), "x", "y"), ("C", AND(pC, qC, rC), "y", "v"), ("B", AND(pB, qB, rB), "x", "C")]
    outs = ["A", "B"]
    zs = pendants(gates, outs, "C", 1 ^ rC, pols, variant, k)
    if variant == "shared" and k:
        gates.append(("Q", XOR(), "z0", "v"))
        outs.append("Q")
    if variant == "exposed":
        outs.append("C")
    return ["x", "y"] + zs, ["v"], gates, outs, [{"x": 1}, {"x": 0, "y": pC}]


def fam_k4(k, bp, cp, pols, variant=None):
    pB, qB, rB = bp
    pC, qC, rC = cp
    gates = [("A", AND(), "x", "y"), ("B", AND(pB, qB, rB), "x", "w"), ("C", AND(pC, qC, rC), "y", "B")]
    outs = ["A", "C"]
    zs = pendants(gates, outs, "B", 1 ^ rB, pols, variant, k)
    if variant == "shared" and k:
        gates.append(("Q", XOR(), "z0", "w"))
        outs.append("Q")
    if variant == "exposed":
        outs.append("B")
    return ["x", "y"] + zs, ["w"], gates, outs, [{"y": 1}, {"y": 0, "x": pB}]


POL3 = list(itertools.product((0, 1), repeat=3))


def pendant_pols(k):
    return list(itertools.product(list(itertools.product((0, 1), repeat=2)), repeat=k))


def knot_contexts(name, variant=None, kmax=3):
    """All contexts of a knot family satisfying (or, for variant='mismatch', violating) its hypotheses."""
    for k in range(0, kmax + 1):
        for pols in pendant_pols(k):
            if name == "K1":
                for bp in POL3:
                    for ct in [XOR(0), XOR(1)] + [AND(*p) for p in POL3]:
                        yield fam_k1(k, bp, ct, pols, variant)
            elif name == "K2":
                for bp in POL3:
                    if (bp[0] == 0) == (variant != "mismatch"):
                        for gc in (0, 1):
                            yield fam_k2(k, bp, gc, pols, variant)
            elif name == "K3":
                for bp in POL3:
                    if (bp[0] == 0) == (variant != "mismatch"):
                        for cp in POL3:
                            yield fam_k3(k, bp, cp, pols, variant)
            else:
                for bp in POL3:
                    for cp in POL3:
                        if (cp[0] == 0) == (variant != "mismatch"):
                            yield fam_k4(k, bp, cp, pols, variant)


def section_knots():
    counts = {}
    for name in ("K1", "K2", "K3", "K4"):
        n_ctx = 0
        for ctx in knot_contexts(name):
            check(window_sound(*ctx), "%s list is sound in every context" % name)
            n_ctx += 1
        counts[name] = n_ctx
        variants = ["shared", "controlled", "exposed"] + ([] if name == "K1" else ["mismatch"])
        for variant in variants:
            found = False
            for ctx in knot_contexts(name, variant, kmax=2):
                if not window_sound(*ctx):
                    found = True
                    break
            check(found, "%s list fails when the hypothesis '%s' is dropped" % (name, variant))
    # the naive XOR knot list: A = xy, B = xw, C = y xor B, out = ~A & B & C
    wit = []
    for x, y, w in itertools.product((0, 1), repeat=3):
        A, B = x & y, x & w
        C = y ^ B
        if (1 ^ A) & B & C:
            wit.append((x, y, w))
    check(wit == [(1, 0, 1)], "unique satisfying assignment (1, 0, 1)")
    covered = [t for t in wit if t[0] == 0 or (t[0] == 1 and t[1] == 1)]
    check(covered == [], "the list {x=0}, {x=1, y=1} misses it")
    # C feeds B: three representatives (1,1), (0,1), (0,0); T may depend on A
    reps = [{"x": 1, "y": 1}, {"x": 0, "y": 1}, {"x": 0, "y": 0}]
    for gb, gc in itertools.product((0, 1), repeat=2):
        gates = [("A", AND(), "x", "y"), ("C", XOR(gc), "y", "T"), ("B", XOR(gb), "x", "C")]
        check(window_sound(["x", "y"], ["T"], gates, ["A", "B"], reps), "C feeds B: three representatives")
    check(len({(x & y, x ^ y) for x in (0, 1) for y in (0, 1)}) == 3, "(xy, x xor y) takes three values")
    # B = C: (A, B) = (xy, f(x, y)) takes at most three values
    for ft in range(16):
        vals = {}
        for x, y in itertools.product((0, 1), repeat=2):
            vals.setdefault((x & y, ev(ft, x, y)), {"x": x, "y": y})
        check(len(vals) <= 3, "(A, B) takes at most three values when B = C")
        gates = [("A", AND(), "x", "y"), ("B", ft, "x", "y")]
        check(window_sound(["x", "y"], [], gates, ["A", "B"], list(vals.values())), "B = C projection")
    return counts


def and_depth(gates, inputs):
    dep = {v: 0 for v in inputs}
    for nm, kind, i0, i1 in gates:
        dep[nm] = max(dep[i0], dep[i1]) + (1 if kind == "and" else 0)
    return max(dep[nm] for nm, _, _, _ in gates)


def section_depth_example():
    ins = ["p1", "p2", "p3", "z", "w"]
    orig = [("P1", "and", "p1", "p2"), ("P", "and", "P1", "p3"), ("X0", "xor", "z", "P"),
            ("Q", "and", "z", "w"), ("R", "and", "Q", "p1"), ("O", "xor", "R", "X0")]
    check(and_depth(orig, ins) == 2, "the example has AND-depth 2")
    # querying X0 = beta substitutes z := P xor beta; Q now reads P
    new = [("P1", "and", "p1", "p2"), ("P", "and", "P1", "p3"), ("Q", "and", "P", "w"),
           ("R", "and", "Q", "p1")]
    check(and_depth(new, ["p1", "p2", "p3", "w"]) == 4, "after the query the AND-depth is 4")
    for beta in (0, 1):
        for p1, p2, p3, w in itertools.product((0, 1), repeat=4):
            P = p1 & p2 & p3
            z = P ^ beta
            X0 = z ^ P
            R = (z & w) & p1
            check(X0 == beta, "the query fixes X0")
            Rn = ((P ^ beta) & w) & p1
            check((R ^ X0) == (Rn ^ beta), "the substituted circuit agrees with the original")
    return 1


# ---------------------------------------------------------------------------
# 4. Potential-tracking simulation of the counterexample windows
# ---------------------------------------------------------------------------

class Window:
    """Cleanup simulator tracking H = s + eX - aL on a window of a circuit.

    gates:   dict name -> [tt, in0, in1]
    inputs:  primary inputs all of whose uses lie in the window
    outside: name -> number of wires to consumers outside the window
    Any other operand name is an opaque external signal.  A window signal that
    becomes constant gives each outside consumer the minimum gain 1 - a (the
    consumer is deleted and may cost one private input).  Implemented rules:
    (C1) unused inputs; (C2) constants, degenerate, dead and duplicate gates;
    (C3) private-XOR rule; (C4) guarded shared-parent rule, cases (i)-(iii);
    (C5) three-gate collapse for AND-type gates controlled together.
    """

    def __init__(self, gates, inputs, outside, rule4="full"):
        self.g = {nm: [tt, i0, i1] for nm, tt, i0, i1 in gates}
        self.inputs = set(inputs)
        self.out = {k: v for k, v in outside.items() if v}
        self.gain = Fr(0)
        self.fresh = 0
        self.rule4 = rule4

    def copy(self):
        w = Window([], [], {}, self.rule4)
        w.g = {k: list(v) for k, v in self.g.items()}
        w.inputs = set(self.inputs)
        w.out = dict(self.out)
        w.gain = self.gain
        w.fresh = self.fresh
        return w

    def consumers(self, node):
        return [(nm, s) for nm, v in self.g.items() for s in (0, 1) if v[1 + s] == node]

    def deg(self, node):
        return len(self.consumers(node)) + self.out.get(node, 0)

    def H(self):
        X = sum(1 for v in self.g.values() if gtype(v[0]) == "xor")
        L = sum(1 for p in self.inputs if self.deg(p) == 1)
        return len(self.g) + E_W * X - A_W * L

    def replace(self, node, const=None, wire=None, neg=0):
        cons = self.consumers(node)
        k = self.out.pop(node, 0)
        if const is not None:
            self.gain += (1 - A_W) * k
        elif k:
            self.out[wire] = self.out.get(wire, 0) + k
        self.g.pop(node, None)
        self.inputs.discard(node)
        for G, slot in cons:
            if G not in self.g or self.g[G][1 + slot] != node:
                continue
            tt, i0, i1 = self.g[G]
            if const is not None:
                if i0 == node and i1 == node:
                    self.replace(G, const=ev(tt, const, const))
                    continue
                other = i1 if slot == 0 else i0
                f0 = ev(tt, const, 0) if slot == 0 else ev(tt, 0, const)
                f1 = ev(tt, const, 1) if slot == 0 else ev(tt, 1, const)
                if f0 == f1:
                    self.replace(G, const=f0)
                else:
                    self.replace(G, wire=other, neg=f0)
            else:
                if neg:
                    tt = neg_slot(tt, slot)
                ins = [i0, i1]
                ins[slot] = wire
                self.g[G] = [tt, ins[0], ins[1]]

    def unary(self, G):
        tt, i0, i1 = self.g[G]
        if i0 == i1:
            f0, f1 = ev(tt, 0, 0), ev(tt, 1, 1)
            if f0 == f1:
                self.replace(G, const=f0)
            else:
                self.replace(G, wire=i0, neg=f0)
            return True
        if gtype(tt) != "deg":
            return False
        if tt in (0, 15):
            self.replace(G, const=tt & 1)
        elif tt in (12, 3):
            self.replace(G, wire=i0, neg=1 if tt == 3 else 0)
        else:
            self.replace(G, wire=i1, neg=1 if tt == 5 else 0)
        return True

    def step(self):
        for G in list(self.g):
            if G in self.g and self.unary(G):
                return True
        for G in list(self.g):
            if self.deg(G) == 0:
                del self.g[G]
                return True
        names = sorted(self.g)
        for i, Ga in enumerate(names):
            for Gb in names[i + 1:]:
                t1, a1, b1 = self.g[Ga]
                t2, a2, b2 = self.g[Gb]
                if (a2, b2) == (b1, a1):
                    t2, a2, b2 = swap_tt(t2), b2, a2
                if (a1, b1) != (a2, b2):
                    continue
                if t2 in (t1, 15 ^ t1):
                    self.replace(Gb, wire=Ga, neg=0 if t2 == t1 else 1)
                    return True
        for p in list(self.inputs):
            if self.deg(p) == 0:
                self.inputs.discard(p)
                return True
        for G, (tt, i0, i1) in list(self.g.items()):
            if gtype(tt) != "xor":
                continue
            for u in (i0, i1):
                if u in self.inputs and self.deg(u) == 1:
                    self.fresh += 1
                    nf = "fresh%d" % self.fresh
                    for J, s in self.consumers(G):
                        self.g[J][1 + s] = nf
                    if self.out.get(G):
                        self.out[nf] = self.out.pop(G)
                    del self.g[G]
                    self.inputs.discard(u)
                    self.inputs.add(nf)
                    return True
        for J, (tt, i0, i1) in list(self.g.items()):
            for slot, G in ((0, i0), (1, i1)):
                p = i1 if slot == 0 else i0
                if G not in self.g:
                    continue
                gt, g0, g1 = self.g[G]
                if p not in (g0, g1) or g0 == g1:
                    continue
                u = g1 if g0 == p else g0

                def gv(pv, uv, gt=gt, g0=g0, p=p):
                    return ev(gt, pv, uv) if g0 == p else ev(gt, uv, pv)

                def jv(pv, uv, tt=tt, slot=slot, gv=gv):
                    return ev(tt, gv(pv, uv), pv) if slot == 0 else ev(tt, pv, gv(pv, uv))
                jt = tt_of(jv)
                gpu = tt_of(gv)
                if self.deg(G) == 1:
                    del self.g[G]
                    self.g[J] = [jt, p, u]
                    return True
                allowed = (0, 15, 3, 12) if self.rule4 == "weak" else DEG_TTS
                if jt in allowed:
                    self.g[J] = [jt, p, u]
                    return True
                if self.rule4 == "full" and jt in (gpu, 15 ^ gpu):
                    self.replace(J, wire=G, neg=0 if jt == gpu else 1)
                    return True
        for S, (tt, i0, i1) in list(self.g.items()):
            if i0 == i1 or i0 not in self.g or i1 not in self.g:
                continue
            if self.deg(i0) != 1 or self.deg(i1) != 1:
                continue
            t1, a0, a1 = self.g[i0]
            t2, b0, b1 = self.g[i1]
            if gtype(t1) != "and" or gtype(t2) != "and":
                continue
            common = {a0, a1} & {b0, b1}
            if len(common) != 1 or a0 == a1 or b0 == b1:
                continue
            K = common.pop()
            u1 = a1 if a0 == K else a0
            u2 = b1 if b0 == K else b0
            if u1 == u2:
                continue

            def Gaf(k, x, t1=t1, a0=a0, K=K):
                return ev(t1, k, x) if a0 == K else ev(t1, x, k)

            def Gbf(k, x, t2=t2, b0=b0, K=K):
                return ev(t2, k, x) if b0 == K else ev(t2, x, k)
            k1 = [k for k in (0, 1) if Gaf(k, 0) == Gaf(k, 1)][0]
            k2 = [k for k in (0, 1) if Gbf(k, 0) == Gbf(k, 1)][0]
            if k1 != k2:
                continue
            c0 = ev(tt, Gaf(k1, 0), Gbf(k1, 0))
            ht = tt_of(lambda x1, x2: ev(tt, Gaf(k1 ^ 1, x1), Gbf(k1 ^ 1, x2)) ^ c0)
            del self.g[i0]
            del self.g[i1]
            self.fresh += 1
            nm = "col%d" % self.fresh
            self.g[nm] = [ht, u1, u2]
            self.g[S] = [tt_of(lambda k, v: ((k ^ k1) & v) ^ c0), K, nm]
            return True
        return False

    def normalize(self):
        while self.step():
            pass


def branch(win, assignment):
    """Fix inputs; return (d, g): inputs eliminated and drop of H (plus outside gains)."""
    w = win.copy()
    H0, n0 = w.H(), len(w.inputs)
    for p, v in assignment.items():
        if p in w.inputs:
            w.replace(p, const=v)
            w.normalize()
    w.normalize()
    return (n0 - len(w.inputs), H0 - w.H() + w.gain)


def vec_ok(outs):
    tot = sum(Fr(1, 2 ** d) for d, _ in outs)
    if tot < 1:
        return tot <= Fr(31, 32) and all(g >= -4 and d <= 5 for d, g in outs)
    return tot == 1 and sum(Fr(1, 2 ** d) * (TAU * d - g) for d, g in outs) <= 0


def section_windows():
    a, e = A_W, E_W
    res = {}
    # swap guard: A = xy, C = y & v, B = ~x & ~C (fan-out 2), S_A = A xnor B, S_B = B & z0
    gates = [("A", AND(), "x", "y"), ("C", AND(), "y", "v"), ("B", AND(1, 1, 0), "x", "C"),
             ("SA", 9, "A", "B"), ("SB", AND(), "B", "z0")]
    w = Window(gates, ["x", "y", "z0"], {"SA": 1, "SB": 1})
    check(all(ev(AND(), 0, v) == 0 for v in (0, 1)) and all(ev(AND(1, 1, 0), 1, v) == 0 for v in (0, 1)),
          "c_A(x) = 0 and c_B(x) = 1 in the swap-guard window")
    vy = [branch(w, {"y": b}) for b in (0, 1)]
    vx = [branch(w, {"x": b}) for b in (0, 1)]
    check(vy == [(1, 4 + e), (1, Fr(2))], "unguarded swap: branching on y gives (4+e, 2)")
    check(not vec_ok(vy), "(4+e, 2) fails")
    check(vec_ok(vx), "the prescribed branch on x passes")
    res["swap guard: y-branch"] = vy
    res["swap guard: x-branch"] = vx
    # acyclicity argument: A = xy, B = x & w, C = y xor B (fan-out 2), S_A = A & B
    T3 = [("A", AND(), "x", "y"), ("B", AND(), "x", "w"), ("C", XOR(), "y", "B"),
          ("SA", AND(), "A", "B"), ("SC0", AND(), "C", "e1"), ("SC1", AND(), "C", "e2")]
    w3 = Window(T3, ["x", "y"], {"SA": 1, "SC0": 1, "SC1": 1})
    v3 = [branch(w3, {"x": b}) for b in (0, 1)]
    check(v3 == [(1, Fr(94, 21)), (1, Fr(2))], "double count: true vector (94/21, 2)")
    check(not vec_ok(v3) and Fr(94, 21) < 5 + e, "(2, 94/21) fails and 5 + e over-counts")
    check(gtype(w3.g["C"][0]) == "xor" and w3.deg("C") == 2 and w3.deg("y") == 2,
          "C is a branching XOR with the input leaf y of degree 2")
    check("y" not in w3.g["B"][1:], "the other leaf B = B(x, w) does not read y: C is queryable")
    res["acyclicity: fo(C) = 2"] = v3
    T3b = T3[:5]
    v3b = [branch(Window(T3b, ["x", "y"], {"SA": 1, "SC0": 1}), {"x": b}) for b in (0, 1)]
    check(vec_ok(v3b), "fo(C) = 1: y earns +a and the vector passes")
    res["acyclicity: fo(C) = 1"] = v3b
    T3c = T3 + [("SA2", AND(), "A", "e3")]
    v3c = [branch(Window(T3c, ["x", "y"], {"SA": 1, "SC0": 1, "SC1": 1, "SA2": 1}), {"x": b})
           for b in (0, 1)]
    check(vec_ok(v3c), "fo(A) = 2: the extra successor of A rescues the count")
    res["acyclicity: fo(A) = 2"] = v3c
    # guarded shared-parent rule: cases (ii) with J' = +-u and (iii) are needed
    G0 = [("A", AND(), "x", "y"), ("B", AND(), "x", "w"), ("C", 14, "y", "B"),
          ("SA", 14, "A", "C"), ("SC", AND(), "C", "z0")]
    w0 = Window(G0, ["x", "y", "z0"], {"SA": 1, "SC": 2})
    full = [branch(w0, {"x": b}) for b in (0, 1)]
    check(full == [(1, Fr(4)), (1, 3 + a)] and vec_ok(full), "complete rule: (4, 3+a) passes")
    res["shared-parent rule, complete"] = full
    for mode in ("no_iii", "weak"):
        wm = w0.copy()
        wm.rule4 = mode
        vm = [branch(wm, {"x": b}) for b in (0, 1)]
        check(vm == [(1, Fr(4)), (1, Fr(2))] and not vec_ok(vm), "without case (iii): (4, 2) fails")
        res["shared-parent rule, " + ("without (iii)" if mode == "no_iii" else "without (iii) and J' = +-u")] = vm
    # symmetric AND knot with mismatched controlling values: branching on y passes
    S1 = [("A", AND(), "x", "y"), ("B", AND(), "x", "w"), ("C", AND(1, 0, 0), "y", "B"),
          ("SA", AND(), "A", "C"), ("SB", AND(1, 0, 0), "B", "z0")]
    ws = Window(S1, ["x", "y", "z0"], {"SA": 1, "SB": 2})
    vys = [branch(ws, {"y": b}) for b in (0, 1)]
    check(vec_ok(vys) and sum(g for _, g in vys) >= 6 + a, "mismatched symmetric knot: sum >= 6 + a")
    res["symmetric knot, c_A != c_C"] = vys
    return res


# ---------------------------------------------------------------------------
# 5. Exact counting for AND-depth d (cut-layer Dickson + Walsh algorithm)
#    Affine forms are bitmasks: bit 0 = constant 1, bits 1..n = x, then y_1..y_M.
# ---------------------------------------------------------------------------

class Flat:
    """Affine flat {x : eq(x) = 0 for all equations}, kept in reduced echelon form."""

    def __init__(self):
        self.piv = {}

    def copy(self):
        f = Flat()
        f.piv = dict(self.piv)
        return f

    def reduce(self, form):
        for p, eq in self.piv.items():
            if (form >> p) & 1:
                form ^= eq
        return form

    def add(self, form):
        f = self.reduce(form)
        if f == 0:
            return True
        if f == 1:
            return False
        p = f.bit_length() - 1
        for q in self.piv:
            if (self.piv[q] >> p) & 1:
                self.piv[q] ^= f
        self.piv[p] = f
        return True


def quad_sum(r, c, lin, rows):
    """Sum over t in F_2^r of (-1)^(c + lin.t + sum_{i<j} rows[i]_j t_i t_j) by Dickson elimination."""
    rows = list(rows)
    alive = (1 << r) - 1
    factor = 1
    while True:
        i = -1
        for cand in bits_of(alive):
            if rows[cand] & alive:
                i = cand
                break
        if i < 0:
            break
        nb = rows[i] & alive
        j = (nb & -nb).bit_length() - 1
        bi, bj = 1 << i, 1 << j
        am, ac = nb & ~bj, (lin >> i) & 1
        bm, bc = rows[j] & alive & ~bi, (lin >> j) & 1
        alive &= ~(bi | bj)
        for kk in bits_of(alive):
            rows[kk] &= ~(bi | bj)
        lin &= alive
        c ^= ac & bc
        if ac:
            lin ^= bm
        if bc:
            lin ^= am
        lin ^= am & bm
        for kk in bits_of(am):
            rows[kk] ^= bm
        for kk in bits_of(bm):
            rows[kk] ^= am
        factor *= 2
    if lin & alive:
        return 0
    val = factor << popcount(alive)
    return -val if c else val


def add_product(a, b, c, lin, rows):
    a0, am = a
    b0, bm = b
    c ^= a0 & b0
    if a0:
        lin ^= bm
    if b0:
        lin ^= am
    lin ^= am & bm
    for kk in bits_of(am):
        rows[kk] ^= bm
    for kk in bits_of(bm):
        rows[kk] ^= am
    return c, lin


def to_t(form, flat, fm):
    f = flat.reduce(form)
    lin = 0
    for q in bits_of(f >> 1):
        lin |= 1 << fm[q + 1]
    return f & 1, lin


def leaf_sum(n, flat, lin_form, products):
    """Exponential sum over the flat of (-1)^(lin_form + sum a*b), forms over (1, x)."""
    free = [q for q in range(1, n + 1) if q not in flat.piv]
    fm = {q: i for i, q in enumerate(free)}
    r = len(free)
    c, lin = to_t(lin_form, flat, fm)
    rows = [0] * r
    for a, b in products:
        c, lin = add_product(to_t(a, flat, fm), to_t(b, flat, fm), c, lin, rows)
    return quad_sum(r, c, lin, rows)


def layers_of(n, gates):
    lam = []
    for A, B in gates:
        ys = (A | B) >> (n + 1)
        lam.append(1 + max([lam[i] for i in bits_of(ys)] + [0]))
    return lam


def brute_sigma(n, gates, out):
    tot = 0
    for x in range(1 << n):
        asg = 1 | (x << 1)
        for j, (A, B) in enumerate(gates):
            if parity(A & asg) & parity(B & asg):
                asg |= 1 << (n + 1 + j)
        tot += -1 if parity(out & asg) else 1
    return tot


def truth_table(n, gates, out):
    tab = []
    for x in range(1 << n):
        asg = 1 | (x << 1)
        for j, (A, B) in enumerate(gates):
            if parity(A & asg) & parity(B & asg):
                asg |= 1 << (n + 1 + j)
        tab.append(parity(out & asg))
    return tab


def anf_degree(n, tab):
    c = list(tab)
    for i in range(n):
        for x in range(1 << n):
            if (x >> i) & 1:
                c[x] ^= c[x ^ (1 << i)]
    return max([popcount(x) for x in range(1 << n) if c[x]] + [0])


def count_cut(n, gates, out, k):
    """Cut-k algorithm of Section 7; returns (Sigma, number of leaves)."""
    M = len(gates)
    lam = layers_of(n, gates)
    fwd = [j for j in range(M) if lam[j] <= k]
    rev = [j for j in range(M - 1, -1, -1) if lam[j] >= k + 2]
    xm = (1 << (n + 1)) - 1

    def ysub(form, Y):
        res, rest, j, rem = form & xm, form >> (n + 1), 0, 0
        while rest:
            if rest & 1:
                if j in Y:
                    res ^= Y[j]
                else:
                    rem |= 1 << j
            rest >>= 1
            j += 1
        return res, rem

    total = [Fr(0)]
    leaves = [0]

    def leaf(flat, Y, psi, sign, h):
        lin, rem = ysub(psi, Y)
        prods = []
        for j in bits_of(rem):
            check(lam[j] == k + 1, "only layer k+1 remains at a leaf")
            a, ra = ysub(gates[j][0], Y)
            b, rb = ysub(gates[j][1], Y)
            check(ra == 0 and rb == 0, "layer-(k+1) operands are affine on the flat")
            prods.append((a, b))
        total[0] += Fr(sign * leaf_sum(n, flat, lin, prods), 1 << h)
        leaves[0] += 1

    def expand(idx, flat, Y, psi, sign, h):
        if idx == len(rev):
            leaf(flat, Y, psi, sign, h)
            return
        j = rev[idx]
        bit = 1 << (n + 1 + j)
        if not psi & bit:
            expand(idx + 1, flat, Y, psi, sign, h)
            return
        base = psi ^ bit
        A, B = gates[j]
        for add, sg in ((0, 1), (A, 1), (B, 1), (A ^ B, -1)):
            expand(idx + 1, flat, Y, base ^ add, sign * sg, h + 1)

    def forward(idx, flat, Y):
        if idx == len(fwd):
            expand(0, flat, Y, out, 1, 0)
            return
        j = fwd[idx]
        a, ra = ysub(gates[j][0], Y)
        b, rb = ysub(gates[j][1], Y)
        check(ra == 0 and rb == 0, "forward operands are affine on the flat")
        for beta in (0, 1):
            f2 = flat.copy()
            if not f2.add(a ^ beta):
                continue
            Y2 = dict(Y)
            Y2[j] = b if beta else 0
            forward(idx + 1, f2, Y2)

    forward(0, Flat(), {})
    return total[0], leaves[0]


def random_layered(rng, n, sizes):
    gates, layers = [], []
    for m in sizes:
        lower = [j for L in layers for j in L]
        prev = layers[-1] if layers else []
        cur = []
        for _ in range(m):
            forms = []
            for _ in range(2):
                f = rng.bits(n + 1)
                for j in lower:
                    if rng.chance(1, 3):
                        f ^= 1 << (n + 1 + j)
                forms.append(f)
            if prev:
                forms[0] |= 1 << (n + 1 + prev[rng.below(len(prev))])
            gates.append((forms[0], forms[1]))
            cur.append(len(gates) - 1)
        layers.append(cur)
    out = rng.bits(n + 1)
    for j in range(len(gates)):
        if rng.chance(2, 3):
            out ^= 1 << (n + 1 + j)
    return gates, out


def E_k(m, k):
    return sum(m[:k]) + 2 * sum(m[k + 1:])


def section_depth_counting():
    rng = Rng(2026)
    runs = 0
    max_leaves = 0
    for trial in range(480):
        d = 1 + trial % 4
        n = 3 + rng.below(5)
        sizes = [1 + rng.below(2) for _ in range(d)]
        gates, out = random_layered(rng, n, sizes)
        lam = layers_of(n, gates)
        check(max(lam) == d, "generated circuit has AND-depth d")
        m = [lam.count(t) for t in range(1, d + 1)]
        M = sum(m)
        sigma = brute_sigma(n, gates, out)
        for k in range(d):
            ek = E_k(m, k)
            if ek > 12:
                continue
            val, leaves = count_cut(n, gates, out, k)
            exact(val)
            check(val == sigma, "cut-%d algorithm equals brute force" % k)
            check(leaves <= 2 ** ek, "at most 2^E_k leaves")
            if d == 1:
                check(leaves == 1, "AND-depth one needs a single leaf")
            max_leaves = max(max_leaves, leaves)
            runs += 1
        best = min(E_k(m, k) for k in range(d))
        check(best * (2 ** d - 1) <= (2 ** d - 2) * M, "min_k E_k <= (2^d-2)/(2^d-1) M")
        check((2 ** n - sigma) % 2 == 0, "#SAT = (2^n - Sigma)/2 is an integer")
        check(anf_degree(n, truth_table(n, gates, out)) <= 2 ** d, "degree at most 2^d")
    # LP lemma for d <= 12
    for d in range(1, 13):
        den = 2 ** d - 1
        for j in range(1, d + 1):
            coef = 0
            for k in range(d):
                c_jk = 1 if j <= k else (0 if j == k + 1 else 2)
                coef += Fr(2 ** k, den) * c_jk
            check(coef == Fr(2 ** d - 2, den), "LP weights give (2^d-2)/(2^d-1) for every layer")
        m = [2 ** (d - j) for j in range(1, d + 1)]
        check(len({E_k(m, k) for k in range(d)}) == 1 and E_k(m, 0) == 2 ** d - 2,
              "equality at m_j = 2^(d-j)")
        check(Fr(2 ** d - 2, 2 ** d - 1) == 1 - Fr(1, 2 ** d - 1), "saving M/(2^d - 1)")
    for _ in range(300):
        d = 1 + rng.below(8)
        m = [rng.below(20) for _ in range(d)]
        check(min(E_k(m, k) for k in range(d)) * (2 ** d - 1) <= (2 ** d - 2) * sum(m), "LP bound")
    # Dickson: exhaustive comparison on random quadratic forms
    for _ in range(300):
        r = rng.below(8)
        c = rng.below(2)
        lin = rng.bits(r)
        rows = [0] * r
        for i in range(r):
            for j in range(i + 1, r):
                if rng.chance(1, 2):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
        brute = 0
        for t in range(1 << r):
            q = c ^ parity(lin & t)
            for i in range(r):
                if (t >> i) & 1:
                    q ^= parity(rows[i] & t & ~((1 << (i + 1)) - 1))
            brute += -1 if q else 1
        val = quad_sum(r, c, lin, rows)
        check(val == brute, "Dickson elimination equals brute force")
        if val:
            h = r - (abs(val).bit_length() - 1)
            check(abs(val) == 1 << (r - h), "the sum is 0 or +-2^(r-h)")
            check(0 <= 2 * h <= r, "h <= r/2")
    return runs, max_leaves


# ---------------------------------------------------------------------------
# 6. 2-adic partial sums, ball lemma, h_D, black-box counter
# ---------------------------------------------------------------------------

def anf_table(n, monos):
    t = [0] * (1 << n)
    for mono in monos:
        t[mono] ^= 1
    for i in range(n):
        for x in range(1 << n):
            if (x >> i) & 1:
                t[x] ^= t[x ^ (1 << i)]
    return t


def random_poly(rng, n, D, density_num=1, density_den=2):
    monos = set()
    for mono in range(1 << n):
        if popcount(mono) <= D and rng.chance(density_num, density_den):
            monos.add(mono)
    return monos


def mod_degree(m, vals, mod):
    """Degree of the multilinear representation of vals (length 2^m) modulo mod."""
    c = [v % mod for v in vals]
    for i in range(m):
        for z in range(1 << m):
            if (z >> i) & 1:
                c[z] = (c[z] - c[z ^ (1 << i)]) % mod
    return max([popcount(z) for z in range(1 << m) if c[z]] + [0])


def partial_sums(n, t, tab):
    """H_t(z) = sum over the first t variables y of P(y, z)."""
    return [sum(tab[y | (z << t)] for y in range(1 << t)) for z in range(1 << (n - t))]


_BALLS = {}


def ball(m, r):
    key = (m, min(r, m))
    if key not in _BALLS:
        _BALLS[key] = [z for z in range(1 << m) if popcount(z) <= r]
    return _BALLS[key]


def blackbox_count(n, D, oracle):
    H = {z: oracle(z) for z in ball(n, D)}
    for t in range(n):
        m = n - t
        rho_t = (D - 1) * (t + 1) + 1
        sig_t = (D - 1) * (t + 2) + 2
        mod = 1 << (t + 1)
        src = ball(m, rho_t)
        coef = {z: H[z] % mod for z in src}
        for i in range(m):
            bit = 1 << i
            for z in src:
                if z & bit:
                    coef[z] = (coef[z] - coef[z ^ bit]) % mod
        dst = ball(m, sig_t)
        val = {z: coef.get(z, 0) for z in dst}
        for i in range(m):
            bit = 1 << i
            for z in dst:
                if z & bit:
                    val[z] = (val[z] + val[z ^ bit]) % mod
        rho_next = (D - 1) * (t + 2) + 1
        H = {zp: val[zp << 1] + val[(zp << 1) | 1] for zp in ball(m - 1, rho_next)}
    return H[0]


def r_bracket(D, k):
    """Integers lo, hi = lo + 1 with lo/2^k < r_D < hi/2^k, where r_D^D = 1 + r_D, r_D > 1."""
    one = 1 << k

    def f(j):
        return j ** D - j * one ** (D - 1) - one ** D
    lo, hi = one, 2 * one
    check(f(lo) < 0 and f(hi) > 0, "r_D lies in (1, 2)")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    check(f(lo) < 0 < f(hi), "bracket of r_D")
    return lo, hi, one


def section_mod2t():
    rng = Rng(151)
    # identity: b_1 xor ... xor b_m = sum_{J != {}} (-2)^(|J|-1) prod b_j
    for m in range(1, 7):
        for bits in itertools.product((0, 1), repeat=m):
            s = 0
            for J in range(1, 1 << m):
                if all(bits[j] for j in bits_of(J)):
                    s += (-2) ** (popcount(J) - 1)
            check(s == (sum(bits) & 1), "XOR as a 2-adic integer combination")
    # degree lemma (a), (b) on random polynomials
    lemma_checks = 0
    for _ in range(100):
        D = 2 + rng.below(2)
        n = D + 1 + rng.below(8 - D)
        tab = anf_table(n, random_poly(rng, n, D))
        for t in range(0, n + 1):
            H = partial_sums(n, t, tab)
            m = n - t
            check(mod_degree(m, H, 1 << (t + 1)) <= (D - 1) * (t + 1) + 1, "degree lemma (a)")
            if t >= 1:
                check(mod_degree(m, H, 1 << t) <= (D - 1) * t, "degree lemma (b)")
            lemma_checks += 1
    # tightness (c)
    for D, t in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2)):
        ys = list(range(t))
        nxt = t
        mu0 = 0
        for _ in range(D):
            mu0 |= 1 << nxt
            nxt += 1
        mus = []
        for j in range(t):
            mono = 1 << ys[j]
            for _ in range(D - 1):
                mono |= 1 << nxt
                nxt += 1
            mus.append(mono)
        n = nxt
        Ha = partial_sums(n, t, anf_table(n, [mu0] + mus))
        check(mod_degree(n - t, Ha, 1 << (t + 1)) == (D - 1) * (t + 1) + 1, "degree lemma (a) is tight")
        n2 = n
        Hb = partial_sums(n2, t, anf_table(n2, mus))
        check(mod_degree(n2 - t, Hb, 1 << t) == (D - 1) * t, "degree lemma (b) is tight")
    # ball lemma with a rational lower bound r' < r_D (implies the claim for r_D)
    for D in (2, 3, 4):
        lo, hi, one = r_bracket(D, 40)
        for a in range(0, 41):
            for i in range(0, a + 1):
                e_ = (D - 1) * a + i
                check(binom(a, i) * one ** e_ <= lo ** e_, "C(a,i) <= r_D^((D-1)a+i)")
            for b in range(0, a + 1):
                size = sum(binom(a, i) for i in range(0, b + 1))
                e_ = (D - 1) * a + b
                check(size * one ** e_ <= (b + 1) * lo ** e_, "|B(a,b)| <= (b+1) 2^(h_D (a + b/(D-1)))")
    # h_D < 1 - 1/(2D) for 2 <= D <= 64 with integer certificates
    for D in range(2, 65):
        lo, hi, one = r_bracket(D, 48)
        check((lo + one) ** (2 * D) < 2 ** (2 * D - 1) * lo ** (2 * D), "h_%d < 1 - 1/(2D)" % D)
    # numerical values h_2 ~ 0.6942, h_3 ~ 0.8114, h_4 ~ 0.8633, h_8 ~ 0.9348
    for D, v in ((2, 6942), (3, 8114), (4, 8633), (8, 9348)):
        lo, hi, one = r_bracket(D, 24)
        check((hi + one) ** 20000 > 2 ** (2 * v - 1) * hi ** 20000, "h_%d > value - 1/20000" % D)
        check((lo + one) ** 20000 < 2 ** (2 * v + 1) * lo ** 20000, "h_%d < value + 1/20000" % D)
    # the analytic proof: 1/2 < ln 2 < 8/9 via rigorous bounds on e
    e_lo = sum(Fr(1, fact(k)) for k in range(13))
    e_hi = e_lo + Fr(2, fact(13))
    check(e_hi < 4, "e < 4, hence ln 2 > 1/2")
    check(e_lo ** 8 > 2 ** 9, "e^8 > 2^9, hence ln 2 < 8/9")
    check(1 - Fr(9, 8) * Fr(8, 9) == 0, "(1 - L) - 2L/16 = 1 - 9L/8 > 0 exactly when L < 8/9")
    for D in range(2, 200):
        t_ = 0
        while t_ <= 3 * D:
            sig = (D - 1) * (t_ + 2) + 2
            check(Fr(sig, D - 1) - t_ == 2 + Fr(2, D - 1) and 2 + Fr(2, D - 1) <= 4, "n-t+sigma_t/(D-1) <= n+4")
            t_ += 7
    # black-box counter against brute force; queries stay inside B(n, D)
    runs = 0
    for _ in range(60):
        D = 2 + rng.below(3)
        n = D + 1 + rng.below(9 - D)
        monos = random_poly(rng, n, D, 1, 3)
        tab = anf_table(n, monos)
        queries = []

        def oracle(z, tab=tab, D=D, queries=queries):
            check(popcount(z) <= D, "oracle queried only on B(n, D)")
            queries.append(z)
            return tab[z]
        cnt = blackbox_count(n, D, oracle)
        check(cnt == sum(tab), "black-box counter equals brute force")
        check(len(queries) == len(ball(n, D)), "one query per point of B(n, D)")
        runs += 1
    return lemma_checks, runs


def binom(a, i):
    if i < 0 or i > a:
        return 0
    r = 1
    for j in range(i):
        r = r * (a - j) // (j + 1)
    return r


def fact(k):
    r = 1
    for j in range(2, k + 1):
        r *= j
    return r


# ---------------------------------------------------------------------------
# 7. Mixed AND-depth two, pin-cover theorem, barrier
# ---------------------------------------------------------------------------

def gf2_rank(vecs):
    piv = {}
    for v in vecs:
        for p in sorted(piv, reverse=True):
            if (v >> p) & 1:
                v ^= piv[p]
        if v:
            piv[v.bit_length() - 1] = v
    return len(piv)


def mixed_brute(n, first, second, out):
    m1 = len(first)
    tot = 0
    for x in range(1 << n):
        asg = 1 | (x << 1)
        for i, (A, B) in enumerate(first):
            if parity(A & asg) & parity(B & asg):
                asg |= 1 << (n + 1 + i)
        for j, (U, V) in enumerate(second):
            if parity(U & asg) & parity(V & asg):
                asg |= 1 << (n + 1 + m1 + j)
        tot += -1 if parity(out & asg) else 1
    return tot


def first_layer_lit(n, f):
    if (f >> 1) & ((1 << n) - 1):
        return None
    ys = f >> (n + 1)
    if popcount(ys) != 1:
        return None
    return ys.bit_length() - 1, f & 1


def mixed_pins(n, first, second, out, pins):
    """First procedure: forward-guess the pinned operands; returns (Sigma, leaves)."""
    m1 = len(first)
    xm = (1 << (n + 1)) - 1
    total = [0]
    leaves = [0]

    def ysub(form, Y):
        res = form & xm
        for i in bits_of((form >> (n + 1)) & ((1 << m1) - 1)):
            res ^= Y[i]
        return res

    def rec(i, flat, Y):
        if i == m1:
            lin = ysub(out & ((1 << (n + 1 + m1)) - 1), Y)
            prods = []
            for j in bits_of(out >> (n + 1 + m1)):
                prods.append((ysub(second[j][0], Y), ysub(second[j][1], Y)))
            total[0] += leaf_sum(n, flat, lin, prods)
            leaves[0] += 1
            return
        p = first[i][pins[i]]
        q = first[i][1 - pins[i]]
        for beta in (0, 1):
            f2 = flat.copy()
            if not f2.add(p ^ beta):
                continue
            Y2 = dict(Y)
            Y2[i] = q if beta else 0
            rec(i + 1, f2, Y2)

    rec(0, Flat(), {})
    return total[0], leaves[0]


def mixed_expand(n, first, second, out):
    """Second procedure: 2/3/4-term expansions of the second layer; returns (Sigma, leaves, kinds)."""
    m1 = len(first)
    zb = n + 1 + m1
    total = [Fr(0)]
    leaves = [0]
    kinds = [0, 0, 0]

    def leaf(coef, cons, psi):
        flat = Flat()
        ok = True
        for a in cons:
            ok = ok and flat.add(first[a][0] ^ 1) and flat.add(first[a][1] ^ 1)
        leaves[0] += 1
        if not ok:
            return
        lin = psi & ((1 << (n + 1)) - 1)
        prods = [first[i] for i in bits_of(psi >> (n + 1))]
        total[0] += coef * leaf_sum(n, flat, lin, prods)

    def rec(j, coef, cons, psi):
        if j == len(second):
            leaf(coef, cons, psi)
            return
        bit = 1 << (zb + j)
        if not psi & bit:
            rec(j + 1, coef, cons, psi)
            return
        psi ^= bit
        U, V = second[j]
        lu, lv = first_layer_lit(n, U), first_layer_lit(n, V)
        if lu is not None and lv is not None:
            (ia, c1), (ib, c2) = lu, lv
            psi2 = psi ^ (c2 << (n + 1 + ia)) ^ (c1 << (n + 1 + ib)) ^ (c1 & c2)
            rec(j + 1, coef, cons, psi2)
            rec(j + 1, coef * (-2), cons + [ia, ib], psi2)
        elif lu is not None or lv is not None:
            if lu is None:
                U, V, lu = V, U, lv
            ia, c1 = lu
            psi2 = psi ^ (V if c1 else 0)
            rec(j + 1, coef, cons, psi2)
            rec(j + 1, -coef, cons + [ia], psi2)
            rec(j + 1, coef, cons + [ia], psi2 ^ V)
        else:
            half = coef * Fr(1, 2)
            rec(j + 1, half, cons, psi)
            rec(j + 1, half, cons, psi ^ U)
            rec(j + 1, half, cons, psi ^ V)
            rec(j + 1, -half, cons, psi ^ U ^ V)

    for U, V in second:
        lu, lv = first_layer_lit(n, U), first_layer_lit(n, V)
        kinds[(lu is None) + (lv is None)] += 1
    rec(0, Fr(1), [], out)
    return total[0], leaves[0], kinds


def random_mixed(rng, n, m1, m2, allow_full=True):
    first = []
    for _ in range(m1):
        first.append((rng.bits(n + 1), rng.bits(n + 1)))
    ymask_bits = n + 1

    def lit():
        return (1 << (ymask_bits + rng.below(m1))) | rng.below(2)

    def mixed_form():
        f = rng.bits(n + 1) | (1 << (1 + rng.below(n)))
        for i in range(m1):
            if rng.chance(1, 2):
                f ^= 1 << (ymask_bits + i)
        return f
    second = []
    for _ in range(m2):
        kind = rng.below(3 if allow_full else 2)
        if kind == 0:
            second.append((lit(), lit()))
        elif kind == 1:
            pair = [lit(), mixed_form()]
            if rng.chance(1, 2):
                pair.reverse()
            second.append(tuple(pair))
        else:
            second.append((mixed_form(), mixed_form()))
    out = rng.bits(n + 1 + m1)
    for j in range(m2):
        if rng.chance(3, 4):
            out ^= 1 << (n + 1 + m1 + j)
    return first, second, out


def pin_cover(n, a, b):
    """Algorithm of the pin-cover theorem; returns (u, branch label)."""
    m1 = len(a)
    if gf2_rank(a) < n:
        piv = {}
        for v in a:
            for p in sorted(piv, reverse=True):
                if (v >> p) & 1:
                    v ^= piv[p]
            if v:
                p = v.bit_length() - 1
                for q in list(piv):
                    if (piv[q] >> p) & 1:
                        piv[q] ^= v
                piv[p] = v
        free = [c for c in range(n) if c not in piv]
        f = free[0]
        u = 1 << f
        for c, row in piv.items():
            if (row >> f) & 1:
                u |= 1 << c
        return u, "not spanning"
    check(m1 == n, "spanning a_i with m_1 <= n forces m_1 = n")
    aug = [a[i] | (1 << (n + i)) for i in range(n)]
    for col in range(n):
        r = [i for i in range(col, n) if (aug[i] >> col) & 1][0]
        aug[col], aug[r] = aug[r], aug[col]
        for i in range(n):
            if i != col and (aug[i] >> col) & 1:
                aug[i] ^= aug[col]
    inv = [aug[i] >> n for i in range(n)]

    def apply_inv(v):
        return sum(parity(inv[i] & v) << i for i in range(n))
    cols = [apply_inv(1 << j) for j in range(n)]
    B = [sum(parity(b[i] & cols[j]) << j for j in range(n)) for i in range(n)]
    for i in range(n):
        if not (B[i] >> i) & 1:
            return apply_inv(1 << i), "zero diagonal"
    adj = [B[i] & ~(1 << i) for i in range(n)]
    best = None
    for s in range(n):
        dist, par, queue = {s: 0}, {s: None}, [s]
        found = None
        for v in queue:
            for w in bits_of(adj[v]):
                if w == s:
                    found = v
                    break
                if w not in dist:
                    dist[w] = dist[v] + 1
                    par[w] = v
                    queue.append(w)
            if found is not None:
                break
        if found is not None:
            length = dist[found] + 1
            if best is None or length < best[0]:
                path, v = [], found
                while v is not None:
                    path.append(v)
                    v = par[v]
                best = (length, list(reversed(path)))
    cyc = best[1]
    for idx, v in enumerate(cyc):
        inside = [w for w in bits_of(adj[v]) if w in cyc]
        check(inside == [cyc[(idx + 1) % len(cyc)]], "a shortest cycle is chordless")
    vvec = sum(1 << v for v in cyc)
    return apply_inv(vvec), "shortest cycle"


def section_mixed():
    rng = Rng(1609)
    runs = 0
    for trial in range(400):
        n = 3 + rng.below(4)
        m1 = 1 + rng.below(3)
        m2 = 1 + rng.below(3)
        first, second, out = random_mixed(rng, n, m1, m2)
        sigma = mixed_brute(n, first, second, out)
        val, leaves, kinds = mixed_expand(n, first, second, out)
        exact(val)
        check(val == sigma, "mixed expansion equals brute force")
        s0, s1, s2 = kinds
        check(leaves <= 2 ** s0 * 3 ** s1 * 4 ** s2, "at most 2^s0 3^s1 4^s2 leaves")
        pins = [rng.below(2) for _ in range(m1)]
        val2, leaves2 = mixed_pins(n, first, second, out, pins)
        check(val2 == sigma, "pinned forward guessing equals brute force")
        rp = gf2_rank([first[i][pins[i]] >> 1 for i in range(m1)])
        check(leaves2 <= 2 ** rp and rp <= min(m1, n), "at most 2^r(p) leaves, r(p) <= min(m1, n)")
        runs += 1
    # consequences: unmixed M/2, semi-mixed log_6(3) M
    check(3 ** 38685 < 2 ** 61315, "log_6 3 < 0.61315")
    check(3 ** 38686 > 2 ** 61314, "log_6 3 > 0.61314")
    check(3 ** 63085 < 2 ** 100000 < 3 ** 63095, "1 + log_3 2 lies in (1.63085, 1.63095)")
    for m1 in range(0, 40):
        for m2 in range(0, 40):
            check(2 * min(m1, m2) <= m1 + m2, "min(m1, m2) <= M/2")
    # pin-cover theorem
    branches = {}
    for trial in range(1000):
        n = 2 + rng.below(8)
        if trial % 2 == 0:
            m1 = 1 + rng.below(n)
            a, b = [], []
            while len(a) < m1:
                x, y = 1 + rng.below((1 << n) - 1), 1 + rng.below((1 << n) - 1)
                if x != y:
                    a.append(x)
                    b.append(y)
        else:
            while True:
                rows = [rng.bits(n) for _ in range(n)]
                if gf2_rank(rows) == n:
                    break
            a = rows
            Bm = []
            for i in range(n):
                while True:
                    r = rng.bits(n) | (1 << i)
                    if r != 1 << i:
                        break
                Bm.append(r)
            b = []
            for i in range(n):
                v = 0
                for k in bits_of(Bm[i]):
                    v ^= a[k]
                b.append(v)
        u, lab = pin_cover(n, a, b)
        branches[lab] = branches.get(lab, 0) + 1
        check(u != 0, "pin cover returns a nonzero vector")
        for ai, bi in zip(a, b):
            check(parity(ai & u) * parity(bi & u) == 0, "<a_i,u><b_i,u> = 0")
        choice = [ai if parity(ai & u) == 0 else bi for ai, bi in zip(a, b)]
        check(gf2_rank(choice) <= n - 1, "the induced pin choice has rank at most n - 1")
    check(set(branches) == {"not spanning", "zero diagonal", "shortest cycle"}, "all three branches exercised")
    # sharp barrier at m_1 = n + 1
    for n in range(2, 11):
        a = [1 << i for i in range(n)]
        b = [(1 << i) | (1 << ((i + 1) % n)) for i in range(n)]
        sols = [u for u in range(1, 1 << n) if all(parity(ai & u) * parity(bi & u) == 0 for ai, bi in zip(a, b))]
        check(sols == [(1 << n) - 1], "the n-cycle has the unique survivor 1 (n = %d)" % n)
        ranks = [gf2_rank([b[i] if (c >> i) & 1 else a[i] for i in range(n)]) for c in range(1 << n)]
        check(min(ranks) == n - 1, "n pairs: best pin choice has rank exactly n - 1")
        a2, b2 = a + [1], b + [2]
        sols2 = [u for u in range(1, 1 << n) if all(parity(ai & u) * parity(bi & u) == 0 for ai, bi in zip(a2, b2))]
        check(sols2 == [], "adding (e_1, e_2) kills the survivor")
        for c in range(1 << (n + 1)):
            check(gf2_rank([b2[i] if (c >> i) & 1 else a2[i] for i in range(n + 1)]) == n,
                  "every pin choice of the n + 1 pairs has full rank")
    return runs, branches


# ---------------------------------------------------------------------------
# 8. Reed-Muller remark and the SETH construction
# ---------------------------------------------------------------------------

def section_rm_seth():
    rng = Rng(35)
    for _ in range(120):
        n = 3 + rng.below(7)
        D = 1 + rng.below(4)
        tab = anf_table(n, random_poly(rng, n, D, 1, 4))
        ones = sum(tab)
        if ones:
            check(any(tab[x] for x in range(1 << n) if popcount(x) <= D), "a witness of weight <= D")
            check(ones * 2 ** D >= 2 ** n, "Warning: at least 2^(n-D) solutions")
    # SETH construction: balanced trees, gate count and AND-depth
    def ceil_log2(m):
        return (m - 1).bit_length()
    for _ in range(80):
        k = 3 + rng.below(3)
        n = k + rng.below(4)
        m = 1 + rng.below(12)
        clauses = []
        for _ in range(m):
            vs = []
            while len(vs) < k:
                v = rng.below(n)
                if v not in vs:
                    vs.append(v)
            clauses.append([(v, rng.below(2)) for v in vs])
        gates = []
        depth = {}

        def tree(nodes, kind):
            level = list(nodes)
            while len(level) > 1:
                nxt = []
                for i in range(0, len(level) - 1, 2):
                    nm = "g%d" % len(gates)
                    gates.append((nm, kind, level[i], level[i + 1]))
                    depth[nm] = 1 + max(depth[level[i]], depth[level[i + 1]])
                    nxt.append(nm)
                if len(level) % 2:
                    nxt.append(level[-1])
                level = nxt
            return level[0]
        tops = []
        lit_of = {}
        for ci, cl in enumerate(clauses):
            lits = []
            for v, sgn in cl:
                nm = "l%d_%d" % (ci, v)
                depth[nm] = 0
                lit_of[nm] = (v, sgn)
                lits.append(nm)
            tops.append(tree(lits, "or"))
        or_gates = len(gates)
        root = tree(tops, "and")
        check(or_gates == m * (k - 1) and len(gates) == m * (k - 1) + m - 1, "gate count")
        check(len(gates) < k * m, "fewer than k m gates")
        check(depth[root] == ceil_log2(k) + ceil_log2(m), "AND-depth ceil(log2 k) + ceil(log2 m)")
        check(2 ** ceil_log2(m) < 2 * m, "ceil(log2 m) < log2 m + 1")
        for x in range(1 << n):
            val = {nm: ((x >> v) & 1) ^ sgn for nm, (v, sgn) in lit_of.items()}
            for nm, kind, i0, i1 in gates:
                val[nm] = (val[i0] | val[i1]) if kind == "or" else (val[i0] & val[i1])
            sat = all(any(((x >> v) & 1) ^ sgn for v, sgn in cl) for cl in clauses)
            check(val[root] == (1 if sat else 0), "the circuit computes the CNF")
    for num in range(1, 50):
        delta = Fr(num, 50)
        eps = delta * Fr(1, 4)
        check(eps + (1 - delta) < 1 - delta * Fr(1, 2), "2^(eps n) 2^((1-delta) n) = o(2^((1-delta/2) n))")
    return 1


# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter_ns()
    lines = self_audit()
    print("[0] self-audit: %d lines, no float literals, no float(), no '/', no math/random" % lines)
    nv, nt = section_vectors()
    nd = section_dominations()
    print("[1] %d branching vectors: exact F values, %d tight, W in [-64, 50]; %d dominations" % (nv, nt, nd))
    for C, k in section_certificates():
        print("    exact masses < 1 at C = %d (largest mass = 1 - 2^-%d approx.)" % (C, k))
    ns = section_thresholds()
    print("[2] thresholds 73/24, 1855879/600000, 19/6, 149/48, 49/16, 1025/336; "
          "C = 125 at c = 3.04; %d saving projections" % ns)
    nj = section_gate_facts()
    print("[3] gate types, escape lemma (%d cases), guarded rule never creates XOR, "
          "collapse identity, MUX needs 3 gates" % nj)
    counts = section_knots()
    print("    knot-breaking lists sound in %s contexts; every dropped hypothesis fails"
          % ", ".join("%s: %d" % kv for kv in sorted(counts.items())))
    section_depth_example()
    print("    query example: AND-depth 2 becomes 4")
    res = section_windows()
    print("[4] potential-tracking windows:")
    for name, vec in res.items():
        print("      %-42s %s" % (name, ", ".join("(d=%d, g=%s)" % (d, g) for d, g in vec)))
    runs, ml = section_depth_counting()
    print("[5] cut-layer counting = brute force on %d (circuit, cut) runs; "
          "leaves <= 2^E_k (max %d); LP identity d <= 12; Dickson" % (runs, ml))
    lc, br = section_mod2t()
    print("[6] degree lemma on %d cases, tightness, ball lemma, h_D < 1 - 1/(2D) for D <= 64, "
          "black-box counter on %d polynomials" % (lc, br))
    mr, branches = section_mixed()
    print("[7] mixed depth two on %d circuits; pin cover (%s); barrier n = 2..10"
          % (mr, ", ".join("%s: %d" % kv for kv in sorted(branches.items()))))
    section_rm_seth()
    print("[8] Reed-Muller hitting set, Warning bound, SETH construction")
    ms = (time.perf_counter_ns() - t0) // 1000000
    print("ALL %d CHECKS PASSED in %d ms" % (CHECKS[0], ms))
    return 0


if __name__ == "__main__":
    sys.exit(main())
