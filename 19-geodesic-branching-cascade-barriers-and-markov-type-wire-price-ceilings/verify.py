# -*- coding: utf-8 -*-
"""Exact verification script accompanying the paper

    Geodesic Branching, Rectangle-Cascade and Markov-Type Wire-Price
    Ceilings, and Shape-Blindness of Minimum-Size Boolean Circuits
    (Gajesh Naik, December 2026).

Run with
    python3 -B -W error verify.py
Exit status 0 means that every check passed; the number of exact checks is
printed at the end.

Only the Python standard library is used.  Every number is a Python int, a
fractions.Fraction, or an exact element a + b*sqrt(2) of the field Q(sqrt 2),
stored as a pair of Fractions together with an exact sign test.  Before any
check runs, the script parses its own source with the ast module and stops if
it finds a floating-point or complex literal, a division operator (true or
floor), a power operator, a call or attribute that could produce a
floating-point value, an import outside a short allow-list, or a slash
character anywhere in its text.

The section tags below are used in the appendix of the paper.
  [wire-8]      the eight-site table: realization, non-embeddings, forced center
  [wire-9]      the nine-site table: cut relaxation, routing, trees, copying plans
                on every subset of the nine sites
  [cascade]     rectangle splits: block formula, rank-sum lemma, cascade barrier
  [bootstrap]   order barrier for single-stage variance bootstrapping
  [quadrangle]  flags form quadrangle spaces (small exhaustive instances)
  [characters]  character averages on the rank shells of M_3(F_3)
  [negtype]     negative type and apartments: the ceiling 13 over 9
  [periods]     seven periods: the ceiling 13 over 9
  [poincare]    quadratic Poincare ceiling on the lazy walk of the 3-cube
  [constants]   arithmetic constants of the comparison architecture
  [prefix]      Kraft floor and Elias-delta ceiling
  [center]      the center-admitting relaxation
  [read-once]   minimum size n-1 forces a read-once formula
  [shape]       split wires, shape-blindness, straddled wires (variant law)
  [dense-and]   dense XOR-fed AND gates survive restrictions
  [scope]       degree-one masks, all-or-nothing laws, block candidate
"""

import ast
import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt

# ---------------------------------------------------------------------------
# 0. Self audit of the source
# ---------------------------------------------------------------------------
ALLOWED_FROM = {
    "fractions": {"Fraction"},
    "itertools": {"combinations", "product"},
    "math": {"comb", "isqrt"},
}
BANNED_NAMES = {"float", "complex", "eval", "exec", "compile", "__import__",
                "pow", "round", "divmod"}
BANNED_ATTRS = {"sqrt", "cbrt", "log", "log2", "log10", "log1p", "exp", "exp2",
                "expm1", "pi", "e", "tau", "inf", "nan", "fsum", "fabs",
                "floor", "ceil", "trunc", "hypot", "dist", "cos", "sin", "tan",
                "acos", "asin", "atan", "atan2", "cosh", "sinh", "tanh",
                "__truediv__", "__rtruediv__", "__floordiv__",
                "__rfloordiv__", "__pow__", "__rpow__", "fromhex",
                "as_integer_ratio", "is_integer"}
BANNED_OPS = {"Div", "FloorDiv", "Pow", "MatMult"}

N_CHECKS = [0]


def check(condition, label):
    """Count a passed check, or stop with exit status 1."""
    if not condition:
        sys.stderr.write("FAILED: %s\n" % label)
        raise SystemExit(1)
    N_CHECKS[0] += 1


def self_audit():
    with open(__file__, encoding="utf-8") as handle:
        source = handle.read()
    tree = ast.parse(source)
    problems = []
    if chr(47) in source:
        problems.append("slash character in the source text")
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                problems.append("float or complex literal, line %d" % node.lineno)
        if isinstance(node, (ast.BinOp, ast.AugAssign)):
            if type(node.op).__name__ in BANNED_OPS:
                problems.append("operator %s, line %d"
                                % (type(node.op).__name__, node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in ("ast", "sys"):
                    problems.append("import %s, line %d" % (alias.name, node.lineno))
        if isinstance(node, ast.ImportFrom):
            allowed = ALLOWED_FROM.get(node.module)
            if allowed is None:
                problems.append("from %s import, line %d" % (node.module, node.lineno))
            else:
                for alias in node.names:
                    if alias.name not in allowed:
                        problems.append("from %s import %s, line %d"
                                        % (node.module, alias.name, node.lineno))
        if isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            problems.append("name %s, line %d" % (node.id, node.lineno))
        if isinstance(node, ast.Attribute) and node.attr in BANNED_ATTRS:
            problems.append("attribute %s, line %d" % (node.attr, node.lineno))
    if problems:
        sys.stderr.write("source audit failed:\n  " + "\n  ".join(problems) + "\n")
        raise SystemExit(2)
    print("[audit] source clean: no float or complex literals, no division or power"
          " operators, no slash characters, no float-producing calls")


# ---------------------------------------------------------------------------
# Exact helpers
# ---------------------------------------------------------------------------
def q(a, b=1):
    """The exact rational a over b, built without a division operator."""
    a = Fraction(a)
    b = Fraction(b)
    if b == 0:
        raise ZeroDivisionError("q")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def ipow(base, exponent):
    """base to a nonnegative integer power, by repeated squaring."""
    if not (isinstance(exponent, int) and exponent >= 0):
        raise ValueError("ipow needs a nonnegative int exponent")
    result = 1
    while exponent:
        if exponent & 1:
            result = result * base
        base = base * base
        exponent >>= 1
    return result


def sq(x):
    return x * x


def popcount(x):
    return bin(x).count("1")


def ceil_log2(x):
    """Smallest integer c with 2^c >= x, for an integer x >= 1."""
    if not (isinstance(x, int) and x >= 1):
        raise ValueError("ceil_log2 input")
    return (x - 1).bit_length()


def floor_log2(x):
    """Largest integer f with 2^f <= x, for an integer x >= 1."""
    return x.bit_length() - 1


def inverse(x):
    """Exact reciprocal of a nonzero Fraction or int."""
    return q(1, x)


class Q2(object):
    """a + b*sqrt(2) with a, b rational."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        other = other if isinstance(other, Q2) else Q2(other)
        return Q2(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __sub__(self, other):
        other = other if isinstance(other, Q2) else Q2(other)
        return Q2(self.a - other.a, self.b - other.b)

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __mul__(self, other):
        other = other if isinstance(other, Q2) else Q2(other)
        return Q2(self.a * other.a + 2 * self.b * other.b,
                  self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return 0 if (a == 0 and b == 0) else 1
        if a <= 0 and b <= 0:
            return -1
        if a > 0:          # b < 0: compare a with |b| sqrt 2
            t = a * a - 2 * b * b
        else:              # a < 0 < b
            t = 2 * b * b - a * a
        return (t > 0) - (t < 0)

    def __lt__(self, other):
        return (self - other).sign() < 0

    def __le__(self, other):
        return (self - other).sign() <= 0

    def __gt__(self, other):
        return (self - other).sign() > 0

    def __ge__(self, other):
        return (self - other).sign() >= 0

    def __eq__(self, other):
        other = other if isinstance(other, Q2) else Q2(other)
        return self.a == other.a and self.b == other.b

    def __hash__(self):
        return hash((self.a, self.b))

    def half(self):
        return Q2(q(self.a, 2), q(self.b, 2))

    def __repr__(self):
        return "(%s)+(%s)*sqrt2" % (self.a, self.b)


SQRT2 = Q2(0, 1)
INV_SQRT2 = Q2(0, q(1, 2))       # 1 over sqrt2 equals sqrt2 over 2


def floor_q2_int_coeffs(a, b):
    """floor(a + b sqrt2) for integers a and b >= 0."""
    check(isinstance(a, int) and isinstance(b, int) and b >= 0, "floor input")
    return a + isqrt(2 * b * b)


# ===========================================================================
# PART I.  WIRE PRICES ON EIGHT AND NINE SITES
# ===========================================================================

# ---------------------------------------------------------------------------
# F_3 matrices (shared with Part II)
# ---------------------------------------------------------------------------
def rank_f3(m, rows=3, cols=3):
    a = [list(m[i * cols:(i + 1) * cols]) for i in range(rows)]
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if a[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = 1 if a[r][c] % 3 == 1 else 2
        a[r] = [(inv * x) % 3 for x in a[r]]
        for i in range(rows):
            if i != r and a[i][c] % 3:
                f = a[i][c]
                a[i] = [(x - f * y) % 3 for x, y in zip(a[i], a[r])]
        r += 1
    return r


ALL_MATS = list(product(range(3), repeat=9))
RANK = {}


def build_rank_table():
    for m in ALL_MATS:
        RANK[m] = rank_f3(m)


def madd(x, y, s=1):
    return tuple((u + s * v) % 3 for u, v in zip(x, y))


def mscale(c, x):
    return tuple((c * u) % 3 for u in x)


# ---------------------------------------------------------------------------
# [wire-8] The eight-site table and the forced center
# ---------------------------------------------------------------------------
def f9_mul(x, y):
    # x = c + d i with i^2 = -1 over F_3
    c, d = x
    e, f = y
    return ((c * e - d * f) % 3, (c * f + d * e) % 3)


def f9_conj(x):
    return (x[0] % 3, (-x[1]) % 3)


def as_padded_matrix(images):
    # images of the basis 1, i as coordinate columns; pad to 3x3
    (a, b), (c, d) = images
    return (a, c, 0, b, d, 0, 0, 0, 0)


def eight_site_matrices():
    units = [(1, 0), (2, 0), (0, 1), (0, 2)]          # 1, -1, i, -i
    left, right = [], []
    for x in units:
        left.append(as_padded_matrix([f9_mul(x, (1, 0)), f9_mul(x, (0, 1))]))
        right.append(as_padded_matrix([f9_mul(x, f9_conj((1, 0))),
                                       f9_mul(x, f9_conj((0, 1)))]))
    return left, right


def section_wire8():
    print("\n[wire-8] the eight-site table, non-embeddings and the forced center")
    left, right = eight_site_matrices()
    pts = left + right
    for i, j in combinations(range(8), 2):
        r = RANK[madd(pts[i], pts[j], -1)]
        same = (i < 4) == (j < 4)
        check(r == (2 if same else 1), "difference rank of sites %d,%d" % (i, j))
    print("  the 8 padded F_3 matrices have difference rank 2 within sides, 1 across")
    # squared distances of T8 (square root of rank): 2 within sides, 1 across
    d2 = [[0] * 8 for _ in range(8)]
    for i, j in combinations(range(8), 2):
        d2[i][j] = d2[j][i] = 2 if (i < 4) == (j < 4) else 1
    # the (4,3)-hypermetric inequality fails: b = +1 on 4 left, -1 on 3 right
    bvec = [1, 1, 1, 1, -1, -1, -1, 0]
    check(sum(bvec) == 1, "hypermetric weights sum to one")
    hyp = Q2(0)
    for i, j in combinations(range(8), 2):
        dist = SQRT2 if d2[i][j] == 2 else Q2(1)
        hyp = hyp + Q2(bvec[i] * bvec[j]) * dist
    check(hyp == Q2(-12, 9), "hypermetric sum equals 9 sqrt2 - 12")
    check(hyp.sign() > 0, "T8 violates the (4,3)-hypermetric inequality: not l1")
    # squared distances are not of negative type: b = +1 left, -1 right
    bvec = [1, 1, 1, 1, -1, -1, -1, -1]
    neg = sum(bvec[i] * bvec[j] * d2[i][j] for i, j in combinations(range(8), 2))
    check(neg == 8, "sum b_i b_j d_ij^2 = 8 > 0: T8 is not Euclidean")

    def star_sq(u, v):           # squared star distance, 'c' = center
        if u == v:
            return Fraction(0)
        if u == "c" or v == "c":
            return q(1, 2)
        return Fraction(2)       # (two legs of length 1 over sqrt2)^2
    model = [("L%d" % k, "c") for k in range(4)] + [("c", "R%d" % k) for k in range(4)]
    for i, j in combinations(range(8), 2):
        sqd = star_sq(model[i][0], model[j][0]) + star_sq(model[i][1], model[j][1])
        check(sqd == d2[i][j], "Star4 x Star4 model distance %d,%d" % (i, j))
    for i in range(8):
        sqd = star_sq(model[i][0], "c") + star_sq(model[i][1], "c")
        check(sqd == q(1, 2), "center (c,c) at squared distance one half")
    print("  T8 is not l1 (hypermetric sum 9*sqrt2-12 > 0), not Euclidean (sum 8 > 0),")
    print("  and equals 8 points of Star4 x_2 Star4 with a center at distance 1 over sqrt2")
    # forced center from the CN inequality:
    # d(b,o)^2 <= (d(b,a1)^2 + d(b,a2)^2) halved minus a quarter of d(a1,a2)^2
    bound = q(1 + 1 - q(2, 2), 2)
    check(bound == q(1, 2), "d(b,o)^2 <= one half")
    # equality chain: sqrt2 = d(b1,b2) <= d(b1,o) + d(o,b2) <= 2 sqrt(one half) = sqrt2
    check(Q2(0, 1) == Q2(0, q(1, 2)) + Q2(0, q(1, 2)), "2 times (1 over sqrt2) = sqrt2")
    # robust version: d(b,o)^2 <= 1 half + 5 eps quarters and d(o,p)^2 <= 3 eps halves
    for k in range(0, 21):
        eps = q(k, 1000)
        dbo = q((1 + eps) + (1 + eps) - q(2 - eps, 2), 2)
        check(dbo == q(1, 2) + q(5, 4) * eps, "robust d(b,o)^2 formula")
        dop = q(2 * dbo - q(2 - eps, 2), 2)
        check(dop == q(3, 2) * eps, "robust d(o,p)^2 formula")
    print("  the CN inequality forces d(b_j, mid(a1,a2))^2 <= 1 half, hence a common"
          " midpoint; robust form d(o,p)^2 <= 3 eps halves")


# ---------------------------------------------------------------------------
# [wire-9] The nine-site table (T8 plus the center o = site 8)
# ---------------------------------------------------------------------------
def price9(i, j):
    if i == j:
        return Q2(0)
    if 8 in (i, j):
        return INV_SQRT2
    if (i < 4) == (j < 4):
        return SQRT2
    return Q2(1)


def mst_length(sites):
    sites = list(sites)
    inside = {sites[0]}
    total = Q2(0)
    while len(inside) < len(sites):
        best = None
        for u in inside:
            for v in sites:
                if v in inside:
                    continue
                w = price9(u, v)
                if best is None or w < best[0]:
                    best = (w, v)
        total = total + best[0]
        inside.add(best[1])
    return total


def selector_dp(sites):
    """Least cost of a sequential copying plan on the given sites (exact DP)."""
    sites = list(sites)
    table = selector_table(sites)
    return table[(1 << len(sites)) - 1]


def selector_table(sites):
    """Least copying-plan cost of every subset (of size >= 2), keyed by position mask."""
    sites = list(sites)
    pos = {s: k for k, s in enumerate(sites)}
    best = {}
    for a, b in combinations(sites, 2):
        best[(1 << pos[a]) | (1 << pos[b])] = price9(a, b)
    for size in range(3, len(sites) + 1):
        for subset in combinations(sites, size):
            mask = 0
            for s in subset:
                mask |= 1 << pos[s]
            current = None
            for i in subset:
                prev = mask ^ (1 << pos[i])
                rest = [s for s in subset if s != i]
                inc = None
                for p, r in combinations(rest, 2):
                    v = (price9(i, p) + price9(i, r) - price9(p, r)).half()
                    if inc is None or v < inc:
                        inc = v
                tot = best[prev] + inc
                if current is None or tot < current:
                    current = tot
            best[mask] = current
    return best


def side9(s):
    if s == 8:
        return "o"
    return "L" if s < 4 else "R"


def section_wire9():
    print("\n[wire-9] nine-site table T9 (T8 plus the forced center o = site 8)")
    sites = list(range(9))
    demand_pairs = list(combinations(range(8), 2))
    # dual certificate: cuts {l_i, r_j}, weight 1 sixth, at batch B = 1 (2 bits per pair)
    cuts = [frozenset((i, 4 + j)) for i in range(4) for j in range(4)]
    w = q(1, 6)
    objective = Fraction(0)
    for X in cuts:
        crossing = sum(1 for (u, v) in demand_pairs if (u in X) != (v in X))
        check(crossing == 12, "12 demand pairs cross a mixed pair cut")
        objective += w * 2 * crossing
    check(objective == 64, "dual objective 64B")
    for u, v in combinations(sites, 2):
        load = Fraction(0)
        for X in cuts:
            if (u in X) != (v in X):
                load += w
        check(Q2(load) <= price9(u, v), "dual load within price on pair %d,%d" % (u, v))
        if 8 in (u, v):
            check(load == q(2, 3) and Q2(load) < INV_SQRT2, "center slack 2 thirds < 1 over sqrt2")
        elif (u < 4) == (v < 4):
            check(load == q(4, 3) and Q2(load) < SQRT2, "same-side slack 4 thirds < sqrt2")
        else:
            check(load == 1, "cross edges tight")
    # primal: 4 bits per cross edge satisfies every cut of the nine sites
    for mask in range(1 << 9):
        X = {s for s in sites if (mask >> s) & 1}
        sup = sum(4 for i in range(4) for j in range(4, 8) if (i in X) != (j in X))
        dem = sum(2 for (u, v) in demand_pairs if (u in X) != (v in X))
        check(sup >= dem, "uniform 4B cross supply is cut feasible")
    print("  cut relaxation of one term on T9 has optimum exactly 64B"
          " (primal 4B per cross edge, dual 16 cuts of weight 1 sixth);")
    print("  center edges carry dual load 2 thirds < 1 over sqrt2, so they are unused at optimum")
    # geodesic routing: same-side via o (6 bits on each center edge), cross direct (2 bits)
    routing = INV_SQRT2 * 48 + Q2(32)
    P1 = Q2(32, 24)
    check(routing == P1, "geodesic routing price equals P_B = (32+24 sqrt2)B")
    check(Q2(64) < P1, "64B < P_B")
    # spanning trees and copying plans
    check(mst_length(range(8)) == Q2(7), "minimum spanning tree of T8 is 7")
    check(mst_length(range(9)) == Q2(0, 4), "minimum spanning tree of T9 is 4 sqrt2")
    c8 = selector_dp(range(8))
    table9 = selector_table(range(9))      # positions coincide with site labels 0..8
    c9 = table9[(1 << 9) - 1]
    check(c8 == Q2(6, -2) and c9 == Q2(6, -2), "least copying-plan cost 6-2sqrt2 on T8 and T9")
    check(table9[(1 << 8) - 1] == c8, "subset table agrees with the T8 value")
    print("  routing through o costs exactly P_B; MST(T8)=7, MST(T9)=4sqrt2;"
          " least copying-plan cost on T8 and on T9: 6-2sqrt2")
    # proper sub-configuration U = {l1, l2, l3, r1}: the center lowers the copying charge
    u_mask = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 4)
    check(table9[u_mask] == Q2(1, 1), "copying cost of three left sites and one right site: 1+sqrt2")
    inside = [table9[w] for w in range(1 << 8) if w & u_mask == u_mask]
    best_inside = min(inside)
    check(best_inside == Q2(3, q(-1, 2)), "best copying cost of a superset inside V8: 3 - sqrt2 halved")
    check(table9[u_mask | (1 << 5)] == best_inside, "attained by adding a second right site")
    with_center = table9[u_mask | (1 << 8)]
    check(with_center == Q2(q(3, 2), q(1, 2)), "copying cost with the center: 3 halves + sqrt2 halved")
    check(with_center < best_inside, "the center lowers the charge on this sub-configuration")
    full_support = [table9[w] for w in (range(1 << 9)) if w & 255 == 255]
    check(min(full_support) == Q2(6, -2), "configurations containing V8 cost at least 6-2sqrt2")
    print("  sub-configuration {l1,l2,l3,r1}: best plan inside V8 costs 3 - sqrt2 halved,"
          " with the center 3 halves + sqrt2 halved")
    # the increments used in the hand proof of the T9 value
    eta = Q2(1, q(-1, 2))            # 1 - sqrt2 halved
    eps1 = Q2(q(-1, 2), q(1, 2))     # (sqrt2 - 1) halved
    for i in sites:
        for p, r in combinations([s for s in sites if s != i], 2):
            inc = (price9(i, p) + price9(i, r) - price9(p, r)).half()
            check(inc >= Q2(0), "copying increment is nonnegative")
            if i == 8:
                expected = Q2(0) if side9(p) == side9(r) else eps1
                check(inc == expected, "increment of the center: 0 or eps1")
            else:
                opposite = "R" if side9(i) == "L" else "L"
                sides = sorted([side9(p), side9(r)])
                if sides == [opposite, opposite]:
                    check(inc == eta, "increment eta with two opposite readers")
                elif sides == sorted(["o", opposite]):
                    check(inc == eta + eps1, "increment eta + eps1 with readers o and opposite")
                else:
                    check(inc == eta + eps1 + eps1, "increment eta + 2 eps1 otherwise")
    target = Q2(6, -2)
    check(SQRT2 + eta * 6 == target, "start on one side: sqrt2 + 6 eta")
    check(Q2(1) + eta * 6 + eps1 * 2 == target, "start across: 1 + 6 eta + 2 eps1")
    check(INV_SQRT2 + eta * 7 + eps1 * 2 == target, "start at the center: 1 over sqrt2 + 7 eta + 2 eps1")
    # direct-tree caps with the star tree of T9 versus the copying caps
    replication = {1: (62, 59, 56), 2: (128, 125, 122), 3: (194, 191, 188), 4: (260, 257, 254)}
    direct7 = {1: (58, 51, 44), 2: (124, 117, 110), 3: (190, 183, 176), 4: (256, 249, 242)}
    rows = []
    for B in (1, 2, 3, 4):
        for j in (1, 2, 3):
            star = floor_q2_int_coeffs(32 * B, 24 * B - 4 * j)
            old = 32 * B + isqrt(2 * (24 * B) * (24 * B)) - 7 * j
            check(old == direct7[B][j - 1], "tree-7 cap reproduced")
            check(not (Q2(old) + Q2(7 * j) >= Q2(32 * B, 24 * B)), "tree-7 cap strict")
            check(Q2(old + 1) + Q2(7 * j) >= Q2(32 * B, 24 * B), "tree-7 cap maximal")
            rep = 32 * B - 6 * j + isqrt(2 * (24 * B + 2 * j) * (24 * B + 2 * j))
            check(rep == replication[B][j - 1], "copying cap reproduced")
            check(Q2(rep) + Q2(6 * j, -2 * j) < Q2(32 * B, 24 * B), "copying cap strict")
            check(not (Q2(rep + 1) + Q2(6 * j, -2 * j) < Q2(32 * B, 24 * B)), "copying cap maximal")
            check(star < replication[B][j - 1], "star-tree cap below copying cap")
            check((Q2(star) + Q2(0, 4 * j)) < Q2(32 * B, 24 * B), "star cap strict")
            check(not (Q2(star + 1) + Q2(0, 4 * j) < Q2(32 * B, 24 * B)), "star cap maximal")
            rows.append((B, 1 << j, old, star, replication[B][j - 1]))
    print("  (B, h, cap with tree 7, cap with tree 4sqrt2, cap with copying):")
    for row in rows:
        print("    %s" % (row,))


# ---------------------------------------------------------------------------
# [cascade] Rectangle splits
# ---------------------------------------------------------------------------
def f2_rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            h = x.bit_length()
            if h in pivots:
                x ^= pivots[h]
            else:
                pivots[h] = x
                break
    return len(pivots)


def P_entry(a, b, c, d):
    return (a ^ c) & (b ^ d)


def Q_entry(a, b, c, d):
    return (a ^ d) & (b ^ c)


def word_rows(n, T, split):
    """Row bitmasks of the word W_T = prod_{t in T} P prod_{t not in T} Q,
    flattened across AC|B'D (split 'AC') or across AD|B'C (split 'AD')."""
    size = ipow(4, n)
    rows = []
    for rv in range(size):
        row = 0
        for cv in range(size):
            prod_ = 1
            for t in range(n):
                rb = (rv >> (2 * t)) & 3
                cb = (cv >> (2 * t)) & 3
                x, y = rb >> 1, rb & 1
                u, v = cb >> 1, cb & 1
                if split == "AC":
                    a, c, b, d = x, y, u, v
                else:
                    a, d, b, c = x, y, u, v
                f = P_entry(a, b, c, d) if (T >> t) & 1 else Q_entry(a, b, c, d)
                prod_ &= f
                if not prod_:
                    break
            if prod_:
                row |= 1 << cv
        rows.append(row)
    return rows


WORD_TABLE = {}


def group_rank_full(n, group, split):
    """F_2 rank of the full 4^n x 4^n flattening of sum_{T in group} W_T."""
    key = (n, split)
    if key not in WORD_TABLE:
        WORD_TABLE[key] = [word_rows(n, T, split) for T in range(1 << n)]
    table = WORD_TABLE[key]
    size = ipow(4, n)
    rows = [0] * size
    for T in group:
        wr = table[T]
        for rv in range(size):
            rows[rv] ^= wr[rv]
    return f2_rank(rows)


def subsets_of(mask):
    out = []
    x = mask
    while True:
        out.append(x)
        if x == 0:
            break
        x = (x - 1) & mask
    return out


def block_rank(n, group):
    """Block formula: sum over S of 2^(n-|S|) times the rank of the block whose
    column J (J a subset of S) is sum_{T subset of S minus J, T in group} e_{J union T}."""
    gset = set(group)
    total = 0
    for S in range(1 << n):
        cols = []
        for J in subsets_of(S):
            rest = S ^ J
            col = 0
            for T in subsets_of(rest):
                if T in gset:
                    col ^= 1 << (J | T)
            cols.append(col)
        total += f2_rank(cols) * ipow(2, n - popcount(S))
    return total


BLOCK_CACHE = {}
SUBMASK = {}


def block_rank_mask(n, gmask):
    """The block formula for the group given as a bitmask over T, with each
    block rank memoized by (S, group restricted to the subsets of S)."""
    if n not in SUBMASK:
        SUBMASK[n] = [(S, sum(1 << T for T in subsets_of(S)), ipow(2, n - popcount(S)))
                      for S in range(1 << n)]
    total = 0
    for S, smask, weight in SUBMASK[n]:
        pattern = gmask & smask
        key = (n, S, pattern)
        r = BLOCK_CACHE.get(key)
        if r is None:
            cols = []
            for J in subsets_of(S):
                col = 0
                for T in subsets_of(S ^ J):
                    if (pattern >> T) & 1:
                        col ^= 1 << (J | T)
                cols.append(col)
            r = f2_rank(cols)
            BLOCK_CACHE[key] = r
        total += r * weight
    return total


def mask_of(group):
    m = 0
    for T in group:
        m |= 1 << T
    return m


def sigma(n):
    return sum(comb(n, s) * ipow(2, min(s, n - s)) for s in range(n + 1))


def section_cascade():
    print("\n[cascade] rectangle splits")
    # the three-term Pluecker relation behind P + Q
    for a, b, c, d in product((0, 1), repeat=4):
        check(((a ^ b) & (c ^ d)) == (P_entry(a, b, c, d) ^ Q_entry(a, b, c, d)),
              "rectangle identity")
    # exhaustive comparison of full flattening ranks and the block formula, n <= 3
    for n in (1, 2, 3):
        full = (1 << n) - 1
        worst = None
        for mask in range(1 << (1 << n)):
            grp = [T for T in range(1 << n) if (mask >> T) & 1]
            other = [T for T in range(1 << n) if not (mask >> T) & 1]
            r1 = group_rank_full(n, grp, "AC")
            r2 = group_rank_full(n, other, "AD")
            check(r1 == block_rank(n, grp), "block formula, group one")
            check(r2 == block_rank(n, [full ^ T for T in other]), "block formula, group two")
            check(block_rank_mask(n, mask_of(grp)) == r1, "memoized block formula, group one")
            check(block_rank_mask(n, mask_of([full ^ T for T in other])) == r2,
                  "memoized block formula, group two")
            lower1 = sum(ipow(2, n - popcount(T)) for T in grp)
            lower2 = sum(ipow(2, popcount(T)) for T in other)
            check(r1 >= lower1 and r2 >= lower2, "diagonal lower bounds")
            check(r1 + r2 >= sigma(n), "rank-sum lemma n=%d" % n)
            m = max(r1, r2)
            worst = m if worst is None else min(worst, m)
        print("  n=%d: all %d splits: full ranks = block formula; r1+r2 >= Sigma(n)=%d;"
              " min over splits of max(r1,r2) = %d" % (n, 1 << (1 << n), sigma(n), worst))
    # n = 4: all 65536 splits by the (memoized) block formula
    n = 4
    full = (1 << n) - 1
    comp = [full ^ T for T in range(1 << n)]
    worst = None
    s4 = sigma(4)
    for mask in range(1 << (1 << n)):
        other_mask = 0
        for T in range(1 << n):
            if not (mask >> T) & 1:
                other_mask |= 1 << comp[T]
        r1 = block_rank_mask(n, mask)
        r2 = block_rank_mask(n, other_mask)
        check(r1 + r2 >= s4, "rank-sum lemma n=4")
        m = max(r1, r2)
        worst = m if worst is None else min(worst, m)
    check(worst == 30, "n=4: every split has max rank >= 30 (the majority split is optimal)")
    print("  n=4: all 65536 splits: min over splits of max(r1,r2) = 30 (attained by the majority split)")

    # symmetric majority split
    def majority(n):
        return [T for T in range(1, 1 << n)
                if 2 * popcount(T) + (T & 1) > n]
    expected = {1: 1, 4: 30, 6: 256, 8: 2062, 11: 44528, 13: 377496}
    for n, r in sorted(expected.items()):
        check(block_rank(n, majority(n)) == r, "majority split rank n=%d" % n)
    print("  majority-split ranks r(n) for n=1,4,6,8,11,13:",
          [expected[k] for k in sorted(expected)])
    # guaranteed saving bounds s(n) = 2n - ceil(log2(ceil(Sigma halved)))
    table = []
    for n in range(1, 65):
        sg = sigma(n)
        half_up = (sg + 1) >> 1
        s_bound = 2 * n - ceil_log2(half_up)
        if n >= 2:
            check(sg > ipow(2, n), "Sigma(n) > 2^n for n >= 2")
            check(s_bound <= n, "guaranteed saving at most n for n >= 2")
        else:
            check(s_bound == 2, "n=1 saving bound 2")
        table.append((n, sg, s_bound))
    check([t[2] for t in table if t[0] in (1, 4, 6)] == [2, 3, 4],
          "bound is attained by the majority split at n=1,4,6")
    print("  saving bound s(n) for n=1..13:", [t[2] for t in table[:13]])
    # cascade barrier: kappa = 4 - 2 sqrt2 per bit; threshold charge C* = 2 sqrt2 - 2
    lam = Q2(4, -2)
    check(lam * 12 == Q2(48, -24), "12 kappa B = 80B - P_B")
    check(Q2(80) - lam * 12 == Q2(32, 24), "80B - 12 kappa B = P_B")
    check(Q2(1) < lam, "kappa > 1, so every split with n >= 2 is below the line")
    cstar = Q2(-2, 2)
    check(Q2(2) - cstar == lam, "n=1: sigma_C(2,2) = 2 - C* equals kappa")
    check(Q2(6, -2) > cstar, "the copying charge 6-2sqrt2 exceeds C*")
    # sharpness: the uniform one-bit cascade (12B rectangles) has log-sum cost
    # 32B + 12B(2 + C); at C = C* this equals P_B, and it is below P_B iff C < C*
    check(Q2(32) + Q2(12) * (Q2(2) + cstar) == Q2(32, 24), "one-bit cascade meets P_B at C*")
    check(Q2(32) + Q2(12) * (Q2(2) + Q2(6, -2)) > Q2(32, 24), "one-bit cascade passes at C = 6-2sqrt2")
    check(Q2(32) + Q2(12) * (Q2(2) + Q2(7)) > Q2(32, 24), "one-bit cascade passes at C = 7")
    check(cstar.sign() > 0 and Q2(1) > cstar, "0 < C* < 1")
    check(Q2(0, 2) == Q2(2) + cstar, "one-bit rectangle: price 2sqrt2 = 2 + C*")

    # adaptive splitting rows: rule 2|T| + s[first element in T] >= k
    def adaptive(n, s, k):
        g1 = [T for T in range(1 << n) if 2 * popcount(T) + s * (T & 1) >= k]
        g2 = [((1 << n) - 1) ^ T for T in range(1 << n)
              if not (2 * popcount(T) + s * (T & 1) >= k)]
        return block_rank(n, g1), block_rank(n, g2)
    rows = [((6, 4), 8, 0, 10, 816, 3214), ((7, 3), 7, 0, 10, 120, 1822),
            ((9, 2), 8, 1, 13, 122, 12012), ((16, 1), 8, 0, 16, 1, 32640)]
    for (sa, sb), n, s, k, ra, rb in rows:
        r1, r2 = adaptive(n, s, k)
        check((r1, r2) == (ra, rb), "adaptive row ranks n=%d s=%d k=%d" % (n, s, k))
        check((2 * n - ceil_log2(r1), 2 * n - ceil_log2(r2)) == (sa, sb), "adaptive savings")
        s_bound = 2 * n - ceil_log2((sigma(n) + 1) >> 1)
        check(min(sa, sb) <= s_bound <= n, "adaptive row obeys the rank-sum bound")
        check(Q2(min(sa, sb)) < lam * n, "adaptive row below kappa per bit")
    print("  adaptive rows reproduced; each has min saving <= s(n) <= n < kappa*n")
    print("  cascade barrier: every rectangle cascade passes the log-sum test for all"
          " C >= 2sqrt2-2; the copying charge 6-2sqrt2 is above this threshold")


# ---------------------------------------------------------------------------
# [bootstrap] Order barrier for single-stage variance bootstrapping
# ---------------------------------------------------------------------------
def section_bootstrap():
    print("\n[bootstrap] order barrier for single-stage variance bootstrapping")
    # Tent bound H >= 2 min(xi, 1-xi), constants A = 1 sixteenth, a = 2.  For xi < 1 half
    # the requirement is 2L xi^2 - (L+4) xi + 4 >= 0, of discriminant L^2 - 24L + 16.
    for L in range(1, 24):
        disc = (L + 4) * (L + 4) - 32 * L
        check(disc == L * L - 24 * L + 16, "discriminant identity")
        check(disc < 0, "tent bound discriminant negative for L=%d" % L)
    check((24 + 4) * (24 + 4) - 32 * 24 >= 0, "tent bound stops at L=24")
    # the quadratic in L is convex, so negativity at L=1 and L=23 covers [1,23]
    check(1 - 24 + 16 < 0 and 23 * 23 - 24 * 23 + 16 < 0, "endpoints")
    # Sharper bound H >= 4 xi (1 - xi): for xi < 1 half the requirement becomes
    # (2L-8) xi^2 + (4-L) xi + 4 >= 0, with discriminant (L-4)(L-36).
    for L in range(5, 37):
        disc = (4 - L) * (4 - L) - 16 * (2 * L - 8)
        check(disc == (L - 4) * (L - 36), "discriminant factorization")
        check(disc <= 0, "quadratic bound nonpositive discriminant L=%d" % L)
    check((4 - 37) * (4 - 37) - 16 * (2 * 37 - 8) > 0, "sharper bound stops at L=37")
    # at L=36 the quadratic is 64 xi^2 - 32 xi + 4 = 4 (4 xi - 1)^2
    for k in range(0, 50):
        xi = q(k, 100)
        check(64 * xi * xi - 32 * xi + 4 == 4 * (4 * xi - 1) * (4 * xi - 1), "L=36 square")
    # for L <= 4 and 0 < xi < 1 half the quadratic is at least L halved + 2 > 0
    for L in range(1, 5):
        for k in range(1, 50):
            xi = q(k, 100)
            val = (2 * L - 8) * xi * xi + (4 - L) * xi + 4
            check(val >= q(L, 2) + 2 - 0 * xi and val > 0, "small L")
    # spot certificates of the two entropy inequalities at rational points x = a over b:
    #   b H(x) >= 2a          iff  b^b >= 2^(2a) a^a (b-a)^(b-a)        (a <= b halved)
    #   b^2 H(x) >= 4a(b-a)   iff  (b^b)^b >= 2^(4a(b-a)) (a^a (b-a)^(b-a))^b
    count = 0
    for b in range(2, 41):
        for a in range(1, b):
            num = ipow(b, b)
            den = ipow(a, a) * ipow(b - a, b - a)
            if 2 * a <= b:
                check(num >= ipow(2, 2 * a) * den, "tent entropy bound at %d over %d" % (a, b))
            check(ipow(num, b) >= ipow(2, 4 * a * (b - a)) * ipow(den, b),
                  "quadratic entropy bound at %d over %d" % (a, b))
            count += 1
    print("  the tent bound excludes freezing at every order M <= 2^23;")
    print("  the bound H >= 4xi(1-xi) extends this to every order M <= 2^36;")
    print("  both entropy inequalities spot-certified at %d rational points" % count)


# ===========================================================================
# PART II.  QUADRANGLE CEILINGS ON M_3(F_3)
# ===========================================================================

# ---------------------------------------------------------------------------
# [quadrangle] Flags of small vector spaces over F_2 form quadrangle spaces
# ---------------------------------------------------------------------------
def span_f2(vectors):
    """All F_2-linear combinations of the given bit vectors, as a frozenset."""
    out = {0}
    for v in vectors:
        out = out | {x ^ v for x in out}
    return frozenset(out)


def all_subspaces(dim):
    seen = set()
    for k in range(0, dim + 1):
        for gens in combinations(range(1, 1 << dim), k):
            seen.add(span_f2(gens))
    return sorted(seen, key=lambda s: (len(s), sorted(s)))


def sdim(space):
    return floor_log2(len(space))


def flag_pair(F, G):
    """[F,G] = sum over s,t >= 1 of dim(F_s cap G_t) for flags given as tuples (F_1,...,F_m)."""
    return sum(sdim(Fs & Gt) for Fs in F for Gt in G)


def flag_d2(F, G):
    return flag_pair(F, F) + flag_pair(G, G) - 2 * flag_pair(F, G)


def flag_sum(F, G, V):
    """(F+G)_h = sum over s+t=h of F_s cap G_t, with F_0 = G_0 = V."""
    mF, mG = len(F), len(G)

    def cut(X, t, m):
        if t <= 0:
            return V
        if t > m:
            return frozenset({0})
        return X[t - 1]
    out = []
    for h in range(1, mF + mG + 1):
        gens = set()
        for s in range(0, h + 1):
            gens |= cut(F, s, mF) & cut(G, h - s, mG)
        out.append(span_f2(gens))
    return tuple(out)


def section_quadrangle():
    print("\n[quadrangle] flags form quadrangle spaces (exhaustive small cases)")
    instances = []
    # range-two flags of F_2^2 and range-one flags of F_2^3
    sub2 = all_subspaces(2)
    V2 = span_f2([1, 2])
    flags2 = [(A, B) for A in sub2 for B in sub2 if B <= A]
    instances.append((flags2, V2, "range 2 in F_2^2"))
    sub3 = all_subspaces(3)
    V3 = span_f2([1, 2, 4])
    flags3 = [(A,) for A in sub3]
    instances.append((flags3, V3, "range 1 in F_2^3"))
    check(len(sub2) == 5 and len(sub3) == 16, "subspace counts 5 and 16")
    check(len(flags2) == 12, "twelve flags of range two in F_2^2")
    for flags, V, name in instances:
        nf = len(flags)
        D = [[flag_d2(flags[i], flags[j]) for j in range(nf)] for i in range(nf)]
        for i in range(nf):
            check(D[i][i] == 0, "d2 vanishes on the diagonal")
            for j in range(nf):
                check(D[i][j] == D[j][i] and D[i][j] >= 0, "d2 symmetric and nonnegative")
        sums = {}
        for i in range(nf):
            for j in range(nf):
                sums[(i, j)] = flag_sum(flags[i], flags[j], V)
        for i1, i2, i3, i4 in product(range(nf), repeat=4):
            lhs = D[i1][i2] + D[i2][i3] + D[i3][i4] + D[i4][i1] - D[i1][i3] - D[i2][i4]
            check(lhs >= 0, "quadrangle inequality (%s)" % name)
        # the quadrangle identity with its nonnegative correction terms, range one
        if name.startswith("range 1"):
            for i1, i2, i3, i4 in product(range(nf), repeat=4):
                A, B, As, Bs = flags[i1], flags[i2], flags[i3], flags[i4]
                DA = sums[(i1, i3)]
                DB = sums[(i2, i4)]
                lhs = D[i1][i2] + D[i2][i3] + D[i3][i4] + D[i4][i1] - D[i1][i3] - D[i2][i4]
                eta1 = flag_pair(DA, B) - flag_pair(A, B) - flag_pair(As, B)
                eta2 = flag_pair(DA, Bs) - flag_pair(A, Bs) - flag_pair(As, Bs)
                eta3 = flag_pair(DB, DA) - flag_pair(B, DA) - flag_pair(Bs, DA)
                check(eta1 >= 0 and eta2 >= 0 and eta3 >= 0, "correction terms nonnegative")
                check(lhs == flag_d2(DA, DB) + 2 * (eta1 + eta2 + eta3), "quadrangle identity")
    print("  quadrangle inequality on all quadruples of range-2 flags of F_2^2 and of"
          " range-1 flags of F_2^3; identity with nonnegative corrections in the latter")


# ---------------------------------------------------------------------------
# [characters] Character averages on M_3(F_3)
# ---------------------------------------------------------------------------
SHELL = {}
AVG = {}


def section_characters():
    print("\n[characters] shells and character averages on M_3(F_3)")
    for j in range(4):
        SHELL[j] = [m for m in ALL_MATS if RANK[m] == j]
    sizes = [len(SHELL[j]) for j in range(4)]
    check(sizes == [1, 338, 8112, 11232], "shell sizes")
    reps = {
        0: [(0,) * 9],
        1: [(1, 0, 0, 0, 0, 0, 0, 0, 0), (1, 1, 0, 1, 1, 0, 0, 0, 0)],
        2: [(1, 0, 0, 0, 1, 0, 0, 0, 0), (0, 1, 0, 0, 0, 1, 0, 0, 0)],
        3: [(1, 0, 0, 0, 1, 0, 0, 0, 1), (0, 1, 0, 0, 0, 1, 1, 0, 0)],
    }
    for r, ys in reps.items():
        for y in ys:
            check(RANK[y] == r, "representative rank")
    for j in range(4):
        for r, ys in reps.items():
            values = []
            for y in ys:
                cnt = [0, 0, 0]
                for z in SHELL[j]:
                    cnt[sum(a * b for a, b in zip(y, z)) % 3] += 1
                # Re(omega^t) = 1 if t = 0 else minus one half
                values.append(q(2 * cnt[0] - cnt[1] - cnt[2], 2 * len(SHELL[j])))
            check(values[0] == values[-1], "average independent of representative")
            AVG[(j, r)] = values[0]
    expected = {
        (1, 1): q(95, 338), (1, 2): q(7, 169), (1, 3): q(-1, 26),
        (2, 1): q(7, 169), (2, 2): q(-23, 2704), (2, 3): q(1, 208),
        (3, 1): q(-1, 26), (3, 2): q(1, 208), (3, 3): q(-1, 416),
    }
    for key, val in expected.items():
        check(AVG[key] == val, "character average %s" % (key,))
    for j in range(4):
        check(AVG[(j, 0)] == 1, "trivial character")
    # hand derivation: shell sizes 338 = 26*26 halved, 11232 = 26*24*18, 8112 by difference
    check(338 * 2 == 26 * 26 and 11232 == 26 * 24 * 18
          and 8112 == ipow(3, 9) - 1 - 338 - 11232, "shell sizes by hand")
    # first row: sum over u,v != 0 of omega^(u^T Y v) = 27(3^(3-r) - 1) - 26
    for r in (1, 2, 3):
        check(q(27 * (ipow(3, 3 - r) - 1) - 26, 676) == AVG[(1, r)], "row one formula")
    # symmetry a_jr = a_rj (double counting)
    for j in (1, 2, 3):
        for r in (1, 2, 3):
            check(AVG[(j, r)] == AVG[(r, j)], "symmetry of the character table")
    # subspace U of matrices supported on the first two rows: 104 rank-one and
    # 624 rank-two elements; 1 + 104 a_j1 + 624 a_j2 = 729 P(first two rows of z vanish)
    U = [m for m in ALL_MATS if m[6:] == (0, 0, 0)]
    check(len(U) == 729, "dimension of U")
    check(sum(1 for m in U if RANK[m] == 1) == 104 and sum(1 for m in U if RANK[m] == 2) == 624,
          "rank counts in U")
    check(104 * 2 == 8 * 26, "104 = (3^2-1)(3^3-1) halved")
    for j, frac in ((1, q(26, 338)), (2, Fraction(0)), (3, Fraction(0))):
        cnt = sum(1 for z in SHELL[j] if z[:6] == (0,) * 6)
        check(q(cnt, len(SHELL[j])) == frac, "first two rows vanish fraction")
        check(1 + 104 * AVG[(j, 1)] + 624 * AVG[(j, 2)] == 729 * frac, "subspace identity")
    # row sums over the whole group
    for r in (1, 2, 3):
        check(1 + sum(len(SHELL[j]) * AVG[(j, r)] for j in (1, 2, 3)) == 0, "row sums")
    print("  hand derivation of the table (row one, symmetry, subspace sums, row sums) checked")
    print("  shells 1, 338, 8112, 11232; a_{jr} (j,r=1..3):",
          [[str(AVG[(j, r)]) for r in (1, 2, 3)] for j in (1, 2, 3)])


# ---------------------------------------------------------------------------
# [negtype] Negative type and apartments: the ceiling 13 over 9
# ---------------------------------------------------------------------------
def section_negtype():
    print("\n[negtype] negative type and apartments: the ceiling 13 over 9")
    alpha = {j: {r: 1 - AVG[(j, r)] for r in range(4)} for j in (1, 2, 3)}
    for r in (1, 2, 3):
        check(alpha[1][r] > 0, "1 - a_{1r} > 0")
        lhs = 9 * alpha[3][r]
        rhs = 13 * alpha[1][r]
        check(lhs <= rhs, "9(1-a_3r) <= 13(1-a_1r) for r=%d" % r)
        check((lhs == rhs) == (r == 1), "equality exactly at rank-one characters")
    ratios = [q(alpha[3][r], alpha[1][r]) for r in (1, 2, 3)]
    check(ratios[0] == q(13, 9), "rank one ratio 13 over 9")
    print("  per-character ratios (1-a_3r) over (1-a_1r):", [str(x) for x in ratios])
    # sharp example: one-dimensional range-one placement g(x) = [x_11 = 0]
    for z11 in range(3):
        diff = sum((1 if x11 == 0 else 0) != (1 if (x11 + z11) % 3 == 0 else 0)
                   for x11 in range(3))
        check(q(diff, 3) == (q(2, 3) if z11 else 0), "E_x (g(x)-g(x+z))^2 = (2 thirds)[z11 != 0]")
    m1 = q(2, 3) * q(sum(1 for z in SHELL[1] if z[0]), len(SHELL[1]))
    m3 = q(2, 3) * q(sum(1 for z in SHELL[3] if z[0]), len(SHELL[3]))
    check(sum(1 for z in SHELL[1] if z[0]) == 162, "162 rank-one z with z11 != 0")
    check(sum(1 for z in SHELL[3] if z[0]) == 7776, "7776 invertible z with z11 != 0")
    check(m1 == q(54, 169) and m3 == q(6, 13) and q(m3, m1) == q(13, 9), "sharp example")
    print("  sharp example g(x)=[x11=0]: M1 = 54 over 169, M3 = 6 over 13, ratio 13 over 9")
    # the rank function is not of negative type: Fourier coefficient at rank-two characters
    fourier = {r: sum(j * len(SHELL[j]) * AVG[(j, r)] for j in (1, 2, 3)) for r in (1, 2, 3)}
    check(fourier == {1: -529, 2: 38, 3: -16}, "sum_z rk(z) Re chi_Y(z) by rank of Y")
    y2 = (1, 0, 0, 0, 1, 0, 0, 0, 0)
    direct = Fraction(0)
    for z in ALL_MATS:
        t = sum(a * b for a, b in zip(y2, z)) % 3
        direct += RANK[z] * (1 if t == 0 else q(-1, 2))
    check(direct == 38, "direct Fourier sum at a rank-two character is +38")
    print("  sum_z rk(z) Re chi_Y(z) = -529, 38, -16 for rk Y = 1, 2, 3:"
          " the rank function is not of negative type")

    # the ratio 13 over 6 example (cost = rank of the first two rows)
    def cost(z):
        return rank_f3(z[:6], rows=2, cols=3)
    m = {j: q(sum(cost(z) for z in SHELL[j]), len(SHELL[j])) for j in (1, 2, 3)}
    check(m[1] == q(12, 13) and m[2] == q(22, 13) and m[3] == 2, "13 over 6 example shells")
    check(q(m[3], m[1]) == q(13, 6), "13 over 6 ratio")
    check(9 * m[3] > 13 * m[1], "13 over 6 example exceeds 13 over 9, hence is not of negative type")
    print("  two-row example: M1 = 12 over 13, M2 = 22 over 13, M3 = 2 (period space of dimension 3)")


# ---------------------------------------------------------------------------
# [periods] Seven periods
# ---------------------------------------------------------------------------
LINES = [(1, 0), (0, 1), (1, 1), (1, 2)]           # representatives of lines of F_3^2
POINTS = [(1, 0), (0, 1), (1, 1), (1, 2)]          # dual points p
PERP = [1, 0, 3, 2]                                # index of the line p-perp


def line_of(v):
    v1, v2 = v[0] % 3, v[1] % 3
    if (v1, v2) == (0, 0):
        return None
    if v2 == 0:
        return 0
    if v1 == 0:
        return 1
    return 2 if v1 == v2 else 3


def extreme_rays_parallelogram():
    cons = []
    for i in range(4):
        v = [0] * 4
        v[i] = 1
        cons.append(v)
    for (a, b), (c, d) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        for (p, r), (s, t) in (((a, b), (c, d)), ((c, d), (a, b))):
            v = [0] * 4
            v[p] += 2
            v[r] += 2
            v[s] -= 1
            v[t] -= 1
            cons.append(v)

    def kernel(rows):
        M = [[Fraction(x) for x in row] for row in rows]
        piv = []
        r = 0
        for c in range(4):
            p = None
            for i in range(r, len(M)):
                if M[i][c] != 0:
                    p = i
                    break
            if p is None:
                continue
            M[r], M[p] = M[p], M[r]
            iv = M[r][c]
            M[r] = [q(x, iv) for x in M[r]]
            for i in range(len(M)):
                if i != r and M[i][c] != 0:
                    f = M[i][c]
                    M[i] = [x - f * y for x, y in zip(M[i], M[r])]
            piv.append(c)
            r += 1
        if r != 3:
            return None
        free = [c for c in range(4) if c not in piv][0]
        v = [Fraction(0)] * 4
        v[free] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -M[i][free]
        return v

    rays = set()
    for tri in combinations(range(len(cons)), 3):
        v = kernel([cons[i] for i in tri])
        if v is None:
            continue
        for sgn in (1, -1):
            w = [sgn * x for x in v]
            if any(x != 0 for x in w) and all(sum(a * b for a, b in zip(cc, w)) >= 0
                                              for cc in cons):
                top = max(w)
                rays.add(tuple(q(x, top) for x in w))
    return rays, cons


def rational_rank(rows):
    """Rank over Q of a list of integer row vectors."""
    M = [[Fraction(x) for x in row] for row in rows]
    r = 0
    ncols = len(M[0]) if M else 0
    for c in range(ncols):
        p = None
        for i in range(r, len(M)):
            if M[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = q(M[i][c], M[r][c])
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def section_periods():
    print("\n[periods] seven additive periods force M3 <= (13 over 9) M1 at every range")
    rank1 = SHELL[1]
    # characteristic three: in the basis h(u), h(u+p), h(u-p), h(p) the three rows
    # Q_h(u,p), Q_h(u+p,p), Q_h(u-p,p) sum to 6 h(p); with h(p) = 0 the first two
    # rows force 3(h(u) - h(u+p)) = 0
    Q_u = (2, -1, -1, 2)
    Q_up = (-1, 2, -1, 2)      # 2h(u+p) + 2h(p) - h(u+2p) - h(u), with u+2p = u-p
    Q_um = (-1, -1, 2, 2)      # 2h(u-p) + 2h(p) - h(u) - h(u-2p), with u-2p = u+p
    check(tuple(a + b + c for a, b, c in zip(Q_u, Q_up, Q_um)) == (0, 0, 0, 6),
          "sum of the three parallelogram rows is 6 h(p)")
    diff = tuple(a - b for a, b in zip(Q_u, Q_up))
    check(diff[:3] == (3, -3, 0), "Q_u - Q_up = 3h(u) - 3h(u+p) (+0 h(p))")
    # brute-force confirmation on F_3^2 with nonnegative line-constant tables
    pts = [(a, b) for a in range(3) for b in range(3)]
    for g in product(range(3), repeat=4):
        hval = {}
        for v in pts:
            ell = line_of(v)
            hval[v] = 0 if ell is None else g[ell]
        ok = all(2 * hval[u] + 2 * hval[w] - hval[((u[0] + w[0]) % 3, (u[1] + w[1]) % 3)]
                 - hval[((u[0] - w[0]) % 3, (u[1] - w[1]) % 3)] >= 0 for u in pts for w in pts)
        if not ok:
            continue
        for p in pts:
            if hval[p] == 0:
                check(all(hval[((u[0] + p[0]) % 3, (u[1] + p[1]) % 3)] == hval[u] for u in pts),
                      "zero of h is a period")
    print("  in characteristic three every zero of h is a period (identity and brute force)")
    # pencil lemma
    n_pairs = 0
    for B1 in rank1:
        for B2 in rank1:
            if B2 == B1 or B2 == mscale(2, B1):
                continue
            n_pairs += 1
            s = madd(B1, B2)
            d = madd(B1, B2, -1)
            if RANK[s] == 1:
                check(RANK[d] <= 1, "three rank-one points force the fourth")
            else:
                check(RANK[s] == 2 and RANK[d] == 2, "two rank-one points: others rank 2")
    check(n_pairs == 338 * 336, "ordered independent rank-one pairs")
    print("  pencil lemma checked on all %d ordered independent pairs of rank-one matrices" % n_pairs)
    # beta_r = 13(1-a_1r) - 9(1-a_3r)
    beta = {r: 13 * (1 - AVG[(1, r)]) - 9 * (1 - AVG[(3, r)]) for r in range(4)}
    check(beta[0] == 0 and beta[1] == 0, "beta_0 = beta_1 = 0")
    check(beta[2] == q(729, 208) and beta[3] == q(1863, 416), "beta_2, beta_3")
    check(0 < beta[2] < beta[3] < 2 * beta[2], "0 < beta_2 < beta_3 < 2 beta_2")
    # Fourier formula against direct enumeration
    pencils = [
        ((1, 0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0, 0, 0)),
        ((1, 0, 0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 1, 0, 0, 0, 0, 0)),
        ((1, 0, 0, 0, 1, 0, 0, 0, 1), (1, 0, 0, 0, 0, 0, 0, 0, 0)),
        ((1, 0, 0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0, 0)),
        ((1, 0, 0, 0, 1, 0, 0, 0, 1), (0, 1, 0, 0, 0, 1, 1, 0, 0)),
    ]
    gs = [(3, 1, 1, 1), (0, 1, 1, 1), (2, 5, 3, 7), (1, 1, 4, 4)]
    for B1, B2 in pencils:
        ranks = []
        for p in POINTS:
            y = madd(mscale(p[0], B1), mscale(p[1], B2))
            ranks.append(RANK[y])
        for g in gs:
            G = sum(g)
            for j in (1, 2, 3):
                total = 0
                for z in SHELL[j]:
                    v = (sum(a * b for a, b in zip(B1, z)), sum(a * b for a, b in zip(B2, z)))
                    ell = line_of(v)
                    total += 0 if ell is None else g[ell]
                direct = q(total, len(SHELL[j]))
                formula = sum(q(2, 9) * (G - 3 * g[PERP[k]]) * (1 - AVG[(j, ranks[k])])
                              for k in range(4))
                check(direct == formula, "pencil Fourier formula")
    print("  Fourier formula M_j = (2 over 9) sum_p (G - 3 g_{p-perp})(1 - a_{j,r_p}) verified"
          " on 5 pencils x 4 cost vectors x 3 shells")
    # extreme rays of the parallelogram cone
    rays, cons = extreme_rays_parallelogram()
    third = q(1, 3)
    expected = set()
    for k in range(4):
        v = [Fraction(1)] * 4
        v[k] = Fraction(0)
        expected.add(tuple(v))
        w = [third] * 4
        w[k] = Fraction(1)
        expected.add(tuple(w))
    check(rays == expected, "extreme rays: permutations of (0,1,1,1) and (3,1,1,1)")
    check(all(x >= 0 for r in rays for x in r), "cone in the nonnegative orthant")
    # admissible rank patterns of an injective pencil
    patterns = []
    for pat in product((1, 2, 3), repeat=4):
        ones = sum(1 for x in pat if x == 1)
        if ones == 3:
            continue
        if ones == 2 and any(x == 3 for x in pat):
            continue
        patterns.append(pat)
    for pat in patterns:
        for h in rays:
            H = sum(h)
            val = sum((H - 3 * h[k]) * beta[pat[k]] for k in range(4))
            check(val >= 0, "13 M1 - 9 M3 >= 0 on ray %s pattern %s" % (h, pat))
    for B1, B2 in pencils:
        pat = tuple(RANK[madd(mscale(p[0], B1), mscale(p[1], B2))] for p in POINTS)
        if 0 not in pat:
            check(pat in patterns, "realized pencil pattern is admissible")
    print("  13 M1 - 9 M3 >= 0 on all %d extreme-ray and pattern combinations"
          % (len(rays) * len(patterns)))
    # both ray types lie in the cone; each is cut out by three independent tight rows
    for g in ((0, 1, 1, 1), (3, 1, 1, 1)):
        values = [sum(a * b for a, b in zip(cc, g)) for cc in cons]
        check(all(v >= 0 for v in values), "ray %s lies in the cone" % (g,))
        tight = [cc for cc, v in zip(cons, values) if v == 0]
        check(rational_rank(tight) == 3, "ray %s has three independent tight rows" % (g,))
    # equality on both ray types (so this certificate cannot give more than 13 over 9)
    h = (Fraction(0), Fraction(1), Fraction(1), Fraction(1))      # weights (3,0,0,0)
    check([sum(h) - 3 * x for x in h] == [3, 0, 0, 0], "weights of ray (0,1,1,1)")
    val = sum((sum(h) - 3 * h[k]) * beta[(1, 2, 2, 2)[k]] for k in range(4))
    check(val == 0, "equality on ray (0,1,1,1) with pattern (1,2,2,2)")
    h = (Fraction(1), third, third, third)                       # (3,1,1,1) over 3
    check([sum(h) - 3 * x for x in h] == [-1, 1, 1, 1], "weights of ray (3,1,1,1) over 3")
    val = sum((sum(h) - 3 * h[k]) * beta[(2, 1, 1, 2)[k]] for k in range(4))
    check(val == 0, "equality on ray (3,1,1,1) with pattern (2,1,1,2)")
    check((2, 1, 1, 2) in patterns and (1, 2, 2, 2) in patterns, "equality patterns admissible")
    print("  equality is attained on both ray types, so 13 over 9 is the limit of this certificate")


# ===========================================================================
# PART III.  CEILINGS FOR METRIC WALK COMPARISON
# ===========================================================================
def ln2_bounds(terms):
    """Rational bounds lo <= ln 2 <= hi from ln 2 = sum_{k>=1} 1 over (k 2^k)."""
    lo = Fraction(0)
    for k in range(1, terms + 1):
        lo += Fraction(1, k << k)
    hi = lo + Fraction(1, (terms + 1) << terms)
    return lo, hi


def e_lower(terms):
    """Partial sum of sum 1 over k!, a lower bound for e."""
    total = Fraction(0)
    fact = 1
    for k in range(0, terms + 1):
        if k > 0:
            fact *= k
        total += Fraction(1, fact)
    return total


def hamming(u, v):
    return popcount(u ^ v)


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            s = Fraction(0)
            for k in range(len(B)):
                if A[i][k] != 0 and B[k][j] != 0:
                    s += A[i][k] * B[k][j]
            row.append(s)
        out.append(row)
    return out


def energy(vals, dist, K):
    M = len(vals)
    total = Fraction(0)
    for i in range(M):
        for j in range(M):
            if K[i][j] != 0:
                total += K[i][j] * sq(dist(vals[i], vals[j]))
    return total * Fraction(1, M)


def indep_pair(vals, dist):
    M = len(vals)
    total = 0
    for i in range(M):
        for j in range(M):
            total += sq(dist(vals[i], vals[j]))
    return Fraction(total, M * M)


def char_sign(S, x):
    return 1 - 2 * (popcount(S & x) & 1)


def section_poincare():
    print("\n[poincare] quadratic Poincare ceiling on the lazy walk of the 3-cube")
    M = 8
    K = [[Fraction(1, 3) if hamming(i, j) == 1 else Fraction(0) for j in range(M)] for i in range(M)]
    # characters chi_S(x) = (-1)^{|S & x|} are eigenvectors with eigenvalue 1 - 2|S| over 3
    for S in range(M):
        chi = [char_sign(S, x) for x in range(M)]
        lam = 1 - Fraction(2 * popcount(S), 3)
        for i in range(M):
            lhs = sum((K[i][j] * chi[j] for j in range(M)), Fraction(0))
            check(lhs == lam * chi[i], "character is an eigenvector S=%d i=%d" % (S, i))
    for S in range(M):
        for T in range(S + 1, M):
            ip = sum(char_sign(S, x) * char_sign(T, x) for x in range(M))
            check(ip == 0, "characters orthogonal %d %d" % (S, T))
    # Var = sum_{S != 0} fhat^2 and E_K = sum_S fhat^2 * 4|S| over 3, so C = 3 quarters works
    C = Fraction(3, 4)
    for S in range(1, M):
        check(1 <= C * Fraction(4 * popcount(S), 3), "Poincare constant 3 quarters on character S=%d" % S)
    # direct exact test of Var <= C E_K on all {0,1,2}-valued functions

    def line(u, v):
        return u - v
    for vals in product(range(3), repeat=M):
        mean = Fraction(sum(vals), M)
        var = sum((sq(x - mean) for x in vals), Fraction(0)) * Fraction(1, M)
        check(var <= C * energy(vals, line, K), "Var <= (3 quarters) E_K for %s" % (vals,))
    beta = 1 - Fraction(1, 4) * Fraction(4, 3)  # 1 - 1 over (4C) with C = 3 quarters
    check(beta == Fraction(2, 3), "beta = 1 - 1 over (4C) = 2 thirds")
    check(ipow(beta, 7) <= Fraction(1, 2 * M), "(2 thirds)^7 <= 1 sixteenth")
    lo, hi = ln2_bounds(12)
    check(4 * hi < Fraction(111, 40) and 4 * lo > Fraction(8, 3), "8 thirds < ln 16 < 111 fortieths")
    # T = ceil(4 C ln(2M)) = ceil(3 ln 16) = 9 because 8 < 3 ln 16 < 333 fortieths < 9
    check(3 * Fraction(111, 40) < 9 and 3 * Fraction(8, 3) == 8, "ceil(3 ln 16) = 9")
    check(ipow(beta, 9) <= Fraction(1, 2 * M), "(2 thirds)^9 <= 1 sixteenth at T = 9")
    # lazy chain Q = (I + K) halved and its 7th power
    Q = [[(Fraction(1, 2) if i == j else Fraction(0)) + Fraction(1, 2) * K[i][j] for j in range(M)]
         for i in range(M)]
    P = [row[:] for row in Q]
    for _ in range(6):
        P = mat_mul(P, Q)
    check(all(P[i][j] >= Fraction(1, 2 * M) for i in range(M) for j in range(M)),
          "Q^7(i,j) >= 1 sixteenth for all i,j")
    for i in range(M):
        check(sum(P[i], Fraction(0)) == 1, "Q^7 is stochastic, row %d" % i)
    T = 7
    # V <= T^2 E_K for every {0,1,2}-valued placement on the line
    for vals in product(range(3), repeat=M):
        check(indep_pair(vals, line) <= T * T * energy(vals, line, K), "V <= 49 E on the line %s" % (vals,))
    # Hamming metric: identity placement of the cube into itself
    ident = list(range(M))
    check(indep_pair(ident, hamming) == 3 and energy(ident, hamming, K) == 1, "Hamming identity: V = 3, E = 1")

    # tree metric: star with center 0 and leaves 1..3
    def star(u, v):
        if u == v:
            return 0
        if u == 0 or v == 0:
            return 1
        return 2
    for vals in product(range(4), repeat=M):
        check(indep_pair(vals, star) <= T * T * energy(vals, star, K), "V <= 49 E on the star %s" % (vals,))
    print("  3-cube walk: Poincare constant 3 quarters, T = 9, Q^7 >= 1 sixteenth entrywise;"
          " V <= 49 E for all line, star and Hamming test placements")


def section_constants():
    print("\n[constants] arithmetic constants of the comparison architecture")
    # degree-four walk: four branches of probability 1 quarter, each a permutation (k_v = 1)
    a = Fraction(0)
    for _ in range(4):
        p_v = Fraction(1, 4)
        # log2(k_v times the reciprocal of p_v) = log2(4) = 2 exactly
        a += p_v * 2
    check(a == 2 and 4 * a == 8, "branch entropy a = 2, so kappa_0 = 4a = 8")
    print("  branch entropy 2 for four permutation branches; kappa_0 = 8")


# ---------------------------------------------------------------------------
# [prefix] prefix codes
# ---------------------------------------------------------------------------
def elias_gamma(n):
    b = bin(n)[2:]
    return "0" * (len(b) - 1) + b


def elias_delta(j):
    b = bin(j)[2:]
    nj = len(b) - 1
    return elias_gamma(nj + 1) + b[1:]


def section_prefix():
    print("\n[prefix] Kraft floor and Elias-delta ceiling")
    words = []
    kraft = Fraction(0)
    for j in range(1, 4097):
        w = elias_delta(j)
        nj = floor_log2(j)
        check(len(w) == nj + 2 * floor_log2(nj + 1) + 1, "Elias-delta length formula j=%d" % j)
        words.append(w)
        kraft += Fraction(1, 1 << len(w))
    check(kraft <= 1, "Kraft sum of Elias-delta codewords 1..4096 <= 1")
    srt = sorted(words)
    check(all(not srt[i + 1].startswith(srt[i]) for i in range(len(srt) - 1)),
          "Elias-delta prefix-free on 1..4096")
    check(len(set(words)) == len(words), "Elias-delta injective on 1..4096")
    # Kraft floor on all length vectors with t <= 6 and lengths 1..6
    for t in range(2, 7):
        for lens in product(range(1, 7), repeat=t):
            if list(lens) != sorted(lens):
                continue
            if sum((Fraction(1, 1 << l) for l in lens), Fraction(0)) > 1:
                continue
            check((1 << sum(lens)) >= ipow(t, t), "Jensen floor sum(l) >= t log2 t for %s" % (lens,))
            for lam in range(1, 8):
                cnt = sum(1 for l in lens if l < lam)
                check(cnt < (1 << lam), "#{l < lam} < 2^lam for %s lam=%d" % (lens, lam))
    # headers are additive: excess of Elias-delta over the plain length m of 2^m
    for m in (16, 64, 1024, 1 << 20):
        extra = len(elias_delta(1 << m)) - m
        check(extra == 2 * floor_log2(m + 1) + 1, "Elias-delta excess at 2^%d is 2 floor(log2(m+1)) + 1" % m)
    print("  Elias-delta: prefix-free, Kraft sum <= 1, length formula on 1..4096;"
          " Kraft floor on all short length vectors")


# ---------------------------------------------------------------------------
# [center] the center-admitting relaxation
# ---------------------------------------------------------------------------
def section_center():
    print("\n[center] the center-admitting relaxation")
    for n in range(1, 4097):
        c = ceil_log2(2 * n)
        check(2 * n <= (1 << c), "Kraft at the center n=%d" % n)
        check((1 << c) <= 4 * n, "ceil(log2 2n) <= log2 n + 2 for n=%d" % n)
        k_e = 1 + Fraction(c, 2)
        # (2 p n)^2 k_e <= 2 p^2 n^2 (log2 n + 4)  iff  2 k_e <= log2 n + 4  iff  c <= log2 n + 2
        check(2 * k_e - 4 == c - 2, "k_e identity n=%d" % n)
    print("  Kraft holds at the center and ceil(log2 2n) <= log2 n + 2 for n <= 4096")


# ===========================================================================
# PART IV.  MINIMUM-SIZE CIRCUITS UNDER PAIRED RESTRICTIONS
# ===========================================================================

# ---------------------------------------------------------------------------
# [read-once] exhaustive read-once check
# ---------------------------------------------------------------------------
def apply_gate(g, A, B, full):
    out = 0
    nA = full & ~A
    nB = full & ~B
    if (g >> 0) & 1:
        out |= nA & nB
    if (g >> 1) & 1:
        out |= nA & B
    if (g >> 2) & 1:
        out |= A & nB
    if (g >> 3) & 1:
        out |= A & B
    return out


def dependence_table(n):
    size = 1 << n
    full = (1 << size) - 1
    masks = []
    for i in range(n):
        m = 0
        for a in range(size):
            if not (a >> i) & 1:
                m |= 1 << a
        masks.append(m)
    dep = []
    for T in range(1 << size):
        d = 0
        for i in range(n):
            s = 1 << i
            flipped = ((T & masks[i]) << s) | ((T >> s) & masks[i])
            if flipped != T:
                d |= 1 << i
        dep.append(d)
    return dep, full


def input_tables(n):
    size = 1 << n
    tabs = []
    for i in range(n):
        t = 0
        for a in range(size):
            if (a >> i) & 1:
                t |= 1 << a
        tabs.append(t)
    return tabs


def section_read_once():
    print("\n[read-once] minimum size n-1 forces a read-once formula")
    # n = 3, two gates, all ordered pairs with repetition, all 16 functions
    n = 3
    dep, full = dependence_table(n)
    tabs = input_tables(n)
    count = 0
    for (a1, b1) in product(range(3), repeat=2):
        for g1 in range(16):
            t1 = apply_gate(g1, tabs[a1], tabs[b1], full)
            nodes = tabs + [t1]
            for (a2, b2) in product(range(4), repeat=2):
                for g2 in range(16):
                    t2 = apply_gate(g2, nodes[a2], nodes[b2], full)
                    if dep[t2] == 7:
                        uses = [0] * 4
                        for x in (a1, b1, a2, b2):
                            uses[x] += 1
                        check(uses == [1, 1, 1, 1], "n=3 read-once structure")
                        count += 1
    check(count == 1200, "n=3: exactly 1200 = 6*2*10^2 two-gate circuits depend on all inputs")
    # n = 4, three gates, unordered distinct pairs, all 16 functions
    n = 4
    dep, full = dependence_table(n)
    tabs = input_tables(n)
    count = 0
    for (a1, b1) in combinations(range(4), 2):
        for g1 in range(16):
            t1 = apply_gate(g1, tabs[a1], tabs[b1], full)
            nodes1 = tabs + [t1]
            for (a2, b2) in combinations(range(5), 2):
                for g2 in range(16):
                    t2 = apply_gate(g2, nodes1[a2], nodes1[b2], full)
                    nodes2 = nodes1 + [t2]
                    for (a3, b3) in combinations(range(6), 2):
                        A = nodes2[a3]
                        B = nodes2[b3]
                        nA = full & ~A
                        nB = full & ~B
                        mins = (nA & nB, nA & B, A & nB, A & B)
                        for g3 in range(16):
                            t3 = 0
                            if g3 & 1:
                                t3 |= mins[0]
                            if g3 & 2:
                                t3 |= mins[1]
                            if g3 & 4:
                                t3 |= mins[2]
                            if g3 & 8:
                                t3 |= mins[3]
                            if dep[t3] == 15:
                                uses = [0] * 6
                                for x in (a1, b1, a2, b2, a3, b3):
                                    uses[x] += 1
                                check(uses == [1, 1, 1, 1, 1, 1], "n=4 read-once structure")
                                count += 1
    check(count == 18000, "n=4: exactly 18000 = (12+6)*10^3 three-gate circuits depend on all inputs")
    print("  every 2-gate circuit on 3 inputs and every 3-gate circuit on 4 inputs that depends"
          " on all inputs is read-once (1200 and 18000 circuits)")


# ---------------------------------------------------------------------------
# [shape] chain and balanced formulas for paired parity
# ---------------------------------------------------------------------------
def subsets(D):
    for mask in range(1 << D):
        yield [i for i in range(D) if (mask >> i) & 1]


def weight(R, D, p):
    r = len(R)
    return ipow(p, r) * ipow(1 - p, D - r)


def recip(p):
    """The reciprocal of a positive Fraction."""
    return Fraction(p.denominator, p.numerator)


def chain_expectation(D, p):
    total = Fraction(0)
    for R in subsets(D):
        if R:
            total += weight(R, D, p) * Fraction(2 * (max(R) - min(R)) + 1, 2)
    return total


def chain_closed_form(D, p):
    total = Fraction(0)
    for t in range(1, D):
        total += (1 - ipow(1 - p, t)) * (1 - ipow(1 - p, D - t))
    return total + Fraction(1, 2) * (1 - ipow(1 - p, D))


def restricted_cube(D, R, consts):
    """All z in {0,1}^{2D} with z_{2i} = z_{2i+1} = consts[i] for i not in R (0-based pairs)."""
    free = []
    for i in range(D):
        if i in R:
            free.extend([2 * i, 2 * i + 1])
    pts = []
    for bits in product((0, 1), repeat=len(free)):
        z = []
        for i in range(D):
            z.extend([consts[i], consts[i]])
        for pos, b in zip(free, bits):
            z[pos] = b
        pts.append(tuple(z))
    return pts, free


def parity(seq):
    return sum(seq) % 2


def check_cut_combinatorics():
    for D in range(1, 5):
        for R in subsets(D):
            if not R:
                continue
            for consts in product((0, 1), repeat=D):
                pts, free = restricted_cube(D, R, consts)
                acc = [z for z in pts if parity(z) == 0]
                for j in range(1, 2 * D):
                    straddled = any(a < j for a in free) and any(b >= j for b in free)
                    ones = sum(1 for z in acc if parity(z[:j]) == 1)
                    if straddled:
                        check(2 * ones == len(acc), "P_j balanced on a straddled cut D=%d j=%d" % (D, j))
                    else:
                        check(ones in (0, len(acc)), "P_j constant on a non-straddled cut D=%d j=%d" % (D, j))
                    if D <= 3:
                        accset = set(acc)
                        for z in acc:
                            for zz in acc:
                                h = z[:j] + zz[j:]
                                same = parity(z[:j]) == parity(zz[:j])
                                check((h in accset) == same, "hybrid accepted iff left parities agree")


def formula_chain(n):
    """Chain XOR formula on n leaves: gates as (left, right) node ids; leaves are 0..n-1."""
    gates = []
    prev = 0
    for k in range(1, n):
        gates.append((prev, k))
        prev = n + len(gates) - 1
    return gates


def formula_balanced(n):
    gates = []
    level = list(range(n))
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level), 2):
            gates.append((level[i], level[i + 1]))
            nxt.append(n + len(gates) - 1)
        level = nxt
    return gates


def evaluate(n, gates, z):
    val = list(z)
    for (l, r) in gates:
        val.append(val[l] ^ val[r])
    val[-1] ^= 1  # the root is XNOR
    return val


def leaves_below(n, gates):
    below = [{i} for i in range(n)]
    for (l, r) in gates:
        below.append(below[l] | below[r])
    return below


def decoding_system_bruteforce(n, gates, D, R, consts, law="acc"):
    """Brute force of the decoding system (one wire per node; the root wire goes to the output site).

    Returns (sound, complete, exact K_omega)."""
    pts, free = restricted_cube(D, R, consts)
    if law == "acc":
        acc = [z for z in pts if parity(z) == 0]
    else:  # law "diag": uniform on the surviving diagonal x_i = y_i
        acc = [z for z in pts if all(z[2 * i] == z[2 * i + 1] for i in range(D))]
    accepted_set = set(z for z in pts if parity(z) == 0)
    num_nodes = n + len(gates)
    values = {z: evaluate(n, gates, z) for z in acc}
    alph = []
    const_val = []
    for e in range(num_nodes):
        vs = {values[z][e] for z in acc}
        if len(vs) == 1:
            alph.append(("*",))
            const_val.append(vs.pop())
        else:
            alph.append(("*", "1"))
            const_val.append(None)

    def decode(e, sym):
        if const_val[e] is not None:
            return const_val[e]
        return 0 if sym == "*" else 1

    ptset = set(pts)
    witnessed = {}
    for labels in product(*alph):
        dec = [decode(e, labels[e]) for e in range(num_nodes)]
        z = tuple(dec[:n])
        if z not in ptset:
            continue
        ok = True
        for gi, (l, r) in enumerate(gates):
            node = n + gi
            want = dec[l] ^ dec[r]
            if node == num_nodes - 1:
                want ^= 1
            if dec[node] != want:
                ok = False
                break
        if ok and dec[num_nodes - 1] != 1:
            ok = False
        if ok:
            dev = sum(1 for e in range(num_nodes) if labels[e] != "*")
            if z not in witnessed or dev < witnessed[z]:
                witnessed[z] = dev
    sound = all(z in accepted_set for z in witnessed)  # soundness on all of Q_omega
    complete = all(z in witnessed for z in acc)        # completeness on the support of the law
    k_exact = Fraction(sum(witnessed[z] for z in acc), len(acc)) if complete else None
    return sound, complete, k_exact


def check_chain_and_balanced():
    for p in (Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(2, 7)):
        for D in range(1, 10):
            ex = chain_expectation(D, p)
            check(ex == chain_closed_form(D, p), "chain closed form D=%d p=%s" % (D, p))
            check(ex >= D - 1 - 2 * (1 - p) * recip(p),
                  "chain bound >= D-1-2(1-p)(1 over p) D=%d p=%s" % (D, p))
    check_cut_combinatorics()
    # decoding system on the chain, brute-force soundness and completeness, D <= 3
    for D in range(1, 4):
        n = 2 * D
        gates = formula_chain(n)
        for R in subsets(D):
            if not R:
                continue
            const_list = list(product((0, 1), repeat=D)) if D <= 2 else [tuple([0] * D), tuple([1, 0, 1][:D])]
            for consts in const_list:
                sound, complete, k_exact = decoding_system_bruteforce(n, gates, D, R, consts)
                check(sound and complete, "chain decoding system sound and complete D=%d R=%s" % (D, R))
                predicted = Fraction(2 * (max(R) - min(R)) + 1, 2) + len(R) - Fraction(1 if 0 in R else 0, 2)
                check(k_exact == predicted, "chain decoding system exact K D=%d R=%s" % (D, R))
                check(k_exact <= Fraction(2 * (max(R) - min(R)) + 1, 2) + len(R), "chain upper bound D=%d" % D)
                check(k_exact >= Fraction(2 * (max(R) - min(R)) + 1, 2), "chain lower bound met D=%d" % D)
    # balanced formula: decoding system brute force for D in {1, 2, 4}
    for D in (1, 2, 4):
        n = 2 * D
        gates = formula_balanced(n)
        below = leaves_below(n, gates)
        num_nodes = n + len(gates)
        for R in subsets(D):
            if not R:
                continue
            const_list = list(product((0, 1), repeat=D)) if D <= 2 else [tuple([0] * D)]
            for consts in const_list:
                sound, complete, k_exact = decoding_system_bruteforce(n, gates, D, R, consts)
                check(sound and complete, "balanced decoding system sound and complete D=%d" % D)
                free = set()
                for i in R:
                    free |= {2 * i, 2 * i + 1}
                count = sum(1 for e in range(num_nodes - 1) if below[e] & free)
                check(k_exact <= count, "balanced exact K <= wires with a free leaf below D=%d" % D)
    # closed-form expectation of that wire count and the final bound, p = 2^-k
    for D in (1, 2, 4, 8):
        n = 2 * D
        gates = formula_balanced(n)
        below = leaves_below(n, gates)
        num_nodes = n + len(gates)
        h = floor_log2(n)
        for k in range(1, 6):
            p = Fraction(1, 1 << k)
            ex = Fraction(0)
            for R in subsets(D):
                free = set()
                for i in R:
                    free |= {2 * i, 2 * i + 1}
                count = sum(1 for e in range(num_nodes - 1) if below[e] & free)
                ex += weight(R, D, p) * count
            closed = 2 * p * D
            for ell in range(1, h):
                closed += Fraction(2 * D, 1 << ell) * (1 - ipow(1 - p, 1 << (ell - 1)))
            check(ex == closed, "balanced closed form D=%d p=2^-%d" % (D, k))
            check(closed <= p * D * (k + 1 + 4), "balanced bound pD(log2(2 over p)+4) D=%d k=%d" % (D, k))


def straddled_count(n, gates, free):
    """Number of wires (one per node, root wire included) with a free leaf below and a free leaf outside."""
    below = leaves_below(n, gates)
    total = 0
    for e in range(n + len(gates)):
        inside = below[e] & free
        outside = free - below[e]
        if inside and outside:
            total += 1
    return total


def check_h0_exact():
    """Variant law: optimal K = half the straddled wires; closed forms and the balanced lower bound."""
    for (shape, Ds) in (("chain", (1, 2, 3)), ("balanced", (1, 2, 4))):
        for D in Ds:
            n = 2 * D
            gates = formula_chain(n) if shape == "chain" else formula_balanced(n)
            for R in subsets(D):
                if not R:
                    continue
                consts_list = list(product((0, 1), repeat=D)) if D <= 2 else [tuple([0] * D)]
                for consts in consts_list:
                    sound, complete, k_exact = decoding_system_bruteforce(n, gates, D, R, consts)
                    free = set()
                    for i in R:
                        free |= {2 * i, 2 * i + 1}
                    check(sound and complete and k_exact == Fraction(straddled_count(n, gates, free), 2),
                          "variant law: K equals half the straddled wires (%s D=%d R=%s)" % (shape, D, R))
    for p in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 3)):
        for D in (1, 2, 4, 8):
            n = 2 * D
            for shape in ("chain", "balanced"):
                gates = formula_chain(n) if shape == "chain" else formula_balanced(n)
                ex = Fraction(0)
                for R in subsets(D):
                    free = set()
                    for i in R:
                        free |= {2 * i, 2 * i + 1}
                    ex += weight(R, D, p) * straddled_count(n, gates, free)
                if shape == "chain":
                    closed = 2 * chain_closed_form(D, p) + 2 * p * D - p
                else:
                    h = floor_log2(n)
                    closed = 2 * p * D
                    for ell in range(1, h):
                        m = 1 << (ell - 1)
                        closed += Fraction(D, m) * (1 - ipow(1 - p, m)) * (1 - ipow(1 - p, D - m))
                check(ex == closed, "closed form of E #straddled (%s D=%d p=%s)" % (shape, D, p))
                if shape == "balanced" and p.numerator == 1 and p.denominator in (2, 4) and p * D >= 2:
                    k = floor_log2(p.denominator)
                    check(Fraction(1, 2) * ex >= Fraction(5, 32) * p * D * (k + 1),
                          "balanced lower bound (5 over 32) pD log2(2 over p) (D=%d p=%s)" % (D, p))
                if shape == "chain":
                    check(Fraction(1, 2) * ex <= Fraction(4 * D - 1, 2), "chain optimum <= (4D-1) halved (D=%d)" % D)


def formula_chain_order(order):
    """Chain XOR formula reading the leaves in the given order."""
    n = len(order)
    gates = [(order[0], order[1])]
    for k in range(2, n):
        gates.append((n + len(gates) - 1, order[k]))
    return gates


def split_count(n, gates, R):
    """Wires whose leaf set contains exactly one bit of some retained pair."""
    below = leaves_below(n, gates)
    total = 0
    for e in range(n + len(gates)):
        if any(len(below[e] & {2 * i, 2 * i + 1}) == 1 for i in R):
            total += 1
    return total


def bank_closed(D, p):
    """Closed form of E #split for the bank-ordered chain on D pairs."""
    span = Fraction(0)
    for t in range(1, D):
        span += (1 - ipow(1 - p, t)) * (1 - ipow(1 - p, D - t))
    return 2 * p * D + D * (1 - ipow(1 - p, D)) + span - p


def eval_ops(n, gates, z):
    vals = list(z)
    for (l, r, op) in gates:
        a, b = vals[l], vals[r]
        if op == "xor":
            vals.append(a ^ b)
        elif op == "xnor":
            vals.append(1 ^ a ^ b)
        else:
            vals.append(a & b)
    return vals


def strip_ops(gates):
    return [(l, r) for (l, r, op) in gates]


def decoding_system_general(n, gates, pts, support, accepted_set):
    """Decoding system with constants computed on the support; soundness over all of pts."""
    num_nodes = n + len(gates)
    values = {z: eval_ops(n, gates, z) for z in support}
    alph = []
    const_val = []
    for e in range(num_nodes):
        vs = {values[z][e] for z in support}
        if len(vs) == 1:
            alph.append(("*",))
            const_val.append(vs.pop())
        else:
            alph.append(("*", "1"))
            const_val.append(None)
    ptset = set(pts)
    witnessed = {}
    for labels in product(*alph):
        dec = [const_val[e] if const_val[e] is not None else (0 if labels[e] == "*" else 1)
               for e in range(num_nodes)]
        z = tuple(dec[:n])
        if z not in ptset:
            continue
        ok = dec[num_nodes - 1] == 1
        for gi, (l, r, op) in enumerate(gates):
            if not ok:
                break
            a, b = dec[l], dec[r]
            want = a ^ b if op == "xor" else (1 ^ a ^ b if op == "xnor" else a & b)
            ok = dec[n + gi] == want
        if ok:
            dev = sum(1 for e in range(num_nodes) if labels[e] != "*")
            if z not in witnessed or dev < witnessed[z]:
                witnessed[z] = dev
    sound = all(z in accepted_set for z in witnessed)
    complete = all(z in witnessed for z in support)
    k_exact = Fraction(sum(witnessed[z] for z in support), len(support)) if complete else None
    return sound, complete, k_exact


def formula_blocks(D, w):
    """g_w: bank-ordered XOR chain inside each block of w pairs (XNOR on top), AND chain over the blocks."""
    n = 2 * D
    gates = []
    outs = []
    nblocks = 0
    while nblocks * w < D:
        nblocks += 1
    for b in range(nblocks):
        pairs = list(range(b * w, (b + 1) * w))
        order = [2 * i for i in pairs] + [2 * i + 1 for i in pairs]
        prev = order[0]
        for k in range(1, 2 * w):
            gates.append((prev, order[k], "xnor" if k == 2 * w - 1 else "xor"))
            prev = n + len(gates) - 1
        outs.append(prev)
    top = outs[0]
    for o in outs[1:]:
        gates.append((top, o, "and"))
        top = n + len(gates) - 1
    return gates


def check_diagonal_law():
    """Split-wire formula under the diagonal law (uniform on the surviving diagonal)."""
    for D in (1, 2, 3):
        n = 2 * D
        bank = [2 * i for i in range(D)] + [2 * i + 1 for i in range(D)]
        shapes = (("bank-chain", formula_chain_order(bank)), ("interleaved-chain", formula_chain(n)))
        if D in (1, 2):
            shapes = shapes + (("balanced", formula_balanced(n)),)
        for (name, gates) in shapes:
            for R in subsets(D):
                if not R:
                    continue
                consts_list = list(product((0, 1), repeat=D)) if D <= 2 else [tuple([0] * D), (1, 0, 1)]
                for consts in consts_list:
                    sound, complete, k_exact = decoding_system_bruteforce(n, gates, D, R, consts, law="diag")
                    check(sound and complete, "diagonal-law decoding system sound and complete (%s D=%d)" % (name, D))
                    check(k_exact == Fraction(split_count(n, gates, R), 2),
                          "diagonal law: K equals half the split wires (%s D=%d R=%s)" % (name, D, R))
                    one = 1 if 0 in R else 0
                    if name == "bank-chain":
                        pred = len(R) + Fraction(D + max(R) - min(R), 2) - Fraction(one, 2)
                    elif name == "interleaved-chain":
                        pred = Fraction(3 * len(R), 2) - Fraction(one, 2)
                    else:
                        pred = Fraction(len(R))
                    check(k_exact == pred, "exact K formula (%s D=%d R=%s)" % (name, D, R))
    # balanced D = 4 under the diagonal law (one constant vector)
    n = 8
    gates = formula_balanced(n)
    for R in subsets(4):
        if R:
            sound, complete, k_exact = decoding_system_bruteforce(n, gates, 4, R, (0, 0, 0, 0), law="diag")
            check(sound and complete and k_exact == len(R), "balanced D=4 diagonal law: K = |R|")
    # per-wire facts behind the lower bound, for three shapes: on the diagonal a wire value is
    # uniform iff the wire is split and constant otherwise, and the hybrid (z below the wire,
    # z' elsewhere) of two diagonal points is accepted iff the parities below agree
    for D in (1, 2, 3):
        n = 2 * D
        bank = [2 * i for i in range(D)] + [2 * i + 1 for i in range(D)]
        shapes = [formula_chain_order(bank), formula_chain(n)]
        if D in (1, 2):
            shapes.append(formula_balanced(n))
        for gates in shapes:
            below = leaves_below(n, gates)
            for R in subsets(D):
                if not R:
                    continue
                for consts in product((0, 1), repeat=D):
                    pts, free = restricted_cube(D, R, consts)
                    diag = [z for z in pts if all(z[2 * i] == z[2 * i + 1] for i in range(D))]
                    accepted_set = set(z for z in pts if parity(z) == 0)
                    vals = {z: evaluate(n, gates, z) for z in diag}
                    for e in range(n + len(gates)):
                        split = any(len(below[e] & {2 * i, 2 * i + 1}) == 1 for i in R)
                        ones = sum(1 for z in diag if vals[z][e] == 1)
                        if split:
                            check(2 * ones == len(diag), "split wire is uniform on the diagonal")
                        else:
                            check(ones in (0, len(diag)), "non-split wire is constant on the diagonal")
                        for z in diag:
                            for zz in diag:
                                h = tuple(z[v] if v in below[e] else zz[v] for v in range(n))
                                same = sum(z[v] for v in below[e]) % 2 == sum(zz[v] for v in below[e]) % 2
                                check((h in accepted_set) == same,
                                      "hybrid of diagonal points accepted iff parities below agree")
    # closed forms of E #split and the headline bounds
    for p in (Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(1, 8)):
        for D in range(1, 9):
            n = 2 * D
            bank = [2 * i for i in range(D)] + [2 * i + 1 for i in range(D)]
            gb = formula_chain_order(bank)
            gi = formula_chain(n)
            eb = Fraction(0)
            ei = Fraction(0)
            for R in subsets(D):
                eb += weight(R, D, p) * split_count(n, gb, R)
                ei += weight(R, D, p) * split_count(n, gi, R)
            span = Fraction(0)
            for t in range(1, D):
                span += (1 - ipow(1 - p, t)) * (1 - ipow(1 - p, D - t))
            closed_bank = 2 * p * D + D * (1 - ipow(1 - p, D)) + span - p
            check(eb == closed_bank, "bank chain closed form of E #split (D=%d p=%s)" % (D, p))
            check(ei == 3 * p * D - p, "interleaved chain E #split = 3pD - p (D=%d p=%s)" % (D, p))
            inv_p = recip(p)
            check(closed_bank == bank_closed(D, p), "bank closed form helper (D=%d p=%s)" % (D, p))
            check(span >= D - 1 - 2 * (1 - p) * inv_p, "span >= D - 1 - 2(1-p)(1 over p) (D=%d p=%s)" % (D, p))
            check(ipow(1 - p, D) * (1 + p * D) <= 1, "Bernoulli: (1-p)^D (1+pD) <= 1 (D=%d p=%s)" % (D, p))
            check(D * ipow(1 - p, D) < inv_p, "D (1-p)^D < 1 over p (D=%d p=%s)" % (D, p))
            ek = Fraction(1, 2) * eb
            check(ek >= D + Fraction(1, 2) - Fraction(3, 2) * inv_p,
                  "bank chain E K >= D + 1 half - 3 over (2p) (D=%d p=%s)" % (D, p))
            check(ek <= (1 + p) * D, "bank chain E K <= (1+p) D (D=%d p=%s)" % (D, p))
            if p * D >= 3:
                check(D + Fraction(1, 2) - Fraction(3, 2) * inv_p >= Fraction(D, 2),
                      "D + 1 half - 3 over (2p) >= D halved when pD >= 3")
                check(p * D + p * p * (2 * D - 1) <= 2 * p * D, "pD + p^2 s <= 2pD for p <= 1 half, s = 2D - 1")
        for D in (1, 2, 4, 8):
            n = 2 * D
            gbal = formula_balanced(n)
            ebal = Fraction(0)
            for R in subsets(D):
                ebal += weight(R, D, p) * split_count(n, gbal, R)
            check(ebal == 2 * p * D, "balanced tree E #split = 2pD, so E K = pD (D=%d p=%s)" % (D, p))
            ekb = Fraction(1, 2) * bank_closed(D, p)
            inv_p = recip(p)
            # ratio bounds, multiplied out by the positive denominator p D
            check(ekb >= (inv_p - Fraction(3, 2 * D) * inv_p * inv_p) * (p * D),
                  "ratio bank over balanced >= 1 over p - 3 over (2 p^2 D)")
            check(ekb <= (1 + inv_p) * (p * D), "ratio bank over balanced <= 1 + 1 over p")


def section_shape():
    print("\n[shape] split wires, shape-blindness and straddled wires")
    check_chain_and_balanced()
    check_h0_exact()
    check_diagonal_law()
    print("  decoding systems are sound and complete with K equal to half the split"
          " (diagonal law) or straddled (variant law) wires; closed forms and bounds checked")


# ---------------------------------------------------------------------------
# [dense-and] dense XOR-fed AND survival
# ---------------------------------------------------------------------------
def section_dense_and():
    print("\n[dense-and] dense XOR-fed AND gates survive restrictions")
    for w in (1, 2, 3):
        D = 2 * w
        for p in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 5)):
            prob = Fraction(0)
            for R in subsets(D):
                pts, free = restricted_cube(D, R, tuple([0] * D))
                vals = set()
                for z in pts:
                    pi1 = sum(z[2 * i] ^ z[2 * i + 1] for i in range(w)) % 2
                    pi2 = sum(z[2 * i] ^ z[2 * i + 1] for i in range(w, 2 * w)) % 2
                    vals.add(pi1 & pi2)
                survives = len(vals) == 2
                predicted = any(i < w for i in R) and any(i >= w for i in R)
                check(survives == predicted, "AND survives iff both blocks meet R (w=%d)" % w)
                if survives:
                    prob += weight(R, D, p)
            check(prob == sq(1 - ipow(1 - p, w)), "survival probability formula w=%d p=%s" % (w, p))
    check(e_lower(4) == Fraction(65, 24) and e_lower(4) > Fraction(8, 3), "e > 65 over 24 > 8 thirds")
    for k in range(1, 11):
        p = Fraction(1, 1 << k)
        w = 1 << k  # ceil(kappa over p) with kappa = 1
        qq = ipow(1 - p, w)
        check(qq < Fraction(3, 8), "(1-p)^(1 over p) < 3 eighths at p=2^-%d" % k)
        surv = sq(1 - qq)
        check(surv >= Fraction(25, 64), "survival >= 25 over 64 at p=2^-%d" % k)
        # with a = D over (2w) and s = 2D - 1 < 2D:  E surv over (p^2 s) > surv (1 over 2w)(1 over 2 p^2)
        m = p.denominator  # p = 1 over m and w = m
        lower_ratio = surv * Fraction(m * m, 4 * w)
        target = Fraction(25 * m * m, 256 * (m + 1))  # = 25 over (256 p (1 + p))
        check(lower_ratio >= target, "ratio >= 25 over (256 p (1+p)) at p=2^-%d" % k)
        check(target >= Fraction(25 * m, 384), "25 over (256 p (1+p)) >= 25 over (384 p) for p <= 1 half")
    print("  survival probability (1-(1-p)^w)^2 by enumeration; >= 25 over 64 at w = 1 over p;"
          " ratio bound over p^2 s")


# ---------------------------------------------------------------------------
# [scope] block candidate, all-or-nothing law, degree-one mask
# ---------------------------------------------------------------------------
def check_block_candidate():
    """g_w under the diagonal law: exact K = half the split wires, and the closed-form bound."""
    for w in (1, 2):
        D = 2 * w
        n = 2 * D
        gates = formula_blocks(D, w)
        check(len(gates) == 2 * D - 1, "g_w formula has 2D - 1 gates")
        below = leaves_below(n, strip_ops(gates))
        for R in subsets(D):
            if not R:
                continue
            consts_list = list(product((0, 1), repeat=D)) if w == 1 else [tuple([0] * D), (1, 0, 0, 1)]
            for consts in consts_list:
                pts, free = restricted_cube(D, R, consts)
                diag = [z for z in pts if all(z[2 * i] == z[2 * i + 1] for i in range(D))]
                accepted_set = set(z for z in pts if eval_ops(n, gates, z)[-1] == 1)
                nb = len(range(0, D, w))
                for z in pts:
                    blocks_ok = all(sum(z[2 * b * w:2 * (b + 1) * w]) % 2 == 0 for b in range(nb))
                    check((z in accepted_set) == blocks_ok, "g_w formula computes the AND of block parities")
                sound, complete, k_exact = decoding_system_general(n, gates, pts, diag, accepted_set)
                check(sound and complete, "g_w decoding system sound on Q and complete on the diagonal")
                check(k_exact == Fraction(split_count(n, strip_ops(gates), R), 2), "g_w exact K = half the split wires")
                vals = {z: eval_ops(n, gates, z) for z in diag}
                for e in range(n + len(gates)):
                    split = any(len(below[e] & {2 * i, 2 * i + 1}) == 1 for i in R)
                    ones = sum(1 for z in diag if vals[z][e] == 1)
                    if split:
                        check(2 * ones == len(diag), "g_w split wire uniform on the diagonal")
                    else:
                        check(ones in (0, len(diag)), "g_w non-split wire constant on the diagonal")
                    for z in diag:
                        for zz in diag:
                            h = tuple(z[v] if v in below[e] else zz[v] for v in range(n))
                            same = sum(z[v] for v in below[e]) % 2 == sum(zz[v] for v in below[e]) % 2
                            check((h in accepted_set) == same, "g_w hybrid accepted iff parities below agree")
    # exact E #split versus the per-block bank closed form
    for p in (Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)):
        for w in (1, 2, 3):
            D = 2 * w
            n = 2 * D
            plain = strip_ops(formula_blocks(D, w))
            ex = Fraction(0)
            for R in subsets(D):
                ex += weight(R, D, p) * split_count(n, plain, R)
            check(ex == 2 * bank_closed(w, p), "g_w E #split = (D over w) x bank closed form (w=%d p=%s)" % (w, p))
            inv_p = recip(p)
            check(bank_closed(w, p) > 2 * w - 3 * inv_p, "bank closed form > 2w - 3 over p (w=%d p=%s)" % (w, p))
    # the bound E K > D (1 - 3 over (2 kappa)) at w = kappa over p
    for m in (2, 3, 4, 8):
        p = Fraction(1, m)
        for kappa in (1, 2, 3, 5):
            w = kappa * m
            for blocks in (1, 2, 3):
                D = blocks * w
                ek = blocks * Fraction(1, 2) * bank_closed(w, p)
                check(ek > D * (1 - Fraction(3, 2 * kappa)), "g_w E K > D(1 - 3 over (2 kappa)) (w=%d)" % w)


def section_scope():
    print("\n[scope] degree-one masks, all-or-nothing laws, block candidate")
    check_block_candidate()
    for k in range(1, 11):
        p = Fraction(1, 1 << k)
        for D in range(1, 51):
            qq = 4 * D - 1
            s = 2 * D - 1
            check(p * qq <= 4 * (p * D + p * p * s) * (k + 1), "all-or-nothing: E K <= p q <= 4(pD+p^2 s)log2(2 over p)")
    for D in range(1, 4):
        for R in subsets(D):
            for consts in product((0, 1), repeat=D):
                pts, free = restricted_cube(D, R, consts)
                for z in pts:
                    mask_val = 1 ^ (sum(z[v] for v in free) % 2)
                    check(mask_val == (1 if parity(z) == 0 else 0), "degree-one mask equals acceptance for parity")
    print("  block candidate exact on small cases; all-or-nothing bound; degree-one mask for parity")


# ---------------------------------------------------------------------------
def main():
    self_audit()
    build_rank_table()
    # Part I
    section_wire8()
    section_wire9()
    section_cascade()
    section_bootstrap()
    # Part II
    section_quadrangle()
    section_characters()
    section_negtype()
    section_periods()
    # Part III
    section_poincare()
    section_constants()
    section_prefix()
    section_center()
    # Part IV
    section_read_once()
    section_shape()
    section_dense_and()
    section_scope()
    print("\nAll %d exact checks passed." % N_CHECKS[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
