#!/usr/bin/env python3
"""Exact, float-free verification script for the paper

  Arbitrary-Depth Polynomial-Space Exact #SAT up to 1.406678995 n Nonaffine
  Gates and Full-B2 CircuitSAT Past 3.103 n and 3.157 n.

Run with:   python3 -B -W error verify.py

Only the Python standard library is used.  There is no floating-point
arithmetic anywhere: before doing anything else the script parses its own
source and rejects floating-point and complex literals, true division,
negative exponents and the names of floating-point modules and functions.
Rationals are fractions.Fraction, everything else is int.  Randomness comes
from a fixed integer linear congruential generator, so runs are reproducible.

Sections
  A  Part I constants (rho, b, 1/b, mu*b, the stopping dimension k,
     the constants of the conditional theorem)
  B  the arbitrary-depth counter, implemented and compared with brute force
  C  the rank estimate of the conditional theorem on random suffixes
  D  the Part II price ledger, all branching rows, the composite move
  E  the exact tilted measure with base R = 1 + 1/P (integer arithmetic)
  F  finite truth-table lemmas
  G  circuit simulations that do not assume the protection lemma
"""

import ast
import sys
import time
from fractions import Fraction

# ---------------------------------------------------------------------------
# Self audit: no floats, no complex numbers, no true division.
# ---------------------------------------------------------------------------

BANNED_NAMES = {
    "float", "complex", "math", "cmath", "decimal", "numpy", "statistics",
    "random", "fsum", "truediv", "sqrt", "exp", "log", "log2", "log10", "pi",
    "eval", "exec", "__import__",
}
# attributes that return a floating-point value even though no literal appears
BANNED_ATTRS = BANNED_NAMES | {
    "time", "perf_counter", "monotonic", "process_time", "thread_time",
    "clock_gettime", "hypot", "pow",
}
ALLOWED_IMPORTS = {"ast", "sys", "time", "fractions"}


def self_audit():
    with open(__file__, "r", encoding="utf-8") as handle:
        tree = ast.parse(handle.read())
    problems = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            value = node.value
            if not (value is None or isinstance(value, (bool, int, str, bytes))):
                problems.append("non-integer literal at line %d" % node.lineno)
        if isinstance(node, ast.Div):
            problems.append("true division operator")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                problems.append("negative exponent at line %d" % node.lineno)
        if isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            problems.append("banned name %s at line %d" % (node.id, node.lineno))
        if isinstance(node, ast.Attribute) and node.attr in BANNED_ATTRS:
            problems.append("banned attribute %s at line %d" % (node.attr, node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                    problems.append("import of %s" % alias.name)
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                problems.append("import from %s" % node.module)
    return problems


AUDIT = self_audit()
if AUDIT:
    print("SELF-AUDIT FAILED:")
    for item in AUDIT:
        print("  " + item)
    sys.exit(2)

# ---------------------------------------------------------------------------
# Bookkeeping, exact helpers and a deterministic integer PRNG.
# ---------------------------------------------------------------------------

FAILURES = []
CHECKS = [0]
LOG = []


def check(condition, message):
    CHECKS[0] += 1
    if condition is not True:
        FAILURES.append(message)


def note(text):
    LOG.append(text)
    print("    " + text)


def fdiv(x, y):
    """Exact quotient of two rationals without the division operator."""
    x = Fraction(x)
    y = Fraction(y)
    if y == 0:
        raise ZeroDivisionError("fdiv by zero")
    return x * Fraction(y.denominator, y.numerator)


def ipow(base, exponent):
    if exponent < 0:
        raise ValueError("negative exponent")
    return base ** exponent


def parity(value):
    return bin(value).count("1") & 1


def popcount(value):
    return bin(value).count("1")


def chi(bit):
    return 1 - 2 * (bit & 1)


class Rng:
    """64-bit linear congruential generator (Knuth's MMIX constants)."""

    def __init__(self, seed):
        self.state = seed % (1 << 64)

    def next(self):
        self.state = (6364136223846793005 * self.state
                      + 1442695040888963407) % (1 << 64)
        return self.state >> 33

    def below(self, k):
        return self.next() % k

    def choice(self, seq):
        return seq[self.below(len(seq))]

    def coin(self, numerator=1, denominator=2):
        return self.below(denominator) < numerator


# ---------------------------------------------------------------------------
# Section A. Part I constants.
# ---------------------------------------------------------------------------

def ln_bounds(x, terms=40):
    """Rational lower and upper bounds for ln x, 1 <= x <= 2, via
    ln x = 2 * sum_{i>=0} t^(2i+1)/(2i+1), t = (x-1)/(x+1) in [0, 1/3]."""
    x = Fraction(x)
    t = fdiv(x - 1, x + 1)
    t2 = t * t
    total = Fraction(0)
    power = t
    for i in range(terms):
        total += Fraction(power.numerator, power.denominator * (2 * i + 1))
        power *= t2
    lower = 2 * total
    remainder = fdiv(2 * power, (2 * terms + 1) * (1 - t2))
    return lower, lower + remainder


def cubic(x):
    return x * x * x - x * x - 1


RHO_LO = Fraction(14655712318767680, 10 ** 16)
RHO_HI = RHO_LO + Fraction(1, 10 ** 16)
MU = Fraction(1406678995, 10 ** 9)
LN2 = ln_bounds(Fraction(2))
LNRHO_LO = ln_bounds(RHO_LO)[0]
LNRHO_HI = ln_bounds(RHO_HI)[1]
A_LO = fdiv(LNRHO_LO, LN2[1])
A_HI = fdiv(LNRHO_HI, LN2[0])
B_LO = fdiv(2 * A_LO, 1 + A_LO)
B_HI = fdiv(2 * A_HI, 1 + A_HI)


def choose_k(M):
    """Lemma choosek: bisection on X^3 - X^2 - 1, then the least j with
    rho_+^(2M-j) <= 2^j (monotone in j, so binary search)."""
    lo, hi = Fraction(1), Fraction(2)
    while hi - lo > Fraction(1, 4 * M):
        mid = (lo + hi) * Fraction(1, 2)
        value = cubic(mid)
        if value == 0:
            raise ValueError("rational root")
        if value < 0:
            lo = mid
        else:
            hi = mid
    rho_plus = hi

    def ok(j):
        return ipow(rho_plus, 2 * M - j) <= ipow(Fraction(2), j)

    left, right = 0, M
    if not ok(M):
        raise ValueError("no admissible k")
    while left < right:
        mid = (left + right) // 2
        if ok(mid):
            right = mid
        else:
            left = mid + 1
    return left, lo, hi, ok


def section_a():
    print("[A] Part I constants")
    check(cubic(RHO_LO) < 0 < cubic(RHO_HI), "rho bracket")
    check(LN2[0] < LN2[1], "ln 2 bracket order")
    check(Fraction(693147, 10 ** 6) < LN2[0] and LN2[1] < Fraction(693148, 10 ** 6),
          "ln 2 bracket value")
    check(LN2[1] - LN2[0] < Fraction(1, 10 ** 30), "ln 2 bracket width")
    check(Fraction(7108942434924737, 10 ** 16) < B_LO, "b lower bound")
    check(B_HI < Fraction(7108942434924739, 10 ** 16), "b upper bound")
    check(Fraction(710894243492, 10 ** 12) < B_LO
          and B_HI < Fraction(710894243493, 10 ** 12), "b 12-digit bracket")
    check(Fraction(1406678995, 10 ** 9) < fdiv(1, B_HI)
          and fdiv(1, B_LO) < Fraction(1406678996, 10 ** 9), "1/b bracket")
    check(MU * B_HI < 1 - Fraction(1, 10 ** 11), "mu*b < 1 - 1e-11")
    for C in (16, 37):
        P = 4 * C * 4 * 200000 * 200000
        exponent = 1 - Fraction(1, C * P) + MU * B_LO
        check(exponent > Fraction(199999999998, 10 ** 11),
              "composition exponent at C=%d" % C)
    note("b in (0.7108942434924737, 0.7108942434924739), 1/b > 1.406678995,"
         " mu*b < 1 - 10^-11")
    # the stopping dimension
    worst = 0
    for M in range(1, 301):
        k, lo, hi, ok = choose_k(M)
        check(cubic(lo) < 0 < cubic(hi) and hi - lo <= Fraction(1, 4 * M),
              "bisection bracket M=%d" % M)
        check(hi <= RHO_HI * (1 + Fraction(1, 4 * M)), "rho_+ <= rho(1+1/4M) M=%d" % M)
        check(ok(k) and (k == 0 or not ok(k - 1)), "least k M=%d" % M)
        check(k >= B_HI * M, "k >= bM at M=%d" % M)
        check(k <= B_LO * M + 2, "k <= bM+2 at M=%d" % M)
        worst = max(worst, k)
    note("stopping dimension k: rho^(2M-k) <= 2^k and bM <= k <= bM+2 for 1<=M<=300")
    # the conditional theorem
    u = Fraction(1443001, 10 ** 6)
    check(fdiv(3, 4 * u) + fdiv(1, u * u) < 1, "cover inequality")
    check(5 ** 1000 * 2 ** 678 < 8 ** 1000, "5/8 < 2^-0.678")
    check(41 ** 500 * 2 ** 482 < 80 ** 500, "s < 2^-0.482")
    lam = Fraction(529073, 10 ** 6)
    check(ln_bounds(u)[1] < lam * LN2[0], "log2 u < lambda_u")
    b1 = Fraction(346009, 500000)
    check(b1 * (1 + lam) - 2 * lam == Fraction(19657, 500000000000), "margin 1")
    coefficient = (2 * (1 - b1) - Fraction(678, 1000) * b1
                   - Fraction(482, 1000) * Fraction(99, 100) * (1 - b1))
    check(coefficient == Fraction(-4676369, 25000000000), "margin 2")
    check(-2 - Fraction(678, 1000) + Fraction(482, 1000) * Fraction(99, 100) < 0,
          "margin 2 decreasing in k")
    check(346009 * 1445 < 500000 * 1000, "b1 * 1.445 < 1")
    s2 = Fraction(41, 80)
    t2 = fdiv(25, 64 * s2)
    check(25 * 80 < 41 * 64 and t2 < 1, "t < 1")
    check(fdiv(1, 4 * s2) == Fraction(20, 41), "1/(4 s^2) = 20/41")
    check(t2 * Fraction(1, 2) + fdiv(1, 8 * s2) == Fraction(5, 8), "b'=2 equality")
    check(Fraction(1, 2) + Fraction(1, 8) == Fraction(5, 8), "b'=0 equality")
    check(49 * 80 <= 100 * 41, "b'=1: 7/(16 s) <= 5/8")
    check(t2 * s2 == Fraction(25, 64), "s t = 5/8")
    for ell in range(1, 120):
        check(2 * ipow(5, ell) * 4 < 3 * ipow(2, 8 * (ell + 1)), "rounding bound l=%d" % ell)
    note("conditional theorem: cover, rates, both margins, rank identities, rounding")


# ---------------------------------------------------------------------------
# Section B. The arbitrary-depth counter.
# ---------------------------------------------------------------------------
# A circuit is a list of nodes.  Node ("in", j) is the input x_j; node
# ("g", f, a, b) is a gate with truth table f (bit (2u+v) of f is the value on
# the operands (u, v)) and operand node indices a, b.  A gate is nonaffine iff
# f in {1, 2, 4, 7, 8, 11, 13, 14}, i.e. iff its quadratic coefficient is one.


def anf(f):
    """Algebraic normal form (t, alpha, beta, omega) of the truth table f."""
    v00 = (f >> 0) & 1
    v01 = (f >> 1) & 1
    v10 = (f >> 2) & 1
    v11 = (f >> 3) & 1
    return v00, v00 ^ v10, v00 ^ v01, v00 ^ v01 ^ v10 ^ v11


def evaluate(nodes, out, x, nvars):
    val = []
    for node in nodes:
        if node[0] == "in":
            val.append((x >> node[1]) & 1)
        else:
            _, f, a, b = node
            val.append((f >> (2 * val[a] + val[b])) & 1)
    return val[out]


def normal_form(nodes, out, nvars):
    """Lemma on the product normal form."""
    prods = [i for i, nd in enumerate(nodes) if nd[0] == "g" and anf(nd[1])[3]]
    index = {}
    for s, i in enumerate(prods):
        index[i] = s
    M = len(prods)
    forms = []
    data = []
    for i, node in enumerate(nodes):
        if node[0] == "in":
            forms.append((1 << node[1], 0, 0))
            continue
        _, f, a, b = node
        t, al, be, om = anf(f)
        fa, fb = forms[a], forms[b]
        if om == 0:
            forms.append((
                (fa[0] if al else 0) ^ (fb[0] if be else 0),
                (fa[1] if al else 0) ^ (fb[1] if be else 0),
                t ^ (fa[2] if al else 0) ^ (fb[2] if be else 0),
            ))
        else:
            s = index[i]
            data.append((fa[0], fa[1], fa[2], fb[0], fb[1], fb[2]))
            forms.append((
                (fa[0] if al else 0) ^ (fb[0] if be else 0),
                ((fa[1] if al else 0) ^ (fb[1] if be else 0)) ^ (1 << s),
                t ^ (fa[2] if al else 0) ^ (fb[2] if be else 0),
            ))
    return M, data, forms[out]


def products_of(data, M, x):
    p = 0
    for i in range(M):
        Ai, Ui, ei, Bi, Vi, fi = data[i]
        lhs = parity(Ai & x) ^ parity(Ui & p) ^ ei
        rhs = parity(Bi & x) ^ parity(Vi & p) ^ fi
        p |= (lhs & rhs) << i
    return p


class Flat:
    """Affine flat of F_2^N, stored as an offset and a basis of directions."""

    __slots__ = ("off", "bas")

    def __init__(self, off, bas):
        self.off = off
        self.bas = bas

    def dim(self):
        return len(self.bas)

    def points(self):
        d = len(self.bas)
        for mask in range(1 << d):
            z = self.off
            mm = mask
            j = 0
            while mm:
                if mm & 1:
                    z ^= self.bas[j]
                mm >>= 1
                j += 1
            yield z

    def cut(self, amask, const, value):
        """Intersect with {parity(amask & z) ^ const == value}."""
        pivot = -1
        for j, v in enumerate(self.bas):
            if parity(amask & v):
                pivot = j
                break
        cur = parity(amask & self.off) ^ const
        if pivot < 0:
            return self if cur == value else None
        off = self.off if cur == value else self.off ^ self.bas[pivot]
        pv = self.bas[pivot]
        bas = []
        for j, v in enumerate(self.bas):
            if j == pivot:
                continue
            bas.append(v ^ pv if parity(amask & v) else v)
        return Flat(off, bas)


def full_flat(N):
    return Flat(0, [1 << i for i in range(N)])


def demand_forms(data, M, wmask):
    """d_i(z) = w_i + sum_{j>i} (U_{j,i} y_j + V_{j,i} y'_j)."""
    out = []
    for i in range(M):
        amask = 0
        for j in range(i + 1, M):
            if (data[j][1] >> i) & 1:
                amask |= 1 << (2 * j)
            if (data[j][4] >> i) & 1:
                amask |= 1 << (2 * j + 1)
        out.append((amask, (wmask >> i) & 1))
    return out


def dmap_forms(data, M, cvec, nvars):
    """D(z)_l = c_l + sum_i (y_i A_{i,l} + y'_i B_{i,l})."""
    out = []
    for l in range(nvars):
        amask = 0
        for i in range(M):
            if (data[i][0] >> l) & 1:
                amask |= 1 << (2 * i)
            if (data[i][3] >> l) & 1:
                amask |= 1 << (2 * i + 1)
        out.append((amask, (cvec >> l) & 1))
    return out


def dvalue(dm, z, nvars):
    v = 0
    for l in range(nvars):
        amask, const = dm[l]
        if parity(amask & z) ^ const:
            v |= 1 << l
    return v


def qvalue(data, M, g, z):
    val = g
    for i in range(M):
        yi = (z >> (2 * i)) & 1
        yp = (z >> (2 * i + 1)) & 1
        val ^= (data[i][2] & yi) ^ (data[i][5] & yp) ^ (yi & yp)
    return val


def weight(dem, data, M, g, z):
    cnt = 0
    for i in range(M):
        di = parity(dem[i][0] & z) ^ dem[i][1]
        if di:
            cnt += 1
        elif (z >> (2 * i)) & 3:
            return None
    return (chi(qvalue(data, M, g, z)), cnt)


def build_tree(dem, M, k):
    """The backward partition tree.  Returns (small leaves, large leaves,
    nodes per level, total nodes, shape checks)."""
    small, large = [], []
    per_level = [0] * (M + 1)
    total = 0
    shape_ok = True
    stack = [(full_flat(2 * M), M)]
    while stack:
        flat, r = stack.pop()
        total += 1
        per_level[r] += 1
        if flat.dim() <= k:
            small.append(flat)
            continue
        if r == 0:
            large.append(flat)
            continue
        amask, const = dem[r - 1]
        varying = any(parity(amask & v) for v in flat.bas)
        h = flat.dim()
        if varying:
            c1 = flat.cut(amask, const, 1)
            c0 = flat.cut(amask, const, 0)
            c0 = c0.cut(1 << (2 * r - 2), 0, 0)
            c0 = c0.cut(1 << (2 * r - 1), 0, 0)
            if c1.dim() != h - 1 or c0.dim() != h - 3:
                shape_ok = False
            stack.append((c1, r - 1))
            stack.append((c0, r - 1))
        else:
            if parity(amask & flat.off) ^ const:
                stack.append((flat, r - 1))
            else:
                c = flat.cut(1 << (2 * r - 2), 0, 0).cut(1 << (2 * r - 1), 0, 0)
                if c.dim() != h - 2:
                    shape_ok = False
                stack.append((c, r - 1))
    return small, large, per_level, total, shape_ok


def dickson(quad, lin, const, r):
    """Sum of chi(Q(t)) over t in F_2^r, by Dickson's reduction."""
    quad = dict(quad)
    lin = list(lin)
    alive = list(range(r))
    factor = 1
    while True:
        pair = None
        for (i, j), c in quad.items():
            if c:
                pair = (i, j)
                break
        if pair is None:
            break
        u, v = pair
        # Q = t_u t_v + t_u * Aform + t_v * Bform + Cform
        aform = {}
        bform = {}
        for (i, j), c in list(quad.items()):
            if not c:
                continue
            if i == u and j == v:
                continue
            if i == u:
                aform[j] = aform.get(j, 0) ^ 1
            elif j == u:
                aform[i] = aform.get(i, 0) ^ 1
            elif i == v:
                bform[j] = bform.get(j, 0) ^ 1
            elif j == v:
                bform[i] = bform.get(i, 0) ^ 1
        aconst = lin[u]
        bconst = lin[v]
        newq = {}
        for (i, j), c in quad.items():
            if c and i != u and j != u and i != v and j != v:
                newq[(i, j)] = c
        newl = list(lin)
        newl[u] = 0
        newl[v] = 0
        newc = const
        # add A*B
        for i, ci in aform.items():
            if not ci:
                continue
            for j, cj in bform.items():
                if not cj:
                    continue
                if i == j:
                    newl[i] ^= 1
                else:
                    key = (i, j) if i < j else (j, i)
                    newq[key] = newq.get(key, 0) ^ 1
            if bconst:
                newl[i] ^= 1
        for j, cj in bform.items():
            if cj and aconst:
                newl[j] ^= 1
        newc ^= aconst & bconst
        quad = newq
        lin = newl
        const = newc
        alive = [i for i in alive if i != u and i != v]
        factor *= 2
    if any(lin[i] for i in alive):
        return 0
    return factor * chi(const) * ipow(2, len(alive))


def quadratic_on_flat(flat, data, M, g):
    """Pull back Q to the affine coordinates of the flat."""
    emask = 0
    for i in range(M):
        if data[i][2]:
            emask |= 1 << (2 * i)
        if data[i][5]:
            emask |= 1 << (2 * i + 1)
    r = flat.dim()
    const = g ^ parity(emask & flat.off)
    lin = [parity(emask & v) for v in flat.bas]
    quad = {}
    for i in range(M):
        ao = (flat.off >> (2 * i)) & 1
        bo = (flat.off >> (2 * i + 1)) & 1
        const ^= ao & bo
        av = [(v >> (2 * i)) & 1 for v in flat.bas]
        bv = [(v >> (2 * i + 1)) & 1 for v in flat.bas]
        for j in range(r):
            lin[j] ^= (ao & bv[j]) ^ (bo & av[j]) ^ (av[j] & bv[j])
            for jj in range(j + 1, r):
                if (av[j] & bv[jj]) ^ (av[jj] & bv[j]):
                    quad[(j, jj)] = quad.get((j, jj), 0) ^ 1
    return quad, lin, const


def rank_gf2(vectors):
    basis = []
    for v in vectors:
        cur = v
        for b in basis:
            low = b & (-b)
            if cur & low:
                cur ^= b
        if cur:
            basis.append(cur)
            basis.sort()
    return len(basis)


def in_span(vectors, v):
    basis = []
    for w in vectors:
        cur = w
        for b in basis:
            low = b & (-b)
            if cur & low:
                cur ^= b
        if cur:
            basis.append(cur)
    cur = v
    for b in basis:
        low = b & (-b)
        if cur & low:
            cur ^= b
    return cur == 0


def select_mask(cands, dm, nvars, k):
    """Lemma on mask selection: conditional expectations, bit by bit."""
    gs = []
    cur = list(cands)
    sizes = [len(cur)]
    for _ in range(k):
        if not cur:
            g = 0
            for j in range(nvars):
                if not in_span(gs, 1 << j):
                    g = 1 << j
                    break
            gs.append(g)
            continue
        g = 0
        for j in range(nvars):
            best, bestbit = None, 0
            for bit in (0, 1):
                v0 = g | (bit << j)
                twice = 0
                for z in cur:
                    dz = dvalue(dm, z, nvars)
                    tail = dz >> (j + 1)
                    if tail:
                        twice += 1
                    else:
                        head = dz & ((1 << (j + 1)) - 1)
                        if parity(head & v0) == 0:
                            twice += 2
                if best is None or twice < best:
                    best, bestbit = twice, bit
            g |= bestbit << j
        nxt = [z for z in cur if parity(dvalue(dm, z, nvars) & g) == 0]
        check(2 * len(nxt) <= len(cur) + 1, "mask halving")
        check(not in_span(gs, g) or not cur, "mask independence")
        gs.append(g)
        cur = nxt
        sizes.append(len(cur))
    return gs, cur, sizes


def count_sat(nodes, out, nvars, kforce=None):
    """The algorithm of the counting theorem."""
    M, data, (cvec, wmask, g) = normal_form(nodes, out, nvars)
    for x in range(1 << nvars):
        p = products_of(data, M, x)
        val = parity(cvec & x) ^ parity(wmask & p) ^ g
        check(val == evaluate(nodes, out, x, nvars), "normal form value")
    if M == 0:
        k = 0
    else:
        k = choose_k(M)[0]
    if kforce is not None:
        k = kforce
    dem = demand_forms(data, M, wmask)
    dm = dmap_forms(data, M, cvec, nvars)
    # frequency expansion
    for x in range(min(1 << nvars, 8)):
        acc = Fraction(0)
        for z in range(1 << (2 * M)):
            w = weight(dem, data, M, g, z)
            if w is None:
                continue
            acc += Fraction(w[0] * chi(parity(dvalue(dm, z, nvars) & x)),
                            ipow(2, w[1]))
        check(acc == chi(evaluate(nodes, out, x, nvars)), "frequency expansion")
    if nvars <= k:
        total = 0
        for x in range(1 << nvars):
            total += evaluate(nodes, out, x, nvars)
        return total, M, k, None
    small, large, per_level, total_nodes, shape_ok = build_tree(dem, M, k)
    check(shape_ok, "tree shape")
    # disjointness and covering
    cover = {}
    for flat in small + large:
        for z in flat.points():
            cover[z] = cover.get(z, 0) + 1
    for z in range(1 << (2 * M)):
        c = cover.get(z, 0)
        check(c <= 1, "leaves disjoint")
        if weight(dem, data, M, g, z) is not None:
            check(c == 1, "leaves cover legal points")
    rho_plus = choose_k(max(M, 1))[2]
    if ipow(rho_plus, 2 * M - k) <= ipow(Fraction(2), k):
        check(total_nodes <= 3 * (M + 1) * ipow(2, k), "tree size bound")
        check(max(per_level) <= max(ipow(2, k), 1) + 1, "nodes per level")
    cands = []
    for flat in small:
        for z in flat.points():
            if dvalue(dm, z, nvars) != 0:
                cands.append(z)
    gs, surviving, sizes = select_mask(cands, dm, nvars, k)
    check(rank_gf2(gs) == k, "mask rank")
    check(len(surviving) <= len(small), "candidates at most small leaves")
    # (i) the masked input sum
    part1 = 0
    for mask in range(1 << k):
        x = 0
        for j in range(k):
            if (mask >> j) & 1:
                x ^= gs[j]
        part1 += chi(evaluate(nodes, out, x, nvars))
    # (ii) small leaves, grouped by the first nonzero coordinate of D
    part2 = Fraction(0)
    seen = 0
    for flat in small:
        for first in range(nvars):
            for z in flat.points():
                dz = dvalue(dm, z, nvars)
                if dz == 0 or (dz & ((1 << first) - 1)) or not ((dz >> first) & 1):
                    continue
                if any(parity(dz & gv) for gv in gs):
                    continue
                w = weight(dem, data, M, g, z)
                seen += 1
                if w is not None:
                    part2 += Fraction(w[0], ipow(2, w[1]))
    check(seen == len(surviving), "small-leaf enumeration matches the mask bound")
    # (iii) large leaves, by Dickson's reduction
    part3 = Fraction(0)
    for flat in large:
        j = 0
        for i in range(M):
            if parity(dem[i][0] & flat.off) ^ dem[i][1]:
                j += 1
        for z in flat.points():
            w = weight(dem, data, M, g, z)
            check(w is not None and w[1] == j, "large leaf is legal with fixed demands")
        perp = flat
        for gv in gs:
            amask = 0
            const = 0
            for l in range(nvars):
                if (gv >> l) & 1:
                    amask ^= dm[l][0]
                    const ^= dm[l][1]
            if perp is not None:
                perp = perp.cut(amask, const, 0)
        zero = flat
        for l in range(nvars):
            if zero is not None:
                zero = zero.cut(dm[l][0], dm[l][1], 0)
        for sub, sign in ((perp, 1), (zero, -1)):
            if sub is None:
                continue
            quad, lin, const = quadratic_on_flat(sub, data, M, g)
            val = dickson(quad, lin, const, sub.dim())
            brute = 0
            for z in sub.points():
                brute += chi(qvalue(data, M, g, z))
            check(val == brute, "Dickson reduction")
            part3 += Fraction(sign * val, ipow(2, j))
    sigma = Fraction(ipow(2, nvars - k) * part1) - ipow(2, nvars) * (part2 + part3)
    cnt = (ipow(2, nvars) - sigma) * Fraction(1, 2)
    check(cnt.denominator == 1, "integral count")
    return int(cnt), M, k, len(small)


def random_circuit(rng, nvars, nprod, nxor):
    nodes = [("in", j) for j in range(nvars)]
    prod_ids = []
    plan = [1] * nprod + [0] * nxor
    for i in range(len(plan) - 1, 0, -1):
        j = rng.below(i + 1)
        plan[i], plan[j] = plan[j], plan[i]
    for want in plan:
        a = rng.below(len(nodes))
        b = rng.below(len(nodes))
        if want and prod_ids and rng.coin():
            a = rng.choice(prod_ids)
        if want:
            f = rng.choice((1, 2, 4, 7, 8, 11, 13, 14))
        else:
            f = rng.choice((6, 9))
        if a == b:
            b = (b + 1) % len(nodes)
        if want:
            prod_ids.append(len(nodes))
        nodes.append(("g", f, a, b))
    return nodes, len(nodes) - 1


def section_b():
    print("[B] The arbitrary-depth counter against brute force")
    rng = Rng(20261219)
    trials = 0
    for nvars in (3, 4, 5):
        for nprod in (0, 1, 2, 3):
            for nxor in (0, 2, 4):
                nodes, out = random_circuit(rng, nvars, nprod, nxor)
                got, M, k, nsmall = count_sat(nodes, out, nvars)
                brute = 0
                for x in range(1 << nvars):
                    brute += evaluate(nodes, out, x, nvars)
                check(got == brute, "count vs brute force (n=%d,M=%d)" % (nvars, M))
                trials += 1
    for seed in range(14):
        rng2 = Rng(777 * seed + 13)
        nvars = 4 + (seed % 3)
        nodes, out = random_circuit(rng2, nvars, 4, 3)
        got, M, k, nsmall = count_sat(nodes, out, nvars)
        brute = 0
        for x in range(1 << nvars):
            brute += evaluate(nodes, out, x, nvars)
        check(got == brute, "count vs brute force, deep products (seed %d)" % seed)
        trials += 1
    # force a small stopping dimension so that large leaves really occur
    for seed in range(8):
        rng3 = Rng(31337 * seed + 5)
        nodes, out = random_circuit(rng3, 4, 3, 3)
        got, _, _, _ = count_sat(nodes, out, 4, kforce=1)
        brute = 0
        for x in range(1 << 4):
            brute += evaluate(nodes, out, x, 4)
        check(got == brute, "count with forced k=1 (seed %d)" % seed)
        trials += 1
    note("%d random circuits counted exactly; normal form, frequency expansion,"
         " tree shape, disjoint cover, mask selection and Dickson all verified"
         % trials)


# ---------------------------------------------------------------------------
# Section C. Exponential sums of quadratics and the suffix-rank estimate.
# ---------------------------------------------------------------------------

def section_c():
    print("[C] Quadratic exponential sums and the suffix-rank estimate")
    rng = Rng(99001)
    for _ in range(120):
        r = 1 + rng.below(6)
        quad = {}
        for i in range(r):
            for j in range(i + 1, r):
                if rng.coin():
                    quad[(i, j)] = 1
        lin = [rng.below(2) for _ in range(r)]
        const = rng.below(2)
        brute = 0
        for t in range(1 << r):
            val = const
            for i in range(r):
                if lin[i] and ((t >> i) & 1):
                    val ^= 1
            for (i, j), c in quad.items():
                if c and ((t >> i) & 1) and ((t >> j) & 1):
                    val ^= 1
            brute += chi(val)
        check(dickson(quad, lin, const, r) == brute, "Dickson on a random quadratic")
    note("120 random quadratic character sums agree with Dickson's reduction")
    # the suffix-rank estimate
    cases = 0
    for trial in range(60):
        m = 2 + (trial % 4)
        rng2 = Rng(4242 * trial + 7)
        if trial % 10 == 0:
            style = "chain"
        elif trial % 10 == 1:
            style = "empty"
        else:
            style = "mixed"
        U = [[0] * m for _ in range(m)]
        V = [[0] * m for _ in range(m)]
        for j in range(m):
            for i in range(j):
                if style == "chain":
                    bit = 1 if j == i + 1 else 0
                    U[j][i] = bit
                elif style == "empty":
                    pass
                else:
                    U[j][i] = rng2.below(2)
                    V[j][i] = rng2.below(2)
        w = rng2.below(1 << m) if style != "empty" else 0
        rows = []
        for direction in range(2 * m):
            j, which = direction // 2, direction % 2
            img = 0
            for i in range(j):
                bit = V[j][i] if which else U[j][i]
                if bit:
                    img |= 1 << i
            rows.append(img)
        R = rank_gf2(rows)
        if style == "chain" and m >= 2:
            check(R == m - 1, "chain has suffix rank m-1")
        if style == "empty":
            check(R == 0, "no dependencies gives suffix rank 0")
        Ns = 0
        for z in range(1 << (2 * m)):
            ok = True
            for i in range(m):
                di = (w >> i) & 1
                for j in range(i + 1, m):
                    if U[j][i] and ((z >> (2 * j)) & 1):
                        di ^= 1
                    if V[j][i] and ((z >> (2 * j + 1)) & 1):
                        di ^= 1
                if di == 0 and ((z >> (2 * i)) & 3):
                    ok = False
                    break
            if ok:
                Ns += 1
        check(Ns * Ns * ipow(80, R) <= ipow(16, m) * ipow(41, R),
              "rank estimate N_s^2 80^R <= 16^m 41^R")
        cases += 1
    note("%d suffix structures satisfy the rank estimate exactly" % cases)


# ---------------------------------------------------------------------------
# Section D. The price ledger of Part II.
# ---------------------------------------------------------------------------

D_PRICE, A_PRICE, E_PRICE, T_PRICE = 361, 251, 55, 1236


def row_table():
    """Rows 1-31.  Each entry is (label, charges, claimed weighted sum,
    claimed margin).  Rows with two charges have d=(1,1); rows with three
    have d=(1;2,2)."""
    D, A, E, T = D_PRICE, A_PRICE, E_PRICE, T_PRICE
    rows = [
        ("1", (4 * D, 4 * D), 2888, 416),
        ("3", (2 * D, 5 * D + 2 * E), 2637, 165),
        ("4", (2 * D, 5 * D + E), 2582, 110),
        ("5", (2 * D, 4 * D + E + A), 2472, 0),
        ("6", (2 * D + E, 4 * D + 2 * E + A), 2582, 110),
        ("7", (4 * D + E, 3 * D + E), 2637, 165),
        ("8", (4 * D + E, 3 * D), 2582, 110),
        ("9", (2 * D, 6 * D + E - A), 2692, 220),
        ("10", (3 * D + E, 5 * D + E - A), 2747, 275),
        ("11", (2 * D, 6 * D + 2 * E - 2 * A), 2496, 24),
        ("12", (3 * D, 5 * D + 2 * E - A), 2747, 275),
        ("13", (3 * D + E + A, 3 * D), 2472, 0),
        ("14", (4 * D + A, 3 * D), 2778, 306),
        ("15", (5 * D + A, 2 * D), 2778, 306),
        ("16", (5 * D, 2 * D), 2527, 55),
        ("17", (2 * D + E, 5 * D + 2 * E), 2692, 220),
        ("18", (3 * D + 2 * E, 4 * D + 2 * E), 2747, 275),
        ("19", (2 * D, 4 * D + 2 * A), 2668, 196),
        ("20", (3 * D, 4 * D + A), 2778, 306),
        ("21", (2 * D, 4 * D + 3 * A), 2919, 447),
        ("22", (2 * D + E, 5 * D + 2 * E + 2 * A), 3194, 722),
        ("23", (2 * D + E, 7 * D + 4 * E), 3524, 1052),
        ("24", (2 * D + E, 4 * D + 3 * E + A), 2637, 165),
        ("25", (4 * D + 3 * E, 6 * D + 2 * E, 6 * D + 2 * E), 7770, 354),
        ("26", (4 * D + 2 * E, 4 * D + 2 * E, 8 * D + 4 * E - A), 7519, 103),
        ("27", (5 * D + 3 * E, 5 * D + 3 * E, 7 * D + 4 * E), 8657, 1241),
        ("28", (4 * D + 3 * E, 4 * D + 2 * E, 7 * D + 4 * E), 7519, 103),
        ("29", (4 * D + 3 * E, 4 * D + 2 * E, 6 * D + 2 * E + 2 * A), 7550, 134),
        ("30", (4 * D + 2 * E, 4 * D + 2 * E, 6 * D + 2 * E + 2 * A), 7440, 24),
        ("31a", (3 * D + A + D, 4 * D, 5 * D + 2 * A + D), 7502, 86),
        ("31b", (3 * D + A, 4 * D + D, 5 * D + 2 * A + 2 * D), 7502, 86),
    ]
    for t in range(4):
        for j in range(t + 1):
            rows.append(("2(t=%d,j=%d)" % (t, j),
                         (3 * D + (3 - t) * E + j * (D - A),
                          3 * D + (3 - t) * E + (t - j) * (D - A)),
                         2496, 24))
    return rows


def row_outcomes(charges):
    if len(charges) == 2:
        return [(1, charges[0]), (1, charges[1])]
    return [(1, charges[0]), (2, charges[1]), (2, charges[2])]


def mean_surplus(outcomes):
    total = Fraction(0)
    for d, h in outcomes:
        total += Fraction(h - T_PRICE * d, ipow(2, d))
    return total


def continuation(p, memo=None):
    """Lemma on continuations: the guaranteed conditional mean surplus of a
    chain of at most p queries, taking the worst of the admissible stops."""
    if memo is None:
        memo = {}
    if p in memo:
        return memo[p]
    if p == 0:
        memo[0] = Fraction(0)
        return memo[0]
    q = 3 * D_PRICE + 3 * E_PRICE - T_PRICE
    options = [
        Fraction(4 * D_PRICE - T_PRICE),              # fan-out at least three
        q + Fraction(A_PRICE, 2),                     # a cheap escape
        Fraction(D_PRICE - A_PRICE),                  # a cleanup credit
        q + continuation(p - 1, memo),                # the protected recursion
    ]
    memo[p] = min(options)
    return memo[p]


def composite_F(r, weak=0, single=0):
    """The values F_r of the composite move.  weak=1 subtracts a candidate
    for every controlled successor (the hypothetical weak model);
    single=1 allows only one query at r=2."""
    base = Fraction(-37)
    p_r = min(2 * r - 2, 7)
    if single and r == 2:
        p_r = 1
    gain = Fraction(6 * p_r)
    if weak:
        gain = min(Fraction(3 * (p_r - b0) + 3 * (p_r - b1))
                   for t in range(3) for b0 in range(t + 1)
                   for b1 in [t - b0])
    if r == 2:
        zero = Fraction(110, 2)
    elif r >= 5:
        zero = Fraction(0)
    else:
        zero = min(Fraction(165, 2), composite_F(r - 1, weak, single)) * Fraction(1, 2)
    return base + gain + zero


def section_d():
    print("[D] The price ledger, the rows and the composite move")
    D, A, E, T = D_PRICE, A_PRICE, E_PRICE, T_PRICE
    check(D - A == 2 * E == 110, "D-A = 2E = 110")
    check(2 * T == 6 * D + A + E, "2T = 6D+A+E")
    check(4 * T == 13 * D + A, "4T = 13D+A")
    check(5 * A < 4 * D, "5A < 4D")
    check(3 * D + 3 * E - T == 12, "q = 12")
    check(3 * T - 9 * D - 7 * E == 2 * 37, "d_0 = 37")
    check(6 * D + 4 * E + A - 2 * T == 165, "p = 165/2")
    check(7 * D + 3 * E - 2 * T == 2 * 110, "b_0 = 110")
    check(4 * D - T == 208, "4D - T = 208")
    check(D + E - A == 165 and D - A == 110 and E >= 12,
          "private-XOR excess E = 55 >= q = 12")
    for label, charges, claimed_sum, claimed_margin in row_table():
        outs = row_outcomes(charges)
        if len(charges) == 2:
            weighted = charges[0] + charges[1]
            need = 2 * T
        else:
            weighted = 2 * charges[0] + charges[1] + charges[2]
            need = 6 * T
        check(weighted == claimed_sum, "row %s weighted sum" % label)
        check(weighted - need == claimed_margin, "row %s margin" % label)
        check(claimed_margin >= 0, "row %s passes" % label)
        surplus = mean_surplus(outs)
        divisor = 2 if len(charges) == 2 else 4
        check(surplus == Fraction(claimed_margin, divisor), "row %s surplus" % label)
        for d, h in outs:
            check(0 <= h <= 100 * D, "row %s charge range" % label)
            check(abs(T * d - h) <= 100000, "row %s exponent range" % label)
    note("all 31 rows (row 2 as a 10-member family) recomputed from"
         " (D,A,E,T) = (361,251,55,1236); every margin matches and is >= 0")
    # base charges of the composite move
    for t in range(3):
        for b0 in range(t + 1):
            b1 = t - b0
            h_zero = 4 * D + 3 * E
            hc = [5 * D + (4 - t) * E + (D - A) * b0,
                  5 * D + (4 - t) * E + (D - A) * b1]
            check(h_zero == 1609, "zero-branch charge")
            check(hc[0] + hc[1] == 10 * D + 8 * E, "sum of the queried charges")
            surplus = (Fraction(h_zero - T, 2)
                       + Fraction(hc[0] - 2 * T, 4) + Fraction(hc[1] - 2 * T, 4))
            check(surplus == Fraction(-37), "base mean surplus -37 (t=%d)" % t)
    rescue_weight = (Fraction(1, 2) + Fraction(1, 4) + Fraction(1, 8)
                     + Fraction(1, 16))
    check(rescue_weight == Fraction(15, 16) and rescue_weight <= 1 - Fraction(1, 1048576),
          "the rescue list is a saving projection of weight 15/16")
    check(Fraction(-37) + Fraction(A, 4) == Fraction(103, 4), "bonus case alpha")
    check(Fraction(103, 4) + 55 >= 30, "bonus case alpha at r=2")
    for p in range(8):
        check(continuation(p) == Fraction(12 * p) or p == 0,
              "continuation value 12p (p=%d)" % p)
        check(continuation(p) >= 12 * p, "continuation at least 12p (p=%d)" % p)
    check(min(Fraction(4 * D - T), Fraction(12) + Fraction(A, 2),
              Fraction(D - A)) >= 12 * 7, "every early stop pays 12*7")
    expected = {2: Fraction(30), 3: Fraction(2), 4: Fraction(0), 5: Fraction(5),
                6: Fraction(5), 7: Fraction(5)}
    for r in range(2, 8):
        check(composite_F(r) == expected[r], "F_%d" % r)
        check(composite_F(r) >= 0, "F_%d non-negative" % r)
    note("composite move: F_2..F_5 = 30, 2, 0, 5, all non-negative;"
         " continuation(p) = 12p with every early stop at least 84")
    weak = {2: Fraction(24), 3: Fraction(-7), 4: Fraction(-21, 2), 5: Fraction(-1)}
    for r in range(2, 6):
        check(composite_F(r, weak=1) == weak[r], "weak model F_%d" % r)
    check(composite_F(2, single=1) == Fraction(24), "one query at r=2 gives 24")
    check(composite_F(3, single=1) == Fraction(-1), "one query at r=2 breaks r=3")
    check(weak[3] < 0 and weak[4] < 0 and weak[5] < 0,
          "the weak model fails from r=3 on")
    note("sensitivity: losing one candidate per controlled successor gives"
         " (24, -7, -21/2, -1); a single query at r=2 gives (24, -1)")
    # depth and charge bounds along a composite path
    check(5 * D + 4 * E + 2 * (D - A) + A == 2496, "maximal base charge")
    check(3 * D + 3 * E + 2 * (D - A) + A == 1719, "maximal query charge")
    check(12 * 2496 < 100 * D, "composite charge bound 12*2496 < 100D")
    # the two thresholds and the admissible C
    comp = Fraction(1291, 416)
    dec = fdiv(1236 + 55 * MU, 416)
    check(dec == Fraction(52534693789, 16640000000), "decision threshold value")
    check(comp > Fraction(310336, 100000), "compiler threshold > 3.10336")
    check(dec > Fraction(315713, 100000), "decision threshold > 3.15713")
    check(comp < Fraction(310337, 100000) + Fraction(1, 100000),
          "compiler threshold is about 3.10337")
    c_dec = Fraction(3157, 1000)
    check(37 * (1236 + 55 * MU - 416 * c_dec) >= 2, "C = 37 works at c = 3.157")
    check(36 * (1236 + 55 * MU - 416 * c_dec) < 2, "C = 36 fails at c = 3.157")
    c_comp = Fraction(310336, 100000)
    Ccomp = 25447
    check(Ccomp * (1291 - 416 * c_comp) >= 57, "an admissible C at c = 3.10336")
    check(Fraction(55, Ccomp) - (1291 - 416 * c_comp) <= fdiv(-2, Ccomp),
          "the compiler root inequality")
    check(1236 + 55 * MU - 416 * c_dec > 0, "decision root inequality at 3.157")
    note("thresholds 1291/416 > 3.10336 and 52534693789/16640000000 > 3.15713;"
         " C = 37 is the least admissible C at c = 3.157")


# ---------------------------------------------------------------------------
# Section E. The exact tilted measure with base R = 1 + 1/P.
# ---------------------------------------------------------------------------

M_SCALE = 200000
LAMBDA = 4 * M_SCALE * M_SCALE


def measure_params(C):
    P = 4 * C * LAMBDA
    return P, P * P + LAMBDA


def mass_below_one(terms, C):
    """True iff sum_i coeff_i 2^{-d_i} R^{W_i} S^{-d_i} < 1, by integers only."""
    P, Qs = measure_params(C)
    dmax = max(d for _, d, _ in terms)
    wlo = min(0, min(W for _, _, W in terms))
    whi = max(0, max(W for _, _, W in terms))
    scale = (ipow(2, dmax) * ipow(P + 1, -wlo) * ipow(P, whi) * ipow(Qs, dmax))
    total = 0
    for coeff, d, W in terms:
        total += (coeff * ipow(2, dmax - d) * ipow(P + 1, W - wlo)
                  * ipow(P, whi - W + 2 * d) * ipow(Qs, dmax - d))
    return total < scale


def terms_of(outcomes):
    """Group outcomes (d, h) by (d, W) with W = T d - h."""
    bag = {}
    for d, h in outcomes:
        key = (d, T_PRICE * d - h)
        bag[key] = bag.get(key, 0) + 1
    return [(coeff, d, W) for (d, W), coeff in bag.items()]


def query_chain(start_d, start_h, depth, profile):
    """A balanced chain of `depth` query pairs with the given charge pair."""
    leaves = [(start_d, start_h)]
    for _ in range(depth):
        nxt = []
        for d, h in leaves:
            nxt.append((d + 1, h + profile[0]))
            nxt.append((d + 1, h + profile[1]))
        leaves = nxt
    return leaves


def composite_outcomes(r, t, b0, b1, profile):
    """A concrete full list realizing the composite move for a parity of r
    products, in the charge profile (t, b0, b1) with the given per-query
    charge pair."""
    D, A, E = D_PRICE, A_PRICE, E_PRICE
    h_zero = 4 * D + 3 * E
    p_r = min(2 * r - 2, 7)
    outs = []
    hc = [5 * D + (4 - t) * E + (D - A) * b0,
          5 * D + (4 - t) * E + (D - A) * b1]
    for c in (0, 1):
        outs.extend(query_chain(2, hc[c], p_r, profile))
    if r == 2:
        outs.append((2, h_zero + 2 * D + E))
        outs.append((2, h_zero + 5 * D + 2 * E))
    elif r >= 5:
        outs.append((1, h_zero))
    else:
        for d, h in composite_outcomes(r - 1, t, b0, b1, profile):
            outs.append((d + 1, h + h_zero))
    return outs


def section_e():
    print("[E] The exact tilted measure (integer arithmetic only)")
    D, A, E, T = D_PRICE, A_PRICE, E_PRICE, T_PRICE
    for C in (16, 37):
        P, Qs = measure_params(C)
        check(C * LAMBDA * 4 == P, "C*Lambda/P = 1/4 exactly (C=%d)" % C)
        check(ipow(P + 1, 100000) < 2 * ipow(P, 100000), "R^100000 < 2 (C=%d)" % C)
        check(ipow(Qs, 20) < 2 * ipow(P, 40), "S^20 < 2 (C=%d)" % C)
        check(10 * ipow(P, A + T) > 8 * ipow(P + 1, A + T),
              "2 R^-(A+T) > 8/5 (C=%d)" % C)
        check((ipow(2, 20) - 1) * ipow(P + 1, 20 * (D + T))
              < ipow(2, 20) * ipow(P, 20 * (D + T)),
              "(1-2^-20) R^(20(D+T)) < 1 (C=%d)" % C)
        check(ipow(P + 1, 100000) * ipow(Qs, 20) < 4 * ipow(P, 100040),
              "R^100000 S^20 < 4 (C=%d)" % C)
        check(ipow(Qs, C) < (P + 1) * ipow(P, 2 * C - 1), "S^C < R (C=%d)" % C)
        lower = 1 + P * Fraction(1, P) + Fraction(P * (P - 1), 2) * Fraction(1, P * P)
        check(lower >= 2, "R^P >= 2 by the binomial lower bound (C=%d)" % C)
        for V in (0, 1, 2, 3, 10, 1000, 100000):
            check(ipow(P + 1, V) * P * P
                  <= (P * P + V * P + 2 * V * V) * ipow(P, V),
                  "binomial bound R^V <= 1+V/P+2V^2/P^2 (C=%d,V=%d)" % (C, V))
    check(ipow(2, 152) > ipow(5, 64), "(8/5)^64 > 2^40")
    check(ipow(2, 173) > ipow(5, 65), "(8/5)^65 > 2^22")
    note("basic bounds, the binomial estimate and S^C < R verified exactly"
         " for C = 16 and C = 37 from powers of P+1, P and P^2+Lambda")
    rows = row_table()
    for C in (16, 37):
        for label, charges, _, _ in rows:
            outs = row_outcomes(charges)
            check(mass_below_one(terms_of(outs), C),
                  "exact mass of row %s < 1 (C=%d)" % (label, C))
    note("every row of the table has exact mass below 1 for C = 16 and C = 37")
    profiles = ((3 * D, 3 * D + 3 * (D - A)), (3 * D + 3 * E, 3 * D + 3 * E),
                (3 * D + E, 3 * D + E + 2 * (D - A)))
    worst = {}
    for C in (16, 37):
        for r in range(2, 6):
            for t in range(3):
                for b0 in range(t + 1):
                    for profile in profiles:
                        outs = composite_outcomes(r, t, b0, t - b0, profile)
                        wsum = Fraction(0)
                        for d, h in outs:
                            wsum += Fraction(1, ipow(2, d))
                        check(wsum == 1, "composite list is full (r=%d)" % r)
                        surplus = mean_surplus(outs)
                        check(surplus >= composite_F(r),
                              "composite surplus at least F_%d" % r)
                        check(surplus >= 0, "composite surplus non-negative (r=%d)" % r)
                        tm = terms_of(outs)
                        check(max(abs(W) for _, _, W in tm) <= 100000,
                              "composite exponents within range")
                        check(max(d for _, d, _ in tm) <= 15,
                              "composite depth at most 15")
                        check(mass_below_one(tm, C),
                              "exact composite mass < 1 (r=%d,C=%d)" % (r, C))
                        key = (r, C)
                        if key not in worst or surplus < worst[key]:
                            worst[key] = surplus
    note("composite lists for r = 2..5, all (t,b_0,b_1) and three query"
         " profiles: full weight, surplus >= F_r, exact mass below 1")
    note("least composite surplus per r at C=16: " + ", ".join(
        "r=%d: %s" % (r, worst[(r, 16)]) for r in range(2, 6)))


# ---------------------------------------------------------------------------
# Section F. Finite lemmas, by exhaustive truth tables.
# ---------------------------------------------------------------------------

AND_TYPE = tuple(f for f in range(16) if anf(f)[3] == 1)
XOR_TYPE = (6, 9)
DEGENERATE = tuple(f for f in range(16) if f not in AND_TYPE and f not in XOR_TYPE)


def tv(f, u, v):
    return (f >> (2 * u + v)) & 1


def control_first(f):
    """The controlling value of the first operand of an AND-type gate."""
    if tv(f, 0, 0) == tv(f, 0, 1):
        return 0
    return 1


def control_second(f):
    if tv(f, 0, 0) == tv(f, 1, 0):
        return 0
    return 1


def composed(outer, inner_left, is_left):
    """J'(p,u) where J reads p and G, with G(p,u) given by inner_left."""
    table = {}
    for p in (0, 1):
        for u in (0, 1):
            gval = tv(inner_left, p, u)
            table[(p, u)] = tv(outer, p, gval) if is_left else tv(outer, gval, p)
    return table


def as_function(table):
    return tuple(table[(p, u)] for p in (0, 1) for u in (0, 1))


def eval_window(gates, nvars, assignment):
    vals = [(assignment >> i) & 1 for i in range(nvars)]
    for f, a, b in gates:
        vals.append(tv(f, vals[a], vals[b]))
    return vals


def reproduction_sound(nvars, gates, exposed, shared, members):
    """Soundness of a restriction list by the reproduction argument: every
    assignment is matched, on the shared inputs and on the exposed signals,
    by an assignment inside some member of the list."""
    for assignment in range(1 << nvars):
        vals = eval_window(gates, nvars, assignment)
        target = tuple(vals[i] for i in exposed)
        ok = False
        for member in members:
            for other in range(1 << nvars):
                if any(((other >> i) & 1) != val for i, val in member.items()):
                    continue
                if any(((other >> i) & 1) != ((assignment >> i) & 1) for i in shared):
                    continue
                vals2 = eval_window(gates, nvars, other)
                if tuple(vals2[i] for i in exposed) == target:
                    ok = True
                    break
            if ok:
                break
        if not ok:
            return False
    return True


AND_GATE = 8  # the function u AND v


def knot_configs():
    """The four knot lists of the knot-savings lemma, as windows."""
    out = []
    for npend in (0, 1, 2):
        for fB in AND_TYPE:
            cB = control_first(fB)
            kappa = tv(fB, cB, 0)
            pend = [f for f in AND_TYPE if control_first(f) != kappa]
            for fP in (pend if npend else [AND_TYPE[0]]):
                # (K1): inputs x,y,w,z1,z2
                nv = 3 + npend
                gates = [(AND_GATE, 0, 1), (fB, 0, 2)]
                exposed = [nv + 0]
                for t in range(npend):
                    gates.append((fP, nv + 1, 3 + t))
                    exposed.append(nv + 2 + t)
                out.append(("K1", nv, gates, exposed, [1, 2],
                            [{1: 1}, {1: 0, 0: cB}]))
                # (K4): C = C(y, B) with c_C(y) = 0
                for fC in AND_TYPE:
                    if control_first(fC) != 0:
                        continue
                    gates4 = [(AND_GATE, 0, 1), (fB, 0, 2), (fC, 1, nv + 1)]
                    exposed4 = [nv + 0, nv + 2]
                    for t in range(npend):
                        gates4.append((fP, nv + 1, 3 + t))
                        exposed4.append(nv + 3 + t)
                    out.append(("K4", nv, gates4, exposed4, [2],
                                [{1: 1}, {1: 0, 0: cB}]))
                if cB == 0:
                    # (K2): C = y + B + gamma
                    for gamma in (0, 1):
                        fC = 9 if gamma else 6
                        gates2 = [(AND_GATE, 0, 1), (fB, 0, 2), (fC, 1, nv + 1)]
                        exposed2 = [nv + 0, nv + 2]
                        for t in range(npend):
                            gates2.append((fP, nv + 1, 3 + t))
                            exposed2.append(nv + 3 + t)
                        out.append(("K2", nv, gates2, exposed2, [2],
                                    [{0: 0}, {0: 1, 1: 1}]))
    # (K3): C = C(y,v) AND-type, B = B(x,C) with c_B(x) = 0
    for npend in (0, 1, 2):
        for fC in AND_TYPE:
            cC = control_first(fC)
            kappa = tv(fC, cC, 0)
            pend = [f for f in AND_TYPE if control_first(f) != kappa]
            for fP in (pend if npend else [AND_TYPE[0]]):
                for fB in AND_TYPE:
                    if control_first(fB) != 0:
                        continue
                    nv = 3 + npend
                    gates = [(AND_GATE, 0, 1), (fC, 1, 2), (fB, 0, nv + 1)]
                    exposed = [nv + 0, nv + 2]
                    for t in range(npend):
                        gates.append((fP, nv + 1, 3 + t))
                        exposed.append(nv + 3 + t)
                    out.append(("K3", nv, gates, exposed, [2],
                                [{0: 1}, {0: 0, 1: cC}]))
    return out


def section_f():
    print("[F] Finite lemmas by exhaustive truth tables")
    check(len(AND_TYPE) == 8 and len(XOR_TYPE) == 2 and len(DEGENERATE) == 6,
          "classification of B_2")
    for f in AND_TYPE:
        cu, cv = control_first(f), control_second(f)
        check(tv(f, cu, 0) == tv(f, cu, 1), "controlling value at the first pin")
        check(tv(f, 0, cv) == tv(f, 1, cv), "controlling value at the second pin")
        check(tv(f, cu ^ 1, 0) != tv(f, cu ^ 1, 1), "neutral value is a copy")
    for f in DEGENERATE:
        vals = set(as_function({(p, u): tv(f, p, u) for p in (0, 1) for u in (0, 1)}))
        const = len(vals) == 1
        copyp = all(tv(f, p, u) == tv(f, p, 0) for p in (0, 1) for u in (0, 1))
        copyu = all(tv(f, p, u) == tv(f, 0, u) for p in (0, 1) for u in (0, 1))
        check(const or copyp or copyu, "degenerate gates are constants or copies")
    # the escape lemma: the possible functions of a successor reading p
    for fG in AND_TYPE:
        cp = control_first(fG)
        comp = {}
        for p in (0, 1):
            for u in (0, 1):
                comp[(p, u)] = 1 if (p == (cp ^ 1) and u == control_second(fG)) else 0
        allowed = set()
        allowed.add(as_function({(p, u): 0 for p in (0, 1) for u in (0, 1)}))
        allowed.add(as_function({(p, u): 1 for p in (0, 1) for u in (0, 1)}))
        for sign in (0, 1):
            allowed.add(as_function({(p, u): p ^ sign for p in (0, 1) for u in (0, 1)}))
            allowed.add(as_function({(p, u): tv(fG, p, u) ^ sign
                                     for p in (0, 1) for u in (0, 1)}))
            allowed.add(as_function({(p, u): comp[(p, u)] ^ sign
                                     for p in (0, 1) for u in (0, 1)}))
        for fJ in range(16):
            for side in (True, False):
                got = as_function(composed(fJ, fG, side))
                check(got in allowed, "escape lemma case list")
                half = set(got[0:2]) if cp == 0 else set(got[2:4])
                check(len(half) == 1, "successor is constant on the controlling half")
                check(got not in (as_function({(p, u): p ^ u for p in (0, 1)
                                               for u in (0, 1)}),
                                  as_function({(p, u): p ^ u ^ 1 for p in (0, 1)
                                               for u in (0, 1)})),
                      "a successor reading a product pin is not XOR-type")
    # the guarded shared-parent rule: J' is always one B_2 gate on (p, u)
    for fG in range(16):
        for fJ in range(16):
            for side in (True, False):
                got = as_function(composed(fJ, fG, side))
                table = {}
                for p in (0, 1):
                    for u in (0, 1):
                        table[(p, u)] = got[2 * p + u]
                code = sum(table[(p, u)] << (2 * p + u) for p in (0, 1) for u in (0, 1))
                check(0 <= code < 16, "shared parent recomputed by one gate")
                if fG in XOR_TYPE and fJ not in DEGENERATE:
                    check(code not in XOR_TYPE,
                          "XOR-type parent: a non-degenerate successor"
                          " does not stay XOR-type")
                if fG in XOR_TYPE and code in XOR_TYPE:
                    check(fJ in DEGENERATE,
                          "only a signed copy of an XOR-type parent stays XOR-type")
    # the three-gate collapse
    collapses = 0
    for f1 in AND_TYPE:
        for f2 in AND_TYPE:
            if control_first(f1) != control_first(f2):
                continue
            kappa = control_first(f1)
            for fS in range(16):
                c0 = None
                ok = True
                hfun = {}
                for u1 in (0, 1):
                    for u2 in (0, 1):
                        g1 = tv(f1, kappa, u1)
                        g2 = tv(f2, kappa, u2)
                        val = tv(fS, g1, g2)
                        if c0 is None:
                            c0 = val
                        elif val != c0:
                            ok = False
                for u1 in (0, 1):
                    for u2 in (0, 1):
                        g1 = tv(f1, kappa ^ 1, u1)
                        g2 = tv(f2, kappa ^ 1, u2)
                        hfun[(u1, u2)] = tv(fS, g1, g2) ^ c0
                check(ok, "S is constant on the controlling half")
                code = sum(hfun[(u1, u2)] << (2 * u1 + u2)
                           for u1 in (0, 1) for u2 in (0, 1))
                check(code in AND_TYPE or code in DEGENERATE or code in XOR_TYPE,
                      "the collapsed function is a B_2 gate")
                for K in (0, 1):
                    for u1 in (0, 1):
                        for u2 in (0, 1):
                            g1 = tv(f1, K, u1)
                            g2 = tv(f2, K, u2)
                            direct = tv(fS, g1, g2)
                            rebuilt = c0 ^ ((1 if K == (kappa ^ 1) else 0)
                                            & hfun[(u1, u2)])
                            check(direct == rebuilt, "collapse rebuild")
                collapses += 1
    # enabled-value substitution
    for f in AND_TYPE:
        alpha = control_first(f)
        for rest in range(4):
            for y in (0, 1):
                for u1 in (0, 1):
                    for u2 in (0, 1):
                        uval = y ^ (u1 if rest & 1 else 0) ^ (u2 if rest & 2 else 0)
                        subst = (alpha ^ 1) ^ (u1 if rest & 1 else 0) \
                            ^ (u2 if rest & 2 else 0)
                        check(tv(f, y, uval) == tv(f, y, subst),
                              "enabled-value substitution")
    # the support guard
    for f in AND_TYPE:
        nu = control_first(f) ^ 1
        for supT in range(1, 8):
            for supU in range(1, 8):
                if supT & supU != supT or supT == supU:
                    continue
                for x in range(8):
                    tval = parity(supT & x)
                    uval = parity(supU & x)
                    newu = parity((supU ^ supT) & x) ^ nu
                    check(tv(f, tval, uval) == tv(f, tval, newu), "support guard")
    # the representatives lemma
    vals = set()
    for x in (0, 1):
        for y in (0, 1):
            vals.add((x & y, x ^ y))
    check(len(vals) == 3, "(xy, x+y) takes three values")
    reps = ((1, 1), (0, 1), (0, 0))
    for x in (0, 1):
        for y in (0, 1):
            check(any((rx & ry, rx ^ ry) == (x & y, x ^ y) for rx, ry in reps),
                  "the three representatives cover every class")
    for fB in range(16):
        vals = set()
        for x in (0, 1):
            for y in (0, 1):
                vals.add((x & y, tv(fB, x, y)))
        check(len(vals) <= 3, "(xy, B) takes at most three values")
    # the neutral-branch rescue
    rescues = 0
    for fG in AND_TYPE:
        for c in (0, 1):
            if control_first(fG) != c:
                continue
            for fE in AND_TYPE:
                reached = set()
                for vval in (0, 1):
                    gval = tv(fG, c ^ 1, vval)
                    reached.add(gval)
                check(reached == {0, 1}, "the neutral branch is a copy of V")
                cg = control_first(fE)
                for zval in (0, 1):
                    check(tv(fE, cg, zval) == tv(fE, cg, 0),
                          "the escape is constant on its controlling value")
                check(cg in reached, "the rescue member exists")
                rescues += 1
    note("classification, escapes, shared parents, %d collapses, enabled"
         " substitution, the support guard and %d rescue pairs verified"
         % (collapses, rescues))
    # the saving lists of the knot lemma and of the no-shared-input lemma
    cfgs = knot_configs()
    for label, nv, gates, exposed, shared, members in cfgs:
        check(reproduction_sound(nv, gates, exposed, shared, members),
              "saving list %s is sound" % label)
        wt = sum(Fraction(1, ipow(2, len(m))) for m in members)
        check(wt == Fraction(3, 4), "saving list %s has weight 3/4" % label)
    note("%d knot configurations (all polarities, up to two pendants):"
         " every list reproduces every exposed signal" % len(cfgs))
    noshare = 0
    for fA2 in AND_TYPE:
        cA2 = control_second(fA2)
        gates = [(AND_GATE, 0, 1), (fA2, 0, 2)]
        members = [{1: 1}, {1: 0, 2: cA2 ^ 1}, {1: 0, 2: cA2, 0: 0}]
        check(reproduction_sound(3, gates, [3, 4], [1, 2], members),
              "the no-shared-input list is sound")
        wt = sum(Fraction(1, ipow(2, len(m))) for m in members)
        check(wt == Fraction(7, 8), "the no-shared-input list has weight 7/8")
        noshare += 1
    # the final configuration of Case I.3: the majority list
    i3 = 0
    for b in (0, 1):
        fB = sum(((x & (w ^ b)) << (2 * x + w)) for x in (0, 1) for w in (0, 1))
        for fS in AND_TYPE:
            sigma = control_first(fS)
            if tv(fS, 0, 0) != tv(fS, sigma, 0):
                continue
            for fP in AND_TYPE:
                if control_first(fP) == 0:
                    continue
                gates = [(AND_GATE, 0, 1), (fB, 0, 2), (fS, 4, 5), (fP, 5, 3)]
                check(reproduction_sound(4, gates, [6, 7], [1, 2],
                                         [{1: sigma ^ 1}, {1: sigma, 0: 0}]),
                      "the majority list of the final configuration is sound")
                i3 += 1
    for fS in AND_TYPE:
        if tv(fS, 0, 0) == tv(fS, control_first(fS), 0):
            continue
        for bval in (0, 1):
            check(tv(fS, 0, 0) != tv(fS, 1, bval),
                  "the minority case forces both values of S")
    note("%d no-shared-input polarities and %d majority configurations are sound;"
         " the minority case forces both values of the consumer" % (noshare, i3))
    # the counterexample after the knot lemma
    sat_full, sat_list = 0, 0
    for assignment in range(8):
        x, y, w = assignment & 1, (assignment >> 1) & 1, (assignment >> 2) & 1
        Aval = x & y
        Bval = x & w
        Cval = y ^ Bval
        outv = (1 ^ Aval) & Bval & Cval
        if outv:
            sat_full += 1
            check((x, y, w) == (1, 0, 1), "the counterexample witness is unique")
        if outv and (x == 0 or (x == 1 and y == 1)):
            sat_list += 1
    check(sat_full == 1 and sat_list == 0,
          "dropping a hypothesis makes the list unsound")
    note("the counterexample has the single witness (x,y,w) = (1,0,1),"
         " which the list of the knot lemma misses")
    # the non-parsimonious example
    wit = []
    for assignment in range(8):
        x, y, t = assignment & 1, (assignment >> 1) & 1, (assignment >> 2) & 1
        Aval = x & y
        Cval = y ^ t
        Bval = x ^ Cval
        if (1 ^ Aval) & Bval:
            wit.append((x, y, t))
    check(len(wit) == 3, "the example has three witnesses")
    check(sorted(wit) == [(0, 0, 1), (0, 1, 0), (1, 0, 0)], "the three witnesses")
    kept = 0
    for x, y in ((1, 1), (0, 1), (0, 0)):
        for t in (0, 1):
            Aval = x & y
            Cval = y ^ t
            Bval = x ^ Cval
            if (1 ^ Aval) & Bval:
                kept += 1
    check(kept == 2, "the representative saving keeps two of the three witnesses")
    note("the representative saving is sound but not parsimonious: 3 witnesses"
         " become 2, so the counter may only be used at the root")


# ---------------------------------------------------------------------------
# Section G. Circuit simulations that assume no structural lemma.
# ---------------------------------------------------------------------------
# A circuit is a list of nodes: ("in",) for an input and ("g", f, a, b) for a
# gate whose operands are the earlier nodes a and b.  One node is the output.
# Nothing below uses the protection lemma, the escape lemma or the ledger:
# constants are propagated, gates are simplified, and the conclusions of the
# lemmas are tested on the resulting graphs.


def pin0_negate(f):
    return ((f & 3) << 2) | ((f >> 2) & 3)


def pin1_negate(f):
    return ((f & 5) << 1) | ((f >> 1) & 5)


def reduce_table(f, n0, n1):
    g = f
    if n0:
        g = pin0_negate(g)
    if n1:
        g = pin1_negate(g)
    return g


def analyze(nodes, out, fixed=None, forced=None, subst=None):
    """Propagate constants and degenerate gates.  Returns the status of every
    node -- ("c", bit) or ("s", ref, negated) -- and the reduced tables."""
    fixed = fixed or {}
    forced = forced or {}
    subst = subst or {}
    status = []
    tables = {}
    for idx, node in enumerate(nodes):
        if idx in subst:
            status.append(subst[idx])
            continue
        if idx in forced:
            status.append(("c", forced[idx]))
            continue
        if node[0] == "in":
            if idx in fixed:
                status.append(("c", fixed[idx]))
            else:
                status.append(("s", idx, 0))
            continue
        f, a, b = node[1], node[2], node[3]
        sa, sb = status[a], status[b]
        if sa[0] == "c" and sb[0] == "c":
            status.append(("c", tv(f, sa[1], sb[1])))
            continue
        if sa[0] == "c":
            v0, v1 = tv(f, sa[1], 0 ^ sb[2]), tv(f, sa[1], 1 ^ sb[2])
            if v0 == v1:
                status.append(("c", v0))
            else:
                status.append(("s", sb[1], v0))
            continue
        if sb[0] == "c":
            v0, v1 = tv(f, 0 ^ sa[2], sb[1]), tv(f, 1 ^ sa[2], sb[1])
            if v0 == v1:
                status.append(("c", v0))
            else:
                status.append(("s", sa[1], v0))
            continue
        g = reduce_table(f, sa[2], sb[2])
        r0, r1 = sa[1], sb[1]
        if r0 == r1:
            v0, v1 = tv(g, 0, 0), tv(g, 1, 1)
            if v0 == v1:
                status.append(("c", v0))
            else:
                status.append(("s", r0, v0))
            continue
        const = len(set((tv(g, 0, 0), tv(g, 0, 1), tv(g, 1, 0), tv(g, 1, 1))))
        if const == 1:
            status.append(("c", tv(g, 0, 0)))
            continue
        if tv(g, 0, 0) == tv(g, 0, 1) and tv(g, 1, 0) == tv(g, 1, 1):
            status.append(("s", r0, tv(g, 0, 0)))
            continue
        if tv(g, 0, 0) == tv(g, 1, 0) and tv(g, 0, 1) == tv(g, 1, 1):
            status.append(("s", r1, tv(g, 0, 0)))
            continue
        tables[idx] = (g, r0, r1)
        status.append(("s", idx, 0))
    return status, tables


def live_graph(nodes, out, status, tables):
    """The alive gates, their operands and the consumer multiset."""
    alive = [idx for idx in tables]
    reach = set()
    stack = []
    so = status[out]
    if so[0] == "s":
        stack.append(so[1])
    while stack:
        idx = stack.pop()
        if idx in reach:
            continue
        reach.add(idx)
        if idx in tables:
            _, r0, r1 = tables[idx]
            stack.append(r0)
            stack.append(r1)
    alive = [idx for idx in alive if idx in reach]
    consumers = {}
    for idx in alive:
        _, r0, r1 = tables[idx]
        for r in (r0, r1):
            consumers.setdefault(r, set()).add(idx)
    if so[0] == "s":
        consumers.setdefault(so[1], set()).add("out")
    return alive, consumers, reach


def eval_all(nodes, out, inputs):
    """Bit-parallel evaluation: bit number `assignment` of the returned int."""
    total = 1 << len(inputs)
    mask = (1 << total) - 1
    vals = {}
    for idx, node in enumerate(nodes):
        if node[0] == "in":
            vals[idx] = 0
    for pos, idx in enumerate(inputs):
        word = 0
        a = 0
        while a < total:
            if (a >> pos) & 1:
                word |= 1 << a
            a += 1
        vals[idx] = word
    for idx, node in enumerate(nodes):
        if node[0] == "in":
            continue
        f, a, b = node[1], node[2], node[3]
        va, vb = vals[a], vals[b]
        res = 0
        if tv(f, 0, 0):
            res |= (~va) & (~vb)
        if tv(f, 0, 1):
            res |= (~va) & vb
        if tv(f, 1, 0):
            res |= va & (~vb)
        if tv(f, 1, 1):
            res |= va & vb
        vals[idx] = res & mask
    return vals


def satisfiable(nodes, out, inputs):
    return eval_all(nodes, out, inputs)[out] != 0


def rebuild(nodes, out, status, tables):
    """Build the reduced circuit from the alive gates."""
    alive, consumers, reach = live_graph(nodes, out, status, tables)
    order = sorted(alive)
    newidx = {}
    newnodes = []
    srcinputs = []
    for idx in sorted(reach):
        if idx not in tables:
            newidx[idx] = len(newnodes)
            newnodes.append(("in",))
            srcinputs.append(idx)
    for idx in order:
        g, r0, r1 = tables[idx]
        newidx[idx] = len(newnodes)
        newnodes.append(("g", g, newidx[r0], newidx[r1]))
    so = status[out]
    if so[0] == "c":
        newnodes.append(("in",))
        anchor = len(newnodes) - 1
        newnodes.append(("g", 15 if so[1] else 0, anchor, anchor))
        return newnodes, len(newnodes) - 1, srcinputs
    newout = newidx[so[1]]
    if so[2]:
        newnodes.append(("g", 3, newout, newout))
        newout = len(newnodes) - 1
    return newnodes, newout, srcinputs


def duplicate_pair(nodes, tables, alive):
    """Two alive gates with the same operands computing the same function up
    to output negation."""
    seen = {}
    for idx in sorted(alive):
        g, r0, r1 = tables[idx]
        key = (r0, r1, min(g, g ^ 15))
        key2 = (r1, r0, min(transpose(g), transpose(g) ^ 15))
        if key in seen or key2 in seen:
            return True
        seen[key] = idx
        seen[key2] = idx
    return False


def transpose(f):
    out = 0
    for u in (0, 1):
        for v in (0, 1):
            if tv(f, v, u):
                out |= 1 << (2 * u + v)
    return out


def degrees(nodes, tables, alive, consumers):
    deg = {}
    for idx, node in enumerate(nodes):
        if node[0] == "in":
            deg[idx] = len(consumers.get(idx, ()))
    return deg


def pending_cleanup(nodes, status, tables, out):
    """Detectors for cleanup rules on the reduced graph.  Returns a label or
    None.  Dead-code and constant folding are already done by `analyze`."""
    alive, consumers, reach = live_graph(nodes, out, status, tables)
    if duplicate_pair(nodes, tables, alive):
        return "duplicate gates"
    deg = degrees(nodes, tables, alive, consumers)
    for idx in alive:
        g, r0, r1 = tables[idx]
        if r0 == r1:
            return "a gate reads one signal twice"
        for r, other in ((r0, r1), (r1, r0)):
            if r in deg and deg[r] == 1:
                if g in XOR_TYPE:
                    return "an XOR-type gate reads a private input"
                if other in deg:
                    return "a product reads a private input and an input"
    for idx in alive:
        gj, r0, r1 = tables[idx]
        for r, other in ((r0, r1), (r1, r0)):
            if r not in tables:
                continue
            gg, p0, p1 = tables[r]
            if other not in (p0, p1):
                continue
            jprime = 0
            for pv in (0, 1):
                for uv in (0, 1):
                    gval = tv(gg, pv, uv) if p0 == other else tv(gg, uv, pv)
                    val = tv(gj, pv, gval) if r == r1 else tv(gj, gval, pv)
                    if val:
                        jprime |= 1 << (2 * pv + uv)
            gnorm = gg if p0 == other else transpose(gg)
            if len(consumers.get(r, ())) == 1:
                return "a shared parent of fan-out one"
            if jprime in DEGENERATE:
                return "a shared parent with a degenerate successor"
            if jprime == gnorm or jprime == (gnorm ^ 15):
                return "a successor recomputing its shared parent"
    return None


def random_dag(rng, nin, ngates):
    nodes = [("in",) for _ in range(nin)]
    for _ in range(ngates):
        a = rng.below(len(nodes))
        b = rng.below(len(nodes))
        if a == b:
            b = (b + 1) % len(nodes)
        f = rng.below(16)
        nodes.append(("g", f, a, b))
    return nodes, len(nodes) - 1


def full_cleanup(nodes, out, limit=40):
    """Apply (C1), (C2) and (C3) until nothing changes.  Returns the reduced
    circuit, its input nodes, and the number of private-XOR absorptions."""
    absorbed = 0
    for _ in range(limit):
        status, tables = analyze(nodes, out)
        alive, consumers, reach = live_graph(nodes, out, status, tables)
        nodes, out, srcinputs = rebuild(nodes, out, status, tables)
        status, tables = analyze(nodes, out)
        alive, consumers, reach = live_graph(nodes, out, status, tables)
        inputs = [i for i, nd in enumerate(nodes) if nd[0] == "in" and i in reach]
        deg = {i: len(consumers.get(i, ())) for i in inputs}
        target = None
        for idx in sorted(alive):
            g, r0, r1 = tables[idx]
            if g in XOR_TYPE and ((deg.get(r0) == 1) or (deg.get(r1) == 1)):
                target = idx
                break
        if target is None:
            return nodes, out, inputs, absorbed
        # private-XOR absorption: the gate becomes a fresh input and the
        # private input loses its only consumer, hence disappears with (C1)
        absorbed += 1
        newnodes = list(nodes)
        newnodes[target] = ("in",)
        nodes = newnodes
        status, tables = analyze(nodes, out)
        nodes, out, srcinputs = rebuild(nodes, out, status, tables)
    return nodes, out, [i for i, nd in enumerate(nodes) if nd[0] == "in"], absorbed


def build_case1c(rng, r):
    """A configuration of the composite-move setting: a parity K of r products
    of fan-out two, with branching XOR consumers (the candidates) below K, two
    successors of K and, for each product-type successor, an escape that reads
    a private input."""
    nodes = []

    def add_in():
        nodes.append(("in",))
        return len(nodes) - 1

    def add_g(f, a, b):
        nodes.append(("g", f, a, b))
        return len(nodes) - 1

    xs, ys = [], []
    for _ in range(r):
        xs.append(add_in())
        ys.append(add_in())
    e0, e1 = add_in(), add_in()
    prods = [add_g(AND_GATE, xs[j], ys[j]) for j in range(r)]
    resid = prods[1]
    for j in range(2, r):
        resid = add_g(6, resid, prods[j])
    K = add_g(6, prods[0], resid)
    H0 = add_g(rng.choice(AND_TYPE + XOR_TYPE), e0, e1)
    f1 = rng.choice(XOR_TYPE) if rng.coin() else rng.choice(AND_TYPE)
    G1 = add_g(f1, K, H0)
    avail = [G1]
    cand = {}
    plan = []
    for j in range(1, r):
        plan.append((j, 0))
        plan.append((j, 1))
    plan.append((0, 0))
    plan.append((0, 1))
    for j, which in plan:
        src = ys[j] if which else xs[j]
        node = add_g(rng.choice(XOR_TYPE), src, rng.choice(avail))
        cand[(j, which)] = node
        avail.append(node)
    others = [cand[key] for key in sorted(cand) if key[0] != 0]
    f2 = rng.choice(AND_TYPE) if rng.coin(3, 4) else rng.choice(XOR_TYPE)
    pin2 = rng.choice(others) if (others and rng.coin(3, 4)) else rng.choice(avail)
    G2 = add_g(f2, K, pin2)
    escapes = {}
    for G, f in ((G1, f1), (G2, f2)):
        if f in AND_TYPE:
            z = add_in()
            escapes[G] = (add_g(rng.choice(AND_TYPE), G, z), z)
    hx = add_g(rng.choice(AND_TYPE + XOR_TYPE), e0, rng.choice(others))
    hy = add_g(rng.choice(AND_TYPE + XOR_TYPE), e1, rng.choice(others))
    sinks = [hx, hy]
    status, tables = analyze(nodes, len(nodes) - 1)
    counts = {}
    for idx in tables:
        _, r0, r1 = tables[idx]
        counts[r0] = counts.get(r0, 0) + 1
        counts[r1] = counts.get(r1, 0) + 1
    for key in sorted(cand):
        node = cand[key]
        while counts.get(node, 0) < 2:
            partner = rng.choice(sinks + others)
            if partner == node:
                partner = e0
            s = add_g(rng.choice(AND_TYPE + XOR_TYPE), node, partner)
            counts[node] = counts.get(node, 0) + 1
            counts[partner] = counts.get(partner, 0) + 1
            sinks.append(s)
    loose = [idx for idx in range(len(nodes))
             if nodes[idx][0] == "g" and counts.get(idx, 0) == 0]
    out = loose[0]
    for idx in loose[1:]:
        out = add_g(AND_GATE, out, idx)
    roles = {"xs": xs, "ys": ys, "prods": prods, "K": K, "G1": G1, "G2": G2,
             "f1": f1, "f2": f2, "escapes": escapes, "cand": cand,
             "resid": resid, "inputs": [i for i, nd in enumerate(nodes)
                                        if nd[0] == "in"]}
    return nodes, out, roles


def rescue_is_sound(nodes, out, roles, Gnode, Vnode, cctrl):
    """Brute-force soundness and weight of the saving list produced by the
    neutral-branch rescue at the pair {x_0 = 1, K = c}, {x_0 = 1, K = c+1}."""
    inputs = roles["inputs"]
    vals = eval_all(nodes, out, inputs)
    x0, K = roles["xs"][0], roles["K"]
    Enode, znode = roles["escapes"][Gnode]
    cE = control_first(nodes[Enode][1])
    sign = None
    for a in range(1 << len(inputs)):
        if ((vals[x0] >> a) & 1) == 1 and ((vals[K] >> a) & 1) == (cctrl ^ 1):
            s = ((vals[Gnode] >> a) & 1) ^ ((vals[Vnode] >> a) & 1)
            if sign is None:
                sign = s
            elif sign != s:
                return False, "the neutral branch is not a copy of the candidate"
    if sign is None:
        return False, "the neutral branch is empty"
    beta_star = cE ^ sign
    bit = 1 << inputs.index(znode)
    dropped = 0
    sat_any, sat_covered = False, False
    for a in range(1 << len(inputs)):
        xv = (vals[x0] >> a) & 1
        kv = (vals[K] >> a) & 1
        vv = (vals[Vnode] >> a) & 1
        zv = (vals[znode] >> a) & 1
        inside = (xv == 1 and kv == (cctrl ^ 1) and vv == beta_star and zv == 1)
        if inside:
            # the member the list drops: the private input must be unused there,
            # so flipping it changes neither the output nor the conditions
            dropped += 1
            other = a ^ bit
            if ((vals[out] >> a) & 1) != ((vals[out] >> other) & 1):
                return False, 0, "the dropped member changes the output"
            if ((vals[K] >> a) & 1) != ((vals[K] >> other) & 1):
                return False, 0, "flipping the private input moves the parity"
            if ((vals[Vnode] >> a) & 1) != ((vals[Vnode] >> other) & 1):
                return False, 0, "flipping the private input moves the candidate"
        if (vals[out] >> a) & 1:
            sat_any = True
            if not inside:
                sat_covered = True
    if sat_any and not sat_covered:
        return False, dropped, "the rescue list loses every witness"
    return True, dropped, "ok"


def kstep_outcome(nodes, out, roles, c):
    """The outcome {x_0 = 1, K = c} of the composite move, by substitution and
    constant propagation."""
    x0, y0, K, resid = roles["xs"][0], roles["ys"][0], roles["K"], roles["resid"]
    fixed = {x0: 1}
    forced = {K: c}
    pre, pretab = analyze(nodes, out, fixed=fixed, forced=forced)
    sr = pre[resid]
    if sr[0] == "c":
        subst = {y0: ("c", sr[1] ^ c)}
    else:
        subst = {y0: ("s", sr[1], sr[2] ^ c)}
    return analyze(nodes, out, fixed=fixed, forced=forced, subst=subst)


def section_g():
    print("[G] Circuit simulations (no structural lemma assumed)")
    rng = Rng(5150607)
    # 1. random circuits: cleanup preserves satisfiability and forces every
    #    reader of a private input to be product-type
    kept = 0
    for trial in range(120):
        nin = 3 + (trial % 4)
        nodes, out = random_dag(rng, nin, 4 + (trial % 6))
        inputs = [i for i, nd in enumerate(nodes) if nd[0] == "in"]
        before = satisfiable(nodes, out, inputs)
        nodes2, out2, inputs2, absorbed = full_cleanup(nodes, out)
        after = satisfiable(nodes2, out2, inputs2)
        check(before == after, "cleanup preserves satisfiability")
        status, tables = analyze(nodes2, out2)
        alive, consumers, reach = live_graph(nodes2, out2, status, tables)
        deg = {i: len(consumers.get(i, ())) for i, nd in enumerate(nodes2)
               if nd[0] == "in"}
        for idx in alive:
            g, r0, r1 = tables[idx]
            for r, other in ((r0, r1), (r1, r0)):
                if deg.get(r) == 1:
                    check(g in AND_TYPE, "a reader of a private input is"
                          " product-type")
        kept += 1
    note("%d random circuits: cleanup preserves satisfiability and every"
         " reader of a private input is product-type" % kept)
    # 2. deliberate XOR-type readers of private inputs are absorbed
    absorbed_total = 0
    for trial in range(60):
        nodes, out = random_dag(rng, 3 + (trial % 3), 3 + (trial % 4))
        base = len(nodes)
        z = len(nodes)
        nodes = nodes + [("in",)]
        target = rng.below(base)
        nodes = nodes + [("g", rng.choice(XOR_TYPE), z, target)]
        nodes = nodes + [("g", AND_GATE, out, len(nodes) - 1)]
        out = len(nodes) - 1
        inputs = [i for i, nd in enumerate(nodes) if nd[0] == "in"]
        before = satisfiable(nodes, out, inputs)
        nodes2, out2, inputs2, absorbed = full_cleanup(nodes, out)
        after = satisfiable(nodes2, out2, inputs2)
        check(before == after, "absorption preserves satisfiability")
        status, tables = analyze(nodes2, out2)
        alive, consumers, reach = live_graph(nodes2, out2, status, tables)
        deg = {i: len(consumers.get(i, ())) for i, nd in enumerate(nodes2)
               if nd[0] == "in"}
        for idx in alive:
            g, r0, r1 = tables[idx]
            check(not (g in XOR_TYPE and (deg.get(r0) == 1 or deg.get(r1) == 1)),
                  "no XOR-type gate reads a private input after cleanup")
        absorbed_total += absorbed
    check(absorbed_total > 0, "private-XOR absorption really fires")
    note("60 circuits with planted XOR-type readers of private inputs:"
         " %d absorptions, none surviving" % absorbed_total)
    # 3. the K-step of the composite move on reduced configurations
    tally = {"kept": 0, "cleanup": 0, "rescue": 0, "terminal": 0, "dropped": 0}
    configs = 0
    for trial in range(700):
        rng2 = Rng(8191 * trial + 2027)
        r = 2 + (trial % 2)
        nodes, out, roles = build_case1c(rng2, r)
        status, tables = analyze(nodes, out)
        if pending_cleanup(nodes, status, tables, out) is not None:
            continue
        alive0, consumers0, reach0 = live_graph(nodes, out, status, tables)
        K, G1, G2 = roles["K"], roles["G1"], roles["G2"]
        if len(consumers0.get(K, ())) != 2:
            continue
        cands = [roles["cand"][key] for key in roles["cand"] if key[0] != 0]
        desig = {}
        for key in roles["cand"]:
            if key[0] != 0:
                desig[roles["cand"][key]] = (roles["ys"][key[0]] if key[1]
                                             else roles["xs"][key[0]])
        if any(v not in alive0 for v in cands):
            continue
        configs += 1
        for c in (0, 1):
            st, tb = kstep_outcome(nodes, out, roles, c)
            alive, consumers, reach = live_graph(nodes, out, st, tb)
            counted = set([roles["prods"][0], roles["cand"][(0, 0)], K, G1, G2])
            for G, f in ((G1, roles["f1"]), (G2, roles["f2"])):
                if f in AND_TYPE and control_first(f) == c and G in roles["escapes"]:
                    counted.add(roles["escapes"][G][0])
            gone = set(alive0) - set(alive)
            extra = gone - counted
            if extra:
                tally["cleanup"] += 1
                continue
            if pending_cleanup(nodes, st, tb, out) is not None:
                tally["cleanup"] += 1
                continue
            so = st[out]
            decided = False
            for V in cands:
                if so[0] == "c" or (so[0] == "s" and so[1] == V
                                    and len(consumers.get(V, ())) == 1):
                    decided = True
            if decided:
                tally["terminal"] += 1
                continue
            for V in cands:
                v = desig[V]
                good = (V in alive and tb[V][0] in XOR_TYPE
                        and v in tb[V][1:3]
                        and len(consumers.get(V, ())) >= 2)
                if good:
                    tally["kept"] += 1
                    continue
                found = False
                for G, f in ((G1, roles["f1"]), (G2, roles["f2"])):
                    if f not in AND_TYPE or control_first(f) != c:
                        continue
                    if G not in roles["escapes"]:
                        continue
                    if V not in (nodes[G][2], nodes[G][3]):
                        continue
                    ok, dropped, why = rescue_is_sound(nodes, out, roles, G, V, c)
                    check(ok, "the rescue saving list is sound (%s)" % why)
                    found = True
                    tally["rescue"] += 1
                    if dropped:
                        tally["dropped"] += 1
                check(found, "a lost candidate use is covered by a rescue")
    check(configs > 0, "some configurations are reduced")
    check(tally["kept"] > 0, "candidates are kept in continuing outcomes")
    check(tally["rescue"] > 0, "the rescue really fires")
    check(tally["dropped"] > 0, "the dropped member of a rescue is nonempty")
    note("%d reduced configurations, %d candidate outcomes kept, %d rescues"
         " (%d with a nonempty dropped member, every one brute-force verified),"
         " %d cleanup credits, %d decided"
         % (configs, tally["kept"], tally["rescue"], tally["dropped"],
            tally["cleanup"], tally["terminal"]))


# ---------------------------------------------------------------------------
# Main.
# ---------------------------------------------------------------------------

def main():
    start = time.perf_counter_ns()
    print("Verification of the exact-algorithm monograph")
    print("  (a) arbitrary-depth polynomial-space exact counting;")
    print("  (b) the full binary basis past 1291/416 and 52534693789/16640000000.")
    print("")
    section_a()
    section_b()
    section_c()
    section_d()
    section_e()
    section_f()
    section_g()
    elapsed = (time.perf_counter_ns() - start) // 1000000
    print("")
    print("checks performed: %d" % CHECKS[0])
    print("elapsed: %d ms" % elapsed)
    if FAILURES:
        print("FAILED (%d):" % len(FAILURES))
        for item in FAILURES[:40]:
            print("  " + item)
        return 1
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
