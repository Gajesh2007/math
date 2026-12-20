"""verify.py -- exact verification script for the monograph

    Parity Obstructions and Duality Ceilings for Kernel-Star Fano Designs on M3(F3),
    and All-Architecture Affine and Merged-Gadget Lower Bounds on 26 Ternary Projections

Run:    python3 -B -W error verify.py

The script uses only the Python standard library.  All arithmetic is exact: int,
bool, fractions.Fraction, and elements a + b sqrt2 of Q(sqrt2) stored as pairs of
Fractions; the sign of a + b sqrt2 + c sqrt3 is decided by comparing squares of
rationals.  The finite fields F_2, F_3, F_4, F_8, F_16 and F_64 are realised on
small integers (carry-less multiplication for the binary fields).

Before anything else the script audits its own source text and syntax tree.  It
rejects floating-point and complex literals, the true-division, floor-division and
power operators, the names float, complex, round, pow, eval, exec, compile and
__import__, every import outside a small whitelist, and, as plain text, the slash
character, the double-star pair and the backslash.

The exit status is 0, and the last line printed is ALL CHECKS PASSED, exactly when
every check passes.  Section tags [0], [I.1], ..., [II.8] are the tags used in the
Verification section of the paper.
"""

import ast
import sys
from fractions import Fraction
from itertools import combinations, product
from collections import Counter

Fr = Fraction
NCHECK = [0]
FAILS = []


def ok(cond, msg):
    NCHECK[0] += 1
    if not cond:
        FAILS.append(msg)
        if len(FAILS) <= 25:
            print("   CHECK FAILED: " + msg)
            sys.stdout.flush()


def say(msg):
    print(msg)
    sys.stdout.flush()


def section(title):
    say("")
    say("== " + title)


SECTION_COUNTS = []


def mark(tag):
    SECTION_COUNTS.append((tag, NCHECK[0]))


# ===========================================================================
# [0] self-audit of this file (zero floats)
# ===========================================================================

ALLOWED_FROM = {
    "fractions": {"Fraction"},
    "itertools": {"combinations", "product"},
    "collections": {"Counter"},
}
ALLOWED_PLAIN = {"ast", "sys"}
FORBIDDEN_NAMES = {"float", "complex", "round", "pow", "eval", "exec", "compile", "__import__"}


def self_audit():
    section("[0] self-audit of the source (zero-float discipline)")
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    ok(chr(47) not in src, "the slash character does not occur anywhere in the source")
    ok(chr(42) + chr(42) not in src, "the double-star pair does not occur anywhere in the source")
    ok(chr(92) not in src, "the backslash does not occur anywhere in the source")
    tree = ast.parse(src)
    banned_ops = (ast.Div, ast.FloorDiv, ast.Pow)
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant):
            ok(type(node.value).__name__ not in ("float", "complex"),
               "floating or complex literal at line %d" % getattr(node, "lineno", -1))
        if isinstance(node, (ast.BinOp, ast.AugAssign)):
            ok(not isinstance(node.op, banned_ops), "banned arithmetic operator at line %d" % node.lineno)
        if isinstance(node, ast.Name):
            ok(node.id not in FORBIDDEN_NAMES, "forbidden name %s at line %d" % (node.id, node.lineno))
        if isinstance(node, ast.Attribute):
            ok(node.attr not in FORBIDDEN_NAMES, "forbidden attribute %s at line %d" % (node.attr, node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                ok(alias.name in ALLOWED_PLAIN, "forbidden import %s" % alias.name)
        if isinstance(node, ast.ImportFrom):
            ok(node.module in ALLOWED_FROM, "forbidden import from %s" % node.module)
            for alias in node.names:
                ok(alias.name in ALLOWED_FROM.get(node.module, set()),
                   "forbidden name %s from %s" % (alias.name, node.module))
    # no top-level name may be defined twice (guards against silent redefinition)
    top = Counter()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            top[node.name] += 1
        elif isinstance(node, ast.Assign):
            for t in node.targets:
                if isinstance(t, ast.Name):
                    top[t.id] += 1
    ok(all(c == 1 for c in top.values()), "top-level names defined once: %r" % [k for k, c in top.items() if c > 1])
    say("   %d syntax nodes; no floats, no slash, no double star, no backslash, no division or power"
        " operators, restricted imports, %d top-level names each defined once" % (nodes, len(top)))


# ===========================================================================
# exact helpers
# ===========================================================================

def ipow(base, e):
    r = 1
    for _ in range(e):
        r *= base
    return r


def ceil_log2(n):
    """least c >= 0 with 2^c >= n (n >= 1)"""
    return (n - 1).bit_length()


def popcount(x):
    return bin(x).count("1")


def isqrt_int(n):
    """floor of the square root of an integer n >= 0 (Newton iteration, integers only)"""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + divmod(n, x)[0]) >> 1
        if y >= x:
            return x
        x = y


def fdiv(x, y):
    """exact quotient of rationals without the division operator"""
    y = Fr(y)
    return Fr(x) * Fr(y.denominator, y.numerator)


def binomial_rows(nmax):
    """Pascal rows 0..nmax (additions only)"""
    rows = [[1]]
    for n in range(1, nmax + 1):
        prev = rows[-1]
        rows.append([1] + [prev[i] + prev[i + 1] for i in range(len(prev) - 1)] + [1])
    return rows


# elements a + b sqrt2 of Q(sqrt2) as pairs of Fractions
def r2(a, b=0):
    return (Fr(a), Fr(b))


def r2add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def r2sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def r2mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def r2scale(k, x):
    return (k * x[0], k * x[1])


def r2sign(x):
    a, b = x
    if a >= 0 and b >= 0:
        return 0 if (a == 0 and b == 0) else 1
    if a <= 0 and b <= 0:
        return -1
    if a > 0:      # b < 0: compare a^2 with 2 b^2
        return 1 if a * a > 2 * b * b else (-1 if a * a < 2 * b * b else 0)
    return 1 if 2 * b * b > a * a else (-1 if 2 * b * b < a * a else 0)


def r2lt(x, y):
    return r2sign(r2sub(y, x)) > 0


def r2le(x, y):
    return r2sign(r2sub(y, x)) >= 0


def sign3(a, b, c):
    """exact sign of a + b sqrt2 + c sqrt3 for rationals a, b, c"""
    u = r2(a, b)
    su = r2sign(u)
    c = Fr(c)
    sv = 1 if c > 0 else (-1 if c < 0 else 0)
    if su == 0:
        return sv
    if sv == 0 or su == sv:
        return su
    usq = (u[0] * u[0] + 2 * u[1] * u[1], 2 * u[0] * u[1])
    dd = r2sign(r2sub(usq, r2(3 * c * c)))
    if dd > 0:
        return su
    if dd < 0:
        return sv
    return 0


def dec_surd(a, b, c, digits):
    """truncated decimal of a + b sqrt2 + c sqrt3 (integers a, b, c, result >= 0)"""
    scale = ipow(10, digits)

    def floor_mul(k, n):          # floor(k sqrt(n) scale) for integers k, n >= 0
        t = isqrt_int(n * k * k * scale * scale)
        if k >= 0:
            return t
        return -t if t * t == n * k * k * scale * scale else -t - 1
    lo = a * scale + floor_mul(b, 2) + floor_mul(c, 3)
    ip, fp = divmod(lo, scale)
    return "%d.%0*d" % (ip, digits, fp)


def dec_r2(x, digits):
    """truncated decimal of a nonnegative element of Q(sqrt2) with rational coordinates"""
    a, b = Fr(x[0]), Fr(x[1])
    den = a.denominator * b.denominator
    A = a.numerator * b.denominator
    B = b.numerator * a.denominator
    scale = ipow(10, digits)
    t = isqrt_int(2 * B * B * scale * scale)
    sb = t if B >= 0 else -t - 1
    tot = divmod(A * scale + sb, den)[0]
    ip, fp = divmod(tot, scale)
    return "%d.%0*d" % (ip, digits, fp)


def dec_fr(x, digits):
    """truncated decimal of a nonnegative rational"""
    x = Fr(x)
    scale = ipow(10, digits)
    ip, fp = divmod(divmod(x.numerator * scale, x.denominator)[0], scale)
    return "%d.%0*d" % (ip, digits, fp)


# ---------------------------------------------------------------------------
# linear algebra over F_2 (bitmask vectors) and over F_3 (integer lists)
# ---------------------------------------------------------------------------

def f2rank(rows):
    basis = {}
    r = 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            bv = basis.get(h)
            if bv is None:
                basis[h] = v
                r += 1
                break
            v ^= bv
    return r


def reduce_basis(vs):
    """reduced echelon basis (list of bitmasks) of the F_2-span of vs"""
    basis = []
    for v in vs:
        for p, bv in basis:
            if v >> p & 1:
                v ^= bv
        if v:
            p = v.bit_length() - 1
            nb = []
            for q, bv in basis:
                if bv >> p & 1:
                    bv ^= v
                nb.append((q, bv))
            basis = nb + [(p, v)]
    return [bv for p, bv in basis]


def gdim(vs):
    return f2rank(list(vs))


def ginter_dim(a, b):
    return gdim(a) + gdim(b) - gdim(list(a) + list(b))


def gspan_set(vs):
    """all vectors of the F_2-span of vs"""
    out = {0}
    for v in reduce_basis(vs):
        out |= {x ^ v for x in out}
    return out


def ginter(a, b):
    """basis of the intersection of two F_2-subspaces given by spanning lists"""
    bb = reduce_basis(b)
    db = len(bb)
    return reduce_basis([x for x in gspan_set(a) if f2rank(bb + [x]) == db])


INV3 = {1: 1, 2: 2}


def rank3(rows):
    m = [[x % 3 for x in r] for r in rows]
    if not m:
        return 0
    rk_ = 0
    ncol = len(m[0])
    for c in range(ncol):
        piv = None
        for r in range(rk_, len(m)):
            if m[r][c]:
                piv = r
                break
        if piv is None:
            continue
        m[rk_], m[piv] = m[piv], m[rk_]
        inv = INV3[m[rk_][c]]
        m[rk_] = [(x * inv) % 3 for x in m[rk_]]
        for r in range(len(m)):
            if r != rk_ and m[r][c]:
                fct = m[r][c]
                m[r] = [(a - fct * b) % 3 for a, b in zip(m[r], m[rk_])]
        rk_ += 1
    return rk_


def nullspace3(rows, n):
    """basis of {x in F_3^n : rows . x = 0}"""
    m = [[x % 3 for x in r] for r in rows]
    pivcols = []
    rk_ = 0
    for c in range(n):
        piv = None
        for r in range(rk_, len(m)):
            if m[r][c]:
                piv = r
                break
        if piv is None:
            continue
        m[rk_], m[piv] = m[piv], m[rk_]
        inv = INV3[m[rk_][c]]
        m[rk_] = [(x * inv) % 3 for x in m[rk_]]
        for r in range(len(m)):
            if r != rk_ and m[r][c]:
                fct = m[r][c]
                m[r] = [(a - fct * b) % 3 for a, b in zip(m[r], m[rk_])]
        pivcols.append(c)
        rk_ += 1
    free = [c for c in range(n) if c not in pivcols]
    basis = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for i, pc in enumerate(pivcols):
            v[pc] = (-m[i][fc]) % 3
        basis.append(v)
    return basis


def rank33(a):
    """rank of a 3 x 3 matrix over F_3 via minors"""
    det = (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
           + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])) % 3
    if det:
        return 3
    for i, j in ((0, 1), (0, 2), (1, 2)):
        for k, l in ((0, 1), (0, 2), (1, 2)):
            if (a[i][k] * a[j][l] - a[i][l] * a[j][k]) % 3:
                return 2
    return 1 if any(x % 3 for r in a for x in r) else 0


def madd(a, b):
    return [[(x + y) % 3 for x, y in zip(r, s)] for r, s in zip(a, b)]


def msub(a, b):
    return [[(x - y) % 3 for x, y in zip(r, s)] for r, s in zip(a, b)]


def outer(u, n):
    return [[(u[i] * n[j]) % 3 for j in range(3)] for i in range(3)]


def dot3(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def normalize3(v):
    v = [x % 3 for x in v]
    for x in v:
        if x:
            inv = INV3[x]
            return tuple((y * inv) % 3 for y in v)
    return None


PTS = sorted({normalize3(v) for v in product(range(3), repeat=3) if any(v)})
LNS = list(PTS)                       # a line is labelled by its normal vector
LINES_THRU = {p: [l for l in LNS if dot3(p, l) == 0] for p in PTS}
PTS_ON = {l: [p for p in PTS if dot3(p, l) == 0] for l in LNS}
LIDX = {l: i for i, l in enumerate(LNS)}


def kernel_pts(y):
    return [p for p in PTS if all(dot3(row, p) == 0 for row in y)]


class Lcg:
    """fixed 64-bit linear congruential generator (integers only)"""

    def __init__(self, seed):
        self.s = seed

    def nxt(self, bound):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return divmod((self.s >> 33) * bound, 1 << 31)[0]


# ===========================================================================
# PART I.  Kernel-star transfers on M_3(F_3)
# ===========================================================================

# [I.1] PG(2,3), the rank shells of M_3(F_3), the Fano law and the inequality N2
FRAME_PTS = ['A', 'B', 'C', 'D', 'd', 'e', 'f']
FRAME_LNS = ['U', 'V', 'W', 'X', 'Y', 'Z', 'T']
FRAME_INC = {'U': 'ABd', 'V': 'ACe', 'W': 'BCf', 'X': 'ADf', 'Y': 'BDe', 'Z': 'CDd', 'T': 'de'}
FRAME_SP = {'A': 'XUV', 'B': 'UWY', 'C': 'VWZ', 'D': 'XYZ', 'd': 'UZT', 'e': 'VYT', 'f': 'XW'}


def n2_value(dim, idim):
    """the left side of N2 for a 14-tuple, given dim(x) and idim(x, y) = dim of intersection"""
    val = 0
    for l, ps in FRAME_INC.items():
        for p in ps:
            val += dim(p) - idim(p, l)
    val += idim('f', 'T') + idim('A', 'D') + idim('B', 'C')
    val += dim('X') + dim('W') + idim('U', 'Z') + idim('V', 'Y')
    val -= sum(dim(p) for p in FRAME_PTS)
    return val


def part_I1():
    section("[I.1] PG(2,3), the rank shells of M_3(F_3), the Fano law, and the inequality N2")
    ok(len(PTS) == 13 and len(LNS) == 13, "13 points and 13 lines")
    ok(all(len(LINES_THRU[p]) == 4 for p in PTS) and all(len(PTS_ON[l]) == 4 for l in LNS), "4 lines per point, 4 points per line")
    ok(sum(len(LINES_THRU[p]) for p in PTS) == 52, "52 incidences")
    shells = Counter()
    for ent in product(range(3), repeat=9):
        m = [list(ent[0:3]), list(ent[3:6]), list(ent[6:9])]
        shells[rank33(m)] += 1
    ok([shells[r] for r in range(4)] == [1, 338, 8112, 11232], "rank shells 1, 338, 8112, 11232")
    R1 = set()
    for u in product(range(3), repeat=3):
        for v in product(range(3), repeat=3):
            if any(u) and any(v):
                R1.add(tuple(tuple(r) for r in outer(u, v)))
    ok(len(R1) == 338, "the 338 rank-one matrices are the products u n^T")
    # the Fano law and its dual on all 16^4 quadruples of subspaces of F_2^3 (subspaces as sets of vectors)
    subs = []
    for mask in range(1, 256):
        S = [v for v in range(8) if mask >> v & 1]
        if 0 in S and all((a ^ b) in S for a in S for b in S):
            subs.append(mask)
    ok(len(subs) == 16, "16 subspaces of F_2^3")
    sidx = {m: i for i, m in enumerate(subs)}

    def span_mask(mask):
        vs = [v for v in range(8) if mask >> v & 1]
        out = 0
        for x in gspan_set(vs):
            out |= 1 << x
        return out
    SUM = [[sidx[span_mask(a | b)] for b in subs] for a in subs]
    CAP = [[sidx[a & b] for b in subs] for a in subs]
    bad1 = bad2 = 0
    for a1, a2, a3, a4 in product(range(16), repeat=4):
        lhs = subs[CAP[SUM[a1][a4]][SUM[a2][a3]]]
        rhs = subs[SUM[CAP[SUM[a1][a2]][SUM[a3][a4]]][CAP[SUM[a1][a3]][SUM[a2][a4]]]]
        if lhs & ~rhs:
            bad1 += 1
        lhs2 = subs[CAP[SUM[CAP[a1][a2]][CAP[a3][a4]]][SUM[CAP[a1][a3]][CAP[a2][a4]]]]
        rhs2 = subs[SUM[CAP[a1][a4]][CAP[a2][a3]]]
        if lhs2 & ~rhs2:
            bad2 += 1
    ok(bad1 == 0 and bad2 == 0, "Fano law and dual Fano law on all 65536 quadruples in F_2^3")

    # failure over F_3 for e1, e2, e3, e1 + e2 + e3
    def spanq(vs, q):
        out = set()
        for coef in product(range(q), repeat=len(vs)):
            out.add(tuple(sum(c * v[i] for c, v in zip(coef, vs)) % q for i in range(3)))
        return out
    e1, e2, e3, e4 = (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)
    lhs = spanq([e1, e4], 3) & spanq([e2, e3], 3)
    rhs = spanq(sorted((spanq([e1, e2], 3) & spanq([e3, e4], 3)) | (spanq([e1, e3], 3) & spanq([e2, e4], 3))), 3)
    ok(lhs == spanq([(0, 1, 1)], 3) and not lhs <= rhs, "the Fano law fails in F_3^3 for e1, e2, e3, e1 + e2 + e3")
    # N2 on the true configurations PG(2,2) and PG(2,3)
    for q, expect in ((2, 0), (3, -1)):
        pts = {'A': [e1], 'B': [e2], 'C': [e3], 'D': [e4]}
        S = {k: spanq(v, q) for k, v in pts.items()}
        lines = {'U': ('A', 'B'), 'V': ('A', 'C'), 'W': ('B', 'C'), 'X': ('A', 'D'), 'Y': ('B', 'D'), 'Z': ('C', 'D')}
        for l, (a, b) in lines.items():
            S[l] = spanq(pts[a] + pts[b], q)
        S['d'] = S['U'] & S['Z']
        S['e'] = S['V'] & S['Y']
        S['f'] = S['X'] & S['W']
        gens = {k: [v for v in sorted(S[k]) if any(v)][:1] for k in ('d', 'e', 'f')}
        ok(all(len(S[k]) == q for k in ('d', 'e', 'f')), "diagonal points are points of PG(2,%d)" % q)
        S['T'] = spanq(gens['d'] + gens['e'], q)

        def dmq(x):
            return {1: 0, q: 1, q * q: 2, q * q * q: 3}[len(x)]
        val = n2_value(lambda x: dmq(S[x]), lambda x, y: dmq(S[x] & S[y]))
        ok(val == expect, "N2 on PG(2,%d) equals %d" % (q, expect))
        ok((S['f'] <= S['T']) == (q == 2), "the diagonal points are collinear exactly in characteristic 2")
    # N2 >= 0 on random binary configurations, with and without the twenty incidences
    rng = Lcg(20261219)
    cnt = 0
    for trial in range(3000):
        n = 3 + rng.nxt(3)
        obj = {}
        for x in FRAME_LNS:
            obj[x] = reduce_basis([rng.nxt(1 << n) for _ in range(rng.nxt(n + 1))])
        for x in FRAME_PTS:
            if trial % 2:
                host = None
                for l in FRAME_SP[x]:
                    host = obj[l] if host is None else ginter(host, obj[l])
                hv = sorted(gspan_set(host))
                obj[x] = reduce_basis([hv[rng.nxt(len(hv))] for _ in range(rng.nxt(3))])
            else:
                obj[x] = reduce_basis([rng.nxt(1 << n) for _ in range(rng.nxt(n + 1))])
        val = n2_value(lambda x: len(obj[x]), lambda x, y: ginter_dim(obj[x], obj[y]))
        ok(val >= 0, "N2 >= 0 on a random binary configuration")
        cnt += 1
    say("   13 points, 13 lines, 52 incidences; shells 1, 338, 8112, 11232; Fano laws on 65536 quadruples;")
    say("   N2 = 0 on PG(2,2), N2 = -1 on PG(2,3); N2 >= 0 on %d random binary configurations" % cnt)


# [I.2] Theorem 1 (parity no-go): no labelling has two exact face pairs at all 13 points
def pairings(ls):
    a, b, c, d = ls
    return [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]


def eqs_for(p, pr):
    (l1, l2), (l3, l4) = pr
    rows = []
    for j in range(3):
        r = [0] * 13
        r[LIDX[l1]] = (r[LIDX[l1]] + l1[j]) % 3
        r[LIDX[l2]] = (r[LIDX[l2]] + l2[j]) % 3
        r[LIDX[l3]] = (r[LIDX[l3]] - l3[j]) % 3
        r[LIDX[l4]] = (r[LIDX[l4]] - l4[j]) % 3
        rows.append(r)
    return rows


def part_I2():
    section("[I.2] Theorem 1 (parity no-go for full two-pair designs)")
    # Lemma: every nonzero relation among the four normals of a pencil has exactly one zero coefficient
    bad = 0
    nrel = Counter()
    for p in PTS:
        ns = LINES_THRU[p]
        for c in product(range(3), repeat=4):
            if not any(c):
                continue
            v = [sum(c[k] * ns[k][i] for k in range(4)) % 3 for i in range(3)]
            if v == [0, 0, 0]:
                nrel[p] += 1
                if sum(1 for x in c if x == 0) != 1:
                    bad += 1
    ok(bad == 0, "pencil relations: exactly one zero coefficient")
    ok(all(nrel[p] == 8 for p in PTS), "pencil relations: 8 nonzero relations per pencil")
    say("   each pencil has 8 nonzero relations, each with exactly one zero coefficient")
    # Lemma: the line sets meeting every pencil in 1 or 4 lines are the 13 stars and the set of all lines
    sols = []
    for mask in range(1 << 13):
        Z = {LNS[i] for i in range(13) if mask >> i & 1}
        if all(len(Z & set(LINES_THRU[p])) in (1, 4) for p in PTS):
            sols.append(Z)
    stars = [set(LINES_THRU[p]) for p in PTS]
    ok(len(sols) == 14, "line sets meeting every pencil in 1 or 4 lines: expected 14, got %d" % len(sols))
    ok(all(Z in stars or len(Z) == 13 for Z in sols), "every such set is a star or all lines")
    say("   line sets meeting every pencil in 1 or 4 lines: %d (13 stars and the set of all lines)" % len(sols))
    # Lemma: symmetric labels lam_l n_l n_l^T have two exact pairs at p iff lam splits 2 + 2 along the pairing
    okc = True
    for p in PTS:
        ls = LINES_THRU[p]
        for lam in product([1, 2], repeat=4):
            ys = [[[(lam[k] * x) % 3 for x in row] for row in outer(ls[k], ls[k])] for k in range(4)]
            for (a, b), (c, d) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
                exact = madd(ys[a], ys[b]) == madd(ys[c], ys[d])
                pred = lam[a] == lam[b] and lam[c] == lam[d] and lam[a] != lam[c]
                if exact != pred:
                    okc = False
    ok(okc, "two exact pairs for symmetric labels iff the signs split 2 + 2 along the pairing")
    say("   for y_l = lam_l n_l n_l^T: y_a + y_b = y_c + y_d iff lam is constant on each pair and differs across")
    # parity: no sign function on the lines with exactly two +1 lines through every point
    cnt = 0
    for mask in range(1 << 13):
        if all(sum(1 for l in LINES_THRU[p] if mask >> LIDX[l] & 1) == 2 for p in PTS):
            cnt += 1
    ok(cnt == 0 and (2 * 13) % 4 != 0, "parity step")
    say("   parity: 26 = 13 * 2 is not divisible by 4; enumeration of the 2^13 sign patterns: %d solutions" % cnt)
    # independent confirmation: exhaustive search over all 3^13 pairing choices
    nodes = [0]
    found = [0]

    def rec(k, rows):
        nodes[0] += 1
        if rows:
            S = nullspace3(rows, 13)
            if not S:
                return
            if any(all(v[i] == 0 for v in S) for i in range(13)):
                return
        if k == 13:
            found[0] += 1
            return
        p = PTS[k]
        for pr in pairings(LINES_THRU[p]):
            rec(k + 1, rows + eqs_for(p, pr))

    rec(0, [])
    ok(found[0] == 0, "the exhaustive search finds no full two-pair design")
    ok(nodes[0] == 1201, "the exhaustive search visits 1201 nodes")
    say("   exhaustive pairing search (prune: some u_l forced to 0): nodes = %d, full designs = %d" % (nodes[0], found[0]))


# [I.3] Proposition (nine points): at most 9 points carry two exact face pairs, and 9 is attained
NINE = [((0, 0, 1), (((0, 1, 0), (1, 0, 0)), ((1, 1, 0), (1, 2, 0)))), ((0, 1, 0), (((0, 0, 1), (1, 0, 0)), ((1, 0, 1), (1, 0, 2)))), ((0, 1, 1), (((0, 1, 2), (1, 0, 0)), ((1, 1, 2), (1, 2, 1)))), ((1, 0, 1), (((0, 1, 0), (1, 2, 2)), ((1, 0, 2), (1, 1, 2)))), ((1, 0, 2), (((0, 1, 0), (1, 1, 1)), ((1, 0, 1), (1, 2, 1)))), ((1, 1, 0), (((0, 0, 1), (1, 2, 2)), ((1, 2, 0), (1, 2, 1)))), ((1, 1, 1), (((0, 1, 2), (1, 1, 1)), ((1, 0, 2), (1, 2, 0)))), ((1, 2, 0), (((0, 0, 1), (1, 1, 1)), ((1, 1, 0), (1, 1, 2)))), ((1, 2, 2), (((0, 1, 2), (1, 2, 2)), ((1, 0, 1), (1, 1, 0))))]
NINE_U = {(0, 0, 1): (1, 2, 0), (0, 1, 0): (0, 2, 1), (0, 1, 1): (0, 0, 2), (0, 1, 2): (2, 0, 1), (1, 0, 0): (2, 2, 1), (1, 0, 1): (0, 2, 2), (1, 0, 2): (2, 0, 2), (1, 1, 0): (1, 2, 1), (1, 1, 1): (0, 0, 2), (1, 1, 2): (2, 1, 1), (1, 2, 0): (1, 0, 0), (1, 2, 1): (0, 1, 0), (1, 2, 2): (1, 1, 0)}


def is_face_pair(ya, yb):
    return rank33(ya) == 1 and rank33(yb) == 1 and rank33(madd(ya, yb)) == 2 and rank33(msub(ya, yb)) == 2


def part_I3():
    section("[I.3] Proposition (nine two-pair points at most; at least 30 faces)")
    y = {l: outer(NINE_U[l], l) for l in LNS}
    ok(all(rank33(y[l]) == 1 and kernel_pts(y[l]) == PTS_ON[l] for l in LNS), "line labels have rank 1 and kernel the line")
    good = 0
    for p, pr in NINE:
        (a, b), (c, d) = pr
        ok(sorted([a, b, c, d]) == sorted(LINES_THRU[p]), "the pairing uses the four lines through p")
        yp = madd(y[a], y[b])
        e1 = yp == madd(y[c], y[d])
        e2 = rank33(yp) == 2 and kernel_pts(yp) == [p]
        e3 = is_face_pair(y[a], y[b]) and is_face_pair(y[c], y[d])
        ok(e1 and e2 and e3, "two exact faces at %r" % (p,))
        good += 1 if (e1 and e2 and e3) else 0
    ok(good == 9, "nine points with two exact face pairs")
    say("   explicit labels: %d points with two exact face pairs {0,y_a,y_b,y_p}, {0,y_c,y_d,y_p}" % good)

    def proj_dim(S, cols):
        return rank3([[v[c] for c in cols] for v in S]) if S else 0

    def feasible(chosen):
        rows = []
        for p, pr in chosen:
            rows += eqs_for(p, pr)
        if not rows:
            return True
        S = nullspace3(rows, 13)
        if not S:
            return False
        for p, pr in chosen:
            for (a, b) in pr:
                if proj_dim(S, [LIDX[a], LIDX[b]]) < 2:
                    return False
        return True

    best = [0]
    nodes = [0]

    def rec(k, chosen):
        nodes[0] += 1
        if len(chosen) + (13 - k) <= best[0]:
            return
        if k == 13:
            best[0] = len(chosen)
            return
        p = PTS[k]
        for pr in pairings(LINES_THRU[p]):
            ch = chosen + [(p, pr)]
            if feasible(ch):
                rec(k + 1, ch)
        rec(k + 1, chosen)

    rec(0, [])
    ok(best[0] == 9, "branch and bound maximum is 9")
    ok(nodes[0] == 18601, "branch and bound visits 18601 nodes")
    ok(9 * 2 + 4 * 3 == 30, "9 points at 2 faces and 4 points at 3 faces: 30 faces")
    say("   branch and bound over all pairing subsets (necessary conditions): max = %d, nodes = %d" % (best[0], nodes[0]))


# [I.4] the fourteen-matrix kernel-star design, its thirteen faces, and the witness table
DESIGN = {
    'U': [[0, 0, 1], [0, 0, 0], [0, 0, 0]], 'V': [[0, 0, 0], [0, 0, 0], [0, 1, 0]],
    'W': [[0, 0, 0], [1, 0, 0], [0, 0, 0]], 'X': [[0, 1, 2], [0, 0, 0], [0, 1, 2]],
    'Y': [[2, 0, 1], [2, 0, 1], [0, 0, 0]], 'Z': [[0, 0, 0], [2, 1, 0], [1, 2, 0]],
    'T': [[1, 2, 2], [1, 2, 2], [2, 1, 1]],
    'A': [[0, 1, 2], [0, 0, 0], [0, 2, 2]], 'B': [[2, 0, 2], [2, 0, 1], [0, 0, 0]],
    'C': [[0, 0, 0], [1, 0, 0], [0, 1, 0]], 'D': [[2, 0, 1], [1, 1, 1], [1, 2, 0]],
    'd': [[0, 0, 1], [2, 1, 0], [1, 2, 0]], 'e': [[1, 2, 2], [1, 2, 2], [2, 2, 1]],
    'f': [[0, 1, 2], [1, 0, 0], [0, 1, 2]],
}
KER_LINE = {'U': (0, 0, 1), 'V': (0, 1, 0), 'W': (1, 0, 0), 'X': (0, 1, 2), 'Y': (1, 0, 2), 'Z': (1, 2, 0), 'T': (1, 2, 2)}
KER_POINT = {'A': (1, 0, 0), 'B': (0, 1, 0), 'C': (0, 0, 1), 'D': (1, 1, 1), 'd': (1, 1, 0), 'e': (1, 0, 1), 'f': (0, 1, 1)}
FACES = {'A': (('X', 'V'), 'U'), 'B': (('U', 'Y'), 'W'), 'C': (('V', 'W'), 'Z'), 'D': (('Y', 'Z'), 'X'),
         'd': (('U', 'Z'), 'T'), 'e': (('V', 'T'), 'Y'), 'f': (('X', 'W'), None)}


def part_I4():
    section("[I.4] the kernel-star design: kernels, incidences, thirteen faces, witnesses")
    for l in FRAME_LNS:
        ok(rank33(DESIGN[l]) == 1 and kernel_pts(DESIGN[l]) == PTS_ON[KER_LINE[l]], "line label %s: rank 1, kernel the line" % l)
    for p in FRAME_PTS:
        ok(rank33(DESIGN[p]) == 2 and kernel_pts(DESIGN[p]) == [KER_POINT[p]], "point label %s: rank 2, kernel the point" % p)
    inc = {(p, l) for p in FRAME_PTS for l in FRAME_LNS if dot3(KER_POINT[p], KER_LINE[l]) == 0}
    ok(inc == {(p, l) for l, ps in FRAME_INC.items() for p in ps}, "the kernel incidences are the twenty incidences (f not on T)")
    ok(all(set(FRAME_SP[p]) == {l for l in FRAME_LNS if p in FRAME_INC[l]} for p in FRAME_PTS), "S_p lists the lines through p")
    nfaces = 0
    for p, ((l1, l2), l3) in FACES.items():
        P, Q = DESIGN[l1], DESIGN[l2]
        ok(madd(P, Q) == DESIGN[p] and is_face_pair(P, Q), "pair face at %s" % p)
        nfaces += 1
        if l3 is not None:
            Qp = msub(DESIGN[p], DESIGN[l3])
            ok(rank33(Qp) == 1 and is_face_pair(DESIGN[l3], Qp), "single face at %s" % p)
            nfaces += 1
        ok({l1, l2} | ({l3} if l3 else set()) == set(FRAME_SP[p]), "the faces at %s cover S_%s" % (p, p))
    ok(nfaces == 13, "thirteen faces")
    ok(rank33(msub(DESIGN['U'], DESIGN['Z'])) == 2 and rank33(msub(DESIGN['V'], DESIGN['Y'])) == 2, "rk(y_U - y_Z) = rk(y_V - y_Y) = 2")
    ok(all(rank33(msub(DESIGN[a], DESIGN[b])) == 3 for a, b in (('f', 'T'), ('A', 'Y'), ('B', 'V'))), "three rank-three differences")
    Z0 = [[0] * 3 for _ in range(3)]
    labels = {p: [Z0, DESIGN[p]] + [DESIGN[l] for l in FRAME_SP[p]] for p in FRAME_PTS}

    def best(La, Lb):
        return max(rank33(msub(a, b)) for a in La for b in Lb)
    pp = [best(labels[p], labels[q]) for p, q in combinations(FRAME_PTS, 2)]
    pl = [best(labels[p], [Z0, DESIGN[l]]) for p in FRAME_PTS for l in FRAME_LNS if p not in FRAME_INC[l]]
    ll = [rank33(msub(DESIGN[a], DESIGN[b])) for a, b in combinations(FRAME_LNS, 2)]
    ok(pp == [3] * 21, "all 21 point pairs have a rank-3 witness")
    ok(pl == [3] * 29, "all 29 non-incident point-line pairs have a rank-3 witness")
    ok(ll == [2] * 21, "all 21 line pairs differ in rank 2")
    say("   kernels and the 20 incidences as in the quadrangle, f not on T; 13 faces; witnesses:")
    say("   21 of 21 point pairs and 29 of 29 non-incident pairs at rank 3; 21 of 21 line pairs at rank 2")


# [I.5] the cost formula, mediants, the range-one bound, the transfer identity, LP sensitivity
def lin(*c):
    return tuple(Fr(x) for x in c)


def ladd(*fs):
    return tuple(sum(f[i] for f in fs) for i in range(len(fs[0])))


def lsc(c, f):
    return tuple(Fr(c) * x for x in f)


# linear forms in (M1, M2, M3)
M1, M2, M3 = lin(1, 0, 0), lin(0, 1, 0), lin(0, 0, 1)
F_ = ladd(lsc(2, M1), lsc(-1, M2))                 # f = 2 M1 - M2
B_ = ladd(M1, M2, lsc(-1, M3))                     # b = M1 + M2 - M3


def transfer(a, phi, psi):
    """sum a_r kappa_r + phi f + psi b at range one, kappa_r = kappa_0 - M_r halves (needs sum a_r = 0)"""
    ok(sum(a) == 0, "balanced coefficient vector")
    Ms = [lin(0, 0, 0), M1, M2, M3]
    acc = lin(0, 0, 0)
    for r in range(4):
        acc = ladd(acc, lsc(Fr(-a[r], 2), Ms[r]))
    return ladd(acc, lsc(phi, F_), lsc(psi, B_))


def cost(a, phi, psi):
    E = sum(r * a[r] for r in range(4))
    return E, fdiv(2 * Fr(phi) - a[0] - a[1], E), fdiv(a[3] + 2 * Fr(psi), E)


SOURCES = ([('def', p) for p in FRAME_PTS] + [('Jpp', p, q) for p, q in combinations(FRAME_PTS, 2)]
           + [('Jpl', p, l) for p in FRAME_PTS for l in FRAME_LNS if p not in FRAME_INC[l]]
           + [('exc', a, b) for a, b in combinations(FRAME_LNS, 2)] + [('sur', p) for p in FRAME_PTS])
NFACES = {p: (1 if p == 'f' else 2) for p in FRAME_PTS}
CAP_B0 = {s: (NFACES[s[1]] - 1 if s[0] == 'def' else 1) for s in SOURCES}
CAP_F0 = {s: (1 if s[0] in ('Jpp', 'Jpl') else 0) for s in SOURCES}
N2Y = {('def', p): 1 for p in FRAME_PTS}
N2Y.update({('Jpl', 'f', 'T'): 1, ('Jpp', 'A', 'D'): 1, ('Jpp', 'B', 'C'): 1, ('exc', 'U', 'Z'): 1, ('exc', 'V', 'Y'): 1})
C9Y = {('def', p): 1 for p in FRAME_PTS}
C9Y.update({('Jpl', 'f', 'T'): 1, ('Jpl', 'A', 'Z'): 1, ('Jpl', 'B', 'V'): 1})
C8Y = {('def', p): 1 for p in FRAME_PTS}
C8Y.update({('Jpl', 'f', 'T'): 1, ('Jpp', 'd', 'e'): Fr(1, 2), ('Jpl', 'A', 'Z'): Fr(1, 2), ('Jpl', 'B', 'V'): Fr(1, 2),
            ('Jpl', 'C', 'Y'): Fr(1, 2), ('Jpl', 'D', 'U'): Fr(1, 2)})


def frame_totals(y):
    """(C_f, C_b, balance quantity 2 Y_J + Y_sur + Y_exc - Y_def) of a source vector"""
    Cf = sum(CAP_B0[s] * v for s, v in y.items())
    Cb = sum(v for s, v in y.items() if s[0] in ('Jpp', 'Jpl'))
    bal = sum((2 if s[0] in ('Jpp', 'Jpl') else (-1 if s[0] == 'def' else 1)) * v for s, v in y.items())
    return Cf, Cb, bal


def transfer_identity(y, E):
    """check 2 (upper bounds - E kappa_1 halves) = (2 beta - E)(kappa_0 - 3 M1 halves) + C_f f + C_b b - E M1
    as an identity of linear forms in (kappa_0, M1, M2, M3), with the source bounds of the kernel-star transfer"""
    K0 = lin(1, 0, 0, 0)
    MM = [lin(0, 0, 0, 0), lin(0, 1, 0, 0), lin(0, 0, 1, 0), lin(0, 0, 0, 1)]
    kap = [ladd(K0, lsc(Fr(-1, 2), MM[r])) for r in range(4)]
    f4 = ladd(lsc(2, MM[1]), lsc(-1, MM[2]))
    b4 = ladd(MM[1], MM[2], lsc(-1, MM[3]))
    half_k1 = lsc(Fr(1, 2), kap[1])
    ub = {}
    for s in SOURCES:
        if s[0] == 'def':
            ub[s] = ladd(half_k1, lsc(-1, kap[2]), lsc(Fr(NFACES[s[1]], 2), f4))
        elif s[0] in ('sur', 'exc'):
            ub[s] = ladd(kap[2], lsc(-1, half_k1))
        else:
            ub[s] = kap[3]
    rhs = lin(0, 0, 0, 0)
    for s, v in y.items():
        rhs = ladd(rhs, lsc(v, ub[s]))
    lhs = lsc(2, ladd(rhs, lsc(-E, half_k1)))
    Cf, Cb, bal = frame_totals(y)
    target = ladd(lsc(bal - E, ladd(K0, lsc(Fr(-3, 2), MM[1]))), lsc(Cf, f4), lsc(Cb, b4), lsc(-E, MM[1]))
    return lhs == target


def part_I5():
    section("[I.5] cost formula, mediants, the range-one bound, the transfer identity, LP sensitivity")
    a = (0, 2, -5, 3)
    phi = Fr(13, 2)
    E, cf, cb = cost(a, phi, 0)
    ok((E, cf, cb) == (1, 11, 3), "N2 transfer: (E, c_f, c_b) = (1, 11, 3)")
    form = transfer(a, phi, 0)
    target = ladd(lsc(11, F_), lsc(3, B_), lsc(-1, M1))      # 11 f + 3 b - M1
    ok(lsc(2, form) == target, "2 (2 kappa_1 - 5 kappa_2 + 3 kappa_3 + 13 f halves) = 11 f + 3 b - M1")
    thmA = lin(24, -8, -3)
    ok(thmA == target, "24 M1 - 8 M2 - 3 M3 = 11 f + 3 b - M1")
    ok(ladd(lin(32, 0, -11), lsc(-1, thmA), lsc(-8, B_)) == lin(0, 0, 0), "32 M1 - 11 M3 = (24 M1 - 8 M2 - 3 M3) + 8 b")
    for a2 in [(1, -3, 1, 1), (0, 1, -1, 0), (2, -1, -2, 1), (-1, 3, -3, 1)]:
        for ph, ps in [(Fr(3), Fr(0)), (Fr(7, 2), Fr(1)), (Fr(0), Fr(2))]:
            E2 = sum(r * a2[r] for r in range(4))
            lhs = lsc(2, transfer(a2, ph, ps))
            rhs = ladd(lsc(2 * ph - a2[0] - a2[1], F_), lsc(a2[3] + 2 * ps, B_), lsc(-E2, M1))
            ok(lhs == rhs, "cost identity %r" % (a2,))
    say("   2 (sum a_r kappa_r + phi f + psi b) = (2 phi - a_0 - a_1) f + (a_3 + 2 psi) b - E M1 checked;")
    say("   N2: E = 1, c_f = 11, c_b = 3; 32 M1 - 11 M3 = (24 M1 - 8 M2 - 3 M3) + 8 b")
    # the frame form of N2 and the transfer identity
    Cf, Cb, bal = frame_totals(N2Y)
    ok((Cf, Cb, bal) == (11, 3, 1), "N2 as a frame inequality: C_f = 11, C_b = 3, balanced (2 Y_J + Y_sur + Y_exc - Y_def = 1)")
    ok(transfer_identity(N2Y, 1), "transfer identity for N2")
    rng = Lcg(424242)
    for _ in range(200):
        y = {}
        for s in SOURCES:
            if rng.nxt(4) == 0:
                y[s] = Fr(rng.nxt(7), 1 + rng.nxt(3))
        ok(transfer_identity(y, Fr(1 + rng.nxt(5), 1 + rng.nxt(2))), "transfer identity for a random source vector")
    say("   frame form of N2: C_f = 11, C_b = 3, balanced; the transfer identity holds as an identity of linear forms")
    # averaging and full-design copies
    ok(cost(a, 7, 0)[1] == 12, "an N2 copy whose 7 points all carry 2 faces has c_f = 12")
    for (x1, e1), (x2, e2) in [((11, 1), (12, 1)), ((23, 2), (12, 1)), ((11, 1), (11, 1)), ((19, 2), (40, 3))]:
        ok(fdiv(x1 + x2, e1 + e2) >= min(fdiv(x1, e1), fdiv(x2, e2)), "mediant")
    say("   mediants never beat the smallest c_f used; an N2 copy with 2 faces at each of its 7 points has c_f = 12")

    # LP sensitivity: min f + b subject to 11 f + 3 b >= 1, c_f f + c_b b >= 1, f, b >= 0  (M1 = 1)
    def dmin(cf2, cb2):
        cands = [(fdiv(1, 11), Fr(0)), (Fr(0), fdiv(1, 3))]
        if cf2 > 0:
            cands.append((fdiv(1, cf2), Fr(0)))
        if cb2 > 0:
            cands.append((Fr(0), fdiv(1, cb2)))
        det = Fr(11) * cb2 - Fr(3) * cf2
        if det != 0:
            cands.append((fdiv(cb2 - 3, det), fdiv(11 - cf2, det)))
        feas = [(x, z) for x, z in cands if x >= 0 and z >= 0 and 11 * x + 3 * z >= 1 and cf2 * x + cb2 * z >= 1]
        return min(x + z for x, z in feas)
    expect = {(Fr(21, 2), Fr(3)): Fr(61, 21), (Fr(10), Fr(100)): Fr(1556, 535), (Fr(0), Fr(50)): Fr(796, 275),
              (Fr(19, 2), Fr(19, 2)): Fr(55, 19), (Fr(13, 2), Fr(15, 2)): Fr(20, 7)}
    for (cf2, cb2), val in expect.items():
        d = dmin(cf2, cb2)
        ok(d > fdiv(1, 11) and 3 - d == val, "new input (%s, %s) gives %s" % (cf2, cb2, val))
        say("   new input M1 <= %s f + %s b  gives  Lambda_1 <= 3 - %s = %s  (< 32 over 11)" % (cf2, cb2, d, 3 - d))
    for cf2 in [Fr(19, 2), Fr(10), Fr(21, 2), Fr(11)]:
        for cb2 in [Fr(0), Fr(1), Fr(3), cf2]:
            ok(dmin(cf2, cb2) == fdiv(1, cf2), "c_b <= c_f <= 11 gives exactly 3 - 1 over c_f")
    say("   if c_b <= c_f <= 11 the value is exactly 3 - 1 over c_f; c_f = 19 halves gives 55 over 19")
    # primal points and dual multipliers of the sensitivity table (weak duality certificates)
    certs = [((Fr(21, 2), Fr(3)), (Fr(2, 21), Fr(0)), (Fr(0), Fr(2, 21))),
             ((Fr(10), Fr(100)), (Fr(97, 1070), Fr(1, 1070)), (Fr(9, 107), Fr(4, 535))),
             ((Fr(0), Fr(50)), (Fr(47, 550), Fr(1, 50)), (Fr(1, 11), Fr(4, 275))),
             ((Fr(19, 2), Fr(19, 2)), (Fr(2, 19), Fr(0)), (Fr(0), Fr(2, 19))),
             ((Fr(13, 2), Fr(15, 2)), (Fr(1, 14), Fr(1, 14)), (Fr(1, 63), Fr(8, 63)))]
    for (cf2, cb2), (x, z), (mu1, mu2) in certs:
        ok(x >= 0 and z >= 0 and 11 * x + 3 * z >= 1 and cf2 * x + cb2 * z >= 1, "primal point feasible")
        ok(mu1 >= 0 and mu2 >= 0 and 11 * mu1 + cf2 * mu2 <= 1 and 3 * mu1 + cb2 * mu2 <= 1, "dual multipliers feasible")
        ok(x + z == mu1 + mu2 == dmin(cf2, cb2), "primal value = dual value = LP minimum")
    say("   each table entry is certified by a primal point and dual multipliers with equal values")


# [I.6] parallelogram lemmas: the value identity
def part_I6():
    section("[I.6] parallelogram lemmas (face, body): the value is kappa_r1 + kappa_r2 - kappa_0")
    Ms = [lin(0, 0, 0), M1, M2, M3]

    def kap(r):
        return lsc(Fr(-1, 2), Ms[r])           # kappa_r - kappa_0 at range one
    for (r1, r2, s1, s2, name) in [(1, 1, 2, 2, "face"), (1, 2, 3, 3, "body"), (2, 2, 3, 3, "rank-2 edges"),
                                   (1, 3, 2, 3, "rank-3 edge")]:
        lhs = ladd(lsc(2, Ms[r1]), lsc(2, Ms[r2]), lsc(-1, Ms[s1]), lsc(-1, Ms[s2]))
        bound = ladd(lsc(Fr(1, 2), ladd(kap(s1), kap(s2))), lsc(Fr(-1, 4), lhs))
        ok(bound == ladd(kap(r1), kap(r2)), name + ": bound equals the trivial modular bound")
    ok(ladd(M1, M1, lsc(-1, M2)) == F_, "face left side over 2 = f")
    ok(ladd(M1, M2, lsc(-1, M3)) == B_, "body left side over 2 = b")
    for fv, bv in [(Fr(0), Fr(0)), (Fr(2, 11), Fr(0)), (Fr(0), Fr(11, 4297)), (Fr(1, 3), Fr(1, 5))]:
        m1, m2 = Fr(2), Fr(4) - fv
        m3 = m1 + m2 - bv
        kp = [Fr(3), 3 - fdiv(m1, 2), 3 - fdiv(m2, 2), 3 - fdiv(m3, 2)]
        ok(kp[1] == 2 and kp[2] == 1 + fdiv(fv, 2) and kp[3] == fdiv(fv + bv, 2), "graph units")
        ok(kp[3] - fdiv(bv, 2) == fdiv(fv, 2) and kp[1] + kp[2] - kp[0] == fdiv(fv, 2), "body value is f halves")
        ok(2 * kp[1] - kp[0] == 1 and kp[2] - fdiv(fv, 2) == 1, "face value is 1 in graph units")
    say("   face: kappa_2 - f halves = 2 kappa_1 - kappa_0; body: kappa_3 - b halves = kappa_1 + kappa_2 - kappa_0 = f halves")
    R1 = []
    for u in product(range(3), repeat=3):
        for v in product(range(3), repeat=3):
            if any(u) and any(v):
                m = outer(u, v)
                if m not in R1:
                    R1.append(m)
    ok(len(R1) == 338, "338 rank-one matrices")
    samples = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[0, 1, 0], [0, 0, 1], [1, 0, 0]], [[1, 1, 0], [0, 1, 1], [1, 0, 1]]]
    for W in samples:
        ok(rank33(W) == 3, "W has rank 3")
        cnt = sum(1 for P in R1 if rank33(msub(W, P)) == 2 and rank33(msub(W, madd(P, P))) == 3)
        cnt2 = sum(1 for P in R1 if rank33(msub(W, P)) == 2)
        ok(cnt == 117 and cnt2 == 117, "117 body decompositions")
    say("   every sampled invertible W has exactly 117 body decompositions W = P + Y (rk P = 1, rk Y = 2, rk(Y - P) = 3)")


# [I.7] the frame ceiling: explicit characteristic-two configurations
def valid_cfg(k, n, O):
    if any(x >= (1 << n) for nm in O for x in O[nm]):
        return False
    if n > 3 * k:
        return False
    for l in FRAME_LNS:
        if gdim(O[l]) != 2 * k:
            return False
        for x in FRAME_INC[l]:
            if gdim(list(O[l]) + list(O[x])) != 2 * k:
                return False
    return True


def srcvec(k, n, O):
    out = []
    for s in SOURCES:
        if s[0] == 'def':
            v = Fr(k - gdim(O[s[1]]), k)
        elif s[0] == 'sur':
            v = Fr(gdim(O[s[1]]) - k, k)
        elif s[0] in ('Jpp', 'Jpl'):
            v = Fr(ginter_dim(O[s[1]], O[s[2]]), k)
        else:
            v = Fr(ginter_dim(O[s[1]], O[s[2]]), k) - 1
        out.append(v)
    return out


def ydot(y, v):
    return sum(y.get(s, 0) * v[i] for i, s in enumerate(SOURCES))


def part_I7():
    section("[I.7] the frame ceiling: explicit GF(2) configurations, refuted candidates")
    ok(len(SOURCES) == 85, "85 sources")
    ok(sum(CAP_B0[s] * N2Y[s] for s in N2Y) == 11, "N2 has cost 11 in the b = 0 source model")
    ok(sum(CAP_F0[s] * N2Y[s] for s in N2Y) == 3, "N2 has J-weight 3 in the f = 0 source model")
    for name, V, KS, CAP in [("b = 0 (unit t = f halves)", KILLERS_B0_V, KILLERS_B0, CAP_B0),
                             ("f = 0 (unit kappa_3 = b halves)", KILLERS_F0_V, KILLERS_F0, CAP_F0)]:
        V = Fr(V[0], V[1])
        tot = [Fr(0)] * len(SOURCES)
        wsum = Fr(0)
        for (wn, wd), k, n, O in KS:
            w = Fr(wn, wd)
            ok(w > 0, "positive weight")
            ok(valid_cfg(k, n, O), "configuration valid (incidences, line dimension 2k, ambient at most 3k)")
            v = srcvec(k, n, O)
            ok(ydot(N2Y, v) >= 1, "N2 holds on the configuration (consistency)")
            for i in range(len(SOURCES)):
                tot[i] += w * v[i]
            wsum += w
        ok(wsum == V, "weights sum to V")
        viol = [SOURCES[i] for i in range(len(SOURCES)) if tot[i] > CAP[SOURCES[i]]]
        ok(not viol, "column sums within the caps: %r" % viol[:3])
        say("   %s: %d configurations, total weight %s, all %d column sums within their caps" % (name, len(KS), V, len(SOURCES)))
        say("      so every frame inequality has cost >= %s (N2: %s)" % (V, 11 if CAP is CAP_B0 else 3))
    # the column sums of the b = 0 certificate, as listed in the paper
    tot = [Fr(0)] * len(SOURCES)
    for (wn, wd), k, n, O in KILLERS_B0:
        v = srcvec(k, n, O)
        for i in range(len(SOURCES)):
            tot[i] += Fr(wn, wd) * v[i]
    col = dict(zip(SOURCES, tot))
    ok(all(col[('def', p)] == 1 for p in 'ABCDde') and col[('def', 'f')] == 0, "def column sums 1, 1, 1, 1, 1, 1, 0")
    ok(all(col[('sur', p)] == -1 for p in 'ABCDde') and col[('sur', 'f')] == 0, "sur column sums -1 (six times) and 0")
    ok(all(col[s] <= 1 for s in SOURCES if s[0] in ('Jpp', 'Jpl', 'exc')), "J and exc column sums at most 1")
    ok(col[('Jpl', 'f', 'T')] == 1 and col[('Jpp', 'd', 'e')] == 1 and col[('exc', 'U', 'Z')] == 1
       and col[('exc', 'V', 'Y')] == 1, "the columns of J(f,T), J(d,e), exc(U,Z), exc(V,Y) are tight")
    v8 = dict(zip(SOURCES, srcvec(*KILLERS_B0[7][1:])))
    ok(v8[('sur', 'd')] == 1 and v8[('sur', 'e')] == 1 and v8[('def', 'd')] == -1 and v8[('Jpp', 'd', 'e')] == 2,
       "configuration 8: d = e is a whole line (surplus 1, deficit -1, J(d,e) = 2)")
    nz = [sum(1 for s in SOURCES if dict(zip(SOURCES, srcvec(k, n, Oc)))[s] != 0) for _, k, n, Oc in KILLERS_B0]
    ok(nz[:7] == [1, 2, 2, 2, 2, 2, 2], "configurations 1 to 7 have one (Fano) or two (deleted point) nonzero sources")
    # the trivial configuration Omega: every object equal to one plane of GF(2)^3
    OM = {x: [1, 2] for x in FRAME_PTS + FRAME_LNS}
    ok(valid_cfg(1, 3, OM), "the configuration Omega is valid")
    vom = srcvec(1, 3, OM)
    ok(all(vom[i] == {'def': -1, 'sur': 1, 'Jpp': 2, 'Jpl': 2, 'exc': 1}[s[0]] for i, s in enumerate(SOURCES)), "sources on Omega")
    ok(ydot(N2Y, vom) == 1, "N2 is tight on Omega (balanced)")
    # candidate C9 (refuted twice) and candidate C8 (refuted by Omega)
    O = C9_CFG
    ok(valid_cfg(2, 6, O), "the GF(2)^6 configuration for C9 is valid")
    v = srcvec(2, 6, O)
    ok(ydot(C9Y, v) == Fr(1, 2) and ydot(N2Y, v) == 1, "C9 has value 1 half there, N2 has value 1")
    ok(ydot(C9Y, vom) == -1, "C9 has value -1 on Omega")
    Cf8, Cb8, bal8 = frame_totals(C8Y)
    ok((Cf8, Cb8, bal8) == (Fr(19, 2), Fr(7, 2), 0), "candidate C8: cost 19 halves, J-weight 7 halves, balance 0")
    ok(ydot(C8Y, vom) == 0, "candidate C8 has value 0 < 1 on Omega, so it is not a frame inequality")
    ok(all(ydot(C8Y, srcvec(k, n, Oc)) == 1 for _, k, n, Oc in KILLERS_B0), "C8 has value exactly 1 on all ten certificate configurations")
    say("   Omega (all fourteen objects one plane of GF(2)^3): N2 = 1, C9 = -1, C8 = 0")
    say("   C9 = 1 half on an explicit GF(2)^6 configuration (N2 = 1 there); C8 = 1 on each certificate configuration")


# [I.8] range two: the extremal histogram is f-free
def part_I8():
    section("[I.8] range two: the extremal histogram has f = 0 and cuts with M1 = 3 b")
    h1 = {(0, 1): Fr(533, 8594), (0, 2): Fr(941, 4297), (1, 2): Fr(533, 8594)}
    h = {1: h1, 2: {e: 2 * v for e, v in h1.items()}, 3: {(0, 1): Fr(0), (0, 2): Fr(3220, 4297), (1, 2): Fr(0)}}

    def stat(c):                               # regrading c = (c1, c2), phi(0), phi(1), phi(2) = 0, c1, c1 + c2
        ph = [0, c[0], c[0] + c[1]]
        M = [None] + [sum((ph[y] - ph[x]) * (ph[y] - ph[x]) * h[j][(x, y)] for (x, y) in h[j]) for j in (1, 2, 3)]
        H = [None] + [sum(h[j][(x, y)] for (x, y) in h[j] if ph[x] != ph[y]) for j in (1, 2, 3)]
        return M, H
    M, H = stat((1, 1))
    ok((M[1], M[2], M[3]) == (1, 2, Fr(12880, 4297)), "M = (1, 2, 12880 over 4297)")
    b = M[1] + M[2] - M[3]
    f = 2 * M[1] - M[2]
    ok(f == 0 and b == Fr(11, 4297), "f = 0 and b = 11 over 4297")
    ok(H[2] == Fr(2948, 4297) and H[2] == 268 * b and 268 * b + 100 * f - H[2] == 0, "H_2 = 268 b (the imported bound is tight)")
    ok(3 - b == Fr(12880, 4297), "12880 over 4297 = 3 - 11 over 4297")
    for c in product(range(5), repeat=2):
        if c == (0, 0):
            continue
        Mc, Hc = stat(c)
        ok(2 * Mc[1] - Mc[2] == 0, "f vanishes at every regrading")
        ok(Mc[1] + Mc[2] - Mc[3] >= 0, "b is nonnegative at every regrading")
    for t in (1, 2):
        Ht = [None] + [sum(h[j][(x, y)] for (x, y) in h[j] if x < t <= y) for j in (1, 2, 3)]
        ft = 2 * Ht[1] - Ht[2]
        bt = Ht[1] + Ht[2] - Ht[3]
        ok(ft == 0 and Ht[1] == 3 * bt and 24 * Ht[1] - 8 * Ht[2] - 3 * Ht[3] == 0, "cut %d: f = 0, M1 = 3 b, range-one bound tight" % t)
        ok(fdiv(Ht[3], Ht[1]) == Fr(8, 3), "cut %d: ratio 8 over 3" % t)
        ok(2 * Ht[1] - 5 * Ht[2] + 3 * Ht[3] == 0, "cut %d: Q = 0" % t)
        for cb in (Fr(3), Fr(7, 2), Fr(10)):
            ok(Ht[1] <= 100 * ft + cb * bt, "cut %d satisfies M1 <= c_f f + c_b b whenever c_b >= 3" % t)
        ok(not Ht[1] <= 1000 * ft + Fr(29, 10) * bt, "cut %d violates any input with c_b < 3" % t)
    say("   M = (1, 2, 12880 over 4297), f = 0 at every regrading, b = 11 over 4297, H_2 = 268 b;")
    say("   both cut placements: f = 0, M1 = 3 b, ratio 8 over 3; binding constant is c_b = 3")


KILLERS_B0_V=(19, 2)
KILLERS_B0=[((1, 1), 1, 3, {'A': [4], 'B': [2], 'C': [1], 'D': [7], 'd': [6], 'e': [5], 'f': [3], 'U': [4, 2], 'V': [4, 1], 'W': [2, 1], 'X': [4, 3], 'Y': [2, 5], 'Z': [6, 1], 'T': [5, 3]}), ((1, 1), 2, 6, {'A': [], 'B': [16, 32], 'C': [4, 8], 'D': [1, 2], 'd': [5, 10], 'e': [17, 34], 'f': [44, 24], 'U': [16, 32, 5, 10], 'V': [4, 8, 17, 34], 'W': [16, 32, 4, 8], 'X': [44, 24, 1, 2], 'Y': [16, 32, 1, 2], 'Z': [4, 8, 1, 2], 'T': [17, 34, 5, 10]}), ((1, 1), 2, 6, {'A': [1, 2], 'B': [16, 32], 'C': [4, 8], 'D': [], 'd': [17, 34], 'e': [5, 10], 'f': [44, 24], 'U': [16, 32, 1, 2], 'V': [4, 8, 1, 2], 'W': [16, 32, 4, 8], 'X': [44, 24, 1, 2], 'Y': [16, 32, 5, 10], 'Z': [4, 8, 17, 34], 'T': [17, 34, 5, 10]}), ((1, 1), 2, 6, {'A': [16, 32], 'B': [], 'C': [1, 2], 'D': [4, 8], 'd': [5, 10], 'e': [17, 34], 'f': [44, 24], 'U': [16, 32, 5, 10], 'V': [16, 32, 1, 2], 'W': [44, 24, 1, 2], 'X': [16, 32, 4, 8], 'Y': [4, 8, 17, 34], 'Z': [4, 8, 1, 2], 'T': [17, 34, 5, 10]}), ((1, 1), 2, 6, {'A': [16, 32], 'B': [1, 2], 'C': [], 'D': [4, 8], 'd': [17, 34], 'e': [5, 10], 'f': [44, 24], 'U': [16, 32, 1, 2], 'V': [16, 32, 5, 10], 'W': [44, 24, 1, 2], 'X': [16, 32, 4, 8], 'Y': [4, 8, 1, 2], 'Z': [4, 8, 17, 34], 'T': [17, 34, 5, 10]}), ((3, 2), 2, 6, {'A': [16, 32], 'B': [4, 8], 'C': [1, 2], 'D': [21, 42], 'd': [], 'e': [17, 34], 'f': [5, 10], 'U': [16, 32, 4, 8], 'V': [16, 32, 1, 2], 'W': [4, 8, 1, 2], 'X': [16, 32, 5, 10], 'Y': [4, 8, 17, 34], 'Z': [20, 40, 1, 2], 'T': [34, 17, 11, 6]}), ((3, 2), 2, 6, {'A': [21, 42], 'B': [4, 8], 'C': [1, 2], 'D': [16, 32], 'd': [17, 34], 'e': [], 'f': [5, 10], 'U': [4, 8, 17, 34], 'V': [20, 40, 1, 2], 'W': [4, 8, 1, 2], 'X': [16, 32, 5, 10], 'Y': [16, 32, 4, 8], 'Z': [16, 32, 1, 2], 'T': [34, 17, 11, 6]}), ((1, 2), 1, 3, {'A': [5], 'B': [2], 'C': [2], 'D': [5], 'd': [2, 5], 'e': [2, 5], 'f': [1], 'U': [5, 2], 'V': [5, 2], 'W': [2, 1], 'X': [4, 1], 'Y': [2, 5], 'Z': [2, 5], 'T': [2, 5]}), ((1, 2), 1, 3, {'A': [2], 'B': [4], 'C': [2], 'D': [4], 'd': [6], 'e': [1], 'f': [4], 'U': [4, 2], 'V': [2, 1], 'W': [4, 2], 'X': [4, 2], 'Y': [4, 1], 'Z': [4, 2], 'T': [6, 1]}), ((1, 2), 1, 3, {'A': [4], 'B': [4], 'C': [2], 'D': [2], 'd': [1], 'e': [6], 'f': [4], 'U': [4, 1], 'V': [4, 2], 'W': [4, 2], 'X': [4, 2], 'Y': [4, 2], 'Z': [2, 1], 'T': [6, 1]})]
KILLERS_F0_V=(1, 1)
KILLERS_F0=[((1, 1), 1, 3, {'A': [4], 'B': [2], 'C': [1], 'D': [7], 'd': [6], 'e': [5], 'f': [3], 'U': [4, 2], 'V': [4, 1], 'W': [2, 1], 'X': [4, 3], 'Y': [2, 5], 'Z': [6, 1], 'T': [5, 3]})]
C9_CFG={'A': [32, 14], 'B': [1, 34], 'C': [22, 32], 'D': [32, 13], 'd': [2, 32], 'e': [32, 14], 'f': [3, 53], 'U': [32, 12, 1, 2], 'V': [32, 8, 16, 6], 'W': [1, 32, 20, 2], 'X': [32, 13, 3, 21], 'Y': [1, 32, 2, 12], 'Z': [20, 32, 13, 2], 'T': [2, 32, 12, 17]}


# ===========================================================================
# PART II.  Networks on the twenty-six ternary projections
# ===========================================================================

def key(i, j):
    return (i, j) if i < j else (j, i)


def p26_instance():
    K = ((1, 0, 1), (0, 1, 0), (2, 0, 0))
    Kinv = ((0, 0, 2), (0, 1, 0), (1, 0, 1))
    ok(all(sum(K[i][k] * Kinv[k][j] for k in range(3)) % 3 == (1 if i == j else 0)
           for i in range(3) for j in range(3)), "K Kinv = I")
    pts = [(0, 1, z) for z in range(3)] + [(1, y, z) for y in range(3) for z in range(3)]
    normals = [tuple(reversed(p_)) for p_ in pts]
    labels = []
    for x in pts:
        xKx = sum(x[i] * K[i][j] * x[j] for i in range(3) for j in range(3)) % 3
        ok(xKx != 0, "anisotropic point")
        xK = [sum(x[i] * K[i][j] for i in range(3)) % 3 for j in range(3)]
        A = tuple(tuple((x[i] * xK[j] * INV3[xKx]) % 3 for j in range(3)) for i in range(3))
        labels.append(("pt", x, A))
    for a in normals:
        aKa = sum(a[i] * Kinv[i][j] * a[j] for i in range(3) for j in range(3)) % 3
        ok(aKa != 0, "anisotropic plane")
        Kia = [sum(Kinv[i][j] * a[j] for j in range(3)) % 3 for i in range(3)]
        A = tuple(tuple(((1 if i == j else 0) - Kia[i] * a[j] * INV3[aKa]) % 3 for j in range(3)) for i in range(3))
        labels.append(("pl", a, A))
    labels.append(("zero", None, ((0, 0, 0),) * 3))
    labels.append(("whole", None, ((1, 0, 0), (0, 1, 0), (0, 0, 1))))
    for t, v, A in labels:
        A2 = tuple(tuple(sum(A[i][k] * A[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))
        ok(A2 == A, "every label is a projection")
    ok(len(set(lab[2] for lab in labels)) == 26, "26 distinct projections")

    def subspace(i):
        t, v, A = labels[i]
        img = set()
        for x in product(range(3), repeat=3):
            img.add(tuple(sum(A[r][k] * x[k] for k in range(3)) % 3 for r in range(3)))
        return frozenset(img)
    SUB = [subspace(i) for i in range(26)]

    def dim_of(S):
        return {1: 0, 3: 1, 9: 2, 27: 3}[len(S)]
    rk = {}
    for i, j in combinations(range(26), 2):
        Dm = [[(labels[i][2][a][b] - labels[j][2][a][b]) % 3 for b in range(3)] for a in range(3)]
        rk[(i, j)] = rank33(Dm)
        ok(rk[(i, j)] == dim_of(SUB[i]) + dim_of(SUB[j]) - 2 * dim_of(SUB[i] & SUB[j]), "projection rank formula")

    def near(i):
        return i in (0, 1, 2, 12, 13, 14)

    def inc(p_, h):
        return sum(a * b for a, b in zip(p_, h)) % 3 == 0

    def wval(i, j):
        ti, tj = labels[i][0], labels[j][0]
        if ti == tj and ti in ("pt", "pl"):
            if near(i) and near(j):
                return 36
            if near(i) != near(j):
                return -3
            return 15 if labels[i][1][1] == labels[j][1][1] else 11
        if {ti, tj} == {"pt", "pl"}:
            p_ = labels[i][1] if ti == "pt" else labels[j][1]
            h = labels[j][1] if ti == "pt" else labels[i][1]
            nn = near(i) + near(j)
            if inc(p_, h):
                ok(nn < 2, "a near point and a near plane are never incident")
                return 62 if nn == 1 else 70
            return {2: -10, 1: -29, 0: -32}[nn]
        st = {ti, tj}
        if st == {"zero", "whole"}:
            return -6
        k = i if ti in ("pt", "pl") else j
        if st == {"zero", "pt"} or st == {"whole", "pl"}:
            return 32 if near(k) else 25
        return 13 if near(k) else -4
    w = {e: wval(*e) for e in rk}
    return labels, rk, w, SUB, K


def by_rank(arr, rk):
    return tuple(sum(v for e, v in arr.items() if rk[e] == r) for r in (1, 2, 3))


ADDED = [(3, 24), (15, 25), (3, 15), (4, 24), (7, 24), (13, 25), (5, 24), (1, 24), (3, 18)]


def part_II1():
    section("[II.1] the instance: 26 projections, ranks, the table theta, supply S', demand D', prices")
    labels, rk, w, SUB, K = p26_instance()
    ok(Counter(rk.values()) == Counter({1: 69, 2: 156, 3: 100}), "rank counts 69, 156, 100")
    ok(by_rank(w, rk) == (3648, 924, -2868), "rank sums of theta")
    ok(sum(v for v in w.values() if v > 0) == 4806 and sum(v for v in w.values() if v < 0) == -3102, "positive and negative parts of theta")
    ok(all(v != 0 for v in w.values()), "theta has no zero entries")
    wp = dict(w)
    for a, b in ADDED:
        ok(rk[key(a, b)] == 1 and w[key(a, b)] > 0, "the nine added pairs are rank-one supply pairs")
        wp[key(a, b)] += 1
    Sp = {e: v for e, v in wp.items() if v > 0}
    Dp = {e: -v for e, v in wp.items() if v < 0}
    ok(sum(Sp.values()) == 4815 and sum(Dp.values()) == 3102, "|S'| = 4815, |D'| = 3102")
    ok(by_rank(Sp, rk) == (3657, 1158, 0) and by_rank(Dp, rk) == (0, 234, 2868), "S' and D' by rank")
    ok(len(Sp) == 153 and len(Dp) == 172, "153 admissible pairs, 172 demand pairs")
    ok(sum(1 for e in Sp if rk[e] == 1) == 69 and sum(1 for e in Sp if rk[e] == 2) == 84, "Gamma: 69 rank-one and 84 rank-two pairs")
    ok(sum(1 for e in Dp if rk[e] == 3) == 100 and sum(1 for e in Dp if rk[e] == 2) == 72, "demand pairs: 100 of rank 3, 72 of rank 2")
    ok(all(Dp.get(e, 0) == max(-w[e], 0) for e in rk), "D' = theta^- (the negative part of theta)")
    thp = {e: max(w[e], 0) for e in rk}
    ok(set(e for e in rk if thp[e] > 0) == set(Sp), "supp theta^+ = Gamma")
    ok(by_rank(thp, rk) == (3648, 1158, 0), "theta^+ carries 3648 rank-one and 1158 rank-two bits")
    ok(sign3(-3657 - 3, -924, 2868) > 0 and sign3(-3657 - 4, -924, 2868) < 0, "pr(D') - pr(S') in (3, 4)")
    say("   69, 156, 100 pairs of rank 1, 2, 3; Gamma has 153 pairs; D' has 3102 bits on 172 pairs")
    say("   pr(S') = 3657 + 1158 sqrt2 ~ %s ; pr(D') = 2868 sqrt3 + 234 sqrt2 ~ %s"
        % (dec_surd(3657, 1158, 0, 4), dec_surd(0, 234, 2868, 4)))
    return labels, rk, w, wp, Sp, Dp, SUB, K


def p26_group(labels):
    pts = {labels[i][1]: i for i in range(12)}
    pls = {labels[i][1]: i for i in range(12, 24)}

    def norm_first(v):
        for t in v:
            if t:
                return tuple((x * INV3[t]) % 3 for x in v)

    def norm_last(v):
        for t in reversed(v):
            if t:
                return tuple((x * INV3[t]) % 3 for x in v)

    def mul(g, h):
        return tuple(tuple(sum(g[i][k] * h[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))
    mats = [((1, 0, 0), (a, b, 0), (c, d, e)) for a, b, c, d, e in product(range(3), (1, 2), range(3), range(3), (1, 2))]
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    G = []
    for g in mats:
        gi = [h for h in mats if mul(g, h) == I3]
        ok(len(gi) == 1, "inverse inside the group")
        giT = tuple(tuple(gi[0][j][i] for j in range(3)) for i in range(3))
        perm = [None] * 26
        for p_, i in pts.items():
            perm[i] = pts[norm_first([sum(g[r][k] * p_[k] for k in range(3)) % 3 for r in range(3)])]
        for nv, i in pls.items():
            perm[i] = pls[norm_last([sum(giT[r][k] * nv[k] for k in range(3)) % 3 for r in range(3)])]
        perm[24], perm[25] = 24, 25
        G.append(tuple(perm))
    ok(len(set(G)) == 108, "a group of order 108 acting on the 26 sites")
    return G


def preserves(sig, rk, w, Sp, Dp):
    for e in rk:
        f = key(sig[e[0]], sig[e[1]])
        if not (rk[f] == rk[e] and w[f] == w[e] and (f in Sp) == (e in Sp) and Dp.get(f, 0) == Dp.get(e, 0)):
            return False
    return True


GAMMA_REPS = [(0, 1), (0, 15), (0, 24), (0, 25), (3, 4), (3, 6), (3, 15), (3, 24)]
DEM_REPS = [(0, 3), (0, 12), (0, 18), (3, 16), (3, 25), (24, 25)]


def part_II2(labels, rk, w, Sp, Dp, SUB, K):
    section("[II.2] symmetry: H (order 108), the correlation pi, the group G216, orbits")
    G = p26_group(labels)
    ok(all(preserves(g, rk, w, Sp, Dp) for g in G), "H preserves ranks, theta, Gamma and D'")
    allv = list(product(range(3), repeat=3))

    def perp(S):
        return frozenset(y for y in allv
                         if all(sum(x[i] * K[i][j] * y[j] for i in range(3) for j in range(3)) % 3 == 0 for x in S))
    idx = {S: i for i, S in enumerate(SUB)}
    pi = []
    for S in SUB:
        P = perp(S)
        ok(P in idx, "the K-orthogonal of a site is a site")
        pi.append(idx[P])
    pi = tuple(pi)
    ok(pi == (12, 14, 13, 16, 15, 17, 19, 18, 20, 22, 21, 23, 0, 1, 2, 5, 4, 3, 11, 10, 9, 8, 7, 6, 25, 24), "the correlation pi (U -> U perp) as a permutation")
    ok(all(12 <= pi[u] < 24 for u in range(12)) and pi[24] == 25 and pi[25] == 24, "pi swaps points and planes, 0 and W")
    ok(preserves(pi, rk, w, Sp, Dp), "pi preserves ranks, theta, Gamma and D'")
    pi2 = tuple(pi[pi[u]] for u in range(26))
    ok(pi2[1] == 2 and pi2 in set(G), "pi is not an involution (pi^2 maps slot 1 to slot 2), but pi^2 lies in H")
    G216 = sorted(set(G) | set(tuple(g[pi[u]] for u in range(26)) for g in G))
    ok(len(G216) == 216, "216 distinct permutations")
    Gs = set(G216)
    ok(tuple(range(26)) in Gs, "identity in G216")
    ok(all(tuple(s[t[u]] for u in range(26)) in Gs for s in G216 for t in G216), "G216 is closed under composition")
    ok(all(preserves(s, rk, w, Sp, Dp) for s in G216), "G216 preserves ranks, theta, Gamma and D'")

    def orbit(e):
        return sorted(set(key(s[e[0]], s[e[1]]) for s in G216))
    gam_orbs = [orbit(e) for e in GAMMA_REPS]
    dem_orbs = [orbit(e) for e in DEM_REPS]
    ok(sorted(f for o in gam_orbs for f in o) == sorted(Sp), "8 orbits partition Gamma")
    ok(sorted(f for o in dem_orbs for f in o) == sorted(Dp), "6 orbits partition the demand pairs")
    ok([len(o) for o in gam_orbs] == [6, 18, 6, 6, 18, 54, 27, 18], "Gamma orbit sizes")
    ok([rk[o[0]] for o in gam_orbs] == [2, 1, 1, 2, 2, 2, 1, 1], "Gamma orbit ranks")
    ok([len(o) for o in dem_orbs] == [54, 9, 36, 54, 18, 1], "demand orbit sizes")
    ok([rk[o[0]] for o in dem_orbs] == [2, 3, 3, 3, 2, 3], "demand orbit ranks")
    ok([Dp[o[0]] for o in dem_orbs] == [3, 10, 29, 32, 4, 6], "D' per demand pair on each orbit")
    ok(all(len(set(Dp[f] for f in o)) == 1 for o in dem_orbs), "D' is constant on demand orbits")
    ok(sum(len(o) * Dp[o[0]] for o in dem_orbs) == 3102, "demand total 3102")
    ok(all(len(set(w[f] for f in o)) == 1 for o in gam_orbs + dem_orbs), "theta is constant on all 14 orbits")
    say("   G216 = H u H pi is a group; 8 orbits on Gamma (sizes 6,18,6,6,18,54,27,18), 6 demand orbits")
    return G, pi, G216, gam_orbs, dem_orbs


def part_II3(rk, Sp, Dp):
    section("[II.3] shortest paths: SP(D') = 3336 + 2868 sqrt2")
    r = {}
    for (a, b), v in rk.items():
        r[(a, b)] = v
        r[(b, a)] = v
    for a, b, c in product(range(26), repeat=3):
        if a != b and b != c and a != c:
            ok(r[(a, c)] <= r[(a, b)] + r[(b, c)], "rank triangle inequality")
    ok(all(rk[e] in (1, 2) for e in Sp) and all(rk[e] in (2, 3) for e in Dp), "ranks on Gamma and on demand pairs")
    ok(all(rk[e] >= 1 for e in rk), "distinct sites have rank at least 1, so every price is at least 1")
    for (a, b) in Dp:
        mids = [m for m in range(26) if m not in (a, b) and key(a, m) in Sp and key(m, b) in Sp]
        if rk[(a, b)] == 3:
            ok(any(sorted([rk[key(a, m)], rk[key(m, b)]]) == [1, 2] for m in mids), "two-edge path 1 + sqrt2")
        else:
            ok(any(rk[key(a, m)] == 1 and rk[key(m, b)] == 1 for m in mids), "two-edge path of length 2")
    SPD = (sum(Dp[e] for e in Dp if rk[e] == 3) + 2 * sum(Dp[e] for e in Dp if rk[e] == 2),
           sum(Dp[e] for e in Dp if rk[e] == 3))
    ok(SPD == (3336, 2868), "SP(D') = 3336 + 2868 sqrt2")
    # rectangles: disjoint demand pairs {a,b}, {c,d} whose four cross pairs are admissible
    dem = sorted(Dp)
    nrect = [0, 0, 0]
    for i1 in range(len(dem)):
        for i2 in range(i1 + 1, len(dem)):
            a, b = dem[i1]
            c, d = dem[i2]
            if len({a, b, c, d}) < 4:
                continue
            cross = [key(a, c), key(b, d), key(a, d), key(b, c)]
            if not all(e in Sp for e in cross):
                continue
            nrect[0] += 1
            m1 = sorted([rk[cross[0]], rk[cross[1]]])
            m2 = sorted([rk[cross[2]], rk[cross[3]]])
            if rk[dem[i1]] == 3 and rk[dem[i2]] == 3:
                ok(sorted([m1, m2]) == [[1, 1], [2, 2]], "rank-three rectangle: matchings of ranks (1,1) and (2,2)")
                nrect[1] += 1
            else:
                ok(rk[dem[i1]] == 2 and rk[dem[i2]] == 2 and m1 == [1, 1] and m2 == [1, 1],
                   "rank-two rectangle: all four cross pairs of rank one")
                nrect[2] += 1
    ok(nrect == [306, 252, 54], "census: 306 rectangles, 252 of rank three and 54 of rank two")
    say("   rectangles: %d (%d with rank-three demand pairs, matchings of ranks 1,1 and 2,2; %d of rank two)"
        % tuple(nrect))
    say("   SP(D') = 3336 + 2868 sqrt2 ~ %s, attained by routing (an affine network)" % dec_surd(3336, 2868, 0, 4))


CUT_ORBIT_DATA = [None, None]


def point_set_orbits(G):
    lo_tab = []
    hi_tab = []
    for g in G:
        lo_tab.append([sum(1 << g[i] for i in range(6) if (m6 >> i) & 1) for m6 in range(64)])
        hi_tab.append([sum(1 << g[i + 6] for i in range(6) if (m6 >> i) & 1) for m6 in range(64)])
    seen = [False] * 4096
    reps = []
    for mk in range(4096):
        if seen[mk]:
            continue
        orb = set()
        for gi in range(len(G)):
            orb.add(lo_tab[gi][mk & 63] | hi_tab[gi][mk >> 6])
        for x in orb:
            seen[x] = True
        reps.append((mk, len(orb)))
    return reps


def scan_cuts(wt, reps, G):
    """min over nontrivial sides C (avoiding slot 24) of wt.delta_C for an H-invariant integer table wt,
    the number of zeros (weighted by orbit sizes) and the representative zero sides"""
    for g in G:
        for e in wt:
            ok(wt[key(g[e[0]], g[e[1]])] == wt[e], "scanned table is H-invariant")

    def ww(i, j):
        return wt[key(i, j)] if i != j else 0
    deg = [sum(ww(u, v) for v in range(26) if v != u) for u in range(26)]
    planes = list(range(12, 24))
    QQ = [0] * 4096
    WS = [[0] * 4096 for _ in range(12)]
    for jj in range(12):
        for mk in range(1, 4096):
            low = (mk & -mk).bit_length() - 1
            WS[jj][mk] = WS[jj][mk ^ (1 << low)] + ww(planes[jj], planes[low])
    for mk in range(1, 4096):
        top = mk.bit_length() - 1
        QQ[mk] = QQ[mk ^ (1 << top)] - 2 * WS[top][mk ^ (1 << top)]
    best = None
    zeros = 0
    zero_reps = []
    for P, osize in reps:
        for t in (0, 1):
            A = [i for i in range(12) if (P >> i) & 1] + ([25] if t else [])
            fA = sum(deg[u] for u in A) - 2 * sum(ww(A[i], A[j]) for i in range(len(A)) for j in range(i + 1, len(A)))
            lin_ = [deg[pj] - 2 * sum(ww(pj, u) for u in A) for pj in planes]
            LIN = [0] * 4096
            for mk in range(1, 4096):
                low = (mk & -mk).bit_length() - 1
                LIN[mk] = LIN[mk ^ (1 << low)] + lin_[low]
            for mk in range(4096):
                if not A and mk == 0:
                    continue
                v = fA + LIN[mk] + QQ[mk]
                if best is None or v < best:
                    best = v
                if v == 0:
                    zeros += osize
                    zero_reps.append(frozenset(A + [planes[j] for j in range(12) if (mk >> j) & 1]))
    return best, zeros, zero_reps


CUTS = [(0, 1, 2), (0, 1, 2, 3, 4, 12, 15, 17, 18, 20, 21, 23, 25), (0, 1, 3, 8, 12, 14, 15, 16, 18, 21, 23, 25),
        (0, 3, 4, 6, 7, 11, 12, 14, 15, 16, 17, 20, 21, 25), (0, 3, 4, 6, 8, 12, 14, 15, 16, 17, 18, 20, 23, 25),
        (0, 15, 16, 17), (3, 6, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22, 25), (3, 6, 10, 15, 18, 22)]
CUT_WEIGHTS = [r2(Fr(46, 53), Fr(-51, 106)), r2(Fr(-96, 53), Fr(141, 106)), r2(Fr(564, 53), Fr(-729, 106)),
               r2(Fr(810, 53), Fr(-570, 53)), r2(Fr(-1734, 53), Fr(2517, 106)), r2(Fr(816, 53), Fr(-1119, 106)),
               r2(Fr(191, 53), Fr(-259, 106)), r2(Fr(-116, 53), Fr(407, 212))]
TABLE_C = [([0, 9, 3, 3, 0, 0, 0, 0], 693), ([2, 4, 5, 1, 8, 24, 12, 5], 1842), ([4, 7, 3, 3, 10, 24, 9, 6], 1907),
           ([4, 5, 2, 4, 10, 30, 8, 9], 1835), ([4, 5, 2, 4, 8, 30, 10, 7], 1895), ([2, 0, 1, 1, 0, 18, 9, 3], 1020),
           ([0, 12, 0, 6, 12, 24, 9, 6], 2046), ([0, 6, 0, 0, 12, 24, 6, 6], 1386)]


def part_II4(rk, w, Sp, Dp, G, G216):
    section("[II.4] cuts: all 2^25 - 1 cuts, 431 tight cuts, theta', and the exact cut optimum (Theorem C)")
    reps = point_set_orbits(G)
    ok(len(reps) == 120 and sum(s for _, s in reps) == 4096, "120 orbits of point sets")
    CUT_ORBIT_DATA[0] = reps
    CUT_ORBIT_DATA[1] = G
    best, zeros, tight_reps = scan_cuts(w, reps, G)
    ok(best == 0 and zeros == 431, "theta.delta_C >= 0 for every side C; exactly 431 nontrivial cuts are tight")
    tight = set()
    for C in tight_reps:
        for g in G:
            tight.add(frozenset(g[u] for u in C))
    ok(len(tight) == 431, "the H-images of the tight representatives are exactly the 431 tight sides")
    for C in tight:
        val = sum(w[e] for e in rk if (e[0] in C) != (e[1] in C))
        ok(val == 0, "listed tight side is tight")
        ok(any((a in C) != (b in C) for (a, b) in ADDED), "every tight cut is crossed by one of the nine added pairs")
    say("   theta.delta_C = 0 on 431 cuts and >= 1 on all others; each tight cut is crossed by an added pair,")
    say("   so (S' - D').delta_C = theta'.delta_C = theta.delta_C + #(added pairs crossing C) >= 1 for every cut")
    for z in CUT_WEIGHTS:
        ok(r2sign(z) > 0, "cut weights are positive")
    for C in CUTS:
        ok(frozenset(C) in tight, "each dual cut is theta-tight")
    gorbs = [sorted(set(key(s[e[0]], s[e[1]]) for s in G216)) for e in GAMMA_REPS]
    sizes = [len(o) for o in gorbs]
    for C, (row, dval) in zip(CUTS, TABLE_C):
        Cs = set(C)
        ok([sum(1 for (a, b) in o if (a in Cs) != (b in Cs)) for o in gorbs] == row, "table: crossing counts")
        ok(sum(d for (a, b), d in Dp.items() if (a in Cs) != (b in Cs)) == dval, "table: D'(C)")
    for k in range(8):
        lhs = r2(0)
        for (row, dval), z in zip(TABLE_C, CUT_WEIGHTS):
            lhs = r2add(lhs, r2scale(row[k], z))
        target = r2(sizes[k]) if rk[GAMMA_REPS[k]] == 1 else r2(0, sizes[k])
        ok(lhs == target, "table identity: sum_i z_i A[k][i] = |O_k| pr(O_k)")
    tv = r2(0)
    for (row, dval), z in zip(TABLE_C, CUT_WEIGHTS):
        tv = r2add(tv, r2scale(dval, z))
    ok(tv == r2(3648, 1158), "table identity: sum_i z_i D'(C_i) = 3648 + 1158 sqrt2")
    pr = {e: (r2(1) if rk[e] == 1 else r2(0, 1)) for e in rk}
    cert = {e: r2(0) for e in rk}
    for C, z in zip(CUTS, CUT_WEIGHTS):
        Cs = set(C)
        for e in rk:
            cnt = sum(1 for s in G216 if (s[e[0]] in Cs) != (s[e[1]] in Cs))
            if cnt:
                cert[e] = r2add(cert[e], r2scale(Fr(cnt, 216), z))
    ok(all(cert[e] == pr[e] for e in Sp), "the averaged cut combination equals pr on every admissible pair")
    val = r2(0)
    for e, d in Dp.items():
        val = r2add(val, r2scale(d, cert[e]))
    ok(val == r2(3648, 1158), "the cut certificate proves 3648 + 1158 sqrt2")
    thp_price = r2(0)
    for e in rk:
        if w[e] > 0:
            thp_price = r2add(thp_price, r2(w[e]) if rk[e] == 1 else r2(0, w[e]))
    ok(thp_price == r2(3648, 1158), "pr(theta^+) = 3648 + 1158 sqrt2 (sharpness)")
    ok(r2lt(val, r2(3657, 1158)) and sign3(3648, 1158 - 234, -2868) < 0, "3648 + 1158 sqrt2 < pr(S') < pr(D')")
    say("   cut optimum = 3648 + 1158 sqrt2 ~ %s (primal theta^+, dual: 8 tight cut orbits)" % dec_surd(3648, 1158, 0, 4))
    return tight


# [II.5] binary two-level placements and Theorem A (6204)
def gf_mul(a, b, k, poly):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if (a >> k) & 1:
            a ^= poly
    return r


def gf_expo(a, e, k, poly):
    r = 1
    base = a
    while e:
        if e & 1:
            r = gf_mul(r, base, k, poly)
        base = gf_mul(base, base, k, poly)
        e >>= 1
    return r


def gf_order(a, k, poly):
    x = a
    o = 1
    while x != 1:
        x = gf_mul(x, a, k, poly)
        o += 1
    return o


def gf_rank(M, k, poly):
    q_ = 1 << k
    M = [list(r) for r in M]
    nr = len(M)
    nc = len(M[0]) if nr else 0
    r = 0
    for c in range(nc):
        piv = None
        for i in range(r, nr):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        iv = gf_expo(M[r][c], q_ - 2, k, poly)
        M[r] = [gf_mul(x, iv, k, poly) for x in M[r]]
        for i in range(nr):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [a ^ gf_mul(f, b, k, poly) for a, b in zip(M[i], M[r])]
        r += 1
    return r


def tworeal_matrices(n, edges, k, poly):
    """R_i e_x = c^(i s_i(x)) e_(x + e_i), s_i(x) = (-1)^((Bx)_i), B_ij = 0 on edges, 1 otherwise (B_ii = 1);
    vertices are 1..n and c = x (the class of the variable), whose order must be odd and > 2n"""
    c = 2
    o = gf_order(c, k, poly)
    ok(o % 2 == 1 and o > 2 * n, "c has odd order > 2n")
    B = [[0 if (key(i, j) in edges) else 1 for j in range(1, n + 1)] for i in range(1, n + 1)]
    N = 1 << n
    R = []
    for i in range(1, n + 1):
        M = [[0] * N for _ in range(N)]
        for x in range(N):
            bx = sum(B[i - 1][j] * ((x >> j) & 1) for j in range(n)) % 2
            e = (i if bx == 0 else -i) % o
            M[x ^ (1 << (i - 1))][x] = gf_expo(c, e, k, poly)
        R.append(M)
    return R


def part_II5(rk, Sp, Dp):
    section("[II.5] binary two-level placements and Theorem A (6204)")
    for n, k, poly in ((3, 3, 0b1011), (4, 4, 0b10011)):
        pairs = list(combinations(range(1, n + 1), 2))
        N = 1 << n
        cnt = 0
        for mask in range(1 << len(pairs)):
            edges = set(pairs[t] for t in range(len(pairs)) if (mask >> t) & 1)
            R = tworeal_matrices(n, edges, k, poly)
            for M in R:
                sq = [[0] * N for _ in range(N)]
                for a in range(N):
                    for b in range(N):
                        if M[a][b]:
                            for c_ in range(N):
                                if M[b][c_]:
                                    sq[a][c_] ^= gf_mul(M[a][b], M[b][c_], k, poly)
                ok(all(sq[a][b] == (1 if a == b else 0) for a in range(N) for b in range(N)), "R_i squared = 1")
            for (i, j) in pairs:
                D = [[R[i - 1][a][b] ^ R[j - 1][a][b] for b in range(N)] for a in range(N)]
                rr = gf_rank(D, k, poly)
                ok(rr == (N >> 1 if (i, j) in edges else N), "rank of R_i - R_j is 2^(n-1) on edges, 2^n otherwise")
                cnt += 1
        say("   n = %d over F_%d: all %d graphs, %d pairs checked" % (n, 1 << k, 1 << len(pairs), cnt))
    sub = [0, 3, 15, 24, 25]
    edges = set(key(a + 1, b + 1) for a, b in combinations(range(5), 2) if key(sub[a], sub[b]) in Sp)
    R = tworeal_matrices(5, edges, 6, 0b1000011)
    for (i, j) in combinations(range(1, 6), 2):
        D = [[R[i - 1][a][b] ^ R[j - 1][a][b] for b in range(32)] for a in range(32)]
        ok(gf_rank(D, 6, 0b1000011) == (16 if (i, j) in edges else 32), "n = 5 over F_64 on an induced subgraph of Gamma")
    ok(gf_order(2, 6, 0b1000011) == 63, "x has multiplicative order 63 in F_64 = F_2[x] mod (x^6 + x + 1)")
    for u, v in combinations(range(26), 2):
        i, j = u + 1, v + 1
        b = 0 if key(u, v) in Sp else 1
        sgn = 1 if b == 0 else -1
        for si, sj in product((1, -1), repeat=2):
            t = j * sj + sgn * i * si
            tp = -sgn * j * sj - i * si
            if b == 0:
                ok(t + tp == 0, "t + t' = 0 on admissible pairs")
            else:
                ok(t + tp == 2 * (j * sj - i * si) and 0 < abs(j * sj - i * si) <= 51 < 63, "0 < |t + t'| halved <= 51")
                ok((t + tp) % 63 != 0, "c^(t + t') != 1 on demand pairs")
    tau_val = sum(2 * d for d in Dp.values())
    ok(tau_val == 6204 and all(rk[e] >= 1 for e in Sp), "tau = 1 + 1_(Gamma^c) has tau.D' = 6204 and tau <= pr on Gamma")
    say("   every admissible affine network implementing D' has price >= 6204 (Theorem A)")


# [II.6] the main certificate (Theorem B) and its optimality within the family (Proposition B')
F4MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]     # 2 = w, 3 = w^2 = w + 1
F4INV = {1: 1, 2: 3, 3: 2}


def f4vec(s):
    return tuple("01wW".index(ch) for ch in s)


def f4rank(vecs):
    rows = [list(v) for v in vecs]
    if not rows:
        return 0
    n = len(rows[0])
    r = 0
    for c in range(n):
        p = None
        for i in range(r, len(rows)):
            if rows[i][c]:
                p = i
                break
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        iv = F4INV[rows[r][c]]
        rows[r] = [F4MUL[iv][x] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [a ^ F4MUL[f][b] for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def f4dot(x, y):
    s = 0
    for a, b in zip(x, y):
        s ^= F4MUL[a][b]
    return s


CONF_C = [["011"], ["110"], ["10W"], ["1Ww"], ["10w"], ["010"], ["1W0"], ["11W"], ["01w"], ["1WW"], ["1w0"], ["01W"],
          ["10w", "010"], ["101", "01W"], ["101", "01w"], ["1W0", "001"], ["010", "001"], ["10w", "011"],
          ["10W", "01w"], ["10W", "010"], ["10w", "01W"], ["100", "01W"], ["100", "010"], ["10w", "01w"],
          [], ["100", "010", "001"]]
NORMALS_C = ["10W", "1W1", "1w1", "1w0", "100", "1WW", "1Ww", "10w", "1wW", "01w", "001", "11W"]
DEFECTS_C = [(0, 15), (1, 21), (2, 20)]
CONF_E = [["101W", "010w"], ["1011", "010w"], ["101w", "0101"], ["01wW"], ["10W1"], ["1WwW"], ["1000"], ["1100"],
          ["1W00"], ["1www"], ["0011"], ["1wWW"], ["10W1", "01wW"], ["1w00", "0011"], ["1000", "0100"],
          ["1000", "010w", "001W"], ["1001", "010w", "001w"], ["100w", "010w", "0011"], ["100W", "0101", "0011"],
          ["1001", "0101", "001W"], ["1000", "0101", "001w"], ["100w", "010w", "001W"], ["1000", "010w", "0011"],
          ["1001", "010w", "0010"], [], ["1000", "0100", "0010", "0001"]]
NORMALS_E = ["01wW", "1ww1", "11WW", "1www", "11W1", "01w1", "11wW", "01WW", "1w01"]
E_DEFECT_REPS = [(0, 24), (3, 15), (0, 3), (0, 12), (3, 16), (3, 25), (24, 25)]


def f2_of_f4(vecs, n):
    """F_2-basis (bitmasks of 2n bits) of the F_4-span of vecs; coordinate j occupies bits 2j, 2j+1"""
    out = []
    for v in vecs:
        for c in (1, 2):
            m = 0
            for j, a in enumerate(v):
                m |= F4MUL[c][a] << (2 * j)
            out.append(m)
    return out


def check_config(name, conf, n, rk, G216):
    vec = [[f4vec(s) for s in sp] for sp in conf]
    ok(all(len(v) == n for sp in vec for v in sp), name + ": vectors of length n")
    dims = [f4rank(sp) for sp in vec]
    ok(all(dims[u] == len(vec[u]) for u in range(26)), name + ": spanning vectors are independent")
    d4 = {}
    for u, v in combinations(range(26), 2):
        d4[(u, v)] = 2 * f4rank(vec[u] + vec[v]) - dims[u] - dims[v]
    m = 2 * n
    V = []
    for u in range(26):
        X = f2_of_f4(vec[u], n)
        xs = [y for y in range(1 << m) if all(popcount(y & x) % 2 == 0 for x in X)]
        ok(len(xs) == (1 << (m - f2rank(X))), name + ": X^perp has the complementary dimension")
        Vu = X + [y << m for y in xs]
        ok(f2rank(Vu) == m, name + ": the placement subspaces have common dimension 2n")
        V.append(Vu)
    for u, v in combinations(range(26), 2):
        delta = f2rank(V[u] + V[v]) - m           # = m - dim(V_u cap V_v)
        ok(delta == 2 * d4[(u, v)], name + ": placement metric = F_2 subspace distance = 2 d4")
    dist = {}
    for (u, v), d in d4.items():
        dist[(u, v)] = 2 * d
        dist[(v, u)] = 2 * d
    avg = {}
    for e in d4:
        avg[e] = Fr(sum(dist[(s[e[0]], s[e[1]])] for s in G216), 216)
    return d4, avg, dims


def part_II6(rk, Sp, Dp, G216, gam_orbs, dem_orbs):
    section("[II.6] Theorem B: every admissible affine network costs >= 3762 + 2442 sqrt2; Proposition B'")
    d4C, avgC, dimsC = check_config("C", CONF_C, 3, rk, G216)
    ok(dimsC == [1] * 12 + [2] * 12 + [0, 3], "C: points, lines, 0 and the whole space")
    vecC = [[f4vec(s) for s in sp] for sp in CONF_C]
    for t in range(12):
        h = f4vec(NORMALS_C[t])
        ok(all(f4dot(v, h) == 0 for v in vecC[12 + t]), "C: line spanned inside its normal hyperplane")
    pC = [tuple(v[0]) for v in vecC[:12]]
    ok(len(set(tuple(F4MUL[c][x] for x in p) for p in pC for c in (1, 2, 3))) == 36, "C: 12 distinct points")
    ok(len(set(tuple(F4MUL[c][x] for x in f4vec(h)) for h in NORMALS_C for c in (1, 2, 3))) == 36, "C: 12 distinct lines")
    for (u, v), d in d4C.items():
        if (u, v) in DEFECTS_C:
            ok(d == 3 and rk[(u, v)] == 1, "C: listed defect (a broken incidence)")
        else:
            ok(d == rk[(u, v)], "C: subspace distance equals the F_3 rank outside the defects")
    for (u, v) in DEFECTS_C:
        ok(u in (0, 1, 2) and 15 <= v <= 23, "C: the defects are near point - far plane pairs")
    say("   C (in F_4^3): d = 2 r except on the 3 incident pairs (0,15), (1,21), (2,20), where d = 2 r + 4")
    d4E, avgE, dimsE = check_config("E", CONF_E, 4, rk, G216)
    ok(dimsE == [2] * 3 + [1] * 9 + [2] * 3 + [3] * 9 + [0, 4], "E: near points and near planes are lines")
    vecE = [[f4vec(s) for s in sp] for sp in CONF_E]
    for t in range(9):
        h = f4vec(NORMALS_E[t])
        ok(all(f4dot(v, h) == 0 for v in vecE[15 + t]), "E: far plane spanned inside its normal hyperplane")
    Fset = set()
    for e in E_DEFECT_REPS:
        for s in G216:
            Fset.add(key(s[e[0]], s[e[1]]))
    for e, d in d4E.items():
        ok(d == rk[e] + (1 if e in Fset else 0), "E: subspace distance = r + [pair in the seven shifted orbits]")
    ok(len(Fset) == 6 + 27 + 54 + 9 + 54 + 18 + 1, "E: the seven shifted orbits have 169 pairs")

    def e_meet(u, v):
        return dimsE[u] + dimsE[v] - f4rank(vecE[u] + vecE[v])

    def e_in(u, v):
        return e_meet(u, v) == dimsE[u]
    for p_ in range(3, 12):
        for h in range(15, 24):
            ok(e_in(p_, h) == (rk[(p_, h)] == 1), "E: far points lie on far planes as in PG(2,3)")
    for u in range(3):
        ok([h for h in range(15, 24) if e_in(u, h)] == [h for h in range(15, 24) if rk[(u, h)] == 1]
           and len([h for h in range(15, 24) if e_in(u, h)]) == 3, "E: a near-point line lies in its three far planes")
        ok(not any(e_in(p_, u) for p_ in range(3, 12)), "E: no far point lies on a near-point line")
    for u in range(12, 15):
        ok([p_ for p_ in range(3, 12) if e_in(p_, u)] == [p_ for p_ in range(3, 12) if rk[(p_, u)] == 1]
           and len([p_ for p_ in range(3, 12) if e_in(p_, u)]) == 3, "E: a near-plane line contains its three far points")
        ok(not any(e_in(u, h) for h in range(15, 24)), "E: no near-plane line lies in a far plane")
    for u, v in combinations(range(3), 2):
        ok(e_meet(u, v) == 1 and e_meet(u + 12, v + 12) == 1, "E: near-point lines meet, near-plane lines meet")
    for u in range(3):
        for v in range(12, 15):
            ok(e_meet(u, v) == 0, "E: a near-point line and a near-plane line are skew")
    say("   E (in F_4^4): d = 2 r + 2 on the orbits of (0,24), (3,15), (0,3), (0,12), (3,16), (3,25), (24,25); d = 2 r elsewhere")
    tabC = [avgC[o[0]] for o in gam_orbs] + [avgC[o[0]] for o in dem_orbs]
    tabE = [avgE[o[0]] for o in gam_orbs] + [avgE[o[0]] for o in dem_orbs]
    ok(tabC == [4, Fr(8, 3), 2, 4, 4, 4, 2, 2] + [4, 6, 6, 6, 4, 6], "averaged C on the 14 orbits")
    ok(tabE == [4, 2, 4, 4, 4, 4, 4, 2] + [6, 8, 6, 8, 6, 8], "averaged E on the 14 orbits")
    for o in gam_orbs + dem_orbs:
        ok(all(avgC[f] == avgC[o[0]] and avgE[f] == avgE[o[0]] for f in o), "averages are constant on orbits")
    y0 = r2(Fr(8, 3), Fr(-5, 3))
    yC = r2(Fr(-1, 2), Fr(1, 2))
    yE = r2(Fr(-1, 6), Fr(1, 6))
    ok(r2sign(y0) > 0 and r2sign(yC) > 0 and r2sign(yE) > 0, "the three weights are positive")
    pr = {e: (r2(1) if rk[e] == 1 else r2(0, 1)) for e in rk}
    cert = {}
    for e in rk:
        tau = 1 if e in Sp else 2
        cert[e] = r2add(r2add(r2scale(tau, y0), r2scale(avgC[e], yC)), r2scale(avgE[e], yE))
    XS = [0, 71, 28, 16, 0, Fr(391, 9), Fr(772, 9), 0]
    x = {}
    for o, xv in zip(gam_orbs, XS):
        for f in o:
            x[f] = Fr(xv)
    pxs = r2(0)
    for e in Sp:
        pxs = r2add(pxs, r2scale(x[e], pr[e]))
    ok(pxs == r2(3762, 2442), "the supply x has price 3762 + 2442 sqrt2")
    ok(sum(x[e] for e in Sp) == 6204, "tau.x = 6204 = tau.D'")
    ok(sum(avgC[e] * x[e] for e in Sp) == 18144 and sum(avgE[e] * x[e] for e in Sp) == 22260,
       "averaged C and E against x equal their values against D'")
    wx = {e: (9 * x[e] if e in Sp else -9 * Dp[e]) for e in rk}
    ok(all(v.denominator == 1 for v in wx.values()), "9 (x - D') is integral")
    mn, zx, tx = scan_cuts({e: int(v) for e, v in wx.items()}, CUT_ORBIT_DATA[0], CUT_ORBIT_DATA[1])
    ok(mn >= 0, "x satisfies every cut constraint x(C) >= D'(C)")
    say("   x (per pair on the Gamma orbits) = 0, 71, 28, 16, 0, 391 ninths, 772 ninths, 0 : price L, all cuts satisfied;")
    say("   so L is the exact optimum of the certificate LP over cuts and the G216-images of tau, C and E")
    tight = 0
    for e in Sp:
        ok(r2le(cert[e], pr[e]), "certificate <= price on every admissible pair")
        if cert[e] == pr[e]:
            tight += 1
    ok(tight == 153 - 18, "tight on every admissible pair except the 18 pairs of the orbit of (3,24)")
    ok(cert[(3, 24)] == r2(Fr(4, 3), Fr(-1, 3)), "value (4 - sqrt2) thirds on the orbit of (3,24)")
    dem_vals = [cert[o[0]] for o in dem_orbs]
    ok(dem_vals == [r2(Fr(7, 3), Fr(-1, 3)), r2(1, 1), r2(Fr(4, 3), Fr(2, 3)), r2(1, 1), r2(Fr(7, 3), Fr(-1, 3)), r2(1, 1)],
       "certificate values on the six demand orbits")
    val = r2(0)
    for e, d in Dp.items():
        val = r2add(val, r2scale(d, cert[e]))
    ok(val == r2(3762, 2442), "the certificate value is 3762 + 2442 sqrt2")
    ok(sum(2 * d for d in Dp.values()) == 6204, "tau.D' = 6204")
    ok(sum(2 * d4C[e] * d for e, d in Dp.items()) == 18144, "delta_C.D' = 18144 = 2 r.D'")
    ok(sum(2 * d4E[e] * d for e, d in Dp.items()) == 22260, "delta_E.D' = 22260")
    ok(sum(rk[e] * d for e, d in Dp.items()) == 9072, "r.D' = 9072")
    tot = r2add(r2add(r2scale(6204, y0), r2scale(18144, yC)), r2scale(22260, yE))
    ok(tot == r2(3762, 2442), "6204 y0 + 18144 yC + 22260 yE = 3762 + 2442 sqrt2")
    L = r2(3762, 2442)
    ok(r2sub(r2(3336, 2868), L) == r2(-426, 426), "SP(D') - L = 426 (sqrt2 - 1)")
    ok(r2lt(r2(5046, 1158), L), "L exceeds the two-level plus cut ceiling 5046 + 1158 sqrt2")
    ok(r2lt(r2(6204), L), "L > 6204")
    ok(sign3(3762, 2442 - 234, -2868) > 0, "L > pr(D') = 2868 sqrt3 + 234 sqrt2")
    ok(r2lt(L, r2(3586, 2668)), "L < 3586 + 2668 sqrt2 (the gadget network of earlier work)")
    ok(r2sub(r2(3586, 2668), L) == r2(-176, 226), "gap to the gadget network of earlier work = 226 sqrt2 - 176")
    ok(sign3(-176 - 143, 226, 0) > 0 and sign3(-176 - 144, 226, 0) < 0, "226 sqrt2 - 176 in (143, 144)")
    ok(sign3(-426 - 176, 426, 0) > 0 and sign3(-426 - 177, 426, 0) < 0, "426 (sqrt2 - 1) in (176, 177)")
    ok(sign3(-426 * 100, 426 * 100, 0) > 0 and 426 * 100 * 1000 < 239 * 7392 * 100, "the loss is below 2.39 percent of SP(D')")
    ok(r2lt(r2sub(r2(3336, 2868), L), r2scale(Fr(239, 10000), r2(3336, 2868))), "SP(D') - L < 0.0239 SP(D')")
    say("   L = 3762 + 2442 sqrt2 ~ %s ; SP(D') - L = 426 (sqrt2 - 1) ~ %s ; gadget network - L ~ %s"
        % (dec_surd(3762, 2442, 0, 4), dec_surd(-426, 426, 0, 4), dec_surd(-176, 226, 0, 4)))


# [II.7] Plucker words: block formula, K-way rank sums, shared selectors, the gadget barrier
SIGMA_CACHE = []


def sigma_table(nmax):
    """Sigma(n) = sum_s C(n,s) 2^min(s,n-s) and the central binomials, n = 0..nmax"""
    sig = [1]
    cen = [1]
    row = [1]
    for n in range(1, nmax + 1):
        row = [1] + [row[i] + row[i + 1] for i in range(len(row) - 1)] + [1]
        sig.append(sum(row[s] << min(s, n - s) for s in range(n + 1)))
        cen.append(row[n >> 1])
    return sig, cen


def Sigma(n):
    return SIGMA_CACHE[0][0][n]


def s_of(n):
    return 2 * n - ceil_log2((Sigma(n) + 1) >> 1)


def word_flattenings(n):
    """for each word T (a subset of [n] as a bitmask) the row bitmasks of W_T across cut 1 = {a,c}|{b,d}
    and across cut 2 = {a,d}|{b,c}; rows and columns are indexed by pairs of n-bit legs"""
    N = 1 << n
    out = {}
    for T in range(1 << n):
        rows1 = [0] * (N * N)
        rows2 = [0] * (N * N)
        for a, b, c, d in product(range(N), repeat=4):
            val = 1
            for k in range(n):
                ak, bk, ck, dk = (a >> k) & 1, (b >> k) & 1, (c >> k) & 1, (d >> k) & 1
                if (T >> k) & 1:
                    val &= (ak ^ ck) & (bk ^ dk)
                else:
                    val &= (ak ^ dk) & (bk ^ ck)
            if val:
                rows1[a * N + c] |= 1 << (b * N + d)
                rows2[a * N + d] |= 1 << (b * N + c)
        out[T] = (rows1, rows2)
    return out


def block_formula(n, fam):
    """sum over S of 2^(n - |S|) dim(g_S A_S), A_S = F_2[x_i : i in S] mod (x_i^2), g_S = sum of x^T, T in fam, T in S"""
    total = 0
    for S in range(1 << n):
        subs = [K for K in range(1 << n) if K & ~S == 0]
        idx = {K: i for i, K in enumerate(subs)}
        Ts = [T for T in subs if fam >> T & 1]
        rows = []
        for K in subs:
            row = 0
            for T in Ts:
                if T & K == 0:
                    row ^= 1 << idx[T | K]
            rows.append(row)
        total += (1 << (n - popcount(S))) * f2rank(rows)
    return total


def part_II7():
    section("[II.7] Plucker words: block formula, K-way rank sums, shared selectors, Theorem D, Corollary D'")
    SIGMA_CACHE.append(sigma_table(1100))
    sig, cen = SIGMA_CACHE[0]
    ok([s_of(n) for n in range(1, 14)] == [2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 8], "s(1..13)")
    ok(Sigma(15) == 2532054 and s_of(15) == 9 and s_of(27) == 16, "Sigma(15) = 2532054, s(15) = 9, s(27) = 16")
    for n in range(1, 4):
        WF = word_flattenings(n)
        words = list(range(1 << n))
        full_word = (1 << n) - 1
        NN_ = 1 << n
        for a, b, c, d in product(range(NN_), repeat=4):
            rv = 1
            for k in range(n):
                rv &= ((a >> k) ^ (b >> k)) & ((c >> k) ^ (d >> k)) & 1
            sv = 0
            for T in words:
                sv ^= (WF[T][0][a * NN_ + c] >> (b * NN_ + d)) & 1
            ok(sv == rv, "Plucker expansion: R_n is the sum of the words W_T, pointwise")
        rank1 = {}
        rank2 = {}
        for fam in range(1 << len(words)):
            r1 = [0] * len(WF[0][0])
            r2_ = [0] * len(WF[0][0])
            for T in words:
                if (fam >> T) & 1:
                    r1 = [x ^ y for x, y in zip(r1, WF[T][0])]
                    r2_ = [x ^ y for x, y in zip(r2_, WF[T][1])]
            rank1[fam] = f2rank(r1)
            rank2[fam] = f2rank(r2_)
        full = (1 << len(words)) - 1
        ok(rank1[full] == ipow(4, n) and rank2[full] == ipow(4, n), "R_n has rank 4^n across both cuts")
        for fam in range(1 << len(words)):
            ok(rank1[fam] == block_formula(n, fam), "block formula (exact) for an arbitrary family")
            cfam = sum(1 << (full_word ^ T) for T in words if (fam >> T) & 1)
            ok(rank2[fam] == rank1[cfam], "swap: the second cut is the first cut of the complemented family")
            lb1 = sum(1 << (n - popcount(T)) for T in words if (fam >> T) & 1)
            lb2 = sum(1 << popcount(T) for T in words if (fam >> T) & 1)
            ok(rank1[fam] >= lb1 and rank2[fam] >= lb2, "family rank >= block-formula lower bound")
        worst = None
        for K in range(2, 5):
            for lab in product(range(K), repeat=len(words)):
                fams = [0] * K
                for T, j in zip(words, lab):
                    fams[j] |= 1 << T
                if n <= 2:
                    ok(sum(rank1[x] for x in fams) >= ipow(4, n) and sum(rank2[x] for x in fams) >= ipow(4, n),
                       "subadditivity: each cut sum >= 4^n")
                for ori in product((1, 2), repeat=K):
                    tot = sum(rank1[fams[j]] if ori[j] == 1 else rank2[fams[j]] for j in range(K))
                    ok(tot >= Sigma(n), "K-way rank sum >= Sigma(n)")
                    if worst is None or tot < worst:
                        worst = tot
        say("   n = %d: block formula exact for all %d families; K-way sums for K = 2..4 (minimum %d, Sigma(n) = %d)"
            % (n, 1 << len(words), worst, Sigma(n)))
    for n in range(1, 61):
        S = Sigma(n)
        base = ceil_log2((S + 1) >> 1)
        for k in range(1, 13):
            ok(ceil_log2(divmod(S + (1 << k) - 1, 1 << k)[0]) >= base - (k - 1), "label width loses <= k - 1 bits")
    # Steiner rounding: sum of ceil log2 K_i - ceil log2 prod K_i lies in [0, k - 1]
    for kk in (1, 2, 3):
        for Ks in product(range(1, 17), repeat=kk):
            P = 1
            for x in Ks:
                P *= x
            dlt = sum(ceil_log2(x) for x in Ks) - ceil_log2(P)
            ok(0 <= dlt <= kk - 1, "Steiner rounding")
    Cstar = r2(-2, 2)
    ok(r2sign(Cstar) > 0 and r2lt(Cstar, r2(1)) and r2lt(Cstar, r2(3)), "0 < C* = 2 sqrt2 - 2 < 1 < 3")
    ok(r2sub(r2(0, 2), r2(2)) == Cstar, "C* = price of two rank-two pairs minus two rank-one pairs")
    # sigma3 = sup (sqrt2 s(n) - 3) over 2n, attained at n = 27
    for n in range(1, 1023):
        s = s_of(n)
        ok(r2sign(r2sub(r2(-6 * n, 32 * n), r2(-162, 54 * s))) >= 0, "per-bit gadget saving <= sigma3 (n <= 1022)")
    ok(r2sub(r2(-6 * 27, 32 * 27), r2(-162, 54 * s_of(27))) == r2(0), "equality at n = 27")
    for n in range(1, 1101):
        e = s_of(n) - ((n + 1) >> 1) - 1
        ok(e < 0 or (1 << e) <= n + 1, "s(n) <= ceil(n halves) + 1 + log2(n + 1)")
        ok(cen[n] * (n + 1) >= (1 << n) and sig[n] >= cen[n] << (n >> 1), "central binomial and Sigma bounds")
    for n in range(1, 200):
        ok(2 * s_of(n) <= n + 1 + 2 + 2 * ceil_log2(n + 1), "s(n) <= (n+1) halves + 1 + ceil log2(n+1) for n < 200")
    lhs10 = r2scale(1023, r2(-6, 5))
    rhs10 = r2(-162, 27 * 25)             # 54 (sqrt2 (10 + 5 halves) - 3) = 675 sqrt2 - 162
    ok(r2le(rhs10, lhs10), "tail base case m = 10")
    ok(r2lt(r2(1095), lhs10) and r2lt(rhs10, r2(793)), "1023 (5 sqrt2 - 6) > 1095 > 793 > 675 sqrt2 - 162")
    ok(r2le(r2(0, 54), lhs10), "tail step: the left side is >= 54 sqrt2 from m = 10 on")
    ok(r2sign(r2(-6, 5)) > 0, "5 sqrt2 - 6 > 0")
    sig3 = r2(Fr(-3, 54), Fr(16, 54))
    bound = r2sub(r2(3336, 2868), r2add(r2scale(2868, sig3), r2mul(sig3, r2(0, 117))))
    ok(bound == r2(3426, Fr(36445, 18)), "gadget bound = 3426 + (36445 over 18) sqrt2")
    ok(r2mul(r2(0, 117), r2(0, 1)) == r2(234), "234 over sqrt2 = 117 sqrt2")
    ok(sign3(3426 - 6289, Fr(36445, 18), 0) > 0 and sign3(3426 - 6290, Fr(36445, 18), 0) < 0, "gadget bound in (6289, 6290)")
    ok(sign3(3426, Fr(36445, 18) - 234, -2868) > 0, "gadget bound > pr(D')")
    ok(r2lt(bound, r2(3586, 2668)), "consistent with the gadget network of earlier work (3586 + 2668 sqrt2)")
    ok([s_of(n) for n in range(1, 21)] == [2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12], "s(1..20)")
    ok(all(2 * s_of(n) <= n + 4 for n in range(1, 21)), "s(n) <= n halves + 2 for n <= 20")
    ok(all(3 * (k + 1) <= (1 << k) for k in range(4, 80)), "3 (k + 1) <= 2^k for k >= 4 (so log2 x < x over 3 for x >= 16)")
    ok(r2sign(r2sub(r2(142, 0), r2(0, 100))) > 0, "sqrt2 < 1.42")
    c142 = Fr(142, 100)
    ok(all(c142 * Fr(n + 4, 2) - 3 < Fr(6 * n, 5) for n in range(1, 21)), "n <= 20: 1.42 (n halves + 2) - 3 < 6 n over 5")
    ok(all(Fr(n, 2) + Fr(3, 2) + Fr(n + 1, 3) == Fr(5 * n + 11, 6) for n in range(21, 200)),
       "n halves + 3 halves + (n + 1) thirds = (5 n + 11) sixths")
    ok(c142 * Fr(5, 6) < Fr(1184, 1000) and c142 * Fr(11, 6) - 3 < 0 and Fr(1184, 1000) < Fr(6, 5),
       "n >= 21: 1.42 ((5 n + 11) sixths) - 3 < 1.184 n < 6 n over 5")
    for n in range(1, 1023):
        ok(r2le(r2(-3, s_of(n)), r2(Fr(6 * n, 5))), "sqrt2 s(n) - 3 <= 6 n over 5 (n <= 1022)")
    weak = r2sub(r2(3336, 2868), r2scale(Fr(3, 5), r2(2868, 117)))
    ok(weak == r2(Fr(8076, 5), Fr(13989, 5)), "weak gadget bound = (8076 + 13989 sqrt2) over 5")
    ok(sign3(Fr(8076, 5), Fr(13989, 5) - 234, -2868) > 0, "weak gadget bound > pr(D')")
    ok(sign3(Fr(8076, 5) - 5571, Fr(13989, 5), 0) > 0 and sign3(Fr(8076, 5) - 5572, Fr(13989, 5), 0) < 0, "weak bound in (5571, 5572)")
    ok(r2le(r2(-5, 4), r2(-3, 9)), "the earlier gadget saving 4 sqrt2 - 5 is below the per-gadget bound 9 sqrt2 - 3")
    ok(r2scale(50, r2(-5, 4)) == r2(-250, 200), "50 gadgets save 200 sqrt2 - 250")
    ok(ceil_log2(3572224) == 22 and ceil_log2((Sigma(15) + 1) >> 1) == 21, "w = 22 for r(15) = 3572224; the bound allows 21")
    say("   s(n) checked for n <= 1100; sigma3 = (16 sqrt2 - 3) over 54 for n <= 1022 and by the tail argument beyond")
    say("   gadget networks cost >= 3426 + (36445 over 18) sqrt2 ~ %s > pr(D'); weak form ~ %s"
        % (dec_r2(bound, 4), dec_r2(weak, 4)))


def part_II8():
    section("[II.8] the price ladder (all comparisons exact)")
    ladder = [("cut optimum 3648 + 1158 sqrt2 (Theorem C)", (3648, 1158, 0)), ("pr(S') = 3657 + 1158 sqrt2", (3657, 1158, 0)),
              ("pr(D') = 2868 sqrt3 + 234 sqrt2", (0, 234, 2868)),
              ("weak gadget bound (8076 + 13989 sqrt2) over 5", (Fr(8076, 5), Fr(13989, 5), 0)),
              ("Theorem A: 6204", (6204, 0, 0)), ("Theorem D: 3426 + 36445 sqrt2 over 18", (3426, Fr(36445, 18), 0)),
              ("two-level plus cut ceiling 5046 + 1158 sqrt2", (5046, 1158, 0)), ("Theorem B: 3762 + 2442 sqrt2", (3762, 2442, 0)),
              ("gadget network of earlier work 3586 + 2668 sqrt2", (3586, 2668, 0)), ("SP(D') = 3336 + 2868 sqrt2", (3336, 2868, 0))]
    vals = [(name, (Fr(t[0]), Fr(t[1]), Fr(t[2]))) for name, t in ladder]
    for (n1, a), (n2, b) in zip(vals, vals[1:]):
        ok(sign3(b[0] - a[0], b[1] - a[1], b[2] - a[2]) > 0, "ladder: %s < %s" % (n1, n2))
    for name, v in vals:
        if v[0].denominator == 1 and v[1].denominator == 1:
            say("   %-48s ~ %s" % (name, dec_surd(int(v[0]), int(v[1]), int(v[2]), 2)))
        else:
            say("   %-48s ~ %s" % (name, dec_r2((v[0], v[1]), 2)))


def main():
    self_audit()
    mark("[0]")
    part_I1()
    mark("[I.1]")
    part_I2()
    mark("[I.2]")
    part_I3()
    mark("[I.3]")
    part_I4()
    mark("[I.4]")
    part_I5()
    mark("[I.5]")
    part_I6()
    mark("[I.6]")
    part_I7()
    mark("[I.7]")
    part_I8()
    mark("[I.8]")
    labels, rk, w, wp, Sp, Dp, SUB, K = part_II1()
    mark("[II.1]")
    G, pi, G216, gam_orbs, dem_orbs = part_II2(labels, rk, w, Sp, Dp, SUB, K)
    mark("[II.2]")
    part_II3(rk, Sp, Dp)
    mark("[II.3]")
    part_II4(rk, w, Sp, Dp, G, G216)
    mark("[II.4]")
    part_II5(rk, Sp, Dp)
    mark("[II.5]")
    part_II6(rk, Sp, Dp, G216, gam_orbs, dem_orbs)
    mark("[II.6]")
    part_II7()
    mark("[II.7]")
    part_II8()
    mark("[II.8]")
    section("summary")
    prev = 0
    parts = []
    for tag, c in SECTION_COUNTS:
        parts.append("%s %d" % (tag, c - prev))
        prev = c
    say("   checks per section: " + ", ".join(parts))
    say("   checks run: %d, failures: %d" % (NCHECK[0], len(FAILS)))
    if FAILS:
        say("SOME CHECKS FAILED")
        sys.exit(1)
    say("ALL CHECKS PASSED")
    sys.exit(0)


if __name__ == "__main__":
    main()
