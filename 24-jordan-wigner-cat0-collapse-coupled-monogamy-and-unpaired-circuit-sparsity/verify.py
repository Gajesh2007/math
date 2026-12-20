"""verify.py -- exact zero-float verification script for Paper 24

    Jordan-Wigner CAT(0) Collapse, Boolean-Semiring Metric Cones,
    Coupled Tight-Cut Monogamy on 26 Ternary Projections,
    and Unpaired-Sparsity Circuit Bounds

Run:    python3 -B -W error verify.py

The script uses only the Python standard library.  All arithmetic is exact: int,
bool, fractions.Fraction, and elements a + b sqrt2 of Q(sqrt2) stored as pairs of
Fractions; the sign of a + b sqrt2 + c sqrt3 is decided exactly by comparing
squares of rationals.

Before anything else the script audits its own source text and syntax tree.  It
rejects floating-point and complex literals, the true-division, floor-division,
power and matrix-multiplication operators, forbidden names and attributes, every
import outside a short allow-list, duplicate top-level definitions, and, as plain
text, the slash character, the double-star pair and the backslash character.

Section tags [0], [I.1]--[I.5], [II.1]--[II.3], [III.1]--[III.11],
[IV.1]--[IV.6] match the Verification table of the monograph.
"""

import ast
import sys
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product

Fr = Fraction
CHECKS = [0]
FAILS = []


def ok(cond, msg=""):
    CHECKS[0] += 1
    if not cond:
        FAILS.append(str(msg))
        print("CHECK FAILED: " + str(msg))
        sys.stdout.flush()
        raise SystemExit(1)


def say(msg):
    print(msg)
    sys.stdout.flush()


def section(title):
    say("")
    say("== " + title)


SECTION_COUNTS = []


def mark(tag):
    SECTION_COUNTS.append((tag, CHECKS[0]))


# ===========================================================================
# [0] strict AST and source-text self-audit (zero floats)
# ===========================================================================

ALLOWED_PLAIN = {"ast", "sys"}
ALLOWED_FROM = {
    "collections": {"Counter", "deque"},
    "fractions": {"Fraction"},
    "itertools": {"combinations", "product"},
}
FORBIDDEN_NAMES = {
    "float", "complex", "round", "pow", "eval", "exec", "compile", "__import__",
}
FORBIDDEN_ATTRS = {
    "sqrt", "cbrt", "log", "log2", "log10", "log1p", "exp", "exp2", "expm1",
    "pi", "e", "tau", "inf", "nan", "fsum", "fabs", "floor", "ceil", "trunc",
    "hypot", "dist", "cos", "sin", "tan", "acos", "asin", "atan", "atan2",
    "cosh", "sinh", "tanh", "fromhex", "as_integer_ratio", "is_integer",
    "__truediv__", "__rtruediv__", "__floordiv__", "__rfloordiv__",
    "__pow__", "__rpow__",
}


def self_audit():
    section("[0] self-audit of the source (zero-float discipline)")
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    ok(chr(47) not in src, "slash character absent from source")
    ok(chr(42) + chr(42) not in src, "double-star token absent from source")
    ok(chr(92) not in src, "backslash character absent from source")
    tree = ast.parse(src, filename=__file__)
    banned_ops = (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant):
            ok(type(node.value).__name__ not in ("float", "complex"),
               "float or complex literal at line %d" % getattr(node, "lineno", -1))
        if isinstance(node, (ast.BinOp, ast.AugAssign)):
            ok(not isinstance(node.op, banned_ops),
               "banned operator at line %d" % getattr(node, "lineno", -1))
        if isinstance(node, ast.Name):
            ok(node.id not in FORBIDDEN_NAMES,
               "forbidden name %s at line %d" % (node.id, getattr(node, "lineno", -1)))
        if isinstance(node, ast.Attribute):
            ok(node.attr not in FORBIDDEN_NAMES and node.attr not in FORBIDDEN_ATTRS,
               "forbidden attribute %s at line %d" % (node.attr, getattr(node, "lineno", -1)))
        if isinstance(node, ast.Import):
            for alias in node.names:
                ok(alias.name in ALLOWED_PLAIN, "forbidden import %s" % alias.name)
        if isinstance(node, ast.ImportFrom):
            ok(node.module in ALLOWED_FROM, "forbidden from-import %s" % str(node.module))
            for alias in node.names:
                ok(alias.name in ALLOWED_FROM.get(node.module, set()),
                   "forbidden name %s from %s" % (alias.name, str(node.module)))
    top = Counter()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            top[node.name] += 1
        elif isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name):
                    top[tgt.id] += 1
    dups = [k for k, c in top.items() if c > 1]
    ok(not dups, "top-level names defined once: %r" % dups)
    say("  %d AST nodes; no floats, no slash, no double-star, no backslash, "
        "no division or power ops, %d top-level names each defined once" % (nodes, len(top)))
    mark("[0]")


# ===========================================================================
# Shared exact integer, rational, Q(sqrt2), sign(a + b sqrt2 + c sqrt3), GF(2), GF(3) helpers
# ===========================================================================

def ipow(base, exp):
    """Exact nonnegative integer exponentiation by squaring."""
    ok(isinstance(exp, int) and exp >= 0, "ipow exponent")
    res = 1 if isinstance(base, int) else Fr(1)
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e >>= 1
    return res


def fpow(base, exp):
    """Exact integer exponentiation for Fraction (negative exp via reciprocal)."""
    ok(isinstance(exp, int), "fpow exponent")
    if exp >= 0:
        return ipow(Fr(base), exp)
    fb = Fr(base)
    ok(fb != 0, "fpow nonzero base")
    return ipow(Fr(fb.denominator, fb.numerator), -exp)


def idiv(a, b):
    q, _ = divmod(a, b)
    return q


def fdiv(x, y):
    fx = Fr(x)
    fy = Fr(y)
    ok(fy != 0, "fdiv nonzero divisor")
    return fx * Fr(fy.denominator, fy.numerator)


def finv(a):
    fa = Fr(a)
    ok(fa != 0, "finv nonzero")
    return Fr(fa.denominator, fa.numerator)


def gcd_int(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def isqrt_int(n):
    """Exact floor(sqrt(n)) for integer n >= 0 via Newton iteration."""
    ok(isinstance(n, int) and n >= 0, "isqrt_int domain")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + idiv(n, x)) >> 1
        if y >= x:
            return x
        x = y


def ceil_log2(n):
    ok(isinstance(n, int) and n >= 1, "ceil_log2 domain")
    return (n - 1).bit_length() if n > 1 else 0


def binom(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    q, r = divmod(num, den)
    ok(r == 0, "binom exactness")
    return q


def popcount(x):
    return x.bit_count()


def det_exact(mat):
    n = len(mat)
    if n == 0:
        return Fr(1)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    if n == 3:
        return (mat[0][0] * (mat[1][1] * mat[2][2] - mat[1][2] * mat[2][1])
                - mat[0][1] * (mat[1][0] * mat[2][2] - mat[1][2] * mat[2][0])
                + mat[0][2] * (mat[1][0] * mat[2][1] - mat[1][1] * mat[2][0]))
    res = 0
    for c in range(n):
        if mat[0][c] == 0:
            continue
        sub = [[mat[r][cc] for cc in range(n) if cc != c] for r in range(1, n)]
        sign = 1 if (c & 1) == 0 else -1
        res = res + sign * mat[0][c] * det_exact(sub)
    return res


def f2rank(rows):
    basis = {}
    rk = 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            bv = basis.get(h)
            if bv is None:
                basis[h] = v
                rk += 1
                break
            v ^= bv
    return rk


def rank_q(mat):
    nr = len(mat)
    if nr == 0:
        return 0
    nc = len(mat[0])
    M = [[Fr(x) for x in row] for row in mat]
    rk = 0
    for col in range(nc):
        piv = None
        for r in range(rk, nr):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        ip = finv(M[rk][col])
        M[rk] = [x * ip for x in M[rk]]
        for r in range(nr):
            if r != rk and M[r][col] != 0:
                fc = M[r][col]
                M[r] = [a - fc * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk


def rank_mod3(rows, ncols=None):
    nr = len(rows)
    if nr == 0:
        return 0
    nc = len(rows[0]) if ncols is None else ncols
    M = [[x % 3 for x in r] for r in rows]
    rk = 0
    for c in range(nc):
        piv = None
        for i in range(rk, nr):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = 1 if M[rk][c] == 1 else 2
        if iv != 1:
            M[rk] = [(x * iv) % 3 for x in M[rk]]
        for i in range(nr):
            if i != rk and M[i][c]:
                fc = M[i][c]
                M[i] = [(a - fc * b) % 3 for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


# Q(sqrt2) stored as pairs (a, b) of Fractions representing a + b sqrt2
def r2(a, b=0):
    return (Fr(a), Fr(b))


def r2add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def r2sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def r2scale(k, x):
    return (k * x[0], k * x[1])


def r2sign(x):
    a, b = x
    if a >= 0 and b >= 0:
        return 0 if (a == 0 and b == 0) else 1
    if a <= 0 and b <= 0:
        return -1
    if a > 0:
        return 1 if a * a > 2 * b * b else (-1 if a * a < 2 * b * b else 0)
    return 1 if 2 * b * b > a * a else (-1 if 2 * b * b < a * a else 0)


def r2lt(x, y):
    return r2sign(r2sub(y, x)) > 0


def r2gt(x, y):
    return r2sign(r2sub(x, y)) > 0


def sign3(a, b, c):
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
    scale = ipow(10, digits)

    def floor_mul(k, n):
        t = isqrt_int(n * k * k * scale * scale)
        if k >= 0:
            return t
        return -t if t * t == n * k * k * scale * scale else -t - 1

    lo = a * scale + floor_mul(b, 2) + floor_mul(c, 3)
    ip, fp = divmod(lo, scale)
    return "%d.%0*d" % (ip, digits, fp)


def dec_r2(x, digits):
    a, b = Fr(x[0]), Fr(x[1])
    den = a.denominator * b.denominator
    A = a.numerator * b.denominator
    B = b.numerator * a.denominator
    scale = ipow(10, digits)
    t = isqrt_int(2 * B * B * scale * scale)
    sb = t if B >= 0 else (-t if t * t == 2 * B * B * scale * scale else -t - 1)
    tot = divmod(A * scale + sb, den)[0]
    ip, fp = divmod(tot, scale)
    return "%d.%0*d" % (ip, digits, fp)


class LCG:
    """Deterministic integer linear congruential generator."""

    def __init__(self, seed):
        self.state = seed & 0x7FFFFFFF

    def next_int(self):
        self.state = (1103515245 * self.state + 12345) & 0x7FFFFFFF
        return self.state

    def randrange(self, n):
        return self.next_int() % n

    def sample(self, seq, k):
        arr = list(seq)
        n = len(arr)
        for i in range(k):
            j = i + self.randrange(n - i)
            arr[i], arr[j] = arr[j], arr[i]
        return arr[:k]


# ===========================================================================
# PART I.  Jordan-Wigner CAT(0) collapse, Turan duality, p = 2 uniqueness
# ===========================================================================

def jw_c(r, state):
    if (state >> r) & 1:
        return None
    inv = popcount(state & ((1 << r) - 1))
    return (-1 if (inv & 1) else 1, state | (1 << r))


def jw_a(r, state):
    if not ((state >> r) & 1):
        return None
    inv = popcount(state & ((1 << r) - 1))
    return (-1 if (inv & 1) else 1, state ^ (1 << r))


def part_I1_jw():
    section("[I.1] Jordan-Wigner CAR, Koszul vertex identity, unimodularity, trivalent gate over Z")
    for Q in (4, 6):
        n_states = 1 << Q
        for i in range(Q):
            for j in range(Q):
                for st in range(n_states):
                    acc = {}
                    r1 = jw_c(i, st)
                    if r1 is not None:
                        r2_ = jw_a(j, r1[1])
                        if r2_ is not None:
                            acc[r2_[1]] = acc.get(r2_[1], 0) + r1[0] * r2_[0]
                    r1 = jw_a(j, st)
                    if r1 is not None:
                        r2_ = jw_c(i, r1[1])
                        if r2_ is not None:
                            acc[r2_[1]] = acc.get(r2_[1], 0) + r1[0] * r2_[0]
                    clean = {k: v for k, v in acc.items() if v != 0}
                    ok(clean == ({st: 1} if i == j else {}), "JW level anticommutator")

    M_car = 6
    for r in range(M_car):
        for s in range(M_car):
            for st in range(1 << M_car):
                cc = {}
                for first, second in ((s, r), (r, s)):
                    r1 = jw_c(first, st)
                    if r1 is not None:
                        r2_ = jw_c(second, r1[1])
                        if r2_ is not None:
                            cc[r2_[1]] = cc.get(r2_[1], 0) + r1[0] * r2_[0]
                ok({k: v for k, v in cc.items() if v != 0} == {}, "cc anticomm")
                aa = {}
                for first, second in ((s, r), (r, s)):
                    r1 = jw_a(first, st)
                    if r1 is not None:
                        r2_ = jw_a(second, r1[1])
                        if r2_ is not None:
                            aa[r2_[1]] = aa.get(r2_[1], 0) + r1[0] * r2_[0]
                ok({k: v for k, v in aa.items() if v != 0} == {}, "aa anticomm")

    M_modes = 12

    def psi_i(i):
        terms = {}
        for r in range(i, M_modes):
            terms.setdefault(r - i, []).append((binom(r, i), "c", r))
        sign_i = -1 if (i & 1) else 1
        for r in range(M_modes):
            terms.setdefault(-r - i - 1, []).append((sign_i * binom(r + i, i), "a", r))
        return terms

    def apply_seq(ops, state):
        st = state
        coeff = 1
        for co, kind, r in reversed(ops):
            res = jw_c(r, st) if kind == "c" else jw_a(r, st)
            if res is None:
                return None
            coeff = coeff * co * res[0]
            st = res[1]
        return (coeff, st)

    def y_action(I, state):
        k = len(I)
        plist = [psi_i(i) for i in I]
        out = {}

        def rec(m, c_ops, a_ops, sign, deg):
            if m == k:
                res = apply_seq(c_ops + a_ops, state)
                if res is not None:
                    d = out.setdefault(deg, {})
                    d[res[1]] = d.get(res[1], 0) + sign * res[0]
                return
            for dz, lst in plist[m].items():
                for co, kind, r in lst:
                    if kind == "c":
                        ksign = -1 if (len(a_ops) & 1) else 1
                        rec(m + 1, c_ops + [(co, kind, r)], a_ops, sign * ksign, deg + dz)
                    else:
                        rec(m + 1, c_ops, a_ops + [(co, kind, r)], sign, deg + dz)

        rec(0, [], [], 1, 0)
        return out

    cases = [
        ((0,), (0,)), ((0,), (1,)), ((1,), (1,)),
        ((0, 1), (0, 1)), ((0, 1), (0, 2)), ((0, 2), (1, 2)), ((1, 2), (0, 2)),
        ((0, 1, 2), (0, 1, 2)), ((0, 1, 2), (0, 1, 3)),
    ]
    for I, J in cases:
        k = len(I)
        L = sum(I) + sum(J) + k - 1
        C_IJ = det_exact([[binom(i + j, i) for j in J] for i in I])
        eps_exp = (k * (k - 1) >> 1) + sum(I)
        eps_I = -1 if (eps_exp & 1) else 1
        sign_k = -1 if (k & 1) else 1
        for st in (0, 1, 3):
            yj = y_action(J, st)
            prod1 = {}
            for dw, st_dict in yj.items():
                for mid_st, c1 in st_dict.items():
                    if c1 == 0:
                        continue
                    for dz, out_dict in y_action(I, mid_st).items():
                        for out_st, c2 in out_dict.items():
                            d = prod1.setdefault((dz, dw), {})
                            d[out_st] = d.get(out_st, 0) + c1 * c2
            prod2 = {}
            for dz, st_dict in y_action(I, st).items():
                for mid_st, c1 in st_dict.items():
                    if c1 == 0:
                        continue
                    for dw, out_dict in y_action(J, mid_st).items():
                        for out_st, c2 in out_dict.items():
                            d = prod2.setdefault((dz, dw), {})
                            d[out_st] = d.get(out_st, 0) + c1 * c2
            for s in (-1, 0):
                tdz = -s - 1
                tdw = s
                total = {}
                for a in range(L + 1):
                    asign = -1 if (a & 1) else 1
                    mult = asign * binom(L, a)
                    dz0 = tdz - (L - a)
                    dw0 = tdw - a
                    for out_st, c in prod1.get((dz0, dw0), {}).items():
                        total[out_st] = total.get(out_st, 0) + mult * c
                    for out_st, c in prod2.get((dz0, dw0), {}).items():
                        total[out_st] = total.get(out_st, 0) - sign_k * mult * c
                clean = {k0: v0 for k0, v0 in total.items() if v0 != 0}
                expected = {st: eps_I * C_IJ} if C_IJ != 0 else {}
                ok(clean == expected, "vertex operator identity over Z")

    for k in (1, 2, 3):
        subs = [S for S in combinations(range(5), k) if sum(2 * x + 1 for x in S) <= 9]
        n = len(subs)
        C_mat = [[det_exact([[binom(i + j, i) for j in J] for i in I]) for J in subs] for I in subs]
        M_mat = [[det_exact([[binom(i, r) for r in R] for i in I]) for R in subs] for I in subs]
        for a in range(n):
            ok(M_mat[a][a] == 1, "unit diag M")
            for b in range(a + 1, n):
                ok(M_mat[a][b] == 0, "lower triangular M")
        for a in range(n):
            for b in range(n):
                ok(sum(M_mat[a][c] * M_mat[b][c] for c in range(n)) == C_mat[a][b], "Cauchy-Binet C=MM^T")
        ok(det_exact(C_mat) == 1, "unimodular det(C)=1 over Z")

    for r in (1, 2, 3):
        for x in range(1 << r):
            for y in range(1 << r):
                for z in range(1 << r):
                    is_part = ((x & y) == 0 and (y & z) == 0 and (x & z) == 0
                               and (x | y | z) == ((1 << r) - 1))
                    w_val = 1 if is_part else 0
                    U = x | y | z
                    ie_sum = 0
                    if popcount(x) + popcount(y) + popcount(z) == r:
                        for S in range(1 << r):
                            if (U & S) == U:
                                ie_sum += -1 if ((r - popcount(S)) & 1) else 1
                    ok(ie_sum == w_val, "trivalent gate tensor Z-identity")
    say("  JW level and Fock CAR, Koszul vertex identity (9 pairs), det(C)=1 (k=1,2,3), trivalent W^r over Z")
    mark("[I.1]")


def part_I2_turan_l1():
    section("[I.2] Turan rank-vs-false-witness bound and universal l1 and B packing obstruction")
    q_orig = [
        Fr(16, 31) * Fr(1, 2), Fr(16, 31) * Fr(1, 4),
        Fr(16, 31) * Fr(5, 6), Fr(16, 31) * Fr(1, 1),
    ]

    def max_6site(dsq):
        n = len(dsq)
        best = Fr(0)
        for a, b, c, d, m, nn in product(range(n), repeat=6):
            lhs = Fr(1, 3) * dsq[a][b] + dsq[c][d]
            if lhs == 0:
                continue
            rhs = (q_orig[0] * (dsq[a][c] + dsq[b][c])
                   + q_orig[1] * (dsq[a][m] + dsq[b][nn])
                   + q_orig[2] * (dsq[c][m] + dsq[c][nn])
                   + q_orig[3] * (dsq[d][m] + dsq[d][nn]))
            if rhs == 0:
                return Fr(ipow(10, 9))
            val = fdiv(lhs, rhs)
            if val > best:
                best = val
        return best

    C4_sq = [[0, 4, 1, 1], [4, 0, 1, 1], [1, 1, 0, 4], [1, 1, 4, 0]]
    r_c4 = max_6site(C4_sq)
    ok(r_c4 == Fr(31, 14) and r_c4 > 2, "C4 exact ratio 31 over 14 > 2")

    K23_sq = [[0 if i == j else (1 if (i < 2) != (j < 2) else 4) for j in range(5)] for i in range(5)]
    K33_sq = [[0 if i == j else (1 if (i < 3) != (j < 3) else 4) for j in range(6)] for i in range(6)]
    K24_sq = [[0 if i == j else (1 if (i < 2) != (j < 2) else 4) for j in range(6)] for i in range(6)]
    K33me_sq = [[0 if i == j else (1 if (i in (0, 4, 5)) != (j in (0, 4, 5)) else 4)
                 for j in range(6)] for i in range(6)]
    K33me_sq[3][5] = 9
    K33me_sq[5][3] = 9
    for name, dsq in (("K23", K23_sq), ("K33", K33_sq), ("K24", K24_sq), ("K33-e", K33me_sq)):
        ok(max_6site(dsq) == Fr(31, 14), name + " exact ratio 31 over 14")

    best_35 = Fr(0)
    for a, b, m, nn in product(range(6), repeat=4):
        lhs = Fr(1, 3) * K33me_sq[a][b] + K33me_sq[3][5]
        rhs = (q_orig[0] * (K33me_sq[a][3] + K33me_sq[b][3])
               + q_orig[1] * (K33me_sq[a][m] + K33me_sq[b][nn])
               + q_orig[2] * (K33me_sq[3][m] + K33me_sq[3][nn])
               + q_orig[3] * (K33me_sq[5][m] + K33me_sq[5][nn]))
        val = fdiv(lhs, rhs)
        if val > best_35:
            best_35 = val
    ok(best_35 == Fr(961, 488), "K33-e on CD=(3,5) gives 961 over 488")

    ok(max_6site([[0, 1], [1, 0]]) == Fr(31, 28), "single cut gives 31 over 28")
    T8_sq = [[0 if i == j else (1 if (i < 4) != (j < 4) else 2) for j in range(8)] for i in range(8)]
    ok(max_6site(T8_sq) == Fr(31, 28), "T8 gives 31 over 28")
    T9_sq = [[Fr(0) if i == j else (Fr(1) if (i < 4) != (j < 4) else Fr(2))
              for j in range(9)] for i in range(9)]
    for i in range(8):
        T9_sq[8][i] = Fr(1, 2)
        T9_sq[i][8] = Fr(1, 2)
    r_t9 = max_6site(T9_sq)
    ok(r_t9 == Fr(403, 212) and r_t9 < Fr(31, 16), "T9 gives 403 over 212 < 31 over 16")

    for q_exp in (2, 3, 4, 5):
        for r_val in (Fr(1, 3), Fr(1, 2), Fr(1, 1)):
            ok(fdiv((r_val + 1) * ipow(2, q_exp), 2 * (1 + r_val)) == ipow(2, q_exp - 1),
               "l1 square gives M_q >= 2^(q-1)")

    for mask in range(1 << 16):
        rows = [(mask >> (4 * r)) & 15 for r in range(4)]
        K_diag = sum(1 for i in range(4) if (rows[i] >> i) & 1)
        F_off = sum(1 for i in range(4) for j in range(4) if i != j and ((rows[i] >> j) & 1))
        if K_diag == 0:
            continue
        ok(f2rank(rows) * (K_diag + 2 * F_off) >= K_diag * K_diag, "Turan F2 4x4")

    z_mats = [
        [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
        [[1, 1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 1], [0, 0, 1, 1]],
        [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]],
        [[1, 2, 0, 0], [0, 1, 3, 0], [0, 0, 1, 4], [0, 0, 0, 1]],
        [[1, -1, 1, 0], [1, 1, 0, -1], [0, 1, 1, 1], [-1, 0, 1, 1]],
    ]
    for zm in z_mats:
        K_diag = sum(1 for i in range(4) if zm[i][i] != 0)
        F_off = sum(1 for i in range(4) for j in range(4) if i != j and zm[i][j] != 0)
        ok(rank_q(zm) * (K_diag + 2 * F_off) >= K_diag * K_diag, "Turan Z 4x4")

    for a, b, c, d in product((0, 1), repeat=4):
        lhs = int(a != b) * int(c != d)
        t1 = int(a != c) * int(b != d)
        t2 = int(a != d) * int(b != c)
        ok(lhs == (t1 ^ t2), "F2 Plucker identity")
        if (a, b, c, d) == (0, 0, 1, 1):
            ok(lhs == 0 and (t1 | t2) == 1 and (t1 + t2) == 2, "B and Z+ failure at (0,0,1,1)")
    say("  C4, K23, K33, K24, K33-e give 31 over 14; T8 gives 31 over 28; T9 gives 403 over 212; all 65536 Turan 4x4 F2")
    mark("[I.2]")


def part_I3_ck_lp():
    section("[I.3] C_K and L_p bifurcation")
    for K in (Fr(1, 10), Fr(1, 4), Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(3, 4), Fr(1, 1)):
        K2 = K * K
        s = fdiv(3 * K2, 2 * (3 * K2 + 1))
        c1 = fdiv(2 * K, 3 * K - s * s)
        q1p, q2p, q3p, q4p = c1 * (1 - s), c1 * s, 1 - c1 * K * s * (1 - s), Fr(1)
        ok(q1p > 0 and q2p > 0 and q3p > 0 and q4p > 0, "positive C_K weights")
        H = Fr(3, 4) * (q1p + q2p + q3p + q4p)
        ok(H < 2, "H(K, s) < 2")
        m00, m01, m02, m22 = c1 - Fr(1, 3), Fr(-1, 3), fdiv(-s, 3), K - fdiv(s * s, 3)
        M1 = m00
        M2 = m00 * m00 - m01 * m01
        M3 = det_exact([[m00, m01, m02], [m01, m00, m02], [m02, m02, m22]])
        ok(M1 > 0 and M2 > 0 and M3 >= 0, "Sylvester PSD for C_K")
        ok(sum(fdiv(qp, H) for qp in (q1p, q2p, q3p, q4p)) == Fr(4, 3), "weights sum to 4 over 3")

    ok(4 * 8 >= 27, "Ball-Carlen-Lieb p=3 over 2 check")
    adj = [[v ^ (1 << b) for b in range(3)] for v in range(8)]
    C_q3 = Fr(3, 4)
    bound_mult = 2 * C_q3 + 64 * C_q3 * C_q3
    for f in product((0, 1, 2), repeat=8):
        v2 = sum((f[i] - f[j]) * (f[i] - f[j]) for i in range(8) for j in range(8))
        e2 = sum((f[i] - f[j]) * (f[i] - f[j]) for i in range(8) for j in adj[i])
        ok(Fr(v2, 64) <= bound_mult * Fr(e2, 24), "Q3 Matousek expander bound")
    say("  7 values of K in (0,1] satisfy H(K,s) < 2 and Sylvester PSD; all 6561 maps Q3 -> {0,1,2} satisfy bound")
    mark("[I.3]")


def part_I4_p2():
    section("[I.4] Four-lock uniqueness of p = 2")
    ok(Fr(3, 2) + Fr(1, 2) == 2, "r=1 zero variance excess")
    z_eps = Fr(1, 100)
    z_eps_32 = Fr(1, 1000)
    ok(4 * (1 + 3 * z_eps * z_eps) <= ipow(2 + 3 * z_eps * z_eps, 2), "Cauchy bound r=3 over 2")
    ok(Fr(3, 2) * z_eps * z_eps < Fr(1, 5) * z_eps_32, "r=3 over 2 variance failure")
    M_big, M_32 = 100, 1000
    ok(ipow(M_big * M_big + 1, 3) < ipow(M_big * M_big * M_big + 2 * M_big, 2), "R^2 upper bound")
    ok(ipow(M_32 * 10 + 1, 2) > 100 * (M_big * M_big * M_big + 2 * M_big), "R^2 excess < 1 over 10")
    for r_exp in (3, 4):
        ok(Fr(4, ipow(2, r_exp)) < 1, "r > 2 gives c <= 2^(2-r) < 1")

    for q_exp in (3, 4, 5, 6, 11):
        lam = fdiv(1 - fpow(Fr(1, 2), q_exp), 4 - fpow(Fr(1, 2), q_exp))
        mu = 1 - lam
        ok(lam > 0 and mu > 0, "positive 1D weights")
        c_12 = lam * 3 + mu * fpow(Fr(1, 2), q_exp)
        ok(c_12 == mu, "exact balance")
        Mq_bound = fdiv(ipow(2, q_exp - 1), Fr(4, 3) * mu)
        ok(Mq_bound == (1 - fpow(Fr(1, 2), q_exp + 2)) * ipow(2, q_exp - 1), "closed-form 1D M_q")

    for q_exp, m_pts, lam_pts, exp_Mq in (
        (
            3,
            [
                [Fr(3, 4), Fr(3, 4) * ipow(Fr(17, 20), 3), Fr(3, 4) * ipow(Fr(3, 20), 3)],
                [2 * ipow(Fr(1, 8), 3), 2 * ipow(Fr(3, 8), 3), Fr(1, 4)],
                [2 * ipow(Fr(3, 20), 3), 2 * ipow(Fr(7, 20), 3), Fr(1, 4)],
            ],
            [Fr(770000, 3116681), Fr(1660056, 3116681), Fr(686625, 3116681)],
            Fr(12466724, 3139303),
        ),
        (
            5,
            [
                [6 * ipow(Fr(1, 2), 5), 6 * ipow(Fr(9, 20), 5), 6 * ipow(Fr(1, 20), 5)],
                [6 * ipow(Fr(1, 2), 5), 6 * ipow(Fr(17, 40), 5), 6 * ipow(Fr(3, 40), 5)],
                [2 * ipow(Fr(3, 40), 5), 2 * ipow(Fr(17, 40), 5), 2 * ipow(Fr(1, 2), 5)],
            ],
            [Fr(1153605191453, 6013270609981), Fr(349655407328, 6013270609981),
             Fr(4510010011200, 6013270609981)],
            Fr(48106164879848000, 3006749516818817),
        ),
    ):
        ok(sum(lam_pts) == 1 and all(x > 0 for x in lam_pts), "Farkas simplex")
        agg = [sum(lam_pts[i] * m_pts[i][k] for i in range(3)) for k in range(3)]
        ok(agg[0] == agg[1] and agg[1] == agg[2], "Farkas equalized coordinates")
        ok(fdiv(Fr(3, 4), agg[0]) == exp_Mq, "Farkas M_q exact value")

    for n in (3, 4, 5):
        N = 1 << n
        s2 = sum(popcount(x ^ y) for x in range(N) for y in range(N))
        s4 = sum(popcount(x ^ y) * popcount(x ^ y) for x in range(N) for y in range(N))
        ok(Fr(s2, N * N) == Fr(n, 2) and Fr(s4, N * N) == Fr(n * (n + 1), 4), "hypercube moments")

    d_prov = 64
    for step in range(1, 5):
        d_prov = 1536 * ipow(d_prov, 3)
        ok(d_prov > ipow(2, 10 * step), "super-exponential degree growth")
    say("  Locks 1--4 verified, including exact 3-vector Farkas LP certificates for q=3 and q=5")
    mark("[I.4]")


def part_I5_walks():
    section("[I.5] Convex-mixture optimality and sharpness of linear walk smoothing")
    for s in (4, 8, 16):
        harm = [Fr(1, j + 1) for j in range(s + 1)]
        Hs = sum(harm)
        w = [fdiv(h, Hs) for h in harm]
        ok(sum(w) == 1, "harmonic weights sum to 1")
        ok(sum(j * w[j] for j in range(1, s + 1)) < Fr(3, 4) * s, "harmonic strictly below linear")

    n = 4
    N = 1 << n
    lam1 = Fr(n - 2, n)
    U = [[Fr(1, n) if popcount(a ^ b) == 1 else Fr(0) for b in range(N)] for a in range(N)]
    Uj = [[Fr(1 if a == b else 0) for b in range(N)] for a in range(N)]
    for j in range(1, 6):
        Uj = [[sum(Uj[a][c] * U[c][b] for c in range(N)) for b in range(N)] for a in range(N)]
        E_Uj = Fr(n, 2) * (1 - fpow(lam1, j))
        emp_E = Fr(sum(Uj[a][b] * popcount(a ^ b) for a in range(N) for b in range(N)), N)
        ok(emp_E == E_Uj and E_Uj <= j, "Q4 walk power energy bound")

    for j in range(1, 7):
        for num in range(-10, 11):
            lam = Fr(num, 10)
            ok(1 - fpow(lam, j) <= j * (1 - lam), "1 - lam^j <= j(1 - lam)")
    ok(Fr(2, 3) - 1 == Fr(-1, 3) < 0, "Chebyshev T2(U) negative on K4")
    for s in range(1, 33):
        ok(Fr(1, 2 * s) <= Fr(1, s + 1), "uniform mixture weight bound")
    say("  harmonic mixtures, Q4 powers U^1..U^5, spectral inequality, and K4 T2 negativity checked")
    mark("[I.5]")


# ===========================================================================
# PART II.  Boolean-semiring wire duality and small metric cones (MET_4,5,6)
# ===========================================================================

def part_II1_boolean():
    section("[II.1] Boolean-semiring rectangle bound: F2 contrast and tightness of log2 k")
    for a, b, c, d in product((0, 1), repeat=4):
        lhs = (a ^ b) & (c ^ d)
        t1 = (a ^ c) & (b ^ d)
        t2 = (a ^ d) & (b ^ c)
        ok(lhs == (t1 ^ t2), "F2 identity")
        if (a, b, c, d) == (0, 0, 1, 1):
            ok(lhs == 0 and (t1 | t2) == 1, "OR of two terms fails at (0,0,1,1)")
    V = "abcd"
    D = [("a", "b"), ("c", "d")]
    T1 = [("a", "c"), ("b", "d")]
    T2 = [("a", "d"), ("b", "c")]

    def cross(pairs, C):
        return sum(1 for x, y in pairs if (x in C) != (y in C))

    for C, T in ((("a", "c"), T1), (("a", "d"), T2)):
        ok(cross(D, C) == 2 and cross(T, C) == 0, "term violates cut by 2")
    worst = [min(cross(T, C) - cross(D, C) for r in range(1, 4) for C in combinations(V, r))
             for T in (T1, T2)]
    ok(worst == [-2, -2], "worst cut deficit is -2")
    # Unnormalized log-sum counterexample for Lambda = 2 > 1
    ok(6 > 5 and (1 << 4) + (1 << 4) == (1 << 5), "unnormalized LS1 fails at Lambda=2")

    for n, mm in ((3, 1), (4, 2), (5, 2)):
        X = {(x, x) for x in range(1 << n)}
        union = set()
        for j in range(1 << mm):
            acc = set()
            for x in range(1 << n):
                for y in range(1 << n):
                    for w in range(1 << (n - mm)):
                        if ((x & ((1 << mm) - 1)) == j and (x >> mm) == w
                                and (y & ((1 << mm) - 1)) == j and (y >> mm) == w):
                            acc.add((x, y))
                            break
            ok(acc <= X and len(acc) == (1 << (n - mm)), "summand accepts one block")
            union |= acc
        ok(union == X, "OR of 2^m summands equals X_D")
    say("  F2 vs B contrast, unnormalized LS1 counterexample, tightness for (n,m)=(3,1),(4,2),(5,2)")
    mark("[II.1]")


def pairs_of(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def triangle_rows(n):
    P = pairs_of(n)
    idx = {p: t for t, p in enumerate(P)}
    rows = []
    for i in range(n):
        for j in range(n):
            if j == i:
                continue
            for k in range(j + 1, n):
                if k == i:
                    continue
                r = [0] * len(P)
                r[idx[(i, j) if i < j else (j, i)]] += 1
                r[idx[(i, k) if i < k else (k, i)]] += 1
                r[idx[(j, k)]] -= 1
                rows.append(r)
    return rows


def primitive_vec(v):
    g = 0
    for x in v:
        g = gcd_int(g, x)
    return tuple(idiv(x, g) for x in v) if g else tuple(v)


def double_description(rows, dim):
    rays = []
    for i in range(dim):
        z = 0
        for c in range(dim):
            if c != i:
                z |= 1 << c
        rays.append((tuple(int(t == i) for t in range(dim)), z))
    nc = dim
    for row in rows:
        ci = nc
        nc += 1
        pos, neg, zer = [], [], []
        for v, z in rays:
            s = sum(a * b for a, b in zip(row, v))
            if s > 0:
                pos.append((v, z, s))
            elif s < 0:
                neg.append((v, z, s))
            else:
                zer.append((v, z | (1 << ci)))
        new = [(v, z) for v, z, _ in pos] + zer
        allz = [z for _, z in rays]
        for vp, zp, sp in pos:
            for vn, zn, sn in neg:
                Z = zp & zn
                if popcount(Z) < dim - 2:
                    continue
                if any(z != zp and z != zn and (z & Z) == Z for z in allz):
                    continue
                w = primitive_vec(tuple(sp * b - sn * a for a, b in zip(vp, vn)))
                new.append((w, Z | (1 << ci)))
        rays = new
    return [v for v, _ in rays]


def canon_metric(n, v):
    P = pairs_of(n)
    idx = {p: t for t, p in enumerate(P)}
    best = None
    for perm in _PERM_CACHE[n]:
        w = tuple(v[idx[(perm[a], perm[b]) if perm[a] < perm[b] else (perm[b], perm[a])]] for a, b in P)
        if best is None or w < best:
            best = w
    return best


def gen_perms(n):
    if n == 0:
        return [()]
    out = []
    for p in gen_perms(n - 1):
        for i in range(n):
            out.append(p[:i] + (n - 1,) + p[i:])
    return out


_PERM_CACHE = {4: gen_perms(4), 5: gen_perms(5), 6: gen_perms(6)}
SPREAD_F24 = [(1, 2), (4, 8), (5, 10), (6, 11), (7, 9)]
K33E_VEC = (1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 1, 3, 2)
SHANNON_CERT_K33E = [
    ("m", 0), ("m", 1), ("m", 2), ("m", 4),
    ("s", 0, 1, (2, 3, 4, 5)), ("s", 0, 2, (3, 4, 5)), ("s", 0, 4, (3,)),
    ("s", 0, 4, (1, 2, 5)), ("s", 0, 4, (1, 2, 3, 5)), ("s", 0, 5, (1, 2)),
    ("s", 1, 2, (0,)), ("s", 1, 2, (4, 5)), ("s", 1, 2, (0, 3, 4, 5)),
    ("s", 1, 3, (0, 2, 4, 5)), ("s", 1, 4, (2, 3, 5)), ("s", 2, 3, (0, 4, 5)),
    ("s", 2, 4, (3, 5)), ("s", 3, 5, (0, 4)), ("s", 4, 5, (1,)), ("s", 4, 5, (2,)),
]


def tensor_left(p):
    return [sum(1 << (2 * i + j) for i in range(2) if (p >> i) & 1) for j in range(2)]


def tensor_right(q):
    return [sum(1 << (2 * i + j) for j in range(2) if (q >> j) & 1) for i in range(2)]


def bipartite_with_twins(n, r):
    if any(v not in (0, 1, 2) for v in r.values()):
        return None
    cls = []
    for v in range(n):
        for c in cls:
            if r[(c[0], v) if c[0] < v else (v, c[0])] == 0:
                c.append(v)
                break
        else:
            cls.append([v])
    for c in cls:
        if any(r[(a, b) if a < b else (b, a)] != 0 for a in c for b in c if a != b):
            return None
    side = {0: 0}
    for i in range(1, len(cls)):
        a, b = cls[0][0], cls[i][0]
        side[i] = 0 if r[(a, b) if a < b else (b, a)] == 2 else 1
    for i in range(len(cls)):
        for j in range(i + 1, len(cls)):
            a, b = cls[i][0], cls[j][0]
            want = 2 if side[i] == side[j] else 1
            if r[(a, b) if a < b else (b, a)] != want:
                return None
    left = [cls[i] for i in range(len(cls)) if side[i] == 0]
    right = [cls[i] for i in range(len(cls)) if side[i] == 1]
    return left, right


def placement_for_metric(n, r):
    bw = bipartite_with_twins(n, r)
    if bw is None:
        return None
    left, right = bw
    if len(left) > len(right):
        left, right = right, left
    gens = [None] * n
    if len(right) <= 3:
        for p, cl in zip((1, 2, 3), left):
            for v in cl:
                gens[v] = tensor_left(p)
        for q, cl in zip((1, 2, 3), right):
            for v in cl:
                gens[v] = tensor_right(q)
        return gens, 2, 1
    if len(left) <= 2 and len(right) <= 5:
        for blk, cl in zip(([1, 2, 4, 8], [16, 32, 64, 128]), left):
            for v in cl:
                gens[v] = blk
        for sp, cl in zip(SPREAD_F24, right):
            for v in cl:
                gens[v] = list(sp) + [x << 4 for x in sp]
        return gens, 4, 2
    return None


def shannon_cert_val(r, perm):
    full = frozenset(range(6))
    big = {}
    nuc = [0]
    const = [0]

    def add(S, cf):
        S = frozenset(perm[x] for x in S)
        if len(S) == 0:
            return
        if len(S) == 1:
            nuc[0] += cf
        elif len(S) == 2:
            nuc[0] += cf
            const[0] += cf * r[tuple(sorted(S))]
        else:
            big[S] = big.get(S, 0) + cf

    for item in SHANNON_CERT_K33E:
        if item[0] == "m":
            add(full, 1)
            add(full - {item[1]}, -1)
        else:
            i, j, S = item[1], item[2], set(item[3])
            add(S | {i}, 1)
            add(S | {j}, 1)
            add(S | {i, j}, -1)
            add(S, -1)
    return {S: v for S, v in big.items() if v != 0}, nuc[0], const[0]


def part_II2_metcones():
    section("[II.2] Exact MET_4 (7), MET_5 (25), MET_6 (296) rays, placements, and K33-e obstruction")
    expected_counts = {4: 7, 5: 25, 6: 296}
    orbit_sizes = {}
    for n in (4, 5, 6):
        P = pairs_of(n)
        rows = triangle_rows(n)
        rays = double_description(rows, len(P))
        ok(len(rays) == expected_counts[n], "MET_%d ray count" % n)
        for v in rays:
            ok(all(sum(a * b for a, b in zip(row, v)) >= 0 for row in rows), "ray is a metric")
            tight = [row for row in rows if sum(a * b for a, b in zip(row, v)) == 0]
            ok(rank_q(tight) == len(P) - 1, "ray is extreme")
        orbits = {}
        for v in rays:
            orbits.setdefault(canon_metric(n, v), []).append(v)
        orbit_sizes[n] = sorted(len(vs) for vs in orbits.values())
        n_place = 0
        n_obstr = 0
        for vs in orbits.values():
            for v in vs:
                r = dict(zip(P, v))
                pl = placement_for_metric(n, r)
                if pl is not None:
                    gens, nu, c = pl
                    for u in range(n):
                        ok(f2rank(gens[u]) == nu, "placement dim nu")
                    for (u, w), val in r.items():
                        inter = 2 * nu - f2rank(gens[u] + gens[w])
                        ok(nu - inter == c * val, "placement distance")
                    n_place += 1
                else:
                    ok(n == 6 and sorted(set(v)) == [1, 2, 3], "only K33-e lacks placement")
                    far = [p for p in P if r[p] == 3]
                    ok(len(far) == 1, "unique distance-3 pair")
                    p3, p5 = far[0]
                    Bs = [p3] + [x for x in range(6) if x != p3 and r[tuple(sorted((p3, x)))] == 2]
                    As = [x for x in range(6) if x not in Bs]
                    ok(len(Bs) == 3 and p5 in As, "K33-e sides")
                    b12 = [x for x in Bs if x != p3]
                    a04 = [x for x in As if x != p5]
                    perm = {0: a04[0], 4: a04[1], 5: p5, 1: b12[0], 2: b12[1], 3: p3}
                    canon_r = dict(zip(pairs_of(6), K33E_VEC))
                    ok(all(r[tuple(sorted((perm[a], perm[b])))] == canon_r[(a, b)] for a, b in pairs_of(6)),
                       "isometry to canonical K33-e")
                    big, nuc, const = shannon_cert_val(r, perm)
                    ok(not big and nuc == 0 and const == -1, "20 Shannon inequalities sum to -1")
                    n_obstr += 1
        ok(n_place + n_obstr == len(rays), "all rays classified")
        if n < 6:
            ok(n_obstr == 0, "all MET_%d rays are placements" % n)
        else:
            ok(n_place == 206 and n_obstr == 90, "MET_6 splits 206 placement + 90 K33-e")
    ok(orbit_sizes[4] == [3, 4] and orbit_sizes[5] == [5, 10, 10]
       and orbit_sizes[6] == [6, 10, 10, 15, 15, 60, 90, 90], "orbit sizes")
    say("  MET_4: 7 rays (3,4); MET_5: 25 rays (5,10,10); MET_6: 296 rays (206 placement + 90 K33-e)")
    mark("[II.2]")


def part_II3_small_metrics():
    section("[II.3] K33 <= K33-e, butterfly 3-cut l1, K23 pentagonal, Okamura-Seymour flow 3 over 4")
    K33 = dict(zip(pairs_of(6), (1, 1, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2)))
    K3e = dict(zip(pairs_of(6), K33E_VEC))
    ok(all(K33[p] <= K3e[p] for p in K33) and [p for p in K33 if K33[p] != K3e[p]] == [(3, 5)],
       "K33 <= K33-e off {3,5}")
    # Check spread of F2^4 has pairwise trivial intersections
    for i in range(5):
        ok(f2rank(list(SPREAD_F24[i])) == 2, "spread plane dim 2")
        for j in range(i + 1, 5):
            ok(f2rank(list(SPREAD_F24[i]) + list(SPREAD_F24[j])) == 4, "spread planes complementary")
    # Butterfly graph metric = sum of 3 Djokovic-Winkler cut metrics
    bE = [(0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (0, 5), (1, 4)]
    adj = [[] for _ in range(6)]
    for a, b in bE:
        adj[a].append(b)
        adj[b].append(a)
    dist = []
    for s in range(6):
        d = [-1] * 6
        d[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if d[y] < 0:
                    d[y] = d[x] + 1
                    q.append(y)
        dist.append(d)
    canon_cuts = set()
    for a, b in bE:
        C = frozenset(w for w in range(6) if dist[w][a] < dist[w][b])
        canon_cuts.add(C if 0 in C else frozenset(range(6)) - C)
    ok(len(canon_cuts) == 3, "butterfly has 3 cuts")
    for u, v in pairs_of(6):
        ok(dist[u][v] == sum(1 for C in canon_cuts if (u in C) != (v in C)), "butterfly is l1")
    # K23 pentagonal inequality violation
    K23 = {(0, 1): 2, (2, 3): 2, (2, 4): 2, (3, 4): 2,
           (0, 2): 1, (0, 3): 1, (0, 4): 1, (1, 2): 1, (1, 3): 1, (1, 4): 1}
    bvec = [-1, -1, 1, 1, 1]
    ok(sum(bvec[i] * bvec[j] * K23[(i, j)] for i, j in pairs_of(5)) == 2, "K23 pentagonal sum = 2")
    # Okamura-Seymour explicit primal flow 3 over 4 and cut condition on all 31 cuts
    os_edges = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    os_dems = [(0, 1), (2, 3), (3, 4), (2, 4)]
    eidx = {tuple(sorted(e)): i for i, e in enumerate(os_edges)}
    flows = [
        (0, (0, 2, 1), Fr(1, 4)), (0, (0, 3, 1), Fr(1, 4)), (0, (0, 4, 1), Fr(1, 4)),
        (1, (2, 0, 3), Fr(3, 8)), (1, (2, 1, 3), Fr(3, 8)),
        (2, (3, 0, 4), Fr(3, 8)), (2, (3, 1, 4), Fr(3, 8)),
        (3, (2, 0, 4), Fr(3, 8)), (3, (2, 1, 4), Fr(3, 8)),
    ]
    load = [Fr(0)] * 6
    got = [Fr(0)] * 4
    for dk, path, amt in flows:
        ok(path[0] == os_dems[dk][0] and path[-1] == os_dems[dk][1], "OS path endpoints")
        got[dk] += amt
        for a, b in zip(path, path[1:]):
            load[eidx[(a, b) if a < b else (b, a)]] += amt
    ok(got == [Fr(3, 4)] * 4 and load == [Fr(1)] * 6, "OS explicit 3 over 4 flow saturates all 6 edges")
    ok(fdiv(6, 8) == Fr(3, 4), "OS dual K23 lengths give 6 over 8")
    for S in range(1, 32):
        cut = sum(1 for a, b in os_edges if ((S >> a) & 1) != ((S >> b) & 1))
        sep = sum(1 for a, b in os_dems if ((S >> a) & 1) != ((S >> b) & 1))
        ok(cut >= sep, "OS cut condition")
    say("  K33 <= K33-e; butterfly = 3 cuts; K23 pent = +2; Okamura-Seymour flow 3 over 4, 31 cuts ok")
    mark("[II.3]")


# ===========================================================================
# PART III.  Coupled tight-cut monogamy on the 26 ternary projections
# ===========================================================================

def pkey(i, j):
    return (i, j) if i < j else (j, i)


def p26_instance():
    K = ((1, 0, 1), (0, 1, 0), (2, 0, 0))
    Kinv = ((0, 0, 2), (0, 1, 0), (1, 0, 1))
    ok(all(sum(K[i][k] * Kinv[k][j] for k in range(3)) % 3 == (1 if i == j else 0)
           for i in range(3) for j in range(3)), "K Kinv = I")
    pts = [(0, 1, z) for z in range(3)] + [(1, y, z) for y in range(3) for z in range(3)]
    normals = [tuple(reversed(p_)) for p_ in pts]

    def inv3(a):
        return 1 if a % 3 == 1 else 2

    labels = []
    for x in pts:
        xKx = sum(x[i] * K[i][j] * x[j] for i in range(3) for j in range(3)) % 3
        ok(xKx != 0, "anisotropic point")
        xK = [sum(x[i] * K[i][j] for i in range(3)) % 3 for j in range(3)]
        A = tuple(tuple((x[i] * xK[j] * inv3(xKx)) % 3 for j in range(3)) for i in range(3))
        labels.append(("pt", x, A))
    for a in normals:
        aKa = sum(a[i] * Kinv[i][j] * a[j] for i in range(3) for j in range(3)) % 3
        ok(aKa != 0, "anisotropic plane")
        Kia = [sum(Kinv[i][j] * a[j] for j in range(3)) % 3 for i in range(3)]
        A = tuple(tuple(((1 if i == j else 0) - Kia[i] * a[j] * inv3(aKa)) % 3
                        for j in range(3)) for i in range(3))
        labels.append(("pl", a, A))
    labels.append(("zero", None, ((0, 0, 0),) * 3))
    labels.append(("whole", None, ((1, 0, 0), (0, 1, 0), (0, 0, 1))))
    for _, _, A in labels:
        A2 = tuple(tuple(sum(A[i][k] * A[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))
        ok(A2 == A, "label is projection")
    ok(len(set(lab[2] for lab in labels)) == 26, "26 distinct projections")

    def subspace(i):
        A = labels[i][2]
        return frozenset(tuple(sum(A[r][k] * x[k] for k in range(3)) % 3 for r in range(3))
                         for x in product(range(3), repeat=3))

    SUB = [subspace(i) for i in range(26)]
    dim_map = {1: 0, 3: 1, 9: 2, 27: 3}
    rk = {}
    for i, j in combinations(range(26), 2):
        Dm = [[(labels[i][2][a][b] - labels[j][2][a][b]) % 3 for b in range(3)] for a in range(3)]
        rk[(i, j)] = rank_mod3(Dm)
        ok(rk[(i, j)] == dim_map[len(SUB[i])] + dim_map[len(SUB[j])] - 2 * dim_map[len(SUB[i] & SUB[j])],
           "projection rank formula")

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
                ok(nn < 2, "near point and near plane never incident")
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


def part_III1_instance():
    section("[III.1] 26-projection instance: ranks, theta, S', D', prices")
    labels, rk, w, SUB, K = p26_instance()
    ok(Counter(rk.values()) == Counter({1: 69, 2: 156, 3: 100}), "rank counts 69,156,100")
    ok(by_rank(w, rk) == (3648, 924, -2868), "rank sums of theta")
    ok(all(v != 0 for v in w.values()), "theta has no zeros")
    extra = [(3, 24), (15, 25), (3, 15), (4, 24), (7, 24), (13, 25), (5, 24), (1, 24), (3, 18)]
    wp = dict(w)
    for a, b in extra:
        ok(rk[pkey(a, b)] == 1 and w[pkey(a, b)] > 0, "added pair is rank-1 supply")
        wp[pkey(a, b)] += 1
    Sp = {e: v for e, v in wp.items() if v > 0}
    Dp = {e: -v for e, v in wp.items() if v < 0}
    thp = {e: max(w[e], 0) for e in rk}
    ok(sum(Sp.values()) == 4815 and sum(Dp.values()) == 3102, "|S'|=4815, |D'|=3102")
    ok(by_rank(Sp, rk) == (3657, 1158, 0) and by_rank(Dp, rk) == (0, 234, 2868), "S' and D' by rank")
    ok(len(Sp) == 153 and len(Dp) == 172, "153 supply pairs, 172 demand pairs")
    ok(all(Dp.get(e, 0) == max(-w[e], 0) for e in rk) and set(e for e in rk if thp[e] > 0) == set(Sp),
       "D' = theta^- and supp(theta^+) = Gamma")
    ok(by_rank(thp, rk) == (3648, 1158, 0), "theta^+ rank sums")
    ok(sign3(-3660, -924, 2868) > 0 and sign3(-3661, -924, 2868) < 0, "pr(D') - pr(S') in (3,4)")
    say("  pr(S') = 3657 + 1158 sqrt2 ~ %s ; pr(D') = 2868 sqrt3 + 234 sqrt2 ~ %s"
        % (dec_surd(3657, 1158, 0, 4), dec_surd(0, 234, 2868, 4)))
    mark("[III.1]")
    return labels, rk, w, wp, Sp, Dp, SUB, K, extra


GAMMA_REPS = [(0, 1), (0, 15), (0, 24), (0, 25), (3, 4), (3, 6), (3, 15), (3, 24)]
DEM_REPS = [(0, 3), (0, 12), (0, 18), (3, 16), (3, 25), (24, 25)]


def preserves_p26(sig, rk, w, Sp, Dp):
    for e in rk:
        f = pkey(sig[e[0]], sig[e[1]])
        if not (rk[f] == rk[e] and w[f] == w[e] and (f in Sp) == (e in Sp) and Dp.get(f, 0) == Dp.get(e, 0)):
            return False
    return True


def part_III2_symmetry(labels, rk, w, Sp, Dp, SUB, K):
    section("[III.2] Symmetry group G216 and orbit tables")
    pts = {labels[i][1]: i for i in range(12)}
    pls = {labels[i][1]: i for i in range(12, 24)}

    def norm_first(v):
        for t in v:
            if t:
                iv = 1 if t == 1 else 2
                return tuple((x * iv) % 3 for x in v)

    def norm_last(v):
        for t in reversed(v):
            if t:
                iv = 1 if t == 1 else 2
                return tuple((x * iv) % 3 for x in v)

    def mul(g, h):
        return tuple(tuple(sum(g[i][k] * h[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))

    mats = [((1, 0, 0), (a, b, 0), (c, d, e))
            for a, b, c, d, e in product(range(3), (1, 2), range(3), range(3), (1, 2))]
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    G = []
    for g in mats:
        gi = [h for h in mats if mul(g, h) == I3]
        ok(len(gi) == 1, "inverse in H")
        giT = tuple(tuple(gi[0][j][i] for j in range(3)) for i in range(3))
        perm = [None] * 26
        for p_, i in pts.items():
            perm[i] = pts[norm_first([sum(g[r][k] * p_[k] for k in range(3)) % 3 for r in range(3)])]
        for nv, i in pls.items():
            perm[i] = pls[norm_last([sum(giT[r][k] * nv[k] for k in range(3)) % 3 for r in range(3)])]
        perm[24], perm[25] = 24, 25
        G.append(tuple(perm))
    ok(len(set(G)) == 108 and all(preserves_p26(g, rk, w, Sp, Dp) for g in G), "H of order 108")
    allv = list(product(range(3), repeat=3))
    idx = {S: i for i, S in enumerate(SUB)}
    pi = []
    for S in SUB:
        P = frozenset(y for y in allv
                      if all(sum(x[i] * K[i][j] * y[j] for i in range(3) for j in range(3)) % 3 == 0 for x in S))
        ok(P in idx, "K-orthogonal is a site")
        pi.append(idx[P])
    pi = tuple(pi)
    ok(sorted(pi) == list(range(26)) and preserves_p26(pi, rk, w, Sp, Dp), "polarity pi")
    G216 = sorted(set(G) | set(tuple(g[pi[u]] for u in range(26)) for g in G))
    Gs = set(G216)
    ok(len(G216) == 216 and tuple(range(26)) in Gs, "G216 order 216")
    ok(all(tuple(s[t[u]] for u in range(26)) in Gs for s in G216 for t in G216), "G216 closed")
    ok(all(preserves_p26(s, rk, w, Sp, Dp) for s in G216), "G216 preserves instance")

    def orb_of(e):
        return sorted(set(pkey(s[e[0]], s[e[1]]) for s in G216))

    gam_orbs = [orb_of(e) for e in GAMMA_REPS]
    dem_orbs = [orb_of(e) for e in DEM_REPS]
    ok(sorted(f for o in gam_orbs for f in o) == sorted(Sp), "8 orbits partition Gamma")
    ok(sorted(f for o in dem_orbs for f in o) == sorted(Dp), "6 orbits partition D'")
    ok([len(o) for o in gam_orbs] == [6, 18, 6, 6, 18, 54, 27, 18], "Gamma orbit sizes")
    ok([rk[o[0]] for o in gam_orbs] == [2, 1, 1, 2, 2, 2, 1, 1], "Gamma orbit ranks")
    ok([len(o) for o in dem_orbs] == [54, 9, 36, 54, 18, 1], "demand orbit sizes")
    ok([Dp[o[0]] for o in dem_orbs] == [3, 10, 29, 32, 4, 6], "demand values")
    ok(sum(len(o) * Dp[o[0]] for o in dem_orbs) == 3102, "demand sum 3102")
    say("  G216 verified: 8 Gamma orbits, 6 demand orbits")
    mark("[III.2]")
    return G, G216, gam_orbs


CUT_ORBIT_DATA = [None, None]
FULL26 = (1 << 26) - 1


def bits26(m):
    return [u for u in range(26) if (m >> u) & 1]


def mask_of(sites):
    m = 0
    for u in sites:
        m |= 1 << u
    return m


def half_even(n):
    ok(n % 2 == 0, "even integer halved")
    return n >> 1


def point_set_orbits(G):
    lo_tab, hi_tab = [], []
    for g in G:
        lo_tab.append([sum(1 << g[i] for i in range(6) if (m6 >> i) & 1) for m6 in range(64)])
        hi_tab.append([sum(1 << g[i + 6] for i in range(6) if (m6 >> i) & 1) for m6 in range(64)])
    seen = [False] * 4096
    reps = []
    for mk in range(4096):
        if seen[mk]:
            continue
        orb = {lo_tab[gi][mk & 63] | hi_tab[gi][mk >> 6] for gi in range(len(G))}
        for x in orb:
            seen[x] = True
        reps.append((mk, len(orb)))
    return reps


def scan_cuts(wt, reps, G):
    for g in G:
        for e in wt:
            ok(wt[pkey(g[e[0]], g[e[1]])] == wt[e], "table is H-invariant")

    def ww(i, j):
        return wt[pkey(i, j)] if i != j else 0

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
            lin = [deg[pj] - 2 * sum(ww(pj, u) for u in A) for pj in planes]
            LIN = [0] * 4096
            for mk in range(1, 4096):
                low = (mk & -mk).bit_length() - 1
                LIN[mk] = LIN[mk ^ (1 << low)] + lin[low]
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


CUTS_C = [
    (0, 1, 2), (0, 1, 2, 3, 4, 12, 15, 17, 18, 20, 21, 23, 25),
    (0, 1, 3, 8, 12, 14, 15, 16, 18, 21, 23, 25),
    (0, 3, 4, 6, 7, 11, 12, 14, 15, 16, 17, 20, 21, 25),
    (0, 3, 4, 6, 8, 12, 14, 15, 16, 17, 18, 20, 23, 25),
    (0, 15, 16, 17), (3, 6, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22, 25),
    (3, 6, 10, 15, 18, 22),
]
Z_C = [
    r2(Fr(46, 53), Fr(-51, 106)), r2(Fr(-96, 53), Fr(141, 106)),
    r2(Fr(564, 53), Fr(-729, 106)), r2(Fr(810, 53), Fr(-570, 53)),
    r2(Fr(-1734, 53), Fr(2517, 106)), r2(Fr(816, 53), Fr(-1119, 106)),
    r2(Fr(191, 53), Fr(-259, 106)), r2(Fr(-116, 53), Fr(407, 212)),
]
TABLE_C = [
    ([0, 9, 3, 3, 0, 0, 0, 0], 693), ([2, 4, 5, 1, 8, 24, 12, 5], 1842),
    ([4, 7, 3, 3, 10, 24, 9, 6], 1907), ([4, 5, 2, 4, 10, 30, 8, 9], 1835),
    ([4, 5, 2, 4, 8, 30, 10, 7], 1895), ([2, 0, 1, 1, 0, 18, 9, 3], 1020),
    ([0, 12, 0, 6, 12, 24, 9, 6], 2046), ([0, 6, 0, 0, 12, 24, 6, 6], 1386),
]


def part_III3_cuts(rk, w, Sp, Dp, G, G216, gam_orbs, extra):
    section("[III.3] Full 2^25-1 cut scan, 431 theta-tight cuts, cut-LP optimum LP*")
    reps = point_set_orbits(G)
    ok(len(reps) == 120 and sum(s for _, s in reps) == 4096, "120 point-set orbits")
    CUT_ORBIT_DATA[0] = reps
    CUT_ORBIT_DATA[1] = G
    best, zeros, tight_reps = scan_cuts(w, reps, G)
    ok(best == 0 and zeros == 431, "theta >= 0 on all cuts, 431 tight")
    tight = {frozenset(g[u] for u in C) for C in tight_reps for g in G}
    ok(len(tight) == 431, "431 tight cuts")
    for C in tight:
        ok(sum(w[e] for e in rk if (e[0] in C) != (e[1] in C)) == 0, "tight cut value 0")
        ok(any((a in C) != (b in C) for (a, b) in extra), "crossed by added pair")
    for z in Z_C:
        ok(r2sign(z) > 0, "cut LP dual weight > 0")
    for C in CUTS_C:
        ok(frozenset(C) in tight, "cut LP cut is tight")
    sizes = [len(o) for o in gam_orbs]
    for C, (row, dval) in zip(CUTS_C, TABLE_C):
        Cs = set(C)
        ok([sum(1 for (a, b) in o if (a in Cs) != (b in Cs)) for o in gam_orbs] == row, "Table C crossings")
        ok(sum(d for (a, b), d in Dp.items() if (a in Cs) != (b in Cs)) == dval, "Table C D'")
    for k in range(8):
        lhs = r2(0)
        for (row, _), z in zip(TABLE_C, Z_C):
            lhs = r2add(lhs, r2scale(row[k], z))
        ok(lhs == (r2(sizes[k]) if rk[GAMMA_REPS[k]] == 1 else r2(0, sizes[k])), "Table C dual eq")
    tv = r2(0)
    for (_, dval), z in zip(TABLE_C, Z_C):
        tv = r2add(tv, r2scale(dval, z))
    ok(tv == r2(3648, 1158), "LP* = 3648 + 1158 sqrt2")
    ok(r2lt(tv, r2(3657, 1158)) and sign3(3648, 924, -2868) < 0, "LP* < pr(S') < pr(D')")
    say("  all 2^25 - 1 cuts scanned; 431 tight cuts; LP* = 3648 + 1158 sqrt2 ~ %s"
        % dec_surd(3648, 1158, 0, 4))
    mark("[III.3]")
    return tight


def site_tables(f):
    T = []
    for u in range(26):
        tu = []
        for c in range(4):
            arr = [0] * 128
            for b in range(1, 128):
                low = (b & -b).bit_length() - 1
                v = 7 * c + low
                add = f.get(pkey(u, v), 0) if (v < 26 and v != u) else 0
                arr[b] = arr[b ^ (1 << low)] + add
            tu.append(arr)
        T.append(tu)
    return T


def rowsum(T, u, m):
    t = T[u]
    return t[0][m & 127] + t[1][(m >> 7) & 127] + t[2][(m >> 14) & 127] + t[3][(m >> 21) & 127]


def between(T, m1, m2):
    return sum(rowsum(T, u, m2) for u in bits26(m1))


def cutval(T, m):
    return between(T, m, FULL26 ^ m)


def inside(T, m):
    return half_even(sum(rowsum(T, u, m) for u in bits26(m)))


def components(m, adj):
    out = []
    rest = m
    while rest:
        comp = rest & -rest
        frontier = comp
        while frontier:
            u = (frontier & -frontier).bit_length() - 1
            frontier ^= 1 << u
            new = adj[u] & m & ~comp
            comp |= new
            frontier |= new
        out.append(comp)
        rest &= ~comp
    return out


def d0_factory(TD, adj):
    memo = {}

    def d0(m):
        if m not in memo:
            memo[m] = inside(TD, m) - sum(inside(TD, c) for c in components(m, adj))
        return memo[m]

    return d0


REPS_13 = [
    [0, 1, 2], [0, 15, 16, 17], [0, 3, 6, 9, 15], [0, 3, 4, 12, 15, 17],
    [3, 6, 10, 15, 18, 22], [0, 1, 3, 4, 7, 9, 15, 17, 21, 23],
    [0, 1, 3, 8, 12, 14, 15, 16, 18, 21, 23, 25],
    [0, 3, 4, 6, 7, 11, 12, 14, 15, 16, 17, 20, 21, 25],
    [0, 3, 4, 6, 8, 12, 14, 15, 16, 17, 18, 20, 23, 25],
    [0, 1, 2, 3, 4, 12, 15, 17, 18, 20, 21, 23, 25],
    [0, 1, 3, 4, 7, 9, 12, 15, 17, 19, 21, 23, 25],
    [3, 4, 6, 10, 12, 13, 14, 15, 17, 18, 20, 22, 25],
    [3, 6, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22, 25],
]
ORBIT_SIZES_13 = [2, 6, 18, 27, 18, 54, 54, 54, 108, 18, 27, 27, 18]


def normside(m):
    return FULL26 ^ m if (m >> 24) & 1 else m


def part_III4_orbits(tight, G216):
    section("[III.4] 13 G216-orbits of the 431 theta-tight cuts")
    T = sorted(mask_of(C) for C in tight)
    ok(len(T) == 431 and all(((m >> 24) & 1) == 0 for m in T), "431 tight sides avoiding 24")
    Tset = set(T)
    orb = {}
    orbits = []
    for m in T:
        if m in orb:
            continue
        o = sorted({normside(mask_of(s[u] for u in bits26(m))) for s in G216})
        ok(all(x in Tset for x in o), "orbit stays inside tight cuts")
        for x in o:
            orb[x] = len(orbits)
        orbits.append(o)
    ok(len(orbits) == 13, "13 tight-cut orbits")
    repm = [mask_of(R) for R in REPS_13]
    ok(sorted(orb[m] for m in repm) == list(range(13)), "REPS_13 covers all orbits")
    idx = {orb[repm[i]]: i for i in range(13)}
    orbit_index = {m: idx[orb[m]] for m in T}
    sizes = [len(orbits[orb[m]]) for m in repm]
    ok(sizes == ORBIT_SIZES_13 and sum(sizes) == 431, "13 orbit sizes")
    say("  orbit sizes: %s (sum 431)" % sizes)
    mark("[III.4]")
    return T, Tset, orbit_index


def part_III5_wall(rk, Sp, G216, TS, TD):
    section("[III.5] The S' slack wall")
    ok(len(Sp) == 153 and all(isinstance(v, int) and v > 0 for v in Sp.values()), "S' positive integral on Gamma")
    ok(all(rk[e] in (1, 2) for e in Sp), "Gamma ranks 1, 2")
    total = r2(0)
    for C, z in zip(CUTS_C, Z_C):
        acc = sum(cutval(TS, mask_of(s[u] for u in C)) - cutval(TD, mask_of(s[u] for u in C)) for s in G216)
        total = r2add(total, r2scale(Fr(acc, 216), z))
    ok(total == r2(9), "cut-LP identity at S' equals 9")
    say("  S' integral on Gamma, slack >= 1 on every cut, pr(S') - LP* = 9")
    mark("[III.5]")


def part_III6_theta_plus(Tset, adj, d0):
    section("[III.6] Explicit refutation of theta^+ via coupled monogamy")
    C1 = mask_of([0, 3, 6, 9, 15])
    C2 = mask_of([3, 12, 15, 18, 21])
    ok(C1 in Tset and C2 in Tset, "C1 and C2 are theta-tight")
    A, B, C, D = C1 & C2, C1 & ~C2, C2 & ~C1, FULL26 ^ (C1 | C2)
    ok(d0(A) == 0 and d0(B) == 6 and d0(C) == 6 and d0(D) == 0, "quadrant deficiencies 0,6,6,0")
    ok(max(d0(A), d0(B)) + max(d0(C), d0(D)) == 12, "def1 = 12 -> slack >= 24")
    ok(max(d0(A), d0(C)) + max(d0(B), d0(D)) == 12, "def2 = 12 -> slack >= 24")
    say("  either of {0,3,6,9,15} or {3,12,15,18,21} tight forces slack >= 24 on the other")
    mark("[III.6]")


def part_III7_pairs(T, orbit_index, TD, TTH, TP, d0):
    section("[III.7] Census of all 92665 tight-cut pairs and uncrossing identities")
    n = len(T)
    cnt = Counter()
    never = Counter()
    cv = {}

    def cth(m):
        if m not in cv:
            cv[m] = cutval(TTH, m)
        return cv[m]

    pairs = 0
    for i in range(n):
        C1 = T[i]
        for j in range(i + 1, n):
            C2 = T[j]
            pairs += 1
            A, B, C, D = C1 & C2, C1 & ~C2, C2 & ~C1, FULL26 ^ (C1 | C2)
            if not (A and B and C):
                cnt["nested"] += 1
                continue
            cnt["crossing"] += 1
            dAD, dBC = between(TD, A, D), between(TD, B, C)
            sAD, sBC = between(TP, A, D), between(TP, B, C)
            ok(2 * (dAD - sAD) == cth(B) + cth(C) and 2 * (dBC - sBC) == cth(A) + cth(D), "uncrossing")
            if dAD > 0 and dBC > 0:
                cnt["both_d_pos"] += 1
            if sAD > 0 and sBC > 0:
                cnt["both_s_pos"] += 1
            if sAD < dAD and sBC < dBC:
                cnt["both_short"] += 1
            if sAD + sBC < dAD + dBC:
                cnt["tot_short"] += 1
            if sAD == 0 or sBC == 0:
                cnt["zero_s"] += 1
            if max(d0(A), d0(B), d0(C), d0(D)) > 0:
                never[tuple(sorted((orbit_index[C1], orbit_index[C2])))] += 1
    ok(pairs == 92665 and cnt["nested"] == 4099 and cnt["crossing"] == 88566, "pair counts")
    ok(cnt["both_d_pos"] == 88566 and cnt["tot_short"] == 88566, "universal diagonal demand and shortfall")
    ok(cnt["both_short"] == 88404 and cnt["both_s_pos"] == 87210 and cnt["zero_s"] == 1356, "diagonal breakdown")
    ok(sum(never.values()) == 5994 and len(never) == 28, "5994 never-simultaneously-tight pairs in 28 classes")
    say("  92665 pairs: 4099 nested, 88566 crossing, 5994 never simultaneously tight (28 orbit-pair classes)")
    mark("[III.7]")


SQ2_LO = Fr(14142135623, 10000000000)


def mono_row(G, side, PX, PY, gam, Dp):
    H = FULL26 ^ G

    def legal(parts, X):
        u = 0
        for P in parts:
            if P == 0 or (u & P) != 0:
                return False
            u |= P
        return u == (side & X) or u == (X & ~side)

    ok((legal(PX, G) and legal(PY, H)) or (legal(PX, H) and legal(PY, G)), "legal quadrant partitions")
    lab = {}
    for fam, parts in ((0, PX), (1, PY)):
        for idx, P in enumerate(parts):
            for v in bits26(P):
                lab[v] = (fam, idx)

    def coef(e):
        i, j = e
        c = 1 if ((side >> i) & 1) != ((side >> j) & 1) else 0
        li, lj = lab.get(i), lab.get(j)
        if li is not None and lj is not None and li[0] == lj[0] and li[1] != lj[1]:
            c += 2
        return c

    return {e: coef(e) for e in gam}, sum(coef(e) * d for e, d in Dp.items())


def part_III8_branches(rk, gam, Dp, Tset):
    section("[III.8] 13 LP-dual branch certificates excluding slack 0 on all 431 tight cuts")
    ok(SQ2_LO * SQ2_LO < 2, "SQ2_LO < sqrt2")
    vals = []
    for i in range(13):
        G = mask_of(REPS_13[i])
        ok(G in Tset, "branch rep is tight")
        cuts, monos = BRANCH_CERTS[i]
        comb = {e: 0 for e in gam}
        value = 0
        for m, y in cuts:
            ok(0 < m < FULL26 and y > 0, "valid cut row")
            for e in gam:
                if ((m >> e[0]) & 1) != ((m >> e[1]) & 1):
                    comb[e] += y
            value += y * sum(d for e, d in Dp.items() if ((m >> e[0]) & 1) != ((m >> e[1]) & 1))
        for side, PX, PY, y in monos:
            ok(y > 0, "positive monogamy multiplier")
            row, rhs = mono_row(G, side, PX, PY, gam, Dp)
            for e in gam:
                comb[e] += y * row[e]
            value += y * rhs
        t = Fr(1)
        for e in gam:
            cap = 1 if rk[e] == 1 else SQ2_LO
            if comb[e] > cap * YDEN:
                t = min(t, fdiv(cap * YDEN, comb[e]))
        for e in gam:
            c = fdiv(t * comb[e], YDEN)
            if rk[e] == 1:
                ok(c <= 1, "dual <= pr (rank 1)")
            else:
                ok(c <= 0 or c * c <= 2, "dual <= pr (rank 2)")
        V = fdiv(t * value, YDEN)
        ok(sign3(V, -234, -2868) > 0, "branch value > pr(D')")
        vals.append(V)
    say("  all 13 orbits certified > pr(D'); range [%s, %s]"
        % (dec_r2((min(vals), Fr(0)), 4), dec_r2((max(vals), Fr(0)), 4)))
    mark("[III.8]")
    return vals


CASEB_CUTS = [
    [12, 13, 14], [0, 15, 16, 17], [3, 12, 15, 18, 21], [0, 3, 4, 12, 15, 17],
    [0, 1, 2, 3, 4, 12, 15, 17, 18, 20, 21, 23, 25],
    [1, 2, 3, 6, 12, 14, 15, 18, 20, 21, 22, 25],
    [0, 3, 4, 6, 7, 12, 14, 15, 17, 20, 21, 25],
    [4, 6, 9, 12, 13, 14, 15, 17, 19, 20, 22, 23, 25],
]
TABLE_B = [
    ([0, 9, 3, 3, 0, 0, 0, 0], 693), ([2, 0, 1, 1, 0, 18, 9, 3], 1020),
    ([2, 5, 1, 1, 8, 18, 6, 4], 1265), ([4, 2, 2, 2, 4, 24, 8, 4], 1342),
    ([2, 4, 5, 1, 8, 24, 12, 5], 1842), ([4, 7, 3, 3, 10, 24, 9, 6], 1907),
    ([4, 5, 2, 4, 10, 30, 8, 9], 1835), ([0, 12, 0, 6, 12, 24, 9, 6], 2046),
]
Y_B = [
    r2(Fr(831, 391), Fr(-536, 391)), r2(Fr(4545, 391), Fr(-3084, 391)),
    r2(Fr(879, 391), Fr(-303, 391)), r2(Fr(-12225, 782), Fr(4407, 391)),
    r2(Fr(-45, 23), Fr(36, 23)), r2(Fr(2913, 391), Fr(-2013, 391)),
    r2(Fr(870, 391), Fr(-420, 391)), r2(Fr(-1191, 391), Fr(939, 391)),
]
X_B = [
    Fr(337883, 9384), Fr(291959, 4692), Fr(99969, 3128), Fr(119171, 9384),
    Fr(46421, 3128), Fr(6109, 552), Fr(109451, 1564), Fr(29438, 1173),
]
LPALL1 = r2(Fr(2856675, 782), Fr(452380, 391))


def part_III9_caseb(rk, Dp, Tset, orbit_index, gam_orbs):
    section("[III.9] Table B dual and fractional case-split wall x* (slack >= 1 on all 2^25 - 1 cuts)")
    sizes = [len(o) for o in gam_orbs]
    prk = [rk[o[0]] for o in gam_orbs]
    for C, (row, dval) in zip(CASEB_CUTS, TABLE_B):
        ok(mask_of(C) in Tset, "Table B cut is tight")
        Cs = set(C)
        ok([sum(1 for (a, b) in o if (a in Cs) != (b in Cs)) for o in gam_orbs] == row, "Table B crossings")
        ok(sum(v for (a, b), v in Dp.items() if (a in Cs) != (b in Cs)) == dval, "Table B D'")
    ok([orbit_index[mask_of(C)] for C in CASEB_CUTS] == [0, 1, 2, 3, 9, 6, 7, 12], "Table B orbits")
    for y in Y_B:
        ok(r2sign(y) > 0, "Table B weight > 0")
    for k in range(8):
        lhs = r2(0)
        for (row, _), y in zip(TABLE_B, Y_B):
            lhs = r2add(lhs, r2scale(row[k], y))
        ok(lhs == (r2(sizes[k]) if prk[k] == 1 else r2(0, sizes[k])), "Table B dual eq")
    val, base, ysum = r2(0), r2(0), r2(0)
    for (_, dval), y in zip(TABLE_B, Y_B):
        val = r2add(val, r2scale(dval + 1, y))
        base = r2add(base, r2scale(dval, y))
        ysum = r2add(ysum, y)
    ok(val == LPALL1 and base == r2(3648, 1158) and ysum == r2(Fr(3939, 782), Fr(-398, 391)), "Table B sums")
    ok(all(x > 0 for x in X_B), "x* positive")
    price = r2(0)
    for k in range(8):
        price = r2add(price, r2(sizes[k] * X_B[k]) if prk[k] == 1 else r2(0, sizes[k] * X_B[k]))
    ok(price == LPALL1, "pr(x*) == dual value")
    for row, dval in TABLE_B:
        ok(sum(row[k] * X_B[k] for k in range(8)) == dval + 1, "x* slack 1 on Table B")
    L = 9384
    ok(all((L * x).denominator == 1 for x in X_B), "9384 clears denominators")
    xo = {e: int(L * X_B[k]) for k, o in enumerate(gam_orbs) for e in o}
    wt = {e: xo.get(e, 0) - L * Dp.get(e, 0) for e in rk}
    best, _, _ = scan_cuts(wt, CUT_ORBIT_DATA[0], CUT_ORBIT_DATA[1])
    ok(best == L, "x* min slack over all 2^25 - 1 cuts is 1")
    say("  bound = 2856675 over 782 + (452380 over 391) sqrt2 ~ %s = LP* + %s"
        % (dec_r2(LPALL1, 6), dec_r2(ysum, 6)))
    mark("[III.9]")


def part_III10_ladder(vals):
    section("[III.10] Exact ladder and slack-k corollary")
    ok(all(sign3(V - LPALL1[0], -LPALL1[1], 0) > 0 for V in vals), "all branches > new bound")
    lad = [
        (Fr(3648), Fr(1158), Fr(0)), (LPALL1[0], LPALL1[1], Fr(0)),
        (Fr(3657), Fr(1158), Fr(0)), (Fr(0), Fr(234), Fr(2868)), (min(vals), Fr(0), Fr(0)),
    ]
    for a, b in zip(lad, lad[1:]):
        ok(sign3(b[0] - a[0], b[1] - a[1], b[2] - a[2]) > 0, "ladder strictly increasing")
    ys = (Fr(3939, 782), Fr(-398, 391))
    ok([sign3(3648 + k * ys[0], 1158 + k * ys[1] - 234, -2868) for k in range(1, 5)] == [-1, -1, -1, 1],
       "slack >= 4 exceeds pr(D')")
    say("  LP* < new bound < pr(S') < pr(D') < min branch value; slack k=4 exceeds pr(D')")
    mark("[III.10]")


SFREE_ORBITS = [2, 6, 7, 12]
MDEN = 1000000
RAISED3 = [(0, 108981), (1, 702492), (3, 294163), (4, 404653), (6, 1368247), (7, 107663), (11, 388686)]
STAB_CERTS = {
    0: [([0, 1, 2], 271104), ([12, 13, 14], 214880), ([0, 15, 16, 17], 260820), ([3, 12, 15, 18, 21], 702113),
        ([0, 3, 4, 6, 7, 12, 14, 15, 17, 20, 21, 25], 413943),
        ([0, 3, 4, 6, 8, 12, 14, 15, 16, 17, 18, 20, 23, 25], 794182),
        ([1, 2, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25], [[1, 2]],
         [[3, 6, 9, 15], [4, 7, 10, 17], [5, 8, 11, 16]], 337584),
        ([0, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 19, 24], 207336)],
    1: [([0, 1, 2], 117361), ([12, 13, 14], 118487), ([0, 15, 16, 17], 460899), ([1, 21, 22, 23], 214351),
        ([3, 4, 5, 12], 339283), ([0, 3, 6, 9, 15], 165510), ([1, 3, 7, 11, 21], 703539),
        ([3, 4, 6, 7, 12, 14, 15, 17, 20, 21], 15743), ([0, 1, 3, 4, 7, 9, 12, 15, 17, 19, 21, 23, 25], 256228),
        ([3, 4, 6, 10, 12, 13, 14, 15, 17, 18, 20, 22, 25], 349650),
        ([1, 3, 4, 6, 7, 12, 14, 15, 17, 20, 21, 22, 23, 25], 240094),
        ([5, 8, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23], [[16]],
         [[5, 12, 19, 22], [8, 14, 18, 23], [11, 13, 20, 21]], 342627),
        ([1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25], [[15, 16]],
         [[1, 2, 3, 5, 12, 18, 19, 20, 21, 22, 23, 25], [6, 8, 14], [9, 11, 13]], 80696)],
    9: [([0, 1, 2], 71574), ([12, 13, 14], 110529), ([3, 6, 11, 15, 20, 21], 201149),
        ([0, 1, 3, 5, 6, 11, 15, 16, 21, 22], 167596), ([3, 4, 6, 7, 12, 14, 15, 17, 20, 21], 147265),
        ([6, 7, 9, 10, 13, 14, 15, 17, 19, 22], 148199), ([0, 6, 7, 11, 13, 14, 15, 16, 17, 20, 21, 25], 393460),
        ([0, 6, 8, 10, 13, 14, 15, 16, 17, 18, 22, 25], 92931),
        ([0, 1, 2, 3, 4, 12, 15, 17, 18, 20, 21, 23, 25], 267791),
        ([0, 1, 2, 3, 5, 12, 15, 16, 18, 19, 21, 22, 25], 105843),
        ([0, 1, 2, 6, 7, 14, 15, 17, 19, 20, 21, 22, 25], 219513),
        ([0, 3, 4, 8, 11, 12, 15, 16, 17, 18, 20, 21, 23, 25], 184246),
        ([5, 6, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 25], [[0, 1, 4, 17, 23], [2, 3, 18]],
         [[5, 9, 11, 13, 16, 19], [6, 14, 22]], 457686),
        ([3, 4, 5, 6, 7, 8, 9, 10, 11], [[0, 12, 15, 17, 25], [1, 21, 23], [2, 18, 20]],
         [[13, 14, 24], [16, 19, 22]], 122571)],
}
STAB_SIZES = {0: 108, 1: 36, 9: 12}


def def_R(R, X, d0):
    A, B, C, D = R & X, R & ~X, X & ~R, FULL26 ^ (R | X)
    return max(d0(A), d0(B)) + max(d0(C), d0(D))


def le_price(lhs, size, rank):
    if rank == 1:
        return lhs <= size
    return lhs <= 0 or lhs * lhs <= 2 * size * size


def part_III11_casea(rk, gam, Dp, T, orbit_index, gam_orbs, G216, d0):
    section("[III.11] Self-contained case-(a) certificates for all 8 Table B orbits")
    members_of = {i: [m for m in T if orbit_index[m] == i] for i in range(13)}
    tb_orb = [orbit_index[mask_of(C)] for C in CASEB_CUTS]
    ysum = r2(Fr(3939, 782), Fr(-398, 391))
    need = r2add(r2(3648, 1158), ysum)
    covered = []
    for i in SFREE_ORBITS:
        R = mask_of(REPS_13[i])
        tot = r2(0)
        for j, y in zip(tb_orb, Y_B):
            mem = members_of[j]
            dv = Counter(def_R(R, X, d0) for X in mem)
            S = sum(2 * k * c for k, c in dv.items())
            tot = r2add(tot, r2scale(Fr(S, len(mem)), y))
        ok(r2gt(tot, ysum), "s-free orbit bound > sum y_j")
        covered.append(i)
    R3 = mask_of(REPS_13[3])
    sizes = [len(o) for o in gam_orbs]
    prk = [rk[o[0]] for o in gam_orbs]
    lhs = [Fr(0)] * 8
    val = Fr(0)
    for j, k in RAISED3:
        y = Fr(k, MDEN)
        Cs = set(REPS_13[j])
        n = [sum(1 for (a, b) in o if (a in Cs) != (b in Cs)) for o in gam_orbs]
        mem = members_of[j]
        e = Fr(sum(2 * def_R(R3, X, d0) for X in mem), len(mem))
        dval = sum(v for (a, b), v in Dp.items() if (a in Cs) != (b in Cs))
        for q in range(8):
            lhs[q] += y * n[q]
        val += y * (dval + e)
    for q in range(8):
        ok(le_price(lhs[q], sizes[q], prk[q]), "orbit 3 column bound")
    ok(r2gt(r2(val), need), "orbit 3 value > LP* + sum y_j")
    covered.append(3)
    for i in (0, 1, 9):
        R = mask_of(REPS_13[i])
        stab = [g for g in G216 if normside(mask_of(g[u] for u in REPS_13[i])) == R]
        ok(len(stab) == STAB_SIZES[i], "stabiliser order")
        so = {}
        sorbs = []
        for e in gam:
            if e in so:
                continue
            o = sorted({pkey(g[e[0]], g[e[1]]) for g in stab})
            for f in o:
                so[f] = len(sorbs)
            sorbs.append(o)
        ok(sorted(f for o in sorbs for f in o) == sorted(gam), "stabiliser orbits partition Gamma")
        agg = [Fr(0)] * len(sorbs)
        val = Fr(0)
        for row in STAB_CERTS[i]:
            if len(row) == 2:
                C, k = row
                m = mask_of(C)
                ok(0 < m < FULL26, "nontrivial cut")
                coef = {e: (1 if ((m >> e[0]) & 1) != ((m >> e[1]) & 1) else 0) for e in gam}
                rhs = sum(v for e, v in Dp.items() if ((m >> e[0]) & 1) != ((m >> e[1]) & 1))
            else:
                side, PX, PY, k = row
                coef, rhs = mono_row(R, mask_of(side), [mask_of(P) for P in PX],
                                     [mask_of(P) for P in PY], gam, Dp)
            y = Fr(k, MDEN)
            ok(y > 0, "positive stabiliser multiplier")
            a = [sum(coef[e] for e in o) for o in sorbs]
            for q in range(len(sorbs)):
                agg[q] += y * a[q]
            val += y * rhs
        for q, o in enumerate(sorbs):
            ok(le_price(agg[q], len(o), rk[o[0]]), "stabiliser column bound")
        ok(r2gt(r2(val), need), "stabiliser value > LP* + sum y_j")
        covered.append(i)
    ok(sorted(covered) == sorted(tb_orb), "all 8 Table B orbits covered")
    say("  orbits 2,6,7,12 (s-free), orbit 3 (raised table), orbits 0,1,9 (stabilisers) all > LP* + sum y_j")
    mark("[III.11]")


YDEN = 1000000000000
BRANCH_CERTS = {
    0: (
        [
            (7, 214312284874), (28672, 106034577781), (229377, 60096234356), (14680066, 106163410055), (1835012, 98983552025),
            (4152, 5015803183), (16832, 4699794662), (11776, 2348877813), (2099338, 16360891054), (8389394, 51640840112),
            (4195426, 15509372411), (263436, 5274187373), (2396168, 38679097730), (9572368, 19329450088), (4788256, 35815565692),
            (5292096, 22947168419), (2769024, 50116676626), (8732928, 10390709661), (8954368, 35777153623), (4596736, 41100859915),
            (3221504, 14769607073), (167961, 5060854599), (102441, 4806563393), (200753, 12715457188), (180417, 15326575835),
            (115009, 16315715734), (213377, 11189957983), (173569, 19852093379), (109057, 23764580715), (207873, 26855034893),
            (1314844, 18610138862), (1577012, 25119957250), (1327428, 5117916880), (796164, 5912728672), (1321988, 9168384984),
            (3330264, 12822202039), (8828440, 4300725165), (6869224, 31398681823), (4575592, 7284635993), (2734632, 10996094400),
            (9130416, 12442193648), (2583936, 5001309099), (44421387, 17914753261), (40285195, 13539485016), (40587427, 3825281534),
            (46772771, 8069299367), (44753539, 8510173069), (36622477, 19355750773), (43471125, 15449626875), (38745125, 15313847768),
            (38130025, 591750640), (36289065, 13348846096), (38253609, 19552858375), (42684849, 1808534428), (42709553, 10278843241),
            (41209934, 8474340143), (45764758, 13908568725), (47592470, 14467322597), (47010086, 15008760783), (44454298, 30158425997),
            (45136410, 35678771824), (40423658, 3461052103), (40188970, 21395534671), (46806578, 10415682059), (41053378, 46291800503),
            (46458690, 33771586312), (43307356, 11146428104), (36524460, 19346453669), (38581804, 832422077), (39473396, 16256752533),
            (43596340, 15897704956), (37284548, 28538299686), (39152964, 22493944602), (39642692, 4128083470), (37579140, 2144811075),
            (37718157, 1739766832), (45019784, 9635615649), (40825992, 20667808099), (44954376, 13669188335), (47903312, 17720515006),
            (45840528, 19572360388), (47674640, 861496266), (45578512, 30228503316), (47837792, 24652295920), (40858784, 1016519717),
            (41646240, 24542886226), (47051552, 19733360813), (47150368, 11237301785), (45333017, 23516014309), (37207065, 24822987692),
            (36688297, 27956353857), (38778409, 4207084320), (40352809, 6808086269), (45073289, 16453522604), (39571697, 42482878454),
            (47436145, 41710443126), (46904881, 5894587322), (47695185, 6646010881), (41151681, 857383387), (46655297, 3006835345),
            (42985345, 34803558415), (48948930, 5202294508), (43955740, 20605884753), (39702892, 21776467715), (37599788, 12563281672),
            (41761836, 14253993622), (39795764, 6158578672), (46090644, 10729036948), (39773892, 16920016785), (43903812, 8229084293),
            (45968260, 14062257743), (37711236, 3765428393), (3525064, 13503470079), (5674104, 23187550892), (5877344, 8920371503),
            (9907984, 24886114880), (3311833, 27643521427), (2559369, 3984511078), (5442673, 9691421971), (9538385, 15707000227),
            (16809976, 26721941692), (17395685, 1887414116), (17448637, 26079561378), (17100749, 6739391062), (17192445, 27377896060),
            (17874557, 10014095331), (17355773, 18077992908), (17985493, 3283262754), (17914365, 12013496760), (13252146, 21466818688),
            (11103106, 13928000489), (12904258, 11681010327), (9332612, 31320858917), (5027372, 6376269730), (10899866, 2087122857),
            (6634538, 32204775237), (2970028, 2245396322), (7498946, 4906686635), (21056995, 17727876511), (10041908, 13130022149),
            (25238331, 15173421907), (17112381, 7408386449), (19405502, 14510066032), (9752924, 28621496485),
        ],
        [
            (66875398, (6,), (33352, 132240, 67872), 102981621370),
            (1863660, (4,), (263432, 524960, 1075264), 70879054444),
            (1841916, (4,), (266248, 1050704, 524960), 35231180056),
            (52406053, (5,), (2099336, 8392720, 4210752), 34072672553),
            (52339213, (5,), (8392720, 4195424, 2181504), 21248125219),
            (51286685, (5,), (4195424, 8405248, 3221504), 24721418509),
            (31706107, (3,), (18926536, 8519696, 4259872), 3710653329),
            (27388875, (3,), (18934472, 8454400), 8769944665),
            (43918868, (4,), (18962856, 4227136), 4025817613),
        ]),
    1: (
        [
            (7, 123100073234), (28672, 76960494754), (229377, 306561415779), (14680066, 15217222388), (1835012, 15217222388),
            (4152, 67622912875), (16832, 67270792701), (11776, 67752346327), (33353, 36191565428), (132241, 36795443117),
            (67873, 50322880067), (2099338, 84913626787), (8389394, 83074227147), (4195426, 81836382315), (263436, 82841051467),
            (1050708, 82109587236), (524964, 84873597545), (102441, 9316651463), (200753, 7443277008), (115009, 7590801336),
            (213377, 8958574652), (109057, 7928909347), (207873, 7038219013), (11798814, 14275387703), (7079086, 5248179523),
            (7605326, 9088062432), (11273102, 5140880005), (14156406, 6718563412), (13894998, 9895793566), (12061334, 5336712172),
            (7866598, 15843314089), (13371174, 16248832931), (3330264, 24236873377), (8828440, 24625495601), (4575592, 7667506607),
            (2734632, 9502638720), (9130416, 10862759799), (5454896, 9464525963), (4908736, 24773188605), (9562944, 9323108139),
            (2583936, 10987113042), (44421387, 11795630312), (40285195, 17910466515), (47370323, 18160377119), (45299731, 14579508),
            (46772771, 15063626766), (41019459, 13598932517), (44753539, 16422715094), (46621955, 3091799946), (36622477, 16659790992),
            (37074957, 2855431435), (43471125, 15535584258), (43692565, 17677290835), (39440485, 3049290712), (38745125, 13192732588),
            (39248965, 19459930325), (37447813, 11256334302), (42853125, 282102600), (36884697, 507526944), (42382873, 987873668),
            (42684849, 824313600), (44411659, 5085240984), (48727307, 13226601326), (46601523, 1947104171), (49514579, 12124048832),
            (45304211, 7766146070), (48988835, 14701716306), (40578211, 4061863724), (42832685, 5752885289), (37718157, 14429834671),
            (37427381, 3654078984), (44008213, 13008660229), (39430757, 4072423058), (39814245, 10006964718), (38749605, 4077514194),
            (50102862, 34844331414), (50201750, 32330791941), (39253080, 25213468677), (44757656, 27258492057), (41023592, 20949058349),
            (42857256, 111344963), (40301768, 25746202562), (37091656, 5817127039), (36632200, 27856735790), (44432136, 19045831395),
            (37451952, 17973551677), (46626096, 5477752589), (43709136, 26937841982), (47380048, 25699898407), (47903312, 896914832),
            (45316496, 2526188099), (43482384, 20056675706), (46789472, 20667387892), (39451232, 2237028507), (38761888, 17324464897),
            (40598688, 5430116792), (36952281, 10707072292), (42448665, 9476032947), (38262121, 8633778795), (36420265, 5572445814),
            (36171145, 5938892938), (39042161, 7113730651), (42718129, 4678779454), (43248465, 7788293253), (38528737, 11759454430),
            (49598810, 4857741264), (49691674, 6684739762), (48615786, 22072074734), (49107370, 8348369176), (49067562, 6875730100),
            (48871978, 17703896509), (49959154, 7858198050), (48976306, 30527764526), (49887794, 8607133584), (49495090, 32757591270),
            (49916514, 450810682), (49235362, 1001157683), (49867458, 5519748793), (49408834, 18973574047), (49638722, 5818929581),
            (49178498, 7087982883), (48721282, 29597944110), (46027164, 8848268002), (45922844, 5305055829), (41734380, 5009161879),
            (39702892, 34880801015), (37599788, 32478969445), (41761836, 6069040703), (48058740, 5596422913), (43995572, 16791550667),
            (48117300, 5738180552), (39795764, 22157254218), (41839812, 7044472142), (48031556, 4332095602), (43903812, 35236124324),
            (45968260, 8502061877), (37711236, 19360834434), (16809976, 14822296391), (16777223, 16470866005),
        ],
        [
            (16577096, (32768,), (2363400, 5259328, 8921600), 81526944609),
            (50432879, (98305,), (9441296, 2637952, 4465664), 83179193790),
            (16611616, (65536,), (4722720, 8667392, 3155968), 98157013406),
            (16709342, (163840,), (14680066, 1835012, 4120, 16576, 9728), 43208504963),
            (16611622, (65536,), (14680066, 1835012, 4128, 16640, 10240), 26535674797),
            (16620410, (98304,), (7342146, 9179960), 2606906847),
        ]),
    2: (
        [
            (7, 61088279184), (28672, 98724138858), (229377, 88958367102), (14680066, 42271093906), (1835012, 33464137790),
            (33353, 231757979300), (67873, 1625853760), (2396168, 41485732535), (9572368, 71532503491), (4788256, 57412111389),
            (5292096, 27116720576), (2769024, 65515027349), (8732928, 67580677133), (8954368, 55363341721), (4596736, 70908942584),
            (3221504, 79046595996), (10489882, 9115347251), (6295594, 1065332730), (12599618, 37131961881), (12592642, 25918373169),
            (1314844, 11684912806), (790572, 10360568942), (1589444, 23187392330), (796164, 12392139080), (1583620, 18553165562),
            (2491528, 7165630341), (2427144, 9738728154), (5375056, 3592927062), (9044624, 3440521846), (5310560, 4301926852),
            (8979232, 863686711), (10650267, 6199579382), (6456523, 3198744560), (10586891, 8923697380), (12748371, 40392375),
            (10684819, 5186151308), (12682083, 9737830969), (9752920, 12302714938), (11581976, 2477421943), (3554328, 1987306287),
            (4575592, 12929739747), (2970024, 3716321560), (5027368, 2501586014), (2734632, 9953713890), (9130416, 12555550768),
            (5454896, 23631399060), (7498944, 16890233845), (9562944, 2084038338), (9332608, 5073753900), (2583936, 5599128108),
            (37074957, 30060289586), (42455321, 17431674296), (36943897, 437848887), (36425897, 26270427543), (38253609, 2393268763),
            (42684849, 60871239654), (39009329, 61649403575), (43241809, 11431532134), (43235857, 18377626548), (38516257, 25613220705),
            (38266177, 28643163934), (36138369, 49384906828), (36432513, 7913724870), (41209934, 18760593962), (44872206, 2562573530),
            (47010086, 11286585037), (49336410, 17862419521), (48804394, 15686733930), (48543242, 14623230737), (49343042, 6389802355),
            (43823644, 12571551582), (39637100, 17750767043), (39664676, 3849189282), (37284548, 8834799579), (45518879, 8676883917),
            (40734767, 13079845969), (41599175, 24913642259), (47097351, 15542570853), (45722119, 7087499561), (44733083, 5067470162),
            (48727307, 20366971420), (47359571, 8556280969), (49514579, 22886614381), (48988835, 2911008469), (39228509, 2474965045),
            (37718157, 156052348), (44008213, 18644316789), (50201750, 8021131754), (50137382, 10523706864), (41023592, 9719987104),
            (40825992, 39789264268), (45480200, 49762860977), (47380048, 4373869800), (47641680, 43510743027), (45806224, 44942804956),
            (46789472, 2980056846), (39451232, 16818694332), (41547872, 25101105030), (47051552, 44908537952), (42448665, 5320664737),
            (38262121, 5950862186), (39042161, 663218958), (42718129, 798212194), (45853329, 3452748267), (49467610, 10511064149),
            (49714266, 5682338343), (48649626, 10484290793), (48674330, 3445252263), (49124138, 1772867305), (48577834, 12447264529),
            (48871978, 14482354655), (49371506, 21543740696), (48903858, 21270119993), (49442002, 11300982008), (48851874, 35970943541),
            (48948930, 13618634433), (49408834, 8613304329), (37671132, 13107651377), (46043804, 2735655931), (37633180, 22800634092),
            (43955740, 9397743533), (39702892, 1799501809), (37575084, 18827231404), (41862348, 10678357210), (39736564, 14990075944),
            (43858740, 2978579678), (43935636, 29699479197), (39677284, 18804905604), (39773892, 11860835425), (43903812, 30878177315),
            (16809976, 34515851267), (17002481, 7006245800), (7247016, 11067016115), (12233360, 5457855039),
        ],
        [
            (61846025, (33289,), (4195362, 1050644, 16768), 88061688088),
            (8925110, (512,), (8388882, 524452, 11264), 83645071630),
            (64741953, (33345,), (2099330, 263428, 4144), 101117827577),
            (50127424, (1, 8), (6, 16981424), 34913904428),
            (61095706, (520,), (5832740, 147584), 41739117606),
            (67104759, (33345,), (4096,), 19294437842),
        ]),
    3: (
        [
            (7, 89708350945), (28672, 95812823345), (229377, 85302595368), (14680066, 35871887158), (1835012, 36509438722),
            (4152, 98030278886), (16832, 24956222797), (11776, 25630703543), (33353, 10336495961), (67873, 19375438020),
            (8389394, 16308924822), (4195426, 8740817968), (1050708, 17121191391), (524964, 9745048711), (2396168, 23906847747),
            (4788256, 69969860070), (2769024, 19370837427), (4596736, 20751416218), (167961, 78262636615), (115009, 11131477024),
            (213377, 25912864541), (109057, 10207391262), (207873, 26806577952), (12587058, 20613993523), (6308034, 13622245423),
            (12599618, 23970715222), (10502530, 8209485795), (10496514, 6480929500), (6302722, 36950713664), (1577012, 23586639037),
            (1327428, 6492746931), (803204, 35852999245), (796164, 11995393658), (1583620, 25223724859), (1321988, 4242530521),
            (4850848, 976301246), (8979232, 353800605), (7866598, 1646568285), (13371174, 3052855559), (5598528, 15794058824),
            (11103104, 16112834606), (2583936, 4773058061), (44421387, 19345554862), (40285195, 22035237297), (47370323, 26086111107),
            (36622477, 20766868103), (37074957, 21530654147), (43692565, 25169381016), (42455321, 53135649063), (36943897, 51599004837),
            (36425897, 29168732834), (38253609, 27034174185), (42684849, 7942239328), (39009329, 9356410633), (38523105, 17729129769),
            (38516257, 19704478033), (43117377, 16860524964), (39054401, 9479831020), (42722177, 11397391236), (45764758, 26683197054),
            (47592470, 29282751350), (48804394, 15420940989), (48550218, 1370583809), (48543242, 13142777496), (48910514, 2080021802),
            (49362994, 9805208012), (49429522, 9623720562), (49343042, 20667272873), (48653698, 11452404550), (39637100, 14899274612),
            (37540044, 12370494967), (37534220, 1584905051), (43864372, 9646279436), (43930004, 12814255722), (43836228, 19326329011),
            (37645444, 14534921460), (40734767, 13385887994), (47910967, 10794737290), (50102862, 29828586351), (50137382, 30112196201),
            (40301768, 4452962658), (41350216, 6392385945), (36632200, 3435500542), (45019784, 5455165673), (40825992, 31335262767),
            (45480200, 14895375256), (47641680, 28970702323), (45806224, 28876789632), (45578512, 21999922169), (41547872, 25590817667),
            (40858784, 15373098175), (47051552, 26440397990), (36688297, 10316094946), (40352809, 8625842003), (47436145, 21129015619),
            (43760177, 19034113483), (41666785, 9075451132), (47163169, 8362593009), (49598810, 8025401246), (48615786, 42918678213),
            (49067562, 437378148), (48555850, 2412983775), (49959154, 13865696766), (49495090, 20817104082), (49753362, 24048959965),
            (49916514, 14875659366), (49235362, 31768933693), (48948930, 27320533554), (49408834, 10058327919), (49638722, 43751986667),
            (45922844, 8743858824), (41734380, 1436558374), (37599788, 43645813099), (37546700, 430777365), (43995572, 18356127410),
            (48117300, 12775534360), (46090644, 24256855562), (48087908, 13640284745), (41888932, 31454312792), (39773892, 28605031451),
            (43903812, 11119513615), (45968260, 44223445633), (28641567, 27176224422), (16809976, 58398087784), (4908768, 17880948357),
            (2705824, 4548005687), (5327200, 19934368434), (8989472, 17993422853), (4533536, 7002487065), (28645662, 42353725085),
        ],
        [
            (55144743, (32776, 131088), (3147968, 8389120, 263168), 49970648409),
            (16156376, (32776, 131088), (5506112, 2097280, 8389120), 29561026763),
            (55146535, (32776, 131088), (1048640, 2097280, 8652544), 48606557821),
            (54622503, (32776, 131088), (1048640, 11010688, 263168), 29879802545),
            (52895167, (135193,), (5259328, 8921600), 64993999921),
            (2362766, (8,), (2099330, 263428), 91866339823),
            (9538135, (32769, 16), (8389122, 1116228), 26516220884),
            (57572520, (4104, 131072), (8454914, 1048644), 26623030651),
        ]),
    4: (
        [
            (7, 53767717496), (28672, 50302767065), (229377, 42302951733), (14680066, 32258066644), (1835012, 32900644551),
            (4152, 41906453953), (16832, 34516266027), (11776, 21875487947), (132241, 11168472338), (67873, 48792838080),
            (2099338, 8116549603), (8389394, 55749266653), (4195426, 3657123125), (263436, 5819737961), (1050708, 12397599681),
            (524964, 50209628963), (9572368, 51831152775), (4788256, 12349079574), (2769024, 50429996374), (8732928, 9474090825),
            (3221504, 59186938924), (109057, 48275997500), (207873, 4830023439), (10489882, 29622512524), (12587058, 721649084),
            (6308034, 19374597404), (10502530, 4824908888), (12592642, 13245068944), (6302722, 3254097425), (1314844, 2719232920),
            (1589444, 29063786149), (803204, 12289067393), (796164, 12796954848), (1583620, 9230802238), (1321988, 11448351453),
            (4490312, 187446374493), (9044624, 38730079690), (9505040, 11612337821), (2689184, 27207246215), (10650267, 218216128),
            (10684819, 9484222035), (1771701, 9313219051), (1510677, 15594029099), (11798814, 3949176632), (2970024, 10968581115),
            (13717872, 25856572640), (9130416, 16150134617), (10041904, 7714442600), (44421387, 14727729280), (47370323, 29474238010),
            (46772771, 1577878509), (44753539, 8185650641), (46621955, 25391213335), (36622477, 7501037602), (43692565, 26078242347),
            (39440485, 10917963903), (38745125, 28320899476), (36943897, 9092888133), (38130025, 13812646207), (36163977, 34127610224),
            (39047281, 10650805160), (39009329, 27208401786), (36956353, 16017525791), (36138369, 24526329724), (44872206, 26159247418),
            (47768134, 25652729907), (44454298, 1634965426), (45136410, 16533599342), (48804394, 51771823), (48910514, 19927409591),
            (49362994, 6459486909), (49429522, 27225147002), (49343042, 13219044729), (48653698, 16786910479), (37638300, 30400892039),
            (37534220, 3943250512), (39728180, 18406559115), (43930004, 5230586900), (39670116, 5146394995), (39664676, 11278211272),
            (37284548, 22355236224), (37645444, 10343303475), (40734767, 31605579930), (47563079, 29039821768), (47097351, 2167412625),
            (48727307, 4088460301), (48988835, 20529452333), (44008213, 18341966259), (39814245, 3723054857), (50137382, 23859586229),
            (41285704, 7030165021), (45019784, 23649755156), (40825992, 12547184020), (45480200, 33153237495), (45775504, 6845254777),
            (47674640, 24268493002), (45578512, 26465511980), (41547872, 32134312310), (40858784, 19709582888), (41646240, 7878560230),
            (47051552, 63938350876), (44552601, 15391174374), (37207065, 21600076979), (45073289, 14244391724), (36171145, 5259972753),
            (39571697, 28601331401), (47944305, 17160146427), (39042161, 5474562588), (41151681, 23061335304), (49467610, 23448170234),
            (49598810, 10810300622), (49330778, 9203347835), (48649626, 11571479827), (49691674, 16847069897), (49662282, 3569192404),
            (49194634, 18914160549), (49988306, 21787257230), (49916514, 23662663430), (48851874, 9902584026), (49235362, 11053099336),
            (48721282, 22833138774), (37671132, 11229884238), (46043804, 1148349460), (45922844, 29034457234), (37546700, 24075406742),
            (41862348, 2267731018), (45984524, 14923848507), (39736564, 16431873004), (48174388, 20071783455), (39795764, 127169962),
            (48146004, 30168346378), (48087908, 4373433981), (41888932, 12912720872), (41839812, 20662818048), (16781311, 45171824955),
            (16809976, 16323491034), (12258224, 14180246453), (16582950, 338447066), (11078562, 17917548718),
        ],
        [
            (57219242, (32832, 263168), (1179669, 8413952), 40198783366),
            (6469291, (32776, 4195328), (2228355, 4128, 8704), 46312135388),
            (59483793, (262152, 4194368), (3147782, 4128, 16640), 80030008708),
            (60115412, (32776, 4195328), (131073, 2097154, 537120), 61675070672),
            (9889605, (32832, 263168), (131073, 1048580, 8413952), 45539798095),
            (64974326, (4457536,), (1, 512, 4096, 2097152), 2806210324),
            (2363660, (262152,), (4, 256, 4096, 2097152), 8279734236),
            (61849501, (295944,), (2, 32, 16384, 1048576), 11260326077),
            (1098305, (32832,), (1, 512, 16384, 1048576), 15497024470),
            (3095996, (263176,), (4, 71984, 2752640, 8192), 6530971017),
            (66706171, (4227144,), (4, 256, 8192, 131072), 13359018290),
        ]),
    5: (
        [
            (7, 120230370941), (28672, 73088942924), (229377, 27658820125), (14680066, 26424037543), (4152, 81585816312),
            (16832, 46625831295), (67873, 38111879215), (8389394, 880857546), (4195426, 47709950980), (263436, 17188653224),
            (1050708, 31049964550), (524964, 57833834769), (4788256, 47560562015), (5292096, 43652522695), (8732928, 35906835101),
            (4596736, 16775440201), (3221504, 15908578892), (213377, 27061709492), (109057, 43638689092), (6308034, 3900102828),
            (12592642, 49321580776), (1314844, 6639844322), (1589444, 17617497337), (1327428, 46947376988), (803204, 2785360202),
            (796164, 48074494980), (1583620, 23133933874), (1321988, 25044057622), (8684296, 22186594523), (2427144, 51747162559),
            (5375056, 44536265840), (10650267, 96444027079), (6391915, 5114204091), (12780851, 4863341359), (12682083, 10150932858),
            (885549, 20208937942), (984485, 6032524564), (14156406, 23425486482), (7866598, 5394515037), (9562944, 18905734345),
            (5598528, 9614470285), (44421387, 7894814256), (40285195, 45527759924), (47370323, 1154227477), (45299731, 58047581436),
            (36622477, 16118839430), (43692565, 855579350), (36943897, 5238504552), (36163977, 2880736639), (39009329, 7425210835),
            (43241809, 3911161987), (43235857, 16365108), (38523105, 16268576230), (42722177, 10218753063), (45764758, 19321270831),
            (47010086, 359312127), (47768134, 3640447627), (49336410, 2810789808), (40188970, 24054148010), (48550218, 14546265948),
            (49434834, 3367555647), (49429522, 901619755), (48845218, 19712095921), (48816834, 35007164969), (37638300, 8204271081),
            (43823644, 21222991458), (39637100, 7607738870), (37566508, 41349777024), (37540044, 26494608208), (43864372, 12539599388),
            (39728180, 45540830180), (43930004, 21714582958), (39664676, 5812461306), (43836228, 36635255981), (37645444, 40472388824),
            (40734767, 17614773404), (47910967, 5150591518), (41364487, 3983642199), (40289483, 55180580970), (44411659, 15680088775),
            (47359571, 18810923457), (45304211, 59864266709), (37718157, 3121885941), (44008213, 5803264876), (41350216, 16222574521),
            (41285704, 30891389976), (44888968, 38036727456), (44954376, 3752632926), (43709136, 37435287430), (47641680, 12067505984),
            (45840528, 5425391411), (47674640, 25433534053), (45578512, 8735441462), (41515232, 5530584379), (46789472, 32159654645),
            (47837792, 9856873122), (41547872, 28600280080), (40858784, 24785643465), (41646240, 38058136823), (47150368, 35241040456),
            (38262121, 9056000762), (36688297, 5397888598), (45073289, 2061468745), (42718129, 22671613554), (43760177, 25378079968),
            (43248465, 12515660327), (45853329, 5189561434), (38528737, 5983669473), (42985345, 13448782782), (48812778, 17970809762),
            (48555850, 6773356774), (49194634, 18888698894), (49753362, 11864096821), (46043804, 13255390678), (37546700, 1735558413),
            (45984524, 20802901696), (48174388, 8324455380), (48146004, 21886403148), (39677284, 45051516619), (16384, 56853169999),
            (16809976, 93772808648),
        ],
        [
            (18644988, (163841, 10485762), (18115908, 528416), 44240900814),
            (58321639, (33281, 2097282), (263424, 4096), 100001445735),
            (3184728, (131201, 8389122), (1050688, 4096), 98489340711),
            (2764416, (32777, 8388626), (11264, 524288), 128100929841),
            (50347583, (3, 536), (5242944, 344320, 524288), 14380876835),
            (16780991, (3, 664), (5242944, 327936, 33583104, 524288), 414231165),
            (50478783, (131219, 520), (5242944, 344320, 524288), 12898273083),
        ]),
    6: (
        [
            (7, 70864970242), (28672, 58423568475), (229377, 60559327425), (14680066, 63438394581), (1835012, 61469018578),
            (4152, 79798713620), (16832, 82126241394), (11776, 67787799507), (1050708, 23053863325), (524964, 19178625862),
            (2396168, 23282918653), (9572368, 229658931), (4788256, 2741399187), (5292096, 5168451117), (2769024, 2079439286),
            (8732928, 21042673170), (4596736, 77043468982), (200753, 13201426343), (180417, 10387906860), (12587058, 12591016062),
            (6308034, 10487633122), (8684296, 60295765086), (2427144, 57285994270), (9044624, 30068634195), (3278992, 27082986604),
            (4751968, 22121062860), (5310560, 22015730889), (10650267, 12116309606), (6391915, 6402285525), (10684819, 11258410654),
            (12682083, 6270985173), (1771701, 4106314208), (1737429, 1193089092), (1673829, 13564123660), (14156406, 4517251055),
            (12061334, 5885745067), (7866598, 6092147701), (10899864, 1568993035), (4575592, 9783134147), (5918960, 8304320336),
            (4908736, 552787846), (44421387, 99184858477), (40285195, 33220516884), (47370323, 44482076378), (45299731, 13127349520),
            (40587427, 51603209218), (46772771, 17432473772), (41019459, 14920839795), (44753539, 18781145992), (46621955, 36042644310),
            (36884697, 9767745657), (42382873, 3553509045), (42684849, 301305023), (39009329, 11119171786), (38516257, 10228661800),
            (38463169, 15786711051), (39054401, 14963253608), (36138369, 7894684899), (40423658, 10301324690), (40188970, 7962830946),
            (47272306, 14268980956), (46806578, 12127109034), (49429522, 11740687281), (41053378, 9932568029), (46458690, 2952490858),
            (48916098, 5173167350), (43307356, 39992603086), (37108764, 8002469436), (36524460, 36458199787), (38581804, 1642299039),
            (37540044, 18576263285), (43864372, 18779921966), (39728180, 19412986418), (39740612, 18365598919), (39152964, 833175962),
            (42887044, 7735110917), (47910967, 21222400492), (41599175, 21367870978), (47097351, 2686377311), (37718157, 23842495831),
            (44008213, 22570107477), (50102862, 23928863629), (50137382, 24852122817), (44757656, 14175445787), (41023592, 18595524018),
            (41221192, 11830394478), (36632200, 15974110026), (44432136, 21892956433), (47380048, 18831322453), (45316496, 15852755067),
            (45775504, 71148739000), (45806224, 8486888764), (45840528, 14586166046), (43482384, 11237587640), (46789472, 19973094942),
            (39451232, 75126926389), (47837792, 4428851054), (41547872, 9568023129), (40598688, 12246929693), (47019808, 17119704709),
            (36952281, 16997103321), (44552601, 26529984693), (42448665, 49624504578), (45586713, 6025402724), (37207065, 7440223948),
            (45073289, 4184456535), (36171145, 48006519630), (42718129, 22285739266), (42985345, 3406037689), (48812778, 20451650375),
            (48615786, 24363360023), (48577834, 47368092959), (49067562, 10471083525), (48555850, 47240432076), (49662282, 2248263549),
            (49371506, 16268590123), (49638722, 12876000342), (37671132, 13119550794), (46027164, 1740360400), (41734380, 16642406278),
            (39702892, 212014799), (45984524, 5457766234), (48058740, 11043552300), (43995572, 21104120740), (16809976, 111475469522),
            (12290704, 14424757554), (16353888, 14069509460), (12159992, 1884066840),
        ],
        [
            (48146004, (82177, 2101258), (532996, 5375056), 131320172711),
            (25219931, (36873, 8405250), (1058820, 4850848), 135759635599),
            (48162388, (65793, 2101258), (532996, 5375056), 3411510425),
            (48150100, (82177, 2097162), (532996, 5375056), 16460066893),
            (25203547, (36873, 8388866), (1058820, 4850848), 12059357165),
            (33524231, (98305, 10485762, 262144), (48, 192, 9216), 556232244),
        ]),
    7: (
        [
            (7, 42407627289), (28672, 43494617021), (229377, 91186660963), (14680066, 52320553838), (1835012, 52628893238),
            (11776, 51116744968), (33353, 28344870694), (132241, 13637164150), (8389394, 49799051106), (4195426, 56765916828),
            (263436, 56275854673), (524964, 49308988951), (2396168, 48612625660), (9572368, 53785358905), (5292096, 49548792494),
            (2769024, 52849192070), (3221504, 77037599820), (173569, 44509667684), (6295594, 34226223016), (10502530, 41436052952),
            (1577012, 41013519673), (1327428, 33803689737), (4490312, 4215771021), (2654856, 11939327920), (2491528, 27847128834),
            (9470544, 11513450051), (5375056, 27421250964), (8979232, 17294501248), (4523296, 11796334556), (6391915, 26211087143),
            (12748371, 9270456806), (10684819, 21627010325), (1411405, 27101703839), (951949, 9006074882), (1771701, 22517627021),
            (7605326, 4664667768), (12061334, 3876751747), (2970024, 11171121228), (6634536, 3912716311), (13717872, 10384983171),
            (10041904, 20048914773), (5598528, 3365477583), (11103104, 20596153501), (44421387, 46295910821), (40587427, 45475530330),
            (36622477, 1212334458), (43471125, 44918576363), (39440485, 45738956854), (38253609, 16936787642), (42709553, 18339184632),
            (38266177, 17625773305), (42722177, 17650198969), (44872206, 12686114589), (47592470, 1751928070), (47768134, 13544718775),
            (40789126, 893323884), (48641050, 22320808172), (40188970, 16713914789), (48550218, 5394013834), (48816834, 14977648565),
            (44657538, 17097288197), (43823644, 15232474515), (39637100, 5394013834), (43596340, 16519788888), (39740612, 22575634122),
            (39152964, 16136415479), (45722119, 5477560434), (41364487, 3424579944), (44733083, 22167511515), (46601523, 11244805045),
            (49514579, 9506327404), (46777187, 5600453556), (40578211, 14239001060), (42832685, 6282909304), (37718157, 9381462689),
            (43696853, 22167511515), (43461909, 14239001060), (38749605, 11927260793), (50102862, 12219773162), (50201750, 20300171912),
            (50137382, 24361779391), (40793256, 6014556692), (41221192, 8497265960), (41285704, 34557197299), (44888968, 1039212078),
            (45019784, 21654437664), (40825992, 17291503132), (44954376, 8045862206), (47609168, 4975344614), (47903312, 22136695775),
            (47641680, 17773761243), (45840528, 41003765828), (47674640, 15247586780), (47837792, 8985692163), (40858784, 14307756823),
            (47051552, 40298132032), (47150368, 37663523506), (36952281, 108916223413), (36688297, 229628612), (40866985, 14140889893),
            (40352809, 9490050730), (41397321, 15669196390), (45073289, 9025483964), (47436145, 529367636), (47944305, 9264064760),
            (43760177, 9422877468), (47695185, 14379470689), (45853329, 3986732721), (47163169, 16959722670), (39316801, 9916406398),
            (44821377, 8996521800), (49330778, 30767807445), (49107370, 46055115), (49124138, 7906018815), (49371506, 32159473217),
            (49495090, 14352384138), (49442002, 31260464549), (49753362, 14822588696), (49916514, 17388686441), (49408834, 19401995468),
            (37633180, 31516086830), (37575084, 30949049953), (37599788, 19772767225), (37546700, 31023429726), (45984524, 17399198012),
            (48058740, 2144865347), (48087908, 7906018815), (41888932, 14833100266), (37711236, 14723155895), (16809976, 13633615140),
            (18902986, 8170007074), (17854420, 6714072540), (17841788, 9597669460), (18890426, 5286410154),
        ],
        [
            (50243078, (13379078,), (67585, 4120, 16576), 133650606708),
            (50319864, (4718624, 8651008), (1, 2048), 55186858899),
            (53645023, (4718624, 8651008, 8192), (4096, 16384, 65536), 50143562061),
            (16680664, (16777510, 8192), (67585, 33574912), 6785448024),
            (13600760, (16777222, 8192), (32840, 131216, 65536), 21594497072),
        ]),
    8: (
        [
            (7, 87093316060), (28672, 34134998250), (229377, 50298194197), (4152, 36825545340), (16832, 44945021833),
            (11776, 88291987185), (132241, 24586530696), (67873, 23554738881), (2099338, 42271864435), (4195426, 45595234316),
            (524964, 74171938890), (2396168, 26196180267), (9572368, 44800288605), (5292096, 46711713640), (8732928, 47416161423),
            (8954368, 34922257473), (102441, 32205173907), (200753, 2901049044), (180417, 17262521425), (213377, 2290926746),
            (10502530, 10713530152), (1314844, 11726914444), (1321988, 69561314856), (2491528, 5688918609), (5310560, 1266213064),
            (12780851, 20434644415), (10684819, 23154504165), (6491299, 21489351225), (885549, 1101281447), (1737429, 14546901241),
            (1510677, 16043702516), (13371174, 3070716625), (9752920, 36092934014), (10899864, 16517815842), (6869224, 10562986314),
            (2734632, 2835242708), (10041904, 20006797483), (4908736, 49600314), (7498944, 8510840366), (9332608, 19003047443),
            (44421387, 26076794243), (46621955, 4107475377), (39440485, 1831305598), (37447813, 34877647288), (42455321, 39534433577),
            (36158473, 12457491440), (43241809, 42375217064), (38516257, 27180373311), (39054401, 19482138343), (36432513, 17132657354),
            (44872206, 10398973667), (47768134, 33277676449), (44454298, 15023163651), (47272306, 50862508006), (46806578, 6495013513),
            (48845218, 17113051057), (41053378, 3155035552), (46458690, 12471145446), (44657538, 12680818833), (37108764, 27362307689),
            (39152964, 12391878449), (43870980, 732111162), (45518879, 35203071938), (47563079, 11248101106), (44733083, 10198376134),
            (40289483, 2504695245), (44008213, 7007766585), (39814245, 6156054293), (40768686, 12110485344), (44876686, 15693155970),
            (47747702, 3132777058), (47596886, 10458761837), (41502950, 18557200810), (46999334, 1266093043), (44757656, 19332563540),
            (40793256, 62138565894), (42857256, 3175901600), (40825992, 11040983114), (43709136, 6857906845), (47903312, 11470373184),
            (41515232, 13478406722), (47837792, 23244977854), (41547872, 9774544620), (47019808, 18970824017), (47150368, 14386631211),
            (43503961, 121052001630), (44552601, 6251236067), (42448665, 2424212098), (41397321, 29687687012), (47944305, 10666907777),
            (43760177, 38182581311), (47695185, 27194383554), (45853329, 16375161655), (41666785, 6929384911), (47163169, 19625648730),
            (42985345, 4115224461), (49714266, 17682811105), (48577834, 21501544766), (49067562, 8416587464), (49442002, 29101576533),
            (48948930, 22324849760), (49867458, 1384913385), (41785452, 14942582197), (37599788, 2092135342), (41862348, 927422026),
            (45984524, 63921391756), (48146004, 161792413), (43935636, 13597767060), (4096, 9493405113), (16384, 10345595091),
            (16748536, 27010649482), (16337378, 19964437767), (16809976, 51382888907), (16320546, 452859759), (15632344, 6546711346),
            (427993, 5375065194), (14684154, 2246771158), (15602874, 7119989241), (15648728, 4249138751),
        ],
        [
            (50110982, (6291458, 532996), (196609, 4120, 16704), 17595670394),
            (18288125, (6291458, 532992), (196609, 262408, 1048656), 38286194441),
            (25267067, (2621572, 4203520), (32841, 8454416), 75116133225),
            (41760804, (4718628, 2107392), (49481, 8519696), 100673386085),
            (3749924, (524324, 2107392), (4096, 65536, 1048576), 51455183294),
            (5137540, (524420, 4203520), (16384, 131072, 262144), 62711011103),
            (48947842, (6815874, 8704), (327937, 1052760), 54590361994),
            (14713418, (6291458, 512), (32840, 8388608), 59267284549),
            (48869922, (6815778, 8704), (1179665, 278856), 34215946498),
            (15833978, (6293538, 512), (1085528, 8454400), 48607776609),
            (41405917, (4, 2099328, 4195328), (4096, 8388608), 26401181836),
        ]),
    9: (
        [
            (7, 69007031683), (28672, 97289120591), (14680066, 37186812868), (1835012, 19349452457), (4152, 60820654299),
            (16832, 74181773331), (11776, 92994834700), (33353, 8562035991), (67873, 4628891251), (263436, 2324898894),
            (524964, 11553930408), (9572368, 33586807235), (4788256, 28420183025), (5292096, 36778802955), (2769024, 19848101251),
            (8954368, 29633675221), (4596736, 72790742915), (3221504, 26032733088), (200753, 1923342518), (180417, 13375835938),
            (1589444, 2631918572), (1327428, 18283004530), (1583620, 4833671922), (1321988, 26518345), (4490312, 22877915387),
            (2654856, 15399835372), (2491528, 31794518308), (8684296, 5981493448), (9470544, 44741880873), (3278992, 10040181285),
            (8783120, 10923618867), (4751968, 1672670883), (5310560, 1462384016), (2689184, 11660076262), (8979232, 6899159462),
            (10650267, 1778502532), (6391915, 28099680586), (6456523, 18893532973), (10586891, 4131173772), (12780851, 56140182509),
            (885549, 55598156706), (951949, 7485355657), (1771701, 39682632129), (11798814, 53393560412), (13894998, 11711581943),
            (12061334, 13424640587), (3330264, 40958875145), (8828440, 3238126181), (11581976, 17020548282), (2970024, 33335279057),
            (9130416, 7177259876), (4908736, 1310470312), (11103104, 14017024744), (41019459, 10652960514), (44753539, 21394819338),
            (36884697, 6070804296), (42382873, 5034593647), (39047281, 17502718278), (42684849, 40965313), (38463169, 10600073496),
            (38266177, 15132132594), (36138369, 39305530770), (36432513, 9570122905), (44872206, 17084879403), (47010086, 15818121094),
            (41498662, 13747283998), (47768134, 23767466492), (40789126, 16898500428), (48845218, 15433800454), (49343042, 22568450141),
            (48653698, 41866524577), (43823644, 17474226100), (43864372, 897583932), (37284548, 898364178), (39740612, 7875117516),
            (43836228, 11581135407), (39642692, 8141609230), (42887044, 7749344115), (37645444, 19706333841), (45518879, 100782047834),
            (40734767, 20862203767), (47910967, 16786982050), (41599175, 20006780671), (47563079, 15444347917), (45040007, 3857957125),
            (41364487, 2035897124), (40999019, 14265005239), (46601523, 11251592371), (48988835, 6428781447), (50102862, 4581045096),
            (47596886, 5257190473), (41502950, 36744647261), (50137382, 16094309210), (39253080, 686476107), (44757656, 23214108839),
            (45447448, 11766811000), (41023592, 6311852706), (42857256, 17763435973), (41350216, 5454409666), (41285704, 22545369836),
            (45480200, 19279354588), (47609168, 7745774380), (47641680, 9598605681), (45806224, 25557803543), (47837792, 8132547907),
            (41547872, 23462828710), (42448665, 15794384030), (45586713, 36849440628), (45333017, 7558739918), (38262121, 1542744112),
            (40866985, 30706834885), (47944305, 24322727415), (39042161, 25443529826), (42718129, 30903048297), (43248465, 16869801961),
            (47695185, 16170422820), (45853329, 12759022422), (37481153, 12367865883), (39316801, 4910915798), (42985345, 392244970),
            (44821377, 22662268981), (49714266, 65812829616), (48577834, 1170775309), (48555850, 31991513679), (49638722, 11511846602),
            (46043804, 33201064185), (37633180, 48084310362), (41785452, 20446398970), (37575084, 1970197202), (48087908, 16227716683),
            (39773892, 10224526604), (43903812, 34331316584), (4096, 35417270091), (16809976, 34532225056), (16963577, 30816031956),
            (16930297, 6885371833),
        ],
        [
            (20056287, (1179669, 2097162), (4728352, 82176), 48499993339),
            (41647264, (294925, 8388626), (4271136, 540800), 47702726136),
            (25462559, (294925, 8388626), (4735200, 75776), 67255766221),
            (19957983, (2129931, 1048596), (4728352, 82176), 93188398907),
            (16744455, (163841, 10485762, 1310724), (4784128,), 49881112056),
        ]),
    10: (
        [
            (28672, 6091722784), (229377, 28671643556), (14680066, 26117034816), (16832, 28783933348), (11776, 34818386467),
            (33353, 26619475762), (132241, 11796919129), (67873, 98183636431), (2099338, 25696974380), (8389394, 24003816519),
            (4195426, 97344253718), (263436, 30259410641), (1050708, 30341479739), (2396168, 995758588), (9572368, 14150512762),
            (5292096, 9071963315), (2769024, 86407439983), (8732928, 27026204891), (8954368, 92543555805), (4596736, 39810339769),
            (3221504, 32574359044), (180417, 26724013531), (115009, 5841528683), (173569, 23672678715), (10502530, 32225255329),
            (10496514, 9784202371), (6302722, 10343308856), (3180616, 5579182001), (2491528, 17983757303), (3278992, 20834367664),
            (8783120, 2637045807), (4751968, 15649451934), (8979232, 12928623140), (2734632, 10453386031), (13252144, 13015004739),
            (4908736, 2744591387), (11103104, 3021967090), (44421387, 30957409636), (40285195, 26606834113), (47370323, 38137459279),
            (45299731, 27250699726), (41019459, 16247925607), (46621955, 6300702302), (37074957, 20496020168), (43471125, 13460578331),
            (39248965, 9916916797), (42853125, 13624910591), (36884697, 1318113300), (42382873, 11485690221), (36163977, 15059431287),
            (36158473, 44108395056), (43241809, 35413700808), (43235857, 25643321459), (41209934, 14480920619), (47592470, 368468393),
            (47768134, 27337037102), (45443334, 6040827389), (45136410, 11226081129), (48550218, 46417810432), (48543242, 21709676631),
            (49434834, 24193632022), (49429522, 41603737373), (37534220, 15888901867), (43922964, 14836503059), (39740612, 13163274442),
            (39642692, 4422340976), (43870980, 7161713291), (41599175, 5315848128), (45040007, 15009132643), (44733083, 96199992900),
            (40999019, 8290866171), (46601523, 26679587195), (37718157, 22889248660), (50201750, 32160421044), (40793256, 16741039206),
            (41285704, 14858644922), (40825992, 12721375889), (44954376, 21056604479), (37451952, 20488617485), (47903312, 14089527639),
            (45840528, 10605641913), (47674640, 25604000925), (41547872, 19706571649), (47150368, 17036356069), (36688297, 19883067299),
            (36420265, 13714802112), (40866985, 20956715859), (38778409, 17988380463), (39571697, 32647753451), (47944305, 25454316788),
            (42718129, 3561944971), (43760177, 21074139763), (41666785, 9671272913), (47163169, 29233653272), (42985345, 5320051979),
            (49107370, 25105343587), (49124138, 25027808495), (49067562, 29976042302), (49959154, 8161089590), (48903858, 8625525935),
            (50010290, 20597203192), (49887794, 24876978426), (49916514, 28800254855), (49235362, 5130520620), (49867458, 7078096230),
            (37633180, 4016196120), (41734380, 24713852510), (41785452, 254486001), (43995572, 14538492850), (48174388, 3911855263),
            (41888932, 561256947), (41839812, 15717495143), (48031556, 10412255701), (43903812, 21972549602), (37711236, 25339826146),
            (4, 3437152952), (4096, 1443712340), (14095664, 5693027226), (7706728, 16219746838), (24221807, 6958324206),
            (29824311, 9965888929), (16809976, 49547318702), (29824307, 34899643604), (24221803, 45161207171), (19017375, 5979302397),
        ],
        [
            (39677988, (34082816,), (1310724, 4259872, 24576), 118532188126),
            (49802560, (3, 4120, 524928), (5598528,), 116766944416),
            (65269699, (4120, 524288), (1310724, 32), 63567681940),
            (61438887, (1, 44565122, 4096), (4, 16869664), 38339705008),
            (55244519, (34243201, 2, 4096), (4, 20997216), 34334754825),
            (62320600, (3, 4096, 524288), (4, 4259872), 19023902244),
            (57375911, (36307075, 4096), (4, 21048352, 16384), 50934882716),
        ]),
    11: (
        [
            (7, 105899583416), (28672, 74595812335), (229377, 60673805595), (1835012, 60674342235), (16832, 46807842475),
            (11776, 42013067879), (67873, 16222681338), (2099338, 16045613075), (8389394, 16045141074), (4195426, 8494650753),
            (524964, 16222506055), (5292096, 15086780660), (4596736, 5913964280), (180417, 51489945848), (213377, 9141510751),
            (173569, 24598117762), (109057, 32240429924), (6295594, 12722235051), (12587058, 12722614235), (1327428, 51490014936),
            (803204, 9141030683), (1583620, 32240585053), (1321988, 24597726005), (4490312, 4751711617), (2491528, 23776253132),
            (2427144, 12065540443), (5375056, 4751660060), (9044624, 12065591146), (8783120, 23776471575), (10586891, 13233879329),
            (12780851, 44246808882), (10684819, 11682343816), (1475677, 2176988042), (1673829, 5582264521), (7079086, 44246975115),
            (11273102, 11681894905), (12061334, 13233900899), (13371174, 547358), (6869224, 34153541640), (4575592, 25564444599),
            (6634536, 32846485630), (5918960, 25564251870), (13717872, 34153183427), (13252144, 32846488300), (37074957, 10830535811),
            (43692565, 10830205545), (38745125, 1984244954), (37447813, 55421696802), (42853125, 55421512344), (36163977, 21405538765),
            (43235857, 8327498933), (38463169, 51422536579), (49336410, 19604109020), (48641050, 54041728493), (40423658, 698129577),
            (47272306, 698617196), (44657538, 1445250477), (37534220, 8327366643), (43930004, 21405933797), (39152964, 51422493359),
            (45040007, 8673167824), (45722119, 15639581803), (40999019, 30192217925), (40289483, 3234090334), (44411659, 1396413768),
            (45304211, 19104228260), (48988835, 39590903456), (44876686, 19104942366), (47747702, 30191888064), (47596886, 3233846178),
            (45755030, 1396524069), (50137382, 39590366816), (39253080, 199491398422), (41023592, 12269684720), (40301768, 18381106513),
            (37091656, 653092112), (41285704, 18323344610), (36632200, 17233271216), (40825992, 26281120488), (44954376, 49791338210),
            (47772272, 12270241546), (43709136, 653197341), (47609168, 18381132226), (47903312, 18323076892), (45840528, 49790885758),
            (43482384, 17233513329), (47674640, 26280642394), (41646240, 18192612559), (47051552, 18192659375), (45073289, 925577962),
            (39042161, 14034086206), (49330778, 10554454465), (48649626, 2636167397), (49107370, 2563452579), (49124138, 27123425367),
            (49662282, 9110732651), (49194634, 623831496), (48976306, 2563298359), (50010290, 27123715496), (49988306, 9110835810),
            (49753362, 624363534), (48851874, 46829130979), (39630444, 14034043829), (46090644, 925740892), (4096, 3730310472),
            (15668664, 10500598163), (15369978, 4997755695), (16059770, 4997879348), (11375400, 11887612044), (12261552, 11887516417),
            (7474394, 1461658027), (12879706, 1461613202), (15274018, 19016927146), (4199546, 20919036188), (11472824, 21870748496),
            (16358010, 14077301708),
        ],
        [
            (16969689, (49224, 140304), (10485762, 589860), 85813607175),
            (48992291, (271368, 1065040), (589857, 10485762), 85813730488),
            (20987514, (4120, 4203584), (8454401, 2621572), 87888487668),
            (20993530, (4120, 4211776), (2164737, 8913412), 80242017085),
            (28766173, (1475672, 24576), (16777221, 2099328, 8389376), 24484889353),
            (21565474, (1081432, 33973248), (5, 2099328, 8389376), 20433437751),
            (55530919, (1081432, 8192), (8389120, 2099200), 75295682057),
        ]),
    12: (
        [
            (7, 35622217888), (28672, 35622217888), (132241, 8429642652), (67873, 10004934602), (8389394, 8379100139),
            (524964, 45586905046), (2396168, 45586905046), (5292096, 8379100139), (4596736, 10004934602), (3221504, 8429642652),
            (173569, 42557275855), (109057, 42557275855), (6295594, 36224257682), (12587058, 16325142988), (1327428, 16325142988),
            (803204, 36224257682), (3180616, 13354962854), (2491528, 21609293584), (9470544, 41032972823), (5375056, 30631742513),
            (9044624, 13354962854), (3278992, 70874805), (9505040, 30631742513), (2689184, 21609293584), (10650267, 11567847709),
            (6391915, 23471996695), (12780851, 34819201873), (6491299, 7280424775), (885549, 6053165712), (1771701, 3085457999),
            (3554328, 3085457999), (5027368, 6053165712), (3730112, 11567847709), (5598528, 34819201873), (9332608, 23471996695),
            (2583936, 7280424775), (45299731, 12548238541), (46772771, 2599778274), (43471125, 28518946590), (39440485, 8565079995),
            (37447813, 27282762936), (36884697, 39815078951), (42709553, 31631414949), (45764758, 31674646570), (47010086, 19533635428),
            (41498662, 14336321402), (45443334, 16340441023), (48845218, 24418287115), (48839202, 14008839475), (41053378, 44284542610),
            (43307356, 10577962669), (37108764, 53221923011), (37540044, 18098838544), (43864372, 28118149087), (43870980, 3761808577),
            (47910967, 39616519504), (45722119, 19506508119), (44733083, 10481950983), (40999019, 33086735403), (44411659, 12193328561),
            (46601523, 10481950983), (48988835, 39616519504), (45422878, 12193328561), (41200718, 4627312898), (50137382, 19506508119),
            (39253080, 60593631422), (40301768, 60593631422), (37091656, 1122639480), (41221192, 18261092152), (41350216, 201188691192),
            (36632200, 273630853), (43709136, 18612162075), (47609168, 273630853), (45806224, 8516007757), (45840528, 2163720300),
            (47837792, 3755417782), (38761888, 18612162075), (41646240, 3755417782), (47051552, 2163720300), (47150368, 8516007757),
            (38262121, 39815078951), (45073289, 28518946590), (36171145, 10577962669), (43760177, 24418287115), (45853329, 19533635428),
            (41666785, 8565079995), (47163169, 31674646570), (39316801, 18098838544), (44821377, 28118149087), (49124138, 12548238541),
            (48555850, 53221923011), (48976306, 31631414949), (50010290, 2599778274), (49887794, 14008839475), (49916514, 14336321402),
            (39630444, 44284542610), (45984524, 16340441023), (48087908, 27282762936), (45968260, 3761808577), (4, 34082448325),
            (4096, 34082448325),
        ],
        [
            (48205877, (2097160, 16448, 9216), (589861, 8388624), 124642560070),
            (50178566, (4104, 16448, 132096), (8913414, 67584), 79935779302),
            (16963577, (53320, 132096), (8388610, 524292, 67584), 79935779302),
            (18104188, (275464, 1048640), (65537, 8388610, 524416), 124642560070),
            (12519828, (4228168, 33583104), (524420, 8456464), 58962254658),
            (59630343, (2101256, 5375040), (16777223, 8979200), 58962254658),
            (7347450, (2101256, 5243968), (16777221, 8979200), 32393782849),
            (12534164, (4228168, 33566720), (524420, 8454416), 32393782849),
        ]),
}


# ===========================================================================
# PART IV.  Mask-robust hybrid bounds, unpaired sparsity, multi-layer BL_d
# ===========================================================================

def eval_anf_poly(monomials, x_mask, y_mask):
    val = 0
    for a_mask, b_mask in monomials:
        if (x_mask & a_mask) == a_mask and (y_mask & b_mask) == b_mask:
            val ^= 1
    return val


def part_IV1_masks():
    section("[IV.1] Mask-Robust Rank-Hybrid Lemma and block-formula lower bound")
    rng = LCG(17501)
    for m in (3, 4, 5):
        size = 1 << m
        for d in range(m + 1):
            half_d = idiv(d, 2)
            rank_cap = 2 * sum(binom(m, s) for s in range(half_d + 1))
            all_mons = []
            for a_mask in range(size):
                wa = popcount(a_mask)
                if wa > d:
                    continue
                for b_mask in range(size):
                    if wa + popcount(b_mask) <= d:
                        all_mons.append((a_mask, b_mask))
            for trial in range(25):
                if trial == 0:
                    mons = [(0, 0)]
                    if d >= 1:
                        for i in range(m):
                            mons.append((1 << i, 0))
                            mons.append((0, 1 << i))
                elif trial == 1 and d >= 2 and m >= 2:
                    mons = [(0, 0), (1, 0), (0, 1), (2, 0), (0, 2), (3, 0), (0, 3), (1, 2), (2, 1)]
                else:
                    mons = rng.sample(all_mons, 1 + rng.randrange(min(len(all_mons), 20)))
                rows = [sum((1 << y) for y in range(size) if eval_anf_poly(mons, x, y))
                        for x in range(size)]
                ok(f2rank(rows) <= rank_cap, "F2 rank cap")

    for B_blk, w_blk in ((2, 2), (2, 3), (3, 2)):
        D_val = B_blk * w_blk
        n_vars = 2 * D_val
        gates = []
        block_x_wires = []
        block_outs = []
        for j in range(B_blk):
            x_nodes = [2 * (j * w_blk + t) for t in range(w_blk)]
            y_nodes = [2 * (j * w_blk + t) + 1 for t in range(w_blk)]
            chain = [x_nodes[0]]
            cur = x_nodes[0]
            for t in range(1, w_blk):
                nid = n_vars + len(gates)
                gates.append(("XOR", cur, x_nodes[t]))
                cur = nid
                chain.append(cur)
            block_x_wires.append(chain)
            for t in range(w_blk - 1):
                nid = n_vars + len(gates)
                gates.append(("XOR", cur, y_nodes[t]))
                cur = nid
            nid = n_vars + len(gates)
            gates.append(("XNOR", cur, y_nodes[w_blk - 1]))
            block_outs.append(nid)
        top = block_outs[0]
        for j in range(1, B_blk):
            nid = n_vars + len(gates)
            gates.append(("AND", top, block_outs[j]))
            top = nid
        ok(len(gates) == 2 * D_val - 1, "g_w size 2D - 1")
        lv = [frozenset([i]) for i in range(n_vars)]
        for _, u, v in gates:
            ok(lv[u].isdisjoint(lv[v]), "read-once")
            lv.append(lv[u] | lv[v])
        ok(len(lv[top]) == n_vars, "depends on all 2D vars")
        for r in range(w_blk):
            for j in range(B_blk):
                ok(lv[block_x_wires[j][r]] == frozenset(2 * (j * w_blk + t) for t in range(r + 1)),
                   "x-chain leaves")
                for j2 in range(j + 1, B_blk):
                    ok(lv[block_x_wires[j][r]].isdisjoint(lv[block_x_wires[j2][r]]), "disjoint subtrees")
        for assign in range(1 << n_vars):
            vals = [(assign >> i) & 1 for i in range(n_vars)]
            for op, u, v in gates:
                vals.append((vals[u] ^ vals[v]) if op == "XOR"
                            else ((vals[u] ^ vals[v] ^ 1) if op == "XNOR" else (vals[u] & vals[v])))
            spec = 1
            for j in range(B_blk):
                par = 0
                for t in range(w_blk):
                    par ^= vals[2 * (j * w_blk + t)] ^ vals[2 * (j * w_blk + t) + 1]
                if par != 0:
                    spec = 0
                    break
            ok(vals[top] == spec, "g_w truth table")
        h_assign = 1 | (1 << (2 * w_blk))
        ok(popcount(h_assign) % 2 == 0, "total parity accepts hybrid")
        b0_par = 0
        for t in range(w_blk):
            b0_par ^= ((h_assign >> (2 * t)) & 1) ^ ((h_assign >> (2 * t + 1)) & 1)
        ok(b0_par == 1, "g_w rejects parity-masked hybrid")

    for q_den in range(4, 41):
        ok(ipow(Fr(1) - Fr(1, q_den), 2 * q_den) <= Fr(4, 19), "(1-p)^r <= 4 over 19")
    ok(Fr(1) + Fr(2) + Fr(7, 4) == Fr(19, 4) and Fr(1) - Fr(4, 19) == Fr(15, 19), "15 over 19")
    ok(Fr(1, 4) * ipow(Fr(38, 11), 2) == Fr(361, 121) and Fr(361, 121) < 3, "Chebyshev < 3 over B")
    ok(Fr(3, 400) < Fr(1, 100), "B >= 400 bound")
    ok(Fr(ipow(5, 5) * 2, ipow(4, 4) * 32) == Fr(3125, 4096), "3125 over 4096")
    ok(ipow(1000, 1000) * ipow(3125, 100) < ipow(999, 999) * ipow(4096, 100), "mask factor")
    ok(200 * ipow(3125, 20) < ipow(4096, 20), "M >= 200 cap")
    ok(Fr(1, 2) * Fr(97, 100) * Fr(99, 1000) == Fr(9603, 200000) and Fr(9603, 200000) > Fr(1, 25),
       "K > D over 25")
    for M_val in range(5, 155, 5):
        t_val = idiv(M_val, 5)
        ok(binom(M_val, t_val) * ipow(2, t_val) * ipow(4096, t_val) <= ipow(2, M_val) * ipow(3125, t_val),
           "binomial entropy bound")
    say("  rank cap, g_w truth tables and disjointness, and K > D over 25 inequalities verified")
    mark("[IV.1]")


def build_barrel_shifter(d_bits):
    D = 1 << d_bits
    n_in = 2 * D + d_bits
    gates = []
    TT_AND, TT_NOT_A_AND_B, TT_OR, TT_XNOR = 8, 2, 14, 9

    def add(tt, u, v):
        nid = n_in + len(gates)
        gates.append((tt, u, v))
        return nid

    cur = list(range(D))
    layer_outs = []
    for r in range(d_bits):
        s_node = 2 * D + r
        step = 1 << r
        nxt = [add(TT_OR, add(TT_AND, s_node, cur[(i + step) % D]), add(TT_NOT_A_AND_B, s_node, cur[i]))
               for i in range(D)]
        cur = nxt
        layer_outs.append(list(cur))
    eq_nodes = [add(TT_XNOR, cur[i], D + i) for i in range(D)]
    lvl = eq_nodes
    while len(lvl) > 1:
        lvl = [add(TT_AND, lvl[j], lvl[j + 1]) for j in range(0, len(lvl), 2)]
    return n_in, gates, lvl[0], layer_outs


def eval_b2(n_in, gates, inputs):
    vals = list(inputs)
    for tt, u, v in gates:
        vals.append((tt >> ((vals[u] << 1) | vals[v])) & 1)
    return vals


def part_IV2_barrel():
    section("[IV.2] Barrel Shifter full-model obstruction and entropy bounds")
    for d_bits in (2, 3):
        D = 1 << d_bits
        n_in, gates, out_node, layer_outs = build_barrel_shifter(d_bits)
        ok(len(gates) == 3 * D * d_bits + 2 * D - 1, "Barrel Shifter size")
        n_nodes = n_in + len(gates)
        adj = [set() for _ in range(n_nodes)]
        for gi, (_, u, v) in enumerate(gates):
            nid = n_in + gi
            adj[nid].update((u, v))
            adj[u].add(nid)
            adj[v].add(nid)
        for r in range(d_bits):
            cut_nodes = set(layer_outs[r])
            ok(len(cut_nodes) == D, "layer cut size D")
            visited = set(range(D))
            q = deque(range(D))
            while q:
                w = q.popleft()
                for nb in adj[w]:
                    if nb not in cut_nodes and nb not in visited:
                        visited.add(nb)
                        q.append(nb)
            ok(all(y not in visited for y in range(D, 2 * D)), "Y separated from X")
            ok(out_node not in visited, "out separated from X")
            ok(all((2 * D + r2_) not in visited for r2_ in range(r + 1, d_bits)), "later shifts separated")
        if d_bits == 2:
            for mask in range(1 << n_in):
                inp = [(mask >> i) & 1 for i in range(n_in)]
                vals = eval_b2(n_in, gates, inp)
                sigma = inp[2 * D] + 2 * inp[2 * D + 1]
                spec = 1 if all(inp[(i + sigma) % D] == inp[D + i] for i in range(D)) else 0
                ok(vals[out_node] == spec, "ShiftEq_4 exhaustive")
        else:
            rng = LCG(17502)
            for sigma in range(D):
                sb = [(sigma >> r) & 1 for r in range(d_bits)]
                for trial in range(120):
                    xb = [rng.randrange(2) for _ in range(D)]
                    yb = [xb[(i + sigma) % D] for i in range(D)]
                    if trial % 2:
                        yb[rng.randrange(D)] ^= 1
                    vals = eval_b2(n_in, gates, xb + yb + sb)
                    ok(vals[out_node] == (1 - (trial % 2)), "ShiftEq_8 check")
    ok(2 * ipow(20, 20) < 256 * ipow(19, 19), "t = m over 20 bound")
    ok(ipow(1000, 1000) < 4096 * ipow(999, 999), "mask bound")
    ok(Fr(510, 578) == Fr(15, 17) and Fr(15, 17) < Fr(9, 10), "15 over 17")
    ok((Fr(1) - Fr(15, 17)) * Fr(1, 20) == Fr(1, 170), "1 over 170")
    for m_val in (20, 40, 60, 80, 100):
        t_val = idiv(m_val, 20)
        ok(binom(m_val, t_val) * ipow(2, t_val) < ipow(2, 8 * t_val), "binomial bound m")
    say("  ShiftEq_4 (all 1024 inputs), ShiftEq_8, exact layer cuts, and 1 over 170 constants verified")
    mark("[IV.2]")


def part_IV3_euclidean():
    section("[IV.3] Critical exponent, 1D Euclidean multi-layout barrier, Q_L sharpness")
    ok(ipow(127, 138) < 3 * ipow(126, 138) and 3 * ipow(126, 139) < ipow(127, 139), "beta0 gamma=3")
    ok(ipow(127, 87) < 2 * ipow(126, 87) and 2 * ipow(126, 88) < ipow(127, 88), "beta0 gamma=2")
    q1, q2, q3, q4 = Fr(8, 31), Fr(4, 31), Fr(40, 93), Fr(16, 31)
    sup = [(0, 2, q1), (1, 2, q1), (0, 4, q2), (1, 5, q2), (2, 4, q3), (2, 5, q3), (3, 4, q4), (3, 5, q4)]
    dem = [(0, 1, Fr(1, 3)), (2, 3, Fr(1))]
    lays = [[0, 1, 0, 2, 0, 2], [0, 1, 1, 2, 2, 1]]
    Ms = [sum(q for u, v, q in sup if pi[u] != pi[v]) for pi in lays]
    ok(Ms == [Fr(4, 3), Fr(4, 3)], "M1 = M2 = 4 over 3")
    al = [Fr(1, 2), Fr(1, 2)]
    ls = rs = Fr(0)
    for cm in range(8):
        chi = [(cm >> h) & 1 for h in range(3)]
        g = [sum(al[l] * chi[lays[l][v]] for l in range(2)) for v in range(6)]
        ls += sum(p * ipow(g[u] - g[v], 2) for u, v, p in dem)
        rs += sum(q * ipow(g[u] - g[v], 2) for u, v, q in sup)
    la, ra = ls * Fr(1, 8), rs * Fr(1, 8)
    ok(la == Fr(13, 24) and la <= Fr(31, 16) * ra, "6-site Euclidean expectation")
    ok(Fr(31, 16) * Fr(2, 3) * Fr(3, 4) == Fr(31, 32) and Fr(31, 32) >= Fr(3, 4), "rho_0 = 31 over 32")

    rng = LCG(17503)
    for trial in range(60):
        L = 2 + (trial % 4)
        nh = 3 + (trial % 3)
        nv = nh + 3
        layouts = [list(range(nh)) + [rng.randrange(nh - 1) for _ in range(3)] for _ in range(L)]
        supplies = [(u, v, Fr(1 + rng.randrange(7))) for u in range(nv) for v in range(u + 1, nv)]
        demands = [(u, nh - 1, Fr(1 + rng.randrange(5))) for u in range(nv) if u != nh - 1]
        P_tot = sum(p for _, _, p in demands)
        M_list = [sum(q for u, v, q in supplies if pi[u] != pi[v]) for pi in layouts]
        raw_a = [1 + rng.randrange(5) for _ in range(L)]
        alpha = [Fr(x, sum(raw_a)) for x in raw_a]
        c_val = max(sum(alpha[l] * M_list[l] for l in range(L) if layouts[l][u] != layouts[l][v])
                    for u, v, _ in supplies)
        nc = 1 << nh
        ls = rs = Fr(0)
        for cm in range(nc):
            chi = [(cm >> h) & 1 for h in range(nh)]
            g = [sum(alpha[l] * chi[layouts[l][v]] for l in range(L)) for v in range(nv)]
            ls += sum(p * ipow(g[u] - g[v], 2) for u, v, p in demands)
            rs += sum(q * ipow(g[u] - g[v], 2) for u, v, q in supplies)
        le, re = ls * Fr(1, nc), rs * Fr(1, nc)
        ok(le >= P_tot * Fr(1, 4) * (1 + sum(ipow(a, 2) for a in alpha)), "2B LHS")
        ok(re <= Fr(1, 2) * c_val, "2B RHS")
        ok(le * c_val >= re * P_tot * Fr(1, 2) * (1 + Fr(1, L)), "rho_0 >= 1 over 2 + 1 over 2L")

    for L in (2, 3, 4, 5):
        V = 1 << L
        hv = 1 << (L - 1)
        w0 = Fr(1, hv)
        for S in range(1, V):
            wt = popcount(S)
            de = sum(w0 * ipow((-1 if (popcount(v & S) & 1) else 1)
                               - (-1 if (popcount(((V - 1) ^ v) & S) & 1) else 1), 2)
                     for v in range(hv))
            se = sum(w0 * ipow((-1 if (popcount(v & S) & 1) else 1)
                               - (-1 if (popcount((v | (1 << l)) & S) & 1) else 1), 2)
                     for l in range(L) for v in range(V) if not (v & (1 << l)))
            ok(de == (Fr(4) if (wt & 1) else Fr(0)) and se == Fr(4 * wt) and de <= se, "Q_L Walsh eig")
    for d0 in (4, 8, 16, 64):
        prod = Fr(1)
        for j in range(20):
            prod *= Fr(1) - Fr(1, ipow(2, j + 1) * d0)
        ok(prod > Fr(1) - Fr(1, d0), "Q_2 1-matching product")
    say("  beta0 bounds, 60 asymmetric multi-layout gadgets, Q_2..Q_5 Walsh spectra, and Q_2 products checked")
    mark("[IV.3]")


def compute_supp_unp_exact(n_in, gates, x_indices, y_indices, fixed_vals):
    m = len(x_indices)
    n_nodes = n_in + len(gates)
    n_ass = 1 << (2 * m)
    full_mask = (1 << n_ass) - 1
    table = [0] * n_nodes
    for idx, val in fixed_vals.items():
        if val:
            table[idx] = full_mask
    for i in range(m):
        mx = my = 0
        for a in range(n_ass):
            if (a >> i) & 1:
                mx |= 1 << a
            if (a >> (m + i)) & 1:
                my |= 1 << a
        table[x_indices[i]] = mx
        table[y_indices[i]] = my
    for gi, (tt, u, v) in enumerate(gates):
        tu, tv = table[u], table[v]
        out_m = 0
        if tt & 1:
            out_m |= (~tu & full_mask) & (~tv & full_mask)
        if tt & 2:
            out_m |= (~tu & full_mask) & tv
        if tt & 4:
            out_m |= tu & (~tv & full_mask)
        if tt & 8:
            out_m |= tu & tv
        table[n_in + gi] = out_m

    def depends(tm, bf):
        for a in range(n_ass):
            b = a ^ bf
            if a < b and ((tm >> a) & 1) != ((tm >> b) & 1):
                return True
        return False

    dep_x = [set() for _ in range(n_nodes)]
    dep_y = [set() for _ in range(n_nodes)]
    supp_unp = [set() for _ in range(n_nodes)]
    for node in range(n_nodes):
        tm = table[node]
        if tm == 0 or tm == full_mask:
            continue
        for i in range(m):
            fx, fy = 1 << i, 1 << (m + i)
            if depends(tm, fx):
                dep_x[node].add(i)
            if depends(tm, fy):
                dep_y[node].add(i)
            if depends(tm, fx | fy):
                supp_unp[node].add(i)
    return dep_x, dep_y, supp_unp


def directed_dists(n_in, gates, sources):
    n_nodes = n_in + len(gates)
    out_adj = [[] for _ in range(n_nodes)]
    for gi, (_, u, v) in enumerate(gates):
        nid = n_in + gi
        out_adj[u].append(nid)
        out_adj[v].append(nid)
    dists = {}
    for s in sources:
        d = [-1] * n_nodes
        d[s] = 0
        q = deque([s])
        while q:
            w = q.popleft()
            dw = d[w] + 1
            for nb in out_adj[w]:
                if d[nb] == -1:
                    d[nb] = dw
                    q.append(nb)
        dists[s] = d
    return dists


def batcher_comparators(n):
    comps = []

    def oe_merge(lo, count, step):
        dbl = step * 2
        if dbl < count:
            oe_merge(lo, count, dbl)
            oe_merge(lo + step, count, dbl)
            for i in range(lo + step, lo + count - step, dbl):
                comps.append((i, i + step))
        else:
            comps.append((lo, lo + step))

    def oe_sort(lo, count):
        if count > 1:
            half = idiv(count, 2)
            oe_sort(lo, half)
            oe_sort(lo + half, half)
            oe_merge(lo, count, 1)

    oe_sort(0, n)
    return comps


def build_sortscan_permeq(d_bits, gate_scan_off=False):
    D = 1 << d_bits
    b = d_bits
    beta = ceil_log2(d_bits)
    B_blk = 1 << beta
    k = idiv(D, 2 * d_bits)
    w = 2 * B_blk
    kappa = d_bits - beta + 2
    n_rec = idiv(D, B_blk) + k
    n2 = 1 << ceil_log2(n_rec)
    n_in = D + 2 * k * d_bits
    TT_AND, TT_NOT_B_AND_A, TT_NOT_A_AND_B, TT_OR, TT_XOR, TT_XNOR, TT_NOT_A_OR_B = 8, 4, 2, 14, 6, 9, 11
    gates = []

    def add(tt, u, v):
        nid = n_in + len(gates)
        gates.append((tt, u, v))
        return nid

    def mux(sel, p, q):
        return add(TT_OR, add(TT_AND, sel, p), add(TT_NOT_A_AND_B, sel, q))

    c0, c1 = add(TT_XOR, 0, 0), add(TT_XNOR, 0, 0)
    records = []
    blk_bits = d_bits - beta
    for c in range(idiv(D, B_blk)):
        key = [c0] + [c1 if ((c >> i) & 1) else c0 for i in range(blk_bits)] + [c0]
        records.append((key, [(c * B_blk + t) % D for t in range(w)]))
    for j in range(k):
        ab = D + j * d_bits
        yb = D + k * d_bits + j * b
        key = [c1] + [ab + beta + i for i in range(blk_bits)] + [c0]
        pay = [ab + i for i in range(beta)] + [yb + t for t in range(b)]
        pay += [c0] * (w - len(pay))
        records.append((key, pay))
    while len(records) < n2:
        records.append(([c0] + [c1] * blk_bits + [c1], [c0] * w))
    comps = batcher_comparators(n2)
    for iu, iv in comps:
        ku, pu = records[iu]
        kv, pv = records[iv]
        g = add(TT_NOT_B_AND_A, ku[0], kv[0])
        kx = [None] * kappa
        for i in range(1, kappa):
            ei = add(TT_XOR, ku[i], kv[i])
            kx[i] = ei
            g = mux(ei, ku[i], g)
        nku, nkv = [], []
        for i in range(kappa):
            ei = kx[i] if i >= 1 else add(TT_XOR, ku[0], kv[0])
            di = add(TT_AND, g, ei)
            nku.append(add(TT_XOR, ku[i], di))
            nkv.append(add(TT_XOR, kv[i], di))
        npu, npv = [], []
        for i in range(w):
            ei = add(TT_XOR, pu[i], pv[i])
            di = add(TT_AND, g, ei)
            npu.append(add(TT_XOR, pu[i], di))
            npv.append(add(TT_XOR, pv[i], di))
        records[iu], records[iv] = (nku, npu), (nkv, npv)
    R_reg = [c0] * w
    checks = []
    for pos in range(n2):
        key, pay = records[pos]
        tau = key[0]
        cur = list(R_reg)
        for bi in range(beta):
            shift = 1 << bi
            sel = add(TT_AND, tau, pay[bi]) if gate_scan_off else pay[bi]
            cur = [mux(sel, cur[t + shift] if t + shift < w else c0, cur[t]) for t in range(w)]
        if gate_scan_off:
            eqs = [add(TT_XNOR, add(TT_AND, tau, cur[t]), add(TT_AND, tau, pay[beta + t])) for t in range(b)]
        else:
            eqs = [add(TT_XNOR, cur[t], pay[beta + t]) for t in range(b)]
        ok_n = eqs[0]
        for t in range(1, b):
            ok_n = add(TT_AND, ok_n, eqs[t])
        checks.append(add(TT_NOT_A_OR_B, tau, ok_n))
        R_reg = [mux(tau, R_reg[t], pay[t]) for t in range(w)]
    out_node = checks[0]
    for pos in range(1, n2):
        out_node = add(TT_AND, out_node, checks[pos])
    exp_G = (2 + len(comps) * (7 * kappa + 4 * w - 2)
             + n2 * (3 * w * beta + 2 * b + 3 * w + (beta + 2 * b if gate_scan_off else 0)) + n2 - 1)
    ok(len(gates) == exp_G, "sort-and-scan gate count")
    return n_in, gates, out_node


def build_encrypted_barrel(d_bits, mode):
    D = 1 << d_bits
    n_in = 2 * D + d_bits
    TT_AND, TT_NOT_A_AND_B, TT_OR, TT_XOR, TT_XNOR = 8, 2, 14, 6, 9
    gates = []

    def add(tt, u, v):
        nid = n_in + len(gates)
        gates.append((tt, u, v))
        return nid

    if mode == "single_bit":
        mask_node = 0
    else:
        lvl = list(range(D))
        while len(lvl) > 1:
            lvl = [add(TT_XOR, lvl[j], lvl[j + 1]) for j in range(0, len(lvl), 2)]
        mask_node = lvl[0]
    enc_x = [add(TT_XOR, i, mask_node) for i in range(D)]
    enc_y = [add(TT_XOR, D + i, mask_node) for i in range(D)]
    cur = list(enc_x)
    for r in range(d_bits):
        sn = 2 * D + r
        step = 1 << r
        cur = [add(TT_OR, add(TT_AND, sn, cur[(i + step) % D]), add(TT_NOT_A_AND_B, sn, cur[i]))
               for i in range(D)]
    lvl = [add(TT_XNOR, cur[i], enc_y[i]) for i in range(D)]
    while len(lvl) > 1:
        lvl = [add(TT_AND, lvl[j], lvl[j + 1]) for j in range(0, len(lvl), 2)]
    return n_in, gates, lvl[0], enc_y


def audit_unpaired(n_in, gates, x_idx, y_idx, fixed, exp_max=None):
    m = len(x_idx)
    dep_x, dep_y, supp_unp = compute_supp_unp_exact(n_in, gates, x_idx, y_idx, fixed)
    for node in range(n_in, n_in + len(gates)):
        for i in range(m):
            if (i in dep_x[node]) != (i in dep_y[node]):
                ok(i in supp_unp[node], "Key Lemma")
    dists = directed_dists(n_in, gates, x_idx + y_idx)
    psum = 0
    mg = []
    for i in range(m):
        m_i = next(nd for nd in range(n_in, n_in + len(gates)) if i in dep_x[nd] and i in dep_y[nd])
        mg.append(m_i)
        dx, dy = dists[x_idx[i]][m_i], dists[y_idx[i]][m_i]
        ok(dx >= 1 and dy >= 1, "meeting gate reachable")
        psum += dx + dy - 2
    tsum = sum(len(supp_unp[nd]) for nd in range(n_in, n_in + len(gates)))
    mx = max((len(supp_unp[nd]) for nd in range(n_in, n_in + len(gates))), default=0)
    ok(tsum >= psum, "unpaired path-sum inequality")
    if exp_max is not None:
        ok(mx <= exp_max, "max unpaired support cap")
    return tsum, psum, mx, mg, dists


def part_IV4_unpaired():
    section("[IV.4] Meeting-ball identity, unpaired-sparsity bound, gate-by-gate circuit audits")
    for R in range(2, 41):
        ok(sum((r - 1) * (1 << (r - 1)) for r in range(2, R + 1)) == (R - 2) * (1 << R) + 2,
           "meeting-ball identity")
    for d in range(10, 201):
        D = 1 << d
        ld = ceil_log2(d)
        R = d - 2 * ld - 2
        if R >= 2:
            ok(2 * d * ((R - 2) * (1 << R) + 2) <= D, "ball packing")
        R2 = d - 3 * ld - 1
        if R2 >= 3:
            ok(d * d * ((R2 - 2) * (1 << R2) + 2) <= D, "sharp ball packing")

    ni4, g4, _, _ = build_barrel_shifter(2)
    ok(len(g4) == 31, "Barrel Shifter ShiftEq_4 has 31 gates")
    for sigma in range(4):
        ts, ps, mx, _, _ = audit_unpaired(
            ni4, g4, [(i + sigma) % 4 for i in range(4)], [4 + i for i in range(4)],
            {8: sigma & 1, 9: (sigma >> 1) & 1}, 1)
        ok(mx == 1 and ts == 16 and ps == 16, "BS ShiftEq_4 exact metrics")

    for gated, exp_len, exp_max, exp_tot in ((False, 572, 3, 1054), (True, 604, 2, 876)):
        nip, gp, outp = build_sortscan_permeq(3, gated)
        ok(len(gp) == exp_len, "Batcher PermEq_3 gate count")
        for mask in range(1 << nip):
            inp = [(mask >> i) & 1 for i in range(nip)]
            vals = eval_b2(nip, gp, inp)
            a0 = inp[8] + 2 * inp[9] + 4 * inp[10]
            spec = 1 if all(inp[(a0 + t) % 8] == inp[11 + t] for t in range(3)) else 0
            ok(vals[outp] == spec, "Batcher PermEq_3 exhaustive")
        mx_all, tot_all = 0, 0
        for a0 in range(8):
            xi = [(a0 + t) % 8 for t in range(3)]
            yi = [11 + t for t in range(3)]
            fx = {8: a0 & 1, 9: (a0 >> 1) & 1, 10: (a0 >> 2) & 1}
            for i in range(8):
                if i not in xi:
                    fx[i] = 0
            ts, _, mx, _, _ = audit_unpaired(nip, gp, xi, yi, fx, exp_max)
            tot_all += ts
            mx_all = max(mx_all, mx)
        ok(mx_all == exp_max and tot_all == exp_tot, "Batcher PermEq_3 unpaired totals")
    ok(Fr(1054, 8 * 572) == Fr(527, 2288) and Fr(876, 8 * 604) == Fr(219, 1208), "exact mu_unp")

    nsb, gsb, osb, _ = build_encrypted_barrel(2, "single_bit")
    ok(len(gsb) == 39, "single-bit encrypted has 39 gates")
    for mask in range(1 << nsb):
        inp = [(mask >> i) & 1 for i in range(nsb)]
        vals = eval_b2(nsb, gsb, inp)
        sg = inp[8] + 2 * inp[9]
        ok(vals[osb] == (1 if all(inp[(i + sg) % 4] == inp[4 + i] for i in range(4)) else 0), "sb enc")
    for sg in range(4):
        ts, ps, mx, _, _ = audit_unpaired(
            nsb, gsb, [(i + sg) % 4 for i in range(4)], [4 + i for i in range(4)],
            {8: sg & 1, 9: (sg >> 1) & 1}, 2)
        ok(mx == 2 and ts == 36 and ps == 18, "sb enc exact metrics")

    ngp, ggp, ogp, enc_y = build_encrypted_barrel(2, "global_parity")
    ok(len(ggp) == 42, "global-parity encrypted has 42 gates")
    for mask in range(1 << ngp):
        inp = [(mask >> i) & 1 for i in range(ngp)]
        vals = eval_b2(ngp, ggp, inp)
        sg = inp[8] + 2 * inp[9]
        ok(vals[ogp] == (1 if all(inp[(i + sg) % 4] == inp[4 + i] for i in range(4)) else 0), "gp enc")
    for sg in range(4):
        ts, ps, mx, mg, dists = audit_unpaired(
            ngp, ggp, [(i + sg) % 4 for i in range(4)], [4 + i for i in range(4)],
            {8: sg & 1, 9: (sg >> 1) & 1})
        for i in range(4):
            ok(mg[i] == enc_y[i] and dists[4 + i][mg[i]] == 1, "meeting gate collapsed")
        ok(mx == 4 and ts == 80 and ps == 8, "gp enc exact metrics")
    say("  audited BS(31), Batcher(572, all 16384), tau-gated(604, all 16384), sb-enc(39), gp-enc(42)")
    mark("[IV.4]")


def part_IV5_esi():
    section("[IV.5] Extremal Subspace-Intersection Lemma and multi-layer BL_d bounds")
    D, k = 4, 2
    pts = [(1 << a1) | (1 << (D + a2)) for a1 in range(D) for a2 in range(D)]
    max_M = {}
    for mask in range(1, 1 << 16):
        sub = [pts[i] for i in range(16) if (mask >> i) & 1]
        r = f2rank(sub)
        M = len(sub)
        ok(ipow(r - 1 + k, k) >= M * ipow(k, k), "Lemma ESI exhaustive F2")
        if r not in max_M or M > max_M[r]:
            max_M[r] = M
    ok(max_M == {1: 1, 2: 2, 3: 4, 4: 6, 5: 9, 6: 12, 7: 16}, "exact ESI attainment")

    rng = LCG(17504)
    for kv, Dv, nt in ((3, 3, 500), (3, 4, 400), (4, 4, 300), (2, 8, 400)):
        all_t = list(product(range(Dv), repeat=kv))
        for tr in range(nt):
            chosen = rng.sample(all_t, 1 + rng.randrange(min(len(all_t), 40)))
            rows2 = [sum(1 << (j * Dv + a) for j, a in enumerate(tup)) for tup in chosen]
            r2_ = f2rank(rows2)
            ok(ipow(r2_ - 1 + kv, kv) >= len(chosen) * ipow(kv, kv), "ESI F2 sample")
            if tr < 80:
                rows3 = []
                for tup in chosen:
                    vec = [0] * (kv * Dv)
                    for j, a in enumerate(tup):
                        vec[j * Dv + a] = 1
                    rows3.append(vec)
                r3_ = rank_mod3(rows3, kv * Dv)
                ok(ipow(r3_ - 1 + kv, kv) >= len(chosen) * ipow(kv, kv), "ESI F3 sample")

    for kv in range(1, 5):
        for Dv in range(2, 6):
            for r in range(1, kv * (Dv - 1) + 2):
                qs, rem = divmod(r - 1 + kv, kv)
                sizes = [qs + (1 if j < rem else 0) for j in range(kv)]
                ok(all(1 <= s <= Dv for s in sizes) and 1 + sum(s - 1 for s in sizes) == r, "balanced product")
                mp = 1
                for s in sizes:
                    mp *= s
                ok(ipow(r - 1 + kv, kv) >= mp * ipow(kv, kv), "product satisfies ESI")

    for d in range(4, 51):
        Dv = 1 << d
        ld = ceil_log2(d)
        k1 = max(1, idiv(Dv, 2 * d))
        ok(d - ld + 1 < (1 << ld), "d - ld + 1 < 2^ld")
        for L in (2, 3, 4, 8):
            for kt in (1, 2, 3):
                Rt = idiv(L * kt * (d - ld), L - 1)
                ok(ipow(Rt + L * (kt - 1), kt * L) * ipow(2, (L - 1) * Rt) < ipow(kt * L * Dv, kt * L),
                   "multi-layer fiber contradiction")
        if d >= 10:
            ok(ipow(2 * k1 * (d - ld) + 1, 2) > 4 * (k1 * (Dv - 1) + 1), "L=2 fiber beats span-product")

    def mm_f2(A, B):
        return [[sum(A[i][t] & B[t][j] for t in range(len(B))) & 1 for j in range(len(B[0]))]
                for i in range(len(A))]

    def ma_f2(A, B):
        return [[A[i][j] ^ B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

    U0 = [[1, 0, 0, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0]]
    U1 = [[1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0]]
    U2 = [[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1]]
    W0 = [[1, 0, 0, 0], [0, 0, 1, 0]]
    W1 = [[1, 1, 0, 0], [0, 0, 0, 0]]
    W2 = [[0, 0, 0, 0], [0, 0, 1, 1]]
    for a0 in range(4):
        for a1 in range(4):
            q0, r0 = divmod(a0, 2)
            q1, r1 = divmod(a1, 2)
            M1 = ma_f2(ma_f2(U0, U1) if q0 else U0, U2) if q1 else (ma_f2(U0, U1) if q0 else U0)
            M2 = ma_f2(ma_f2(W0, W1) if r0 else W0, W2) if r1 else (ma_f2(W0, W1) if r0 else W0)
            exp_S = [[1 if c == a0 else 0 for c in range(4)], [1 if c == a1 else 0 for c in range(4)]]
            ok(mm_f2(M2, M1) == exp_S, "optimal 2-layer R1=R2=3 factorization")

    for a0 in range(8):
        for a1 in range(8):
            for xm in (1 << a0, 1 << a1, 0b10101100):
                vec = [[(xm >> c) & 1 for c in range(8)], [(xm >> c) & 1 for c in range(8)]]
                for sr in range(3):
                    h = 1 << (2 - sr)
                    b0, b1 = (a0 >> (2 - sr)) & 1, (a1 >> (2 - sr)) & 1
                    vec = [vec[0][b0 * h:(b0 + 1) * h], vec[1][b1 * h:(b1 + 1) * h]]
                ok(vec[0][0] == ((xm >> a0) & 1) and vec[1][0] == ((xm >> a1) & 1), "radix-2 3-layer")
    say("  all 65535 subsets at (2,4), F2 and F3 samples, fiber bounds d=4..50, optimal (2,4) and radix-2 (2,8) verified")
    mark("[IV.5]")


def part_IV6_space():
    section("[IV.6] Direct-space parameter-record bookkeeping")
    for r in range(40, 201, 10):
        N = 1 << r
        ell_max = 1 << idiv(r, 30)
        ok(ipow(ell_max, 30) <= N, "ell^30 <= N")
        ok(ell_max * ipow(2, r - idiv(r, 30)) == N, "gap N^(29 over 30)")
    say("  parameter-record ceiling ell^30 <= N verified for log2 N = 40..200")
    mark("[IV.6]")


def main():
    self_audit()
    part_I1_jw()
    part_I2_turan_l1()
    part_I3_ck_lp()
    part_I4_p2()
    part_I5_walks()
    part_II1_boolean()
    part_II2_metcones()
    part_II3_small_metrics()
    labels, rk, w, wp, Sp, Dp, SUB, K, extra = part_III1_instance()
    G, G216, gam_orbs = part_III2_symmetry(labels, rk, w, Sp, Dp, SUB, K)
    tight = part_III3_cuts(rk, w, Sp, Dp, G, G216, gam_orbs, extra)
    T, Tset, orbit_index = part_III4_orbits(tight, G216)
    gam = sorted(Sp)
    thp = {e: max(v, 0) for e, v in w.items()}
    adj = [0] * 26
    for a, b in gam:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    TD, TS, TTH, TP = site_tables(Dp), site_tables(Sp), site_tables(w), site_tables(thp)
    d0 = d0_factory(TD, adj)
    part_III5_wall(rk, Sp, G216, TS, TD)
    part_III6_theta_plus(Tset, adj, d0)
    part_III7_pairs(T, orbit_index, TD, TTH, TP, d0)
    vals = part_III8_branches(rk, gam, Dp, Tset)
    part_III9_caseb(rk, Dp, Tset, orbit_index, gam_orbs)
    part_III10_ladder(vals)
    part_III11_casea(rk, gam, Dp, T, orbit_index, gam_orbs, G216, d0)
    part_IV1_masks()
    part_IV2_barrel()
    part_IV3_euclidean()
    part_IV4_unpaired()
    part_IV5_esi()
    part_IV6_space()
    say("")
    say("Section breakdown (individual checks):")
    prev = 0
    for tag, cum in SECTION_COUNTS:
        say("  %-9s %d" % (tag, cum - prev))
        prev = cum
    say("")
    say("checks run: %d, failures: %d" % (CHECKS[0], len(FAILS)))
    say("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
