#!/usr/bin/env python3
"""Exact verification of every finite computation in the accompanying paper.

Pure Python 3 standard library.  All arithmetic is exact: integers, fractions,
and finite fields.  No floating-point value is created anywhere; the AST audit
below enforces this before any check runs.

Run:  python3 -B -W error verify.py
"""

import ast
import sys
import itertools
import math
import functools
import collections
from fractions import Fraction as Fr

_ALLOWED_IMPORTS = {"ast", "sys", "itertools", "math", "functools",
                    "collections", "fractions", "time"}
_ALLOWED_MATH = {"isqrt", "comb", "gcd", "factorial", "prod", "lcm"}
_BANNED_NAMES = {"float", "complex", "eval", "exec", "random", "statistics",
                 "decimal", "cmath", "numpy", "__truediv__", "__rtruediv__"}
_ALLOWED_TIME = {"perf_counter_ns"}


def _audit():
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    bad = []
    for node in ast.walk(tree):
        line = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append((line, "float/complex literal"))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append((line, "true division operator"))
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            bad.append((line, "true division assignment"))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            r = node.right
            if isinstance(r, ast.UnaryOp) and isinstance(r.op, ast.USub):
                bad.append((line, "negative exponent"))
            if isinstance(r, ast.Constant) and isinstance(r.value, int) and r.value < 0:
                bad.append((line, "negative exponent"))
        elif isinstance(node, ast.Name) and node.id in _BANNED_NAMES:
            bad.append((line, "banned name " + node.id))
        elif isinstance(node, ast.Attribute):
            if node.attr in _BANNED_NAMES:
                bad.append((line, "banned attribute " + node.attr))
            if isinstance(node.value, ast.Name) and node.value.id == "math" \
                    and node.attr not in _ALLOWED_MATH:
                bad.append((line, "banned math." + node.attr))
            if isinstance(node.value, ast.Name) and node.value.id == "time" \
                    and node.attr not in _ALLOWED_TIME:
                bad.append((line, "banned time." + node.attr))
        elif isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] not in _ALLOWED_IMPORTS:
                    bad.append((line, "import " + a.name))
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in _ALLOWED_IMPORTS:
                bad.append((line, "import from " + str(node.module)))
            if node.module == "math":
                for a in node.names:
                    if a.name not in _ALLOWED_MATH:
                        bad.append((line, "from math import " + a.name))
    if bad:
        for line, what in bad:
            print("AUDIT FAILURE line %d: %s" % (line, what))
        sys.exit(2)


_audit()

# ---------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------

_COUNT = [0]


def check(cond, msg):
    """Record one exact check; abort with a message if it fails."""
    _COUNT[0] += 1
    if not cond:
        print("CHECK FAILED: " + msg)
        sys.exit(1)


def div(a, b):
    """Exact quotient of two integers or fractions, as a Fraction."""
    a = Fr(a)
    b = Fr(b)
    if b == 0:
        raise ZeroDivisionError("div by zero")
    return a * Fr(b.denominator, b.numerator)


class LCG:
    """Deterministic integer pseudo-random generator (no floats)."""

    def __init__(self, seed):
        self.s = seed % (1 << 64)

    def next(self):
        self.s = (6364136223846793005 * self.s + 1442695040888963407) % (1 << 64)
        return self.s >> 33

    def below(self, n):
        return self.next() % n


def rank_mod_p(rows, p):
    """Rank of an integer matrix (list of lists) over GF(p), p prime."""
    m = [[x % p for x in r] for r in rows]
    rk = 0
    ncols = len(m[0]) if m else 0
    for c in range(ncols):
        piv = None
        for i in range(rk, len(m)):
            if m[i][c]:
                piv = i
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], p - 2, p)
        m[rk] = [(x * inv) % p for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c]
                m[i] = [(x - f * y) % p for x, y in zip(m[i], m[rk])]
        rk += 1
    return rk


def rank_gf2_bits(rows):
    """Rank over GF(2) of a matrix given as a list of integer bitmasks (rows)."""
    basis = {}
    rk = 0
    for r in rows:
        x = r
        while x:
            h = x.bit_length() - 1
            if h in basis:
                x ^= basis[h]
            else:
                basis[h] = x
                rk += 1
                break
    return rk


def frac_rank(rows):
    """Rank of a matrix of Fractions/ints over Q."""
    m = [[Fr(x) for x in r] for r in rows]
    rk = 0
    ncols = len(m[0]) if m else 0
    for c in range(ncols):
        piv = None
        for i in range(rk, len(m)):
            if m[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        pv = m[rk][c]
        m[rk] = [div(x, pv) for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[rk])]
        rk += 1
    return rk


def gf2k_mul(a, b, k, poly):
    """Multiply in GF(2^k) = F_2[z]/(poly); poly given as integer with bit k set."""
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> k & 1:
            a ^= poly
    return r


def gf2k_rank(rows, k, poly):
    """Rank over GF(2^k) of a matrix with entries encoded as integers."""
    m = [list(r) for r in rows]
    order = (1 << k) - 1

    def inv(x):
        return gf2k_pow(x, order - 1, k, poly)

    rk = 0
    ncols = len(m[0]) if m else 0
    for c in range(ncols):
        piv = None
        for i in range(rk, len(m)):
            if m[i][c]:
                piv = i
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        iv = inv(m[rk][c])
        m[rk] = [gf2k_mul(x, iv, k, poly) for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c]
                m[i] = [x ^ gf2k_mul(f, y, k, poly) for x, y in zip(m[i], m[rk])]
        rk += 1
    return rk


def gf2k_pow(a, e, k, poly):
    r = 1
    while e:
        if e & 1:
            r = gf2k_mul(r, a, k, poly)
        a = gf2k_mul(a, a, k, poly)
        e >>= 1
    return r


# rank of a 3x3 matrix over F_3 given as a tuple of 9 entries (row major)
def rank3(x):
    return rank_mod_p([list(x[0:3]), list(x[3:6]), list(x[6:9])], 3)


# ---------------------------------------------------------------------------
# shared tables for G = M_3(F_3); a matrix is a 9-tuple (row major) or its code
# sum_k x_k 3^k, so that the three base-27 chunks of a code are the three rows
# ---------------------------------------------------------------------------

_M3_CACHE = {}


def _m3_tables():
    if _M3_CACHE:
        return _M3_CACHE
    pw = [3 ** k for k in range(9)]
    allm = [tuple((c // pw[k]) % 3 for k in range(9)) for c in range(19683)]

    def rk(m):
        if not any(m):
            return 0
        a, b, c, d, e, f, g, h, i = m
        if (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % 3:
            return 3
        minors = (a * e - b * d, a * f - c * d, b * f - c * e, a * h - b * g,
                  a * i - c * g, b * i - c * h, d * h - e * g, d * i - f * g,
                  e * i - f * h)
        return 2 if any(x % 3 for x in minors) else 1

    add27 = [[0] * 27 for _ in range(27)]
    for a in range(27):
        for b in range(27):
            add27[a][b] = sum((((a // 3 ** t) % 3 + (b // 3 ** t) % 3) % 3) * 3 ** t
                              for t in range(3))
    _M3_CACHE.update(pw=pw, all=allm, rk=[rk(m) for m in allm], add27=add27)
    return _M3_CACHE


def _m3_enc(m):
    return sum(m[k] * 3 ** k for k in range(9))


def _m3_add(p, q):
    a = _M3_CACHE["add27"]
    return (a[p % 27][q % 27] + 27 * a[(p // 27) % 27][(q // 27) % 27]
            + 729 * a[p // 729][q // 729])


def _m3_mul(A, B):
    return tuple(sum(A[3 * i + k] * B[3 * k + j] for k in range(3)) % 3
                 for i in range(3) for j in range(3))


def _m3_parse(s):
    return tuple(int(ch) for ch in s.replace("/", ""))


def _m3_E(i, j):
    m = [0] * 9
    m[3 * i + j] = 1
    return tuple(m)


def _m3_lin_perm(L):
    """Permutation of codes induced by an F_3-linear map L on 9-tuples."""
    T = _m3_tables()
    allm = T["all"]
    chunk = []
    for t in range(3):
        row = []
        for v in range(27):
            row.append(_m3_enc(L(allm[v * 27 ** t])))
        chunk.append(row)
    perm = [0] * 19683
    for x2 in range(27):
        a = chunk[2][x2]
        for x1 in range(27):
            b = _m3_add(a, chunk[1][x1])
            base = 27 * x1 + 729 * x2
            for x0 in range(27):
                perm[base + x0] = _m3_add(b, chunk[0][x0])
    return perm


# ---------------------------------------------------------------------------
# Appendix "The chart of fifty idempotents" (used in the proof of the
# universal bound H_2 <= 268 b + 100 f)
# ---------------------------------------------------------------------------

def sec_chart():
    pts = [v for v in itertools.product(range(3), repeat=3)
           if any(v) and v[next(i for i in range(3) if v[i])] == 1]
    check(len(pts) == 13 and pts[0] == (0, 0, 1) and pts[-1] == (1, 2, 2), "13 points")

    def dot(v, w):
        return sum(a * b for a, b in zip(v, w)) % 3

    pairs = [(v, w) for v in pts for w in pts if dot(w, v)]
    check(len(pairs) == 117, "117 ordered pairs with w^T v != 0")

    def idem(c):
        v, w = pairs[c]
        s = dot(w, v)
        inv = 1 if s == 1 else 2
        return tuple((v[i] * w[j] * inv) % 3 for i in range(3) for j in range(3))

    ids = [idem(c) for c in range(117)]
    check(len(set(ids)) == 117, "the 117 idempotents are distinct")
    for X in ids:
        check(_m3_mul(X, X) == X and rank3(X) == 1, "rank-one idempotent")
    T = _m3_tables()
    n_idem = sum(1 for c in range(19683) if T["rk"][c] == 1
                 and _m3_mul(T["all"][c], T["all"][c]) == T["all"][c])
    check(n_idem == 117, "M_3(F_3) has exactly 117 rank-one idempotents")
    check(pairs[1] == ((0, 0, 1), (0, 1, 1)) and pairs[2] == ((0, 0, 1), (0, 1, 2))
          and pairs[19] == ((0, 1, 1), (0, 1, 0)), "numbering examples 1, 2, 19")
    COLS = (1, 2, 4, 8, 19, 20, 28, 29, 30, 31, 34, 35, 36, 38, 39, 40, 43, 44, 46,
            47, 50, 51, 52, 53, 55, 56, 58, 61, 62, 63, 64, 68, 70, 73, 74, 76, 77,
            79, 80, 87, 89, 100, 101, 104, 106, 107, 109, 110, 112, 113)
    check(len(set(COLS)) == 50, "fifty columns")
    zero = (0,) * 9
    I3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    frames = [f for f in itertools.combinations(COLS, 3)
              if all(_m3_mul(ids[a], ids[b]) == zero for a in f for b in f if a != b)]
    check(len(frames) == 50, "exactly 50 frames among the columns")
    for f in frames:
        s = tuple(sum(ids[c][k] for c in f) % 3 for k in range(9))
        check(s == I3, "P + Q + R = I for a frame")
    ORIENTED = [
        (1, 28, 36), (39, 1, 100), (2, 19, 36), (109, 2, 39), (50, 4, 100),
        (52, 4, 73), (4, 77, 106), (8, 50, 109), (63, 8, 52), (19, 43, 56),
        (36, 20, 29), (20, 43, 101), (28, 40, 55), (44, 28, 46), (51, 28, 62),
        (29, 40, 74), (110, 29, 44), (113, 29, 80), (55, 30, 87), (30, 62, 113),
        (89, 30, 110), (31, 46, 107), (80, 31, 51), (74, 31, 104), (34, 64, 89),
        (34, 70, 80), (34, 74, 87), (104, 35, 55), (70, 35, 62), (107, 35, 64),
        (100, 38, 46), (73, 38, 47), (101, 38, 74), (101, 39, 110), (73, 40, 56),
        (100, 43, 55), (109, 44, 47), (80, 47, 112), (107, 50, 112), (73, 51, 58),
        (80, 52, 68), (100, 53, 58), (63, 53, 62), (107, 53, 68), (76, 56, 113),
        (104, 58, 79), (70, 61, 79), (76, 61, 87), (106, 68, 79), (101, 77, 112),
    ]
    check(sorted(tuple(sorted(e)) for e in ORIENTED) == sorted(frames),
          "the listed oriented frames are exactly the 50 frames")
    check(all(len(set(e)) == 3 for e in ORIENTED), "frames are triples of distinct columns")
    firsts = set(e[0] for e in ORIENTED)
    check(len(firsts) == 33 and len(ORIENTED) - len(firsts) == 17, "33 distinct first columns")
    colidx = {c: k for k, c in enumerate(COLS)}
    rows = [sum(1 << colidx[c] for c in e) for e in ORIENTED]
    check(rank_gf2_bits(rows) == 50, "the 50 x 50 frame-column matrix B is invertible over F_2")


# ---------------------------------------------------------------------------
# Section "Additive periods and the lower example 13/6" and its appendix
# ---------------------------------------------------------------------------

def sec_period():
    T = _m3_tables()
    RK = T["rk"]
    allm = T["all"]
    # rank shell sizes of M_3(F_3)
    sizes = collections.Counter(RK)
    check([sizes[r] for r in range(4)] == [1, 338, 8112, 11232], "rank shell sizes")

    # data printed in the paper: orbit tables (index, representative, size, rank),
    # headers (a_r, orbit of C_r, mu_r) and certificate rows for r = 2, 3
    ORB = {
        1: [
            (0, "000/000/000", 1, 0),
            (1, "100/000/000", 2, 1),
            (2, "010/000/000", 48, 1),
            (3, "010/100/000", 192, 2),
            (4, "000/010/000", 288, 1),
            (5, "100/010/000", 576, 2),
            (6, "001/010/000", 3456, 2),
            (7, "001/010/100", 3456, 3),
            (8, "000/001/010", 3888, 2),
            (9, "100/001/010", 7776, 3),
        ],
        2: [
            (0, "000/000/000", 1, 0),
            (1, "100/000/000", 24, 1),
            (2, "010/000/000", 8, 1),
            (3, "001/000/000", 144, 1),
            (4, "010/100/000", 12, 2),
            (5, "110/100/000", 12, 2),
            (6, "020/100/000", 6, 2),
            (7, "120/100/000", 16, 2),
            (8, "001/100/000", 864, 2),
            (9, "100/010/000", 2, 2),
            (10, "001/010/000", 288, 2),
            (11, "001/000/100", 1296, 2),
            (12, "001/010/100", 2592, 3),
            (13, "000/001/100", 432, 2),
            (14, "010/001/100", 864, 3),
            (15, "000/000/001", 162, 1),
            (16, "100/000/001", 3888, 2),
            (17, "010/000/001", 1296, 2),
            (18, "010/100/001", 1944, 3),
            (19, "110/100/001", 1944, 3),
            (20, "020/100/001", 972, 3),
            (21, "120/100/001", 2592, 3),
            (22, "100/010/001", 324, 3),
        ],
        3: [
            (0, "000/000/000", 1, 0),
            (1, "100/000/000", 234, 1),
            (2, "010/000/000", 104, 1),
            (3, "010/100/000", 1404, 2),
            (4, "110/100/000", 1404, 2),
            (5, "020/100/000", 702, 2),
            (6, "120/100/000", 1872, 2),
            (7, "001/100/000", 624, 2),
            (8, "101/100/000", 1872, 2),
            (9, "100/010/000", 234, 2),
            (10, "001/010/100", 234, 3),
            (11, "101/010/100", 1404, 3),
            (12, "201/010/100", 1404, 3),
            (13, "011/010/100", 1872, 3),
            (14, "002/010/100", 1404, 3),
            (15, "202/010/100", 208, 3),
            (16, "212/010/100", 1248, 3),
            (17, "011/110/100", 864, 3),
            (18, "111/110/100", 864, 3),
            (19, "021/110/100", 864, 3),
            (20, "221/110/100", 864, 3),
            (21, "100/010/001", 2, 3),
        ],
    }
    HDR = {1: (Fr(19, 28), 1, Fr(359, 364)), 2: (Fr(9, 13), 9, Fr(27593, 17576)), 3: (Fr(4111, 5616), 21, Fr(140125, 73008))}
    CERT = {
        2: [
            (Fr(823, 4394), "100/010/000", 15, 9, 22, 22),
            (Fr(14289, 35152), "001/000/000", 9, 3, 10, 10),
            (Fr(2417, 17576), "101/000/101", 22, 15, 12, 16),
            (Fr(360, 2197), "100/000/000", 9, 1, 1, 4),
            (Fr(7, 17576), "002/010/101", 22, 22, 11, 16),
            (Fr(191, 4394), "111/100/000", 15, 8, 19, 19),
            (Fr(60, 2197), "100/010/000", 17, 9, 21, 21),
            (Fr(180, 2197), "001/010/000", 4, 10, 8, 8),
            (Fr(151, 4394), "100/010/001", 10, 22, 16, 18),
            (Fr(1219, 17576), "201/010/000", 15, 10, 18, 18),
            (Fr(1, 26), "000/100/010", 3, 8, 14, 14),
            (Fr(60, 2197), "000/000/001", 2, 15, 17, 17),
            (Fr(7, 35152), "200/001/011", 11, 22, 20, 20),
            (Fr(387, 4394), "111/010/000", 15, 10, 21, 21),
            (Fr(757, 8788), "112/111/000", 16, 10, 19, 20),
            (Fr(1639, 35152), "000/010/100", 3, 10, 12, 12),
        ],
        3: [
            (Fr(9457, 18252), "100/010/001", 1, 21, 9, 10),
            (Fr(1303, 73008), "002/020/101", 6, 15, 17, 17),
            (Fr(1505, 36504), "200/012/010", 13, 15, 17, 19),
            (Fr(151, 24336), "010/100/000", 15, 3, 20, 20),
            (Fr(1303, 73008), "020/001/001", 15, 8, 19, 19),
            (Fr(1303, 36504), "120/100/000", 21, 6, 8, 13),
            (Fr(13751, 73008), "100/010/000", 21, 9, 1, 10),
            (Fr(1, 8), "001/010/100", 1, 10, 11, 12),
            (Fr(2597, 24336), "010/000/000", 10, 2, 13, 13),
            (Fr(1, 12), "110/100/000", 21, 4, 11, 14),
            (Fr(151, 24336), "011/100/100", 9, 5, 18, 18),
            (Fr(1, 8), "100/100/000", 2, 1, 4, 6),
            (Fr(785, 12168), "100/211/100", 6, 9, 18, 20),
            (Fr(6745, 73008), "010/000/000", 21, 2, 15, 15),
            (Fr(1, 24), "100/010/001", 11, 21, 4, 14),
            (Fr(151, 12168), "000/100/000", 2, 2, 3, 5),
            (Fr(1, 9), "201/111/001", 1, 10, 6, 16),
        ],
    }

    CERT[1] = [
        (Fr(1, 2), _m3_E(0, 0), _m3_E(1, 1), 1, 4, 5, 5),
        (Fr(2, 13), _m3_E(0, 1), (1, 0, 0, 0, 0, 1, 0, 0, 0), 2, 5, 6, 6),
        (Fr(1, 7), _m3_E(1, 1), (0, 0, 1, 0, 0, 1, 1, 0, 0), 4, 6, 7, 7),
        (Fr(9, 26), (1, 0, 0, 0, 1, 0, 0, 0, 0), _m3_E(2, 2), 5, 4, 9, 9),
        (Fr(1, 91), (0, 0, 1, 0, 1, 0, 0, 0, 0), _m3_E(2, 0), 6, 2, 7, 7),
    ]
    I3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)

    def addm(A, B):
        return tuple((a + b) % 3 for a, b in zip(A, B))

    def negm(A):
        return tuple((-a) % 3 for a in A)

    def trm(A):
        return tuple(A[3 * j + i] for i in range(3) for j in range(3))

    def inv3(P):
        for c in range(19683):
            if _m3_mul(P, allm[c]) == I3:
                return allm[c]
        raise ValueError("singular")

    def gamma_gens(r):
        """Generators of the group Gamma_r of Definition (Gamma_r), 0-based indices."""
        gens = [negm, trm]
        conj, left, right = [], [], []
        for i in range(3):
            for j in range(3):
                if i != j and i < r and j < r:
                    conj.append(addm(I3, _m3_E(i, j)))
        for i in range(r):
            conj.append(addm(I3, _m3_E(i, i)))          # I - 2E_ii over F_3
        for i in range(3):
            for j in range(r, 3):
                if i != j:
                    left.append(addm(I3, _m3_E(i, j)))
        for j in range(r, 3):
            left.append(addm(I3, _m3_E(j, j)))          # I - 2E_jj
        for i in range(r, 3):
            for j in range(r):
                right.append(addm(I3, _m3_E(i, j)))
        for P in conj:
            Pi = inv3(P)
            gens.append(lambda x, P=P, Pi=Pi: _m3_mul(_m3_mul(P, x), Pi))
        for P in left:
            gens.append(lambda x, P=P: _m3_mul(P, x))
        for P in right:
            gens.append(lambda x, P=P: _m3_mul(x, P))
        return gens

    for r in (1, 2, 3):
        a_r, oc, mu = HDR[r]
        Cr = tuple(1 if (k % 4 == 0 and k // 4 < r) else 0 for k in range(9))
        cC = _m3_enc(Cr)
        gens = gamma_gens(r)
        for g in gens:
            check(g(Cr) in (Cr, negm(Cr)), "generator maps C_r to +-C_r")
        perms = [_m3_lin_perm(g) for g in gens]
        for p in perms:
            check(len(set(p)) == 19683, "generator is a bijection of G")
        orb = [-1] * 19683
        reps = []
        for c in range(19683):
            if orb[c] >= 0:
                continue
            k = len(reps)
            reps.append(c)
            orb[c] = k
            stack = [c]
            while stack:
                x = stack.pop()
                for p in perms:
                    y = p[x]
                    if orb[y] < 0:
                        orb[y] = k
                        stack.append(y)
        size = collections.Counter(orb)
        check(len(reps) == len(ORB[r]), "number of orbits of Gamma_%d" % r)
        for i, rep, sz, rkk in ORB[r]:
            c = _m3_enc(_m3_parse(rep))
            check(orb[c] == i, "orbit table r=%d row %d" % (r, i))
            check(size[i] == sz and RK[c] == rkk, "orbit size/rank r=%d row %d" % (r, i))
            check(reps[i] == c, "representative is the first element of its orbit")
        check(sum(size.values()) == 19683, "orbit sizes add up")
        check(orb[cC] == oc and size[oc] == 2, "orbit of C_r is {C_r, -C_r}")
        # shell weights of the orbits
        n1 = Fr(0)
        rows = CERT[r]
        coef = collections.defaultdict(Fr)        # coefficients of h_i on the right
        for row in rows:
            lam = row[0]
            check(lam > 0, "certificate weight positive")
            if r == 1:
                u, v, i, j, k, l = row[1], row[2], row[3], row[4], row[5], row[6]
            else:
                i, j, k, l = row[2], row[3], row[4], row[5]
                u = allm[reps[i]]
                v = _m3_parse(row[1])
            cu, cv = _m3_enc(u), _m3_enc(v)
            cs, cd = _m3_enc(addm(u, v)), _m3_enc(addm(u, negm(v)))
            check(orb[cu] == i and orb[cv] == j, "certificate row: orbits of u, v")
            check(sorted((orb[cs], orb[cd])) == sorted((k, l)), "certificate row: orbits of u+v, u-v")
            for q, cf in ((i, 2), (j, 2), (k, -1), (l, -1)):
                coef[q] += lam * cf
        # left side: (3 - a_r) M_1 - M_3 + mu_r h(C_r)
        lhs = collections.defaultdict(Fr)
        for i, rep, sz, rkk in ORB[r]:
            if rkk == 1:
                lhs[i] += (3 - a_r) * Fr(sz, 338)
            if rkk == 3:
                lhs[i] -= Fr(sz, 11232)
        lhs[oc] += mu
        for i in range(1, len(reps)):
            check(lhs[i] == coef[i], "certificate identity, r=%d, coefficient of h_%d" % (r, i))
        # optimality: D(x, y) = q_r(x - y), q_r(z) = min_t rank(z + t C_r)
        c2 = _m3_enc(negm(Cr))
        m1 = Fr(0)
        m3 = Fr(0)
        for c in range(19683):
            if RK[c] in (1, 3):
                q = min(RK[c], RK[_m3_add(c, cC)], RK[_m3_add(c, c2)])
                if RK[c] == 1:
                    m1 += q
                else:
                    m3 += q
        m1 = div(m1, 338)
        m3 = div(m3, 11232)
        check(m3 == (3 - a_r) * m1 and m1 > 0, "optimality example, r=%d" % r)
        check((m1, m3) == {1: (Fr(168, 169), Fr(30, 13)), 2: (Fr(1), Fr(30, 13)),
                           3: (Fr(1), Fr(12737, 5616))}[r], "optimality values, r=%d" % r)
        if r == 1:
            # q_1 on invertible z equals 2 iff (z^{-1})_{11} != 0, probability 18/26
            cnt = 0
            for c in range(19683):
                if RK[c] == 3:
                    z = allm[c]
                    q = min(3, RK[_m3_add(c, cC)], RK[_m3_add(c, c2)])
                    a, b, cc, d, e, f, g, h, i9 = z
                    cof11 = (e * i9 - f * h) % 3          # (z^{-1})_{11} != 0 iff cofactor != 0
                    check((q == 2) == (cof11 != 0) and q in (2, 3), "q_1 on invertible matrices")
                    cnt += cof11 != 0
            check(Fr(cnt, 11232) == Fr(18, 26), "probability 18/26")
    # the displayed rank-one identity and the comparisons of the constants
    check(Fr(4, 13) + Fr(2, 91) == Fr(30, 91) == Fr(65, 28) * Fr(48, 338), "coefficient of h_2")
    check(1 + Fr(2, 7) + Fr(9, 13) == Fr(180, 91) == Fr(65, 28) * Fr(288, 338), "coefficient of h_4")
    check(-1 + Fr(4, 13) + Fr(9, 13) == 0 and -Fr(4, 13) + Fr(2, 7) + Fr(2, 91) == 0, "h_5, h_6")
    check(-Fr(2, 7) - Fr(2, 91) == -Fr(4, 13), "coefficient of h_7")
    check(Fr(65, 28) * Fr(2, 338) + Fr(359, 364) == 1, "coefficient of h_1")
    check(Fr(3456, 11232) == Fr(4, 13) and Fr(7776, 11232) == Fr(9, 13), "M_3 weights")
    check(Fr(9, 13) > Fr(19, 28) and Fr(4111, 5616) > Fr(19, 28), "rank one is the worst case")
    check(3 - Fr(19, 28) == Fr(65, 28) and 3 - Fr(9, 13) == Fr(30, 13)
          and 3 - Fr(4111, 5616) == Fr(12737, 5616), "values 3 - a_r")
    check(Fr(30, 13) * Fr(169, 168) == Fr(65, 28), "ratio 65/28")

    # ---- the lower example 13/6 ----
    rk2 = {}
    for c in range(729):
        m = allm[c]
        rk2[c] = rank_mod_p([list(m[0:3]), list(m[3:6])], 3)
    s1 = Fr(0)
    s3 = Fr(0)
    for c in range(19683):
        if RK[c] == 1:
            s1 += {0: 0, 1: 1, 2: 2}[rk2[c % 729]]
        elif RK[c] == 3:
            check(rk2[c % 729] == 2, "invertible matrices have two independent first rows")
            s3 += 2
    M1 = div(s1, 338)
    M3 = div(s3, 11232)
    check(M1 == Fr(12, 13) and M3 == 2 and div(M3, M1) == Fr(13, 6), "lower example 13/6")
    check(rk2[_m3_enc(_m3_E(2, 0)) % 729] == 0, "E_31 is an additive period of the example")
    # the field F_{2^11}: z has multiplicative order 2047 > 2 * 729, odd
    poly11 = (1 << 11) | (1 << 2) | 1
    check(gf2k_pow(2, 2047, 11, poly11) == 1, "z^2047 = 1 in F_2048")
    check(gf2k_pow(2, 89, 11, poly11) != 1 and gf2k_pow(2, 23, 11, poly11) != 1, "order of z is 2047")
    check(2047 == 23 * 89 and 2047 > 2 * 729 and 2047 % 2 == 1, "2047 odd and > 2n")

    # ---- Lemma (binary realization of two-valued costs) on small graphs over F_16 ----
    MT = [[gf2k_mul(a, b, 4, 19) for b in range(16)] for a in range(16)]
    INV16 = [0] + [next(b for b in range(16) if MT[a][b] == 1) for a in range(1, 16)]
    o = 15
    cpow = [1]
    for _ in range(o):
        cpow.append(MT[cpow[-1]][2])
    check(cpow[o] == 1 and all(cpow[e] != 1 for e in (3, 5)), "z has order 15 in F_16")

    def rank16(M):
        M = [list(r) for r in M]
        rkk = 0
        for col in range(len(M[0])):
            piv = next((i for i in range(rkk, len(M)) if M[i][col]), None)
            if piv is None:
                continue
            M[rkk], M[piv] = M[piv], M[rkk]
            iv = INV16[M[rkk][col]]
            M[rkk] = [MT[x][iv] for x in M[rkk]]
            for i in range(len(M)):
                if i != rkk and M[i][col]:
                    f = M[i][col]
                    M[i] = [x ^ MT[f][y] for x, y in zip(M[i], M[rkk])]
            rkk += 1
        return rkk

    gen = LCG(2026)
    for n in (3, 4, 4, 5):
        if 2 * n >= o:
            continue
        edges = set()
        for i in range(1, n + 1):
            for j in range(i + 1, n + 1):
                if gen.below(2):
                    edges.add((i, j))
        B = [[0 if ((min(i, j), max(i, j)) in edges) else 1 for j in range(1, n + 1)]
             for i in range(1, n + 1)]
        dim = 1 << n

        def Rmat(i):
            M = [[0] * dim for _ in range(dim)]
            for x in range(dim):
                bits = [(x >> t) & 1 for t in range(n)]
                par = sum(B[i - 1][t] * bits[t] for t in range(n)) % 2
                e = (i * (1 if par == 0 else -1)) % o
                y = x ^ (1 << (i - 1))
                M[y][x] = cpow[e]
            return M

        R = {i: Rmat(i) for i in range(1, n + 1)}
        for i in range(1, n + 1):
            sq = [[0] * dim for _ in range(dim)]
            for a in range(dim):
                for b in range(dim):
                    if R[i][a][b]:
                        for cidx in range(dim):
                            if R[i][b][cidx]:
                                sq[a][cidx] ^= MT[R[i][a][b]][R[i][b][cidx]]
            check(all(sq[a][b] == (1 if a == b else 0) for a in range(dim) for b in range(dim)),
                  "R_i^2 = 1")
        for i in range(1, n + 1):
            for j in range(i + 1, n + 1):
                D = [[R[i][a][b] ^ R[j][a][b] for b in range(dim)] for a in range(dim)]
                want = dim // 2 if (i, j) in edges else dim
                check(rank16(D) == want, "rank of R_i - R_j (two-valued costs)")


# ---------------------------------------------------------------------------
# Section "The 702 minimal non-Fano obstructions"
# labels: points 0..12 and lines 13..25 of PG(2,3) (lines labelled by normals)
# ---------------------------------------------------------------------------

def sec_nonfano():
    P3 = [v for v in itertools.product(range(3), repeat=3)
          if any(v) and v[next(i for i in range(3) if v[i])] == 1]
    IDX = {p: i for i, p in enumerate(P3)}

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b)) % 3

    def norm(v):
        v = tuple(x % 3 for x in v)
        i = next(k for k in range(3) if v[k])
        f = 1 if v[i] == 1 else 2
        return tuple((x * f) % 3 for x in v)

    def cross(a, b):
        return norm((a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
                     a[0] * b[1] - a[1] * b[0]))

    inc = [[dot(P3[p], P3[L]) == 0 for L in range(13)] for p in range(13)]
    check(all(sum(inc[p]) == 4 for p in range(13)), "each point on 4 lines")

    def join(p, q):
        return 13 + IDX[cross(P3[p], P3[q])]

    def meet(L, M):
        return IDX[cross(P3[L - 13], P3[M - 13])]

    # quadrangles and patterns
    quads = [Q for Q in itertools.combinations(range(13), 4)
             if not any(inc[c][join(a, b) - 13] for a, b, c in itertools.permutations(Q, 3))]
    check(len(quads) == 234, "234 quadrangles")
    pats = set()
    for Q in quads:
        c1, c2, c3, c4 = Q
        d = [meet(join(c1, c2), join(c3, c4)), meet(join(c1, c3), join(c2, c4)),
             meet(join(c1, c4), join(c2, c3))]
        check(len(set(d)) == 3 and not inc[d[2]][join(d[0], d[1]) - 13],
              "diagonal points of a quadrangle are not collinear over F_3")
        base = set(Q) | set(d) | {join(a, b) for a, b in itertools.combinations(Q, 2)}
        for i, j in itertools.combinations(range(3), 2):
            S = base | {join(d[i], d[j])}
            check(len(S) == 14, "a pattern has 14 labels")
            pats.add(sum(1 << x for x in S))
    pats = sorted(pats)
    check(len(pats) == 702, "702 distinct patterns")

    def pts_of(m):
        return [x for x in range(13) if m >> x & 1]

    def lns_of(m):
        return [x for x in range(13, 26) if m >> x & 1]

    # the pattern determines its quadrangle and diagonal pair
    for m in pats:
        P = pts_of(m)
        Ls = lns_of(m)
        two = [L for L in Ls if sum(inc[p][L - 13] for p in P) == 2]
        onlytwo = [p for p in P if sum(inc[p][L - 13] for L in Ls) == 2]
        check(len(two) == 1 and len(onlytwo) == 1, "pattern determines its diagonal pair")
    # PGL(3,3) generated by the coordinate cycle, a transposition and a shear
    lin = [lambda v: (v[1], v[2], v[0]), lambda v: (v[1], v[0], v[2]),
           lambda v: (v[0] + v[1], v[1], v[2])]

    def label_perm(f):
        # f acts on points; a line with normal n goes to the line through the images
        pp = [IDX[norm(f(P3[p]))] for p in range(13)]
        lp = []
        for L in range(13):
            on = [p for p in range(13) if inc[p][L]]
            img = join(pp[on[0]], pp[on[1]])
            check(all(inc[pp[p]][img - 13] for p in on), "collineation maps lines to lines")
            lp.append(img)
        return pp + lp

    gens = [label_perm(f) for f in lin]
    for g in gens:
        check(sorted(g) == list(range(26)), "generator permutes labels")
        check(all(inc[p][L] == inc[g[p]][g[13 + L] - 13] for p in range(13) for L in range(13)),
              "generator preserves incidence")
    # closure: the group generated has order 5616
    ident = tuple(range(26))
    group = {ident}
    frontier = [ident]
    while frontier:
        nxt = []
        for h in frontier:
            for g in gens:
                k = tuple(g[h[x]] for x in range(26))
                if k not in group:
                    group.add(k)
                    nxt.append(k)
        frontier = nxt
    check(len(group) == 5616, "the generated collineation group has order 5616")

    def app(g, mask):
        out = 0
        x = 0
        while mask:
            if mask & 1:
                out |= 1 << g[x]
            mask >>= 1
            x += 1
        return out

    patset = set(pats)
    orbit = {pats[0]}
    frontier = [pats[0]]
    while frontier:
        nxt = []
        for m in frontier:
            for g in gens:
                k = app(g, m)
                if k not in orbit:
                    orbit.add(k)
                    nxt.append(k)
        frontier = nxt
    check(orbit == patset, "the 702 patterns form a single orbit")
    pol = [(x + 13) % 26 for x in range(26)]
    check(all(inc[p][L] == inc[L][p] for p in range(13) for L in range(13)), "polarity preserves incidence")
    check({app(pol, m) for m in pats} == patset, "patterns are invariant under the polarity")

    # orbits of point sets
    ptg = [g[:13] for g in gens]
    seen = [False] * 8192
    reps = []
    for s in range(8192):
        if seen[s]:
            continue
        orb = {s}
        fr = [s]
        while fr:
            nx = []
            for t in fr:
                for g in ptg:
                    k = app(g, t)
                    if k not in orb:
                        orb.add(k)
                        nx.append(k)
            fr = nx
        for t in orb:
            seen[t] = True
        reps.append((s, len(orb)))
    check(len(reps) == 30 and sum(o for s, o in reps) == 8192, "30 orbits of point sets")
    byk = collections.Counter(bin(s).count("1") for s, o in reps)
    check([byk[k] for k in range(14)] == [1, 1, 1, 2, 3, 3, 4, 4, 3, 3, 2, 1, 1, 1],
          "orbits of point sets by size")

    # bitset over all 8192 line sets Y (bit Y of an integer)
    FULLB = (1 << 8192) - 1
    notk = []
    hask = []
    for k in range(13):
        mk = 0
        for Y in range(8192):
            if not Y >> k & 1:
                mk |= 1 << Y
        notk.append(mk)
        hask.append(FULLB ^ mk)
    bysize = [0] * 14
    for Y in range(8192):
        bysize[bin(Y).count("1")] |= 1 << Y
    lp = [(m & 8191, m >> 13) for m in pats]
    configs = []
    cnt = collections.Counter()
    nmax_by = collections.Counter()
    for s, o in reps:
        bad = 0
        for x, y in lp:
            if x & ~s == 0:
                bad |= 1 << y
        for k in range(13):                       # close upwards: supersets are bad
            bad |= (bad & notk[k]) << (1 << k)
        good = FULLB ^ bad
        maximal = good
        for k in range(13):
            maximal &= ((bad >> (1 << k)) & notk[k]) | hask[k]
        ks = bin(s).count("1")
        for t in range(14):
            cnt[ks + t] += o * bin(good & bysize[t]).count("1")
        ys = [Y for Y in range(8192) if maximal >> Y & 1]
        nmax_by[ks] += len(ys)
        for Y in ys:
            configs.append((s, Y))
    check(len(configs) == 835, "835 maximal configurations")
    check([nmax_by[k] for k in range(14)] == [1, 1, 1, 2, 3, 3, 4, 10, 10, 25, 70, 103, 121, 481],
          "maximal configurations by number of points")
    expect = {13: 10400600, 14: 9656998, 15: 7719140, 16: 5280379, 17: 3042650,
              18: 1424917, 19: 505232, 20: 118612, 21: 13832, 22: 338}
    for k in range(27):
        if k <= 13:
            check(cnt[k] == math.comb(26, k), "every set of at most 13 labels is pattern-free")
        elif k <= 22:
            check(cnt[k] == expect[k], "pattern-free sets of size %d" % k)
        else:
            check(cnt[k] == 0, "no pattern-free set of size %d" % k)
    check(expect[13] == math.comb(26, 13) and expect[14] == math.comb(26, 14) - 702,
          "9656998 = C(26,14) - 702")

    # witnesses in PG(2,16), F_16 = F_2[z]/(z^4 + z + 1)
    MT = [[gf2k_mul(a, b, 4, 19) for b in range(16)] for a in range(16)]
    INV = [0] + [next(b for b in range(16) if MT[a][b] == 1) for a in range(1, 16)]
    PTS = ([(1, i, j) for i in range(16) for j in range(16)] + [(0, 1, i) for i in range(16)]
           + [(0, 0, 1)])
    PID = {p: k for k, p in enumerate(PTS)}
    NP = len(PTS)
    check(NP == 273, "PG(2,16) has 273 points")

    def nrm(v):
        z = INV[next(c for c in v if c)]
        return PID[tuple(MT[c][z] for c in v)]

    INC = [[(MT[a[0]][b[0]] ^ MT[a[1]][b[1]] ^ MT[a[2]][b[2]]) == 0 for b in PTS] for a in PTS]
    JN = [[0] * NP for _ in range(NP)]
    for i in range(NP):
        a = PTS[i]
        for j in range(i + 1, NP):
            b = PTS[j]
            k = nrm((MT[a[1]][b[2]] ^ MT[a[2]][b[1]], MT[a[2]][b[0]] ^ MT[a[0]][b[2]],
                     MT[a[0]][b[1]] ^ MT[a[1]][b[0]]))
            JN[i][j] = k
            JN[j][i] = k
    ONL = [[q for q in range(NP) if INC[q][L]] for L in range(NP)]
    check(all(len(r) == 17 for r in ONL), "lines of PG(2,16) have 17 points")

    def witness(X, Y):
        xs = [p for p in range(13) if X >> p & 1]
        ys = [L for L in range(13) if Y >> L & 1]
        order = []
        rem = list(xs)
        while rem:
            best = max(rem, key=lambda p: (sum(1 for L in ys if inc[p][L] and any(inc[q][L] for q in order)),
                                           sum(1 for L in ys if inc[p][L])))
            order.append(best)
            rem.remove(best)
        phi = {}
        psi = {}

        def line_ok(L, img):
            if img in psi.values():
                return False
            return all(INC[iq][img] == inc[q][L] for q, iq in phi.items())

        def place_lines():
            rest = [L for L in ys if L not in psi]

            def rec(j):
                if j == len(rest):
                    return True
                L = rest[j]
                on = [q for q in xs if inc[q][L]]
                cands = range(NP) if not on else [l for l in range(NP) if INC[phi[on[0]]][l]]
                for l in cands:
                    if line_ok(L, l):
                        psi[L] = l
                        if rec(j + 1):
                            return True
                        del psi[L]
                return False
            return rec(0)

        def place(i):
            if i == len(order):
                return place_lines()
            p = order[i]
            known = [L for L in ys if L in psi and inc[p][L]]
            if len(known) >= 2:
                cands = [JN[psi[known[0]]][psi[known[1]]]]
            elif len(known) == 1:
                cands = ONL[psi[known[0]]]
            else:
                cands = range(NP) if i >= 2 else ([PID[(1, 0, 0)]] if i == 0 else [PID[(0, 1, 0)]])
            used = set(phi.values())
            for c in cands:
                if c in used or any(INC[c][psi[L]] != inc[p][L] for L in psi):
                    continue
                phi[p] = c
                added = []
                ok = True
                for L in ys:
                    if L in psi or not inc[p][L]:
                        continue
                    others = [q for q in phi if q != p and inc[q][L]]
                    if others:
                        img = JN[c][phi[others[0]]]
                        if not line_ok(L, img):
                            ok = False
                            break
                        psi[L] = img
                        added.append(L)
                if ok and place(i + 1):
                    return True
                for L in added:
                    del psi[L]
                del phi[p]
            return False

        if not place(0):
            return None
        return phi, psi

    for X, Y in configs:
        w = witness(X, Y)
        check(w is not None, "configuration has an F_16-witness")
        phi, psi = w
        xs = [p for p in range(13) if X >> p & 1]
        ys = [L for L in range(13) if Y >> L & 1]
        check(sorted(phi) == xs and sorted(psi) == ys, "witness covers the configuration")
        check(len(set(phi.values())) == len(xs) and len(set(psi.values())) == len(ys),
              "witness maps are injective")
        check(all(INC[phi[p]][psi[L]] == inc[p][L] for p in xs for L in ys),
              "witness preserves incidence and non-incidence")

    # Corollary (two-level flags): scores scaled by sqrt 2: points (2, -1), lines (1, -2);
    # cells (F_16-dimensions) and squared differences; d^2 = sum / (2 * 3)
    def d2(cells):
        return div(sum(dm * (a - b) ** 2 for dm, a, b in cells), 6)
    check(d2([(0, 2, 2), (1, 2, -1), (1, -1, 2), (1, -1, -1)]) == 3, "two points: d^2 = 3")
    check(d2([(1, 1, 1), (1, 1, -2), (1, -2, 1), (0, -2, -2)]) == 3, "two lines: d^2 = 3")
    check(d2([(1, 2, 1), (0, 2, -2), (1, -1, 1), (1, -1, -2)]) == 1, "incident pair: d^2 = 1")
    check(d2([(0, 2, 1), (1, 2, -2), (2, -1, 1), (0, -1, -2)]) == 4, "non-incident pair: d^2 = 4")

SECTIONS = [
    ("Chart of fifty idempotents and the frame matrix", sec_chart),
    ("Additive periods, optimal constants, lower example 13/6", sec_period),
    ("The 702 minimal non-Fano obstructions and 835 witnesses", sec_nonfano),
]


# ---------------------------------------------------------------------------
# runner
# ---------------------------------------------------------------------------

def main():
    import time
    sections = [(title, fn) for title, fn in SECTIONS]
    t_all = time.perf_counter_ns()
    for title, fn in sections:
        before = _COUNT[0]
        t0 = time.perf_counter_ns()
        fn()
        ms = (time.perf_counter_ns() - t0) // 1000000
        print("[ok] %-62s %7d checks %6d ms" % (title, _COUNT[0] - before, ms))
    ms = (time.perf_counter_ns() - t_all) // 1000000
    print("ALL CHECKS PASSED: %d exact checks in %d ms" % (_COUNT[0], ms))


if __name__ == "__main__":
    main()
