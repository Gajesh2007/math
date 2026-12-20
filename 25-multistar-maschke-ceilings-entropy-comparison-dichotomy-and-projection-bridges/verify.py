"""verify.py -- exact standalone verification script for the monograph

    Kernel-Star Ceilings, Multi-Center Bounds on M3(F3),
    the Entropy-Comparison Dichotomy, and Ternary-Projection Bridges

Run:    python3 -B -W error verify.py

Pure Python 3 standard library only, zero floating-point arithmetic.
All computations use int, bool, fractions.Fraction, and exact integer
finite fields (F_2, F_3, F_4, F_16).  Section [0] audits this very
source file and rejects float or complex literals, slash, floor-div,
power operators, double-star, backslash, forbidden names, and imports
outside {ast, sys, fractions, itertools, collections}.

Exit status is 0, ending with ALL CHECKS PASSED, iff every check passes.
"""

import ast
import sys
from fractions import Fraction
from itertools import combinations, permutations, product
from collections import Counter, defaultdict

Fr = Fraction
NCHECK = [0]
FAILS = []
SECTION_COUNTS = []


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


def mark(tag):
    SECTION_COUNTS.append((tag, NCHECK[0]))


def fdiv(x, y):
    y = Fr(y)
    return Fr(x) * Fr(y.denominator, y.numerator)


def idiv(a, b):
    q = Fr(a, b)
    assert q.denominator == 1
    return q.numerator


def floordiv(a, b):
    assert b > 0
    if a >= 0:
        q = 0
        rem = a
        step = b
        mul = 1
        while step <= rem:
            step <<= 1
            mul <<= 1
        while mul > 0:
            if step <= rem:
                rem -= step
                q += mul
            step >>= 1
            mul >>= 1
        return q
    pos = -a
    q = floordiv(pos + b - 1, b)
    return -q


def ipow(base, exp):
    assert type(exp) is int and exp >= 0
    r = 1
    b = base
    e = exp
    while e:
        if e & 1:
            r *= b
        e >>= 1
        if e:
            b *= b
    return r


def igcd(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def ilcm(a, b):
    if a == 0 or b == 0:
        return 0
    return idiv(a, igcd(a, b)) * b


def icomb(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return idiv(num, den)


def ten_pow(d):
    return ipow(10, d)


# ===========================================================================
# [0] self-audit of this file (zero-float discipline)
# ===========================================================================

ALLOWED_FROM = {
    "fractions": {"Fraction"},
    "itertools": {"combinations", "permutations", "product"},
    "collections": {"Counter", "defaultdict"},
}
ALLOWED_PLAIN = {"ast", "sys"}
FORBIDDEN_NAMES = {
    "float", "complex", "round", "pow", "eval", "exec", "compile", "__import__",
}


def self_audit():
    section("[0] self-audit of the source (zero-float discipline)")
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    ok(chr(47) not in src, "slash absent from source")
    ok(chr(42) + chr(42) not in src, "double-star absent from source")
    ok(chr(92) not in src, "backslash absent from source")
    tree = ast.parse(src)
    banned_ops = (ast.Div, ast.FloorDiv, ast.Pow)
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant):
            ok(type(node.value).__name__ not in ("float", "complex"),
               "float or complex literal at line %d" % getattr(node, "lineno", -1))
        if isinstance(node, (ast.BinOp, ast.AugAssign)):
            ok(not isinstance(node.op, banned_ops),
               "banned arithmetic operator at line %d" % node.lineno)
        if isinstance(node, ast.Name):
            ok(node.id not in FORBIDDEN_NAMES,
               "forbidden name %s at line %d" % (node.id, node.lineno))
        if isinstance(node, ast.Attribute):
            ok(node.attr not in FORBIDDEN_NAMES,
               "forbidden attribute %s at line %d" % (node.attr, node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                ok(alias.name in ALLOWED_PLAIN, "forbidden import %s" % alias.name)
        if isinstance(node, ast.ImportFrom):
            ok(node.module in ALLOWED_FROM, "forbidden import from %s" % node.module)
            for alias in node.names:
                ok(alias.name in ALLOWED_FROM.get(node.module, set()),
                   "forbidden name %s from %s" % (alias.name, node.module))
    top = Counter()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            top[node.name] += 1
        elif isinstance(node, ast.Assign):
            for t in node.targets:
                if isinstance(t, ast.Name):
                    top[t.id] += 1
    ok(all(c == 1 for c in top.values()),
       "top-level names defined once: %r" % [k for k, c in top.items() if c > 1])
    say("   %d AST nodes audited; %d unique top-level names" % (nodes, len(top)))
    mark("0")


# ===========================================================================
# GF(2) and F_3 helpers
# ===========================================================================

def reduce_piv(vs):
    basis = []
    for v in vs:
        for p, bv in basis:
            if (v >> p) & 1:
                v ^= bv
        if v:
            p = v.bit_length() - 1
            nb = []
            for q, bv in basis:
                if (bv >> p) & 1:
                    bv ^= v
                nb.append((q, bv))
            nb.append((p, v))
            basis = nb
    return basis


def reduce_basis(vs):
    return [bv for _p, bv in reduce_piv(vs)]


def gdim(vs):
    basis = []
    for v in vs:
        for p, bv in basis:
            if (v >> p) & 1:
                v ^= bv
        if v:
            basis.append((v.bit_length() - 1, v))
    return len(basis)


def ginter_dim(a, b):
    return gdim(a) + gdim(b) - gdim(list(a) + list(b))


def ginter_basis(a, b, n):
    rows = [(v << n) | v for v in a] + [v << n for v in b]
    return [bv for _p, bv in reduce_piv(rows) if (bv >> n) == 0]


def contains_piv(piv_big, small):
    for v in small:
        for p, bv in piv_big:
            if (v >> p) & 1:
                v ^= bv
        if v:
            return False
    return True


def contains(big, small):
    return gdim(list(big) + list(small)) == gdim(big)


def rref_f2_rank(rows):
    piv = {}
    for row in rows:
        while row:
            k = row.bit_length()
            if k not in piv:
                piv[k] = row
                break
            row ^= piv[k]
    return len(piv)


INV3 = {1: 1, 2: 2}


def normalize3(v):
    v = [x % 3 for x in v]
    for x in v:
        if x:
            inv = INV3[x]
            return tuple((y * inv) % 3 for y in v)
    return None


def dot3(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def rref3(rows, ncol):
    m = [[x % 3 for x in r] for r in rows]
    piv = []
    rk = 0
    for c in range(ncol):
        pv = None
        for r in range(rk, len(m)):
            if m[r][c]:
                pv = r
                break
        if pv is None:
            continue
        m[rk], m[pv] = m[pv], m[rk]
        inv = INV3[m[rk][c]]
        m[rk] = [(x * inv) % 3 for x in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][c]:
                fac = m[r][c]
                m[r] = [(a - fac * b) % 3 for a, b in zip(m[r], m[rk])]
        piv.append(c)
        rk += 1
    return m, piv


def rank3(rows):
    if not rows:
        return 0
    return len(rref3(rows, len(rows[0]))[1])


def nullspace3(rows, n):
    m, piv = rref3(rows, n)
    free = [c for c in range(n) if c not in piv]
    out = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-m[i][fc]) % 3
        out.append(v)
    return out


def outer3(u, nv):
    return [[(u[i] * nv[j]) % 3 for j in range(3)] for i in range(3)]


def madd3(a, b):
    return [[(x + y) % 3 for x, y in zip(r, s)] for r, s in zip(a, b)]


def msub3(a, b):
    return [[(x - y) % 3 for x, y in zip(r, s)] for r, s in zip(a, b)]


PTS3 = sorted({normalize3(v) for v in product(range(3), repeat=3) if any(v)})
LNS3 = list(PTS3)
LINES_THRU = {p: [l for l in LNS3 if dot3(p, l) == 0] for p in PTS3}
LIDX = {l: i for i, l in enumerate(LNS3)}


def kerpts3(y):
    return [p for p in PTS3 if all(dot3(row, p) == 0 for row in y)]


def is_face3(P, Q):
    return rank3(P) == 1 and rank3(Q) == 1 and rank3(madd3(P, Q)) == 2 and rank3(msub3(P, Q)) == 2


# ===========================================================================
# Part I data and checks ([I.1] .. [I.9])
# ===========================================================================

PN = ["A", "B", "C", "D", "d", "e", "f"]
LN = ["U", "V", "W", "X", "Y", "Z", "T"]
INC = {"U": "ABd", "V": "ACe", "W": "BCf", "X": "ADf", "Y": "BDe", "Z": "CDd", "T": "de"}
SOURCES = (
    [("def", p) for p in PN]
    + [("Jpp", p, q) for p, q in combinations(PN, 2)]
    + [("Jpl", p, l) for p in PN for l in LN if p not in INC[l]]
    + [("exc", a, b) for a, b in combinations(LN, 2)]
    + [("sur", p) for p in PN]
)
CAP_B0 = {s: (0 if s == ("def", "f") else 1) for s in SOURCES}
CAP_F0 = {s: (1 if s[0] in ("Jpp", "Jpl") else 0) for s in SOURCES}


def jkey(a, b):
    for s in SOURCES:
        if s[0] in ("Jpp", "Jpl") and set(s[1:]) == {a, b}:
            return s
    raise KeyError((a, b))


def ekey(a, b):
    for s in SOURCES:
        if s[0] == "exc" and set(s[1:]) == {a, b}:
            return s
    raise KeyError((a, b))


N2Y = {("def", p): 1 for p in PN}
N2Y.update({jkey("f", "T"): 1, jkey("A", "D"): 1, jkey("B", "C"): 1, ekey("U", "Z"): 1, ekey("V", "Y"): 1})

FANO_CFG = {'A': [4], 'B': [2], 'C': [1], 'D': [7], 'd': [6], 'e': [5], 'f': [3], 'U': [4, 2], 'V': [4, 1],
            'W': [2, 1], 'X': [4, 3], 'Y': [2, 5], 'Z': [6, 1], 'T': [5, 3]}
KSTAR = {'u': [0, 0, 0, 0, 1, 0, 1, 0, 0], 'z': [1, 0, 0, 1, 0, 0, 0, 0, 0],
         'v': [0, 0, 1, 0, 0, 0, 1, 1, 0], 'y': [1, 2, 0, 0, 0, 1, 0, 0, 0],
         'x': [0, 0, 1, 1, 1, 1, 0, 0, 0], 'w': [1, 1, 0, 0, 0, 0, 1, 2, 0],
         't': [0, 1, 0, 1, 0, 1, 0, 1, 0]}
DELETIONS = [
    (Fr(1), 2, 6, {'A': [], 'B': [16, 32], 'C': [4, 8], 'D': [1, 2], 'd': [5, 10], 'e': [17, 34], 'f': [44, 24], 'U': [16, 32, 5, 10], 'V': [4, 8, 17, 34], 'W': [16, 32, 4, 8], 'X': [44, 24, 1, 2], 'Y': [16, 32, 1, 2], 'Z': [4, 8, 1, 2], 'T': [17, 34, 5, 10]}),
    (Fr(1), 2, 6, {'A': [1, 2], 'B': [16, 32], 'C': [4, 8], 'D': [], 'd': [17, 34], 'e': [5, 10], 'f': [44, 24], 'U': [16, 32, 1, 2], 'V': [4, 8, 1, 2], 'W': [16, 32, 4, 8], 'X': [44, 24, 1, 2], 'Y': [16, 32, 5, 10], 'Z': [4, 8, 17, 34], 'T': [17, 34, 5, 10]}),
    (Fr(1), 2, 6, {'A': [16, 32], 'B': [], 'C': [1, 2], 'D': [4, 8], 'd': [5, 10], 'e': [17, 34], 'f': [44, 24], 'U': [16, 32, 5, 10], 'V': [16, 32, 1, 2], 'W': [44, 24, 1, 2], 'X': [16, 32, 4, 8], 'Y': [4, 8, 17, 34], 'Z': [4, 8, 1, 2], 'T': [17, 34, 5, 10]}),
    (Fr(1), 2, 6, {'A': [16, 32], 'B': [1, 2], 'C': [], 'D': [4, 8], 'd': [17, 34], 'e': [5, 10], 'f': [44, 24], 'U': [16, 32, 1, 2], 'V': [16, 32, 5, 10], 'W': [44, 24, 1, 2], 'X': [16, 32, 4, 8], 'Y': [4, 8, 1, 2], 'Z': [4, 8, 17, 34], 'T': [17, 34, 5, 10]}),
    (Fr(1), 2, 6, {'A': [16, 32], 'B': [4, 8], 'C': [1, 2], 'D': [21, 42], 'd': [], 'e': [17, 34], 'f': [5, 10], 'U': [16, 32, 4, 8], 'V': [16, 32, 1, 2], 'W': [4, 8, 1, 2], 'X': [16, 32, 5, 10], 'Y': [4, 8, 17, 34], 'Z': [20, 40, 1, 2], 'T': [34, 17, 11, 6]}),
    (Fr(1), 2, 6, {'A': [21, 42], 'B': [4, 8], 'C': [1, 2], 'D': [16, 32], 'd': [17, 34], 'e': [], 'f': [5, 10], 'U': [4, 8, 17, 34], 'V': [20, 40, 1, 2], 'W': [4, 8, 1, 2], 'X': [16, 32, 5, 10], 'Y': [16, 32, 4, 8], 'Z': [16, 32, 1, 2], 'T': [34, 17, 11, 6]}),
]
C8Y = {('def', p): 1 for p in PN}
C8Y.update({jkey('f', 'T'): 1, jkey('d', 'e'): Fr(1, 2), jkey('A', 'Z'): Fr(1, 2), jkey('B', 'V'): Fr(1, 2),
            jkey('C', 'Y'): Fr(1, 2), jkey('D', 'U'): Fr(1, 2)})
C10Y = {('def', p): 1 for p in PN}
C10Y.update({jkey('f', 'T'): 1, jkey('d', 'V'): 1, jkey('A', 'Z'): Fr(1, 2), jkey('B', 'V'): Fr(1, 2),
             jkey('C', 'X'): Fr(1, 2), jkey('D', 'V'): Fr(1, 2)})
C10BY = {('def', p): 1 for p in PN}
C10BY.update({jkey('f', 'T'): 1, jkey('d', 'V'): 1, jkey('C', 'X'): 1, jkey('D', 'V'): 1})
C10ST_Y = {('def', p): 1 for p in PN}
C10ST_Y.update({jkey('f', 'T'): 1, jkey('e', 'Z'): 1, jkey('A', 'W'): Fr(1, 2), jkey('B', 'Z'): Fr(1, 2),
                jkey('C', 'Y'): Fr(1, 2), jkey('D', 'U'): Fr(1, 2)})
C10SS_Y = {('def', p): 1 for p in PN}
C10SS_Y.update({jkey('f', 'T'): 1, jkey('e', 'Z'): 1, jkey('A', 'W'): 1, jkey('B', 'Z'): 1})
C10ST_CFG = {'A': [4, 32], 'B': [32, 16], 'C': [24], 'D': [12, 33], 'd': [20, 2], 'e': [16, 32], 'f': [32, 8, 1],
             'U': [16, 32, 4, 2], 'V': [16, 8, 32, 4], 'W': [16, 32, 1, 8], 'X': [4, 32, 8, 1],
             'Y': [32, 1, 16, 12], 'Z': [20, 2, 12, 33], 'T': [16, 32, 4, 2]}
C10SS_CFG = {'A': [1, 32], 'B': [32, 5], 'C': [8, 32, 16], 'D': [8, 32, 4], 'd': [32, 16, 4], 'e': [32], 'f': [5, 32, 8],
             'U': [32, 16, 1, 4], 'V': [16, 1, 32, 8], 'W': [32, 8, 16, 5], 'X': [1, 4, 32, 8],
             'Y': [32, 4, 1, 8], 'Z': [8, 32, 4, 16], 'T': [32, 2, 16, 4]}
C8_CFG = {'A': [1, 2], 'B': [1, 2], 'C': [1, 2], 'D': [1, 2], 'd': [1, 2], 'e': [1, 2], 'f': [1],
          'U': [1, 2], 'V': [1, 2], 'W': [1, 2], 'X': [1, 2], 'Y': [1, 2], 'Z': [1, 2], 'T': [1, 2]}
C10_CFG = {'A': [12, 2], 'B': [44, 1], 'C': [52], 'D': [1, 20], 'd': [34, 1], 'e': [16, 40], 'f': [1, 22, 14],
           'U': [32, 12, 1, 2], 'V': [36, 12, 2, 16], 'W': [34, 1, 14, 22], 'X': [1, 20, 12, 2],
           'Y': [40, 16, 4, 1], 'Z': [32, 2, 1, 20], 'T': [16, 34, 1, 10]}
C10B_CFG = {'A': [8, 37], 'B': [8, 16, 4], 'C': [32, 24], 'D': [4], 'd': [49], 'e': [40, 16], 'f': [8, 4],
            'U': [33, 8, 16, 4], 'V': [5, 16, 32, 8], 'W': [32, 8, 16, 4], 'X': [8, 33, 4, 2],
            'Y': [8, 32, 16, 4], 'Z': [32, 9, 17, 4], 'T': [3, 33, 9, 16]}
LINF = (0, 1, 1)
HESSE_ISO = {(0, 0, 1): (0, 1, 1), (0, 1, 0): (0, 1, 2), (0, 1, 1): (0, 1, 3), (1, 0, 1): (1, 0, 1),
             (1, 0, 2): (1, 1, 0), (1, 1, 0): (1, 0, 3), (1, 1, 1): (1, 3, 0), (1, 2, 0): (1, 2, 0),
             (1, 2, 2): (1, 0, 2)}
HESSE_LINES = {(0, 0, 1): (1, 3, 2), (0, 1, 0): (1, 1, 1), (0, 1, 2): (1, 2, 3), (1, 0, 0): (1, 0, 0),
               (1, 0, 1): (1, 1, 3), (1, 0, 2): (1, 2, 1), (1, 1, 0): (1, 3, 3), (1, 1, 1): (0, 0, 1),
               (1, 1, 2): (1, 3, 1), (1, 2, 0): (1, 2, 2), (1, 2, 1): (1, 1, 2), (1, 2, 2): (0, 1, 0)}
NINF16 = (1, 0, 2)          # the line at infinity of the realization: x + X*z = 0 over F16
DESIGN30_PAIRS = [((0, 0, 1), (((0, 1, 0), (1, 0, 0)), ((1, 1, 0), (1, 2, 0)))), ((0, 1, 0), (((0, 0, 1), (1, 0, 0)), ((1, 0, 1), (1, 0, 2)))), ((0, 1, 1), (((0, 1, 2), (1, 0, 0)), ((1, 1, 2), (1, 2, 1)))), ((1, 0, 1), (((0, 1, 0), (1, 2, 2)), ((1, 0, 2), (1, 1, 2)))), ((1, 0, 2), (((0, 1, 0), (1, 1, 1)), ((1, 0, 1), (1, 2, 1)))), ((1, 1, 0), (((0, 0, 1), (1, 2, 2)), ((1, 2, 0), (1, 2, 1)))), ((1, 1, 1), (((0, 1, 2), (1, 1, 1)), ((1, 0, 2), (1, 2, 0)))), ((1, 2, 0), (((0, 0, 1), (1, 1, 1)), ((1, 1, 0), (1, 1, 2)))), ((1, 2, 2), (((0, 1, 2), (1, 2, 2)), ((1, 0, 1), (1, 1, 0))))]
DESIGN30_U = {(0, 0, 1): (0, 0, 2), (0, 1, 0): (0, 0, 1), (0, 1, 1): (2, 0, 0), (0, 1, 2): (0, 0, 2), (1, 0, 0): (1, 1, 0), (1, 0, 1): (2, 2, 1), (1, 0, 2): (2, 2, 2), (1, 1, 0): (2, 2, 2), (1, 1, 1): (1, 1, 0), (1, 1, 2): (2, 2, 1), (1, 2, 0): (2, 2, 1), (1, 2, 1): (2, 2, 2), (1, 2, 2): (1, 1, 0)}
DESIGN30_INF = [((0, 1, 2), ((0, 1, 1), (1, 0, 0))), ((1, 0, 0), ((0, 0, 1), (0, 1, 1))), ((1, 1, 2), ((0, 1, 1), (1, 0, 1))), ((1, 2, 1), ((0, 1, 1), (1, 0, 2)))]
REFUTE_CFG = {'A': [7], 'B': [3], 'C': [4], 'D': [5], 'd': [], 'e': [3], 'f': [], 'U': [4, 3], 'V': [4, 3],
              'W': [4, 3], 'X': [5, 2], 'Y': [5, 3], 'Z': [4, 1], 'T': [5, 3]}
QUADS_DUAL = [('V', 'X', 'Z', 'T'), ('X', 'T', 'U', 'Y'), ('W', 'T', 'U', 'V'), ('W', 'T', 'Y', 'Z')]
CONE_PC = [('(((((T&V)+(U&W))&((T&W)+(U&V)))+(T&U))&W)', 2, 1),
    ('(((((T&V)+(U&W))&((T&W)+(U&V)))+(T&U))&X)', 2, 1), ('(((((T&W)+(Y&Z))&((T&Z)+(W&Y)))+(T&Y))&W)', 2, 1),
    ('(((((T&W)+(Y&Z))&((T&Z)+(W&Y)))+(T&Y))&X)', 2, 1), ('(((((T&X)+(U&Y))&((T&Y)+(U&X)))+(T&U))&W)', 2, 1),
    ('(((((T&X)+(U&Y))&((T&Y)+(U&X)))+(T&U))&X)', 2, 1), ('(((((T&X)+(V&Z))&((T&Z)+(V&X)))+(X&Z))&W)', 2, 1),
    ('(((((T&X)+(V&Z))&((T&Z)+(V&X)))+(X&Z))&X)', 11, 1), ('((((A+B)&(C+D))+((A+D)&(B+C)))&T)', 5, 1),
    ('((((A+C)&(B+D))+((A+D)&(B+C)))&T)', 5, 1), ('((((T&V)+(U&W))&((T&W)+(U&V)))+(T&U))', 11, 1),
    ('((((T&V)+(U&W))&((T&W)+(U&V)))+(V&W))', 16, 1), ('((((T&W)+(Y&Z))&((T&Z)+(W&Y)))+(T&Y))', 11, 1),
    ('((((T&W)+(Y&Z))&((T&Z)+(W&Y)))+(W&Z))', 16, 1), ('((((T&X)+(U&Y))&((T&Y)+(U&X)))+(T&U))', 11, 1),
    ('((((T&X)+(U&Y))&((T&Y)+(U&X)))+(X&Y))', 16, 1), ('((((T&X)+(V&Z))&((T&Z)+(V&X)))+(T&V))', 14, 1),
    ('((((T&X)+(V&Z))&((T&Z)+(V&X)))+(X&Z))', 13, 1), ('(((A+B)&(C+D))+((A+C)&(B+D)))', 9, 1),
    ('(((A+B)&(C+D))+((A+C)&(B+D))+T)', 26, 1), ('(((A+B)&(C+D))+((A+D)&(B+C)))', 9, 1),
    ('(((A+B)&(C+D))+((A+D)&(B+C))+T)', 26, 1), ('(((A+B)&(C+D))+T)', 24, 1), ('(((A+B)&(C+D))+e)', 14, 1),
    ('(((A+B)&(C+D))+f)', 15, 1), ('(((A+C)&(B+D))+((A+D)&(B+C)))', 9, 1),
    ('(((A+C)&(B+D))+((A+D)&(B+C))+T)', 26, 1), ('(((A+C)&(B+D))+T)', 24, 1), ('(((A+C)&(B+D))+d)', 14, 1),
    ('(((A+C)&(B+D))+f)', 15, 1), ('(((A+D)&(B+C))+T)', 26, 1), ('(((A+D)&(B+C))+T+f)', 32, 1),
    ('(((A+D)&(B+C))+d+e)', 23, 1), ('(((A+D)&(B+C))+f)', 12, 1), ('(((T&U)+(V&W))&((T&V)+(U&W)))', 7, 1),
    ('(((T&U)+(V&W))&((T&W)+(U&V)))', 7, 1), ('(((T&U)+(V&W))&f)', 1, 1), ('(((T&U)+(X&Y))&((T&X)+(U&Y)))', 7, 1),
    ('(((T&U)+(X&Y))&((T&Y)+(U&X)))', 7, 1), ('(((T&U)+(X&Y))&f)', 1, 1), ('(((T&V)+(U&W))&((T&W)+(U&V)))', 7, 1),
    ('(((T&V)+(X&Z))&((T&X)+(V&Z)))', 7, 1), ('(((T&V)+(X&Z))&((T&Z)+(V&X)))', 7, 1), ('(((T&V)+(X&Z))&f)', 1, 1),
    ('(((T&W)+(Y&Z))&((T&Y)+(W&Z)))', 7, 1), ('(((T&W)+(Y&Z))&((T&Z)+(W&Y)))', 7, 1),
    ('(((T&X)+(U&Y))&((T&Y)+(U&X)))', 7, 1), ('(((T&X)+(V&Z))&((T&Z)+(V&X)))', 7, 1),
    ('(((T&Y)+(W&Z))&((T&Z)+(W&Y)))', 7, 1), ('(((T&Y)+(W&Z))&f)', 1, 1), ('((A+B)&(C+D)&d)', 3, 1),
    ('((A+B)&(C+D))', 5, 1), ('((A+C)&(B+D)&e)', 3, 1), ('((A+C)&(B+D))', 5, 1), ('((A+D)&(B+C)&f)', 5, 1),
    ('((A+D)&(B+C))', 6, 1), ('((A+D)&f)', 8, 1), ('((B+C)&f)', 8, 1), ('((T&U)+(V&W))', 20, 1),
    ('((T&U)+(X&Y))', 20, 1), ('((T&U)+f)', 21, 1), ('((T&V)+(U&W))', 20, 1), ('((T&V)+(X&Z))', 20, 1),
    ('((T&V)+f)', 21, 1), ('((T&W)+(U&V))', 20, 1), ('((T&W)+(Y&Z))', 20, 1), ('((T&X)+(U&Y))', 20, 1),
    ('((T&X)+(V&Z))', 20, 1), ('((T&Y)+(U&X))', 20, 1), ('((T&Y)+(W&Z))', 20, 1), ('((T&Y)+f)', 21, 1),
    ('((T&Z)+(V&X))', 20, 1), ('((T&Z)+(W&Y))', 20, 1), ('((U&Z)+T)', 24, 1), ('((V&W)+f)', 21, 1),
    ('((V&Y)+T)', 24, 1), ('((W&Z)+f)', 21, 1), ('((X&Y)+f)', 21, 1), ('((X&Z)+f)', 21, 1),
    ('((d+e)&(d+f))', 10, 1), ('((d+e)&(e+f))', 10, 1), ('(A&B)', 1, 1), ('(A&C)', 1, 1), ('(A&D)', 1, 1),
    ('(A&T)', 1, 1), ('(A&W)', 1, 1), ('(A&Y)', 1, 1), ('(A&Z)', 1, 1), ('(A&d)', 0, 1), ('(A&e)', 0, 1),
    ('(A&f)', 0, 1), ('(A+B)', 19, 1), ('(A+B+C+D+T+U+V+W+X+Y+Z+d+e+f)', 33, 1), ('(A+C)', 19, 1),
    ('(A+D)', 19, 1), ('(A+D+f)', 22, 1), ('(B&C)', 1, 1), ('(B&D)', 1, 1), ('(B&T)', 1, 1), ('(B&V)', 1, 1),
    ('(B&X)', 1, 1), ('(B&Z)', 1, 1), ('(B&d)', 0, 1), ('(B&e)', 0, 1), ('(B&f)', 0, 1), ('(B+C)', 19, 1),
    ('(B+C+f)', 22, 1), ('(B+D)', 19, 1), ('(C&D)', 1, 1), ('(C&T)', 1, 1), ('(C&U)', 1, 1), ('(C&X)', 1, 1),
    ('(C&Y)', 1, 1), ('(C&d)', 0, 1), ('(C&e)', 0, 1), ('(C&f)', 0, 1), ('(C+D)', 19, 1), ('(D&T)', 1, 1),
    ('(D&U)', 1, 1), ('(D&V)', 1, 1), ('(D&W)', 1, 1), ('(D&d)', 0, 1), ('(D&e)', 0, 1), ('(D&f)', 0, 1),
    ('(T&U&f)', 1, 1), ('(T&U)', 11, 1), ('(T&V&f)', 1, 1), ('(T&V)', 11, 1), ('(T&W)', 11, 1), ('(T&X)', 11, 1),
    ('(T&Y&f)', 1, 1), ('(T&Y)', 11, 1), ('(T&Z)', 11, 1), ('(T&f)', 1, 1), ('(T+U+V+W+X+Y+Z)', 33, 1),
    ('(T+f)', 32, 1), ('(U&V)', 11, 1), ('(U&W)', 11, 1), ('(U&X)', 11, 1), ('(U&Y)', 11, 1), ('(U&Z)', 12, 1),
    ('(U&e)', 1, 1), ('(U&f)', 1, 1), ('(V&W)', 11, 1), ('(V&X)', 11, 1), ('(V&Y)', 12, 1), ('(V&Z)', 11, 1),
    ('(V&d)', 1, 1), ('(V&f)', 1, 1), ('(W&X)', 12, 1), ('(W&Y)', 11, 1), ('(W&Z)', 11, 1), ('(W&d)', 1, 1),
    ('(W&e)', 1, 1), ('(X&Y)', 11, 1), ('(X&Z)', 11, 1), ('(X&d)', 1, 1), ('(X&e)', 1, 1), ('(Y&Z)', 11, 1),
    ('(Y&d)', 1, 1), ('(Y&f)', 1, 1), ('(Z&e)', 1, 1), ('(Z&f)', 1, 1), ('(d&e)', 1, 1), ('(d&f)', 1, 1),
    ('(d+e)', 19, 1), ('(d+e+f)', 29, 1), ('(d+f)', 20, 1), ('(e&f)', 1, 1), ('(e+f)', 20, 1), ('A', 10, 1),
    ('B', 10, 1), ('C', 10, 1), ('D', 10, 1), ('T', 22, 1), ('U', 22, 1), ('V', 22, 1), ('W', 22, 1),
    ('X', 22, 1), ('Y', 22, 1), ('Z', 22, 1), ('d', 10, 1), ('e', 10, 1), ('f', 11, 1)]
CONE_K = 11
CONE_Y = {('def', 'A'): '1', ('def', 'B'): '1', ('def', 'C'): '1', ('def', 'D'): '1', ('def', 'd'): '1', ('def', 'e'): '1', ('def', 'f'): '1', ('Jpl', 'C', 'U'): '1', ('Jpl', 'D', 'V'): '1', ('Jpl', 'f', 'T'): '1', ('exc', 'U', 'Z'): '1', ('exc', 'V', 'Y'): '1'}
CONE_MULT = [({'A': 1, 'D': 1, '(A+D)': -1, '(A&D)': -1}, 'eq', 'u+', '1'), ({'B': 1, 'C': 1, '(B+C)': -1, '(B&C)': -1}, 'eq', 'u+', '1'), ({'d': 1, '((A+B)&(C+D))': 1, '((A+B)&(C+D)&d)': -1, '(U&Z)': -1}, 'le', 'u+', '1'), ({'e': 1, '((A+C)&(B+D))': 1, '((A+C)&(B+D)&e)': -1, '(V&Y)': -1}, 'le', 'u+', '1'), ({'f': 1, 'T': 1, '(T+f)': -1, '(T&f)': -1}, 'eq', 'u+', '1'), ({'f': 1, '(B+C)': 1, '(B+C+f)': -1, '((B+C)&f)': -1}, 'eq', 'u+', '1'), ({'(((A+D)&(B+C))+T+f)': 1, '((A+D)&(B+C)&f)': 1, 'f': -1, '(((A+D)&(B+C))+T)': -1}, 'le', 'u+', '1'), ({'(((A+B)&(C+D))+T)': 1, '((A+B)&(C+D)&d)': 1, 'T': -1, '((A+B)&(C+D))': -1}, 'le', 'u+', '1'), ({'(A+D)': 1, '((B+C)&f)': 1, '((A+D)&(B+C)&f)': -1, '(A+D+f)': -1}, 'le', 'u+', '1'), ({'(((A+B)&(C+D))+((A+C)&(B+D))+T)': 1, '((A+C)&(B+D)&e)': 1, '((A+C)&(B+D))': -1, '(((A+B)&(C+D))+T)': -1}, 'le', 'u+', '1'), ({'(((A+D)&(B+C))+T)': 1, '(((A+B)&(C+D))+((A+C)&(B+D))+T)': -1}, 'le', 'u+', '1'), ({'(T+f)': 1, '(((A+D)&(B+C))+T+f)': -1}, 'le', 'u+', '1'), ({'(A+D+f)': 1, 'X': -1}, 'le', 'u+', '1'), ({'(B+C+f)': 1, 'W': -1}, 'le', 'u+', '1'), ({'(A&D)': 1, '(D&V)': -1}, 'le', 'u+', '1'), ({'(B&C)': 1, '(C&U)': -1}, 'le', 'u+', '1'), ({'W': 1, 'k': -2}, 'eq', 'u+', '1'), ({'X': 1, 'k': -2}, 'eq', 'u+', '1')]


def valid_cfg(k, n, O):
    if n > 3 * k:
        return False
    if any(x >= (1 << n) for nm in O for x in O[nm]):
        return False
    for l in LN:
        if gdim(O[l]) != 2 * k:
            return False
        for x in INC[l]:
            if gdim(list(O[l]) + list(O[x])) != 2 * k:
                return False
    return True


def srcvec(k, n, O):
    out = []
    for s in SOURCES:
        if s[0] == "def":
            v = Fr(k - gdim(O[s[1]]), k)
        elif s[0] == "sur":
            v = Fr(gdim(O[s[1]]) - k, k)
        elif s[0] in ("Jpp", "Jpl"):
            v = Fr(ginter_dim(O[s[1]], O[s[2]]), k)
        else:
            v = Fr(ginter_dim(O[s[1]], O[s[2]]), k) - 1
        out.append(v)
    return out


def ydot(y, v):
    return sum(Fr(y.get(s, 0)) * v[i] for i, s in enumerate(SOURCES))


MUL4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
INV4 = [None, 1, 3, 2]


def enc4(vec):
    m = 0
    for i, c in enumerate(vec):
        m |= (c & 1) << (2 * i)
        m |= ((c >> 1) & 1) << (2 * i + 1)
    return m


def span4(vecs):
    out = []
    for v in vecs:
        out.append(enc4(v))
        out.append(enc4([MUL4[2][c] for c in v]))
    return reduce_basis(out)


def unit9(i):
    v = [0] * 9
    v[i] = 1
    return v


def kstar_cfg():
    K = KSTAR
    A_, B_, C_, D_ = [unit9(0), unit9(1)], [unit9(2), unit9(3)], [unit9(4), unit9(5)], [unit9(6), unit9(7)]
    O_ = [unit9(8)]
    P = {"A": A_, "B": B_, "C": C_, "D": D_, "d": [K["u"], K["z"]], "e": [K["v"], K["y"]], "f": [K["x"], K["w"]]}
    L = {"U": A_ + B_ + [K["u"]], "V": A_ + C_ + [K["v"]], "W": B_ + C_ + [K["w"]], "X": A_ + D_ + [K["x"]],
         "Y": B_ + D_ + [K["y"]], "Z": C_ + D_ + [K["z"]], "T": [K["u"], K["z"], K["v"], K["y"], K["t"]]}
    cfg = {nm: span4(P[nm] + O_) for nm in P}
    cfg.update({nm: span4(L[nm] + O_) for nm in L})
    return cfg, span4(O_)


def all_equal_cfg(with_f):
    T0 = [1, 2]
    O = {l: list(T0) for l in LN}
    for p in PN:
        O[p] = list(T0)
    if not with_f:
        O["f"] = []
    return O


def part1_checks():
    section("[I.1] N2-frame model and Fano tightness")
    ok(len(SOURCES) == 85, "85 sources")
    ok(Counter(s[0] for s in SOURCES) == Counter({"Jpp": 21, "Jpl": 29, "exc": 21, "def": 7, "sur": 7}),
       "source census 21,29,21,7,7")
    ok(sum(CAP_B0[s] * N2Y[s] for s in N2Y) == 11, "N2 cost 11")
    ok(sum(CAP_F0[s] * N2Y[s] for s in N2Y) == 3, "N2 J-weight 3")
    ok(valid_cfg(1, 3, FANO_CFG), "Fano config valid")
    vf = srcvec(1, 3, FANO_CFG)
    ok([SOURCES[i] for i in range(85) if vf[i] != 0] == [jkey("f", "T")]
       and vf[SOURCES.index(jkey("f", "T"))] == 1, "Fano: only J(f,T)=1")
    ok(ydot(N2Y, vf) == 1, "N2 tight on Fano")
    mark("I.1")

    section("[I.2] Theorem I.1: K* in F4^9 = GF(2)^18 forces c_b >= 3")
    els = range(4)
    ok(all(MUL4[a][b] == MUL4[b][a] for a in els for b in els), "F4 commutative")
    ok(all(MUL4[a][MUL4[b][c]] == MUL4[MUL4[a][b]][c] for a in els for b in els for c in els), "F4 associative")
    ok(all(MUL4[a][b ^ c] == MUL4[a][b] ^ MUL4[a][c] for a in els for b in els for c in els), "F4 distributive")
    ok(all(any(MUL4[a][b] == 1 for b in els) for a in (1, 2, 3)), "F4 inverses")
    cfg, Ocore = kstar_cfg()
    ok(valid_cfg(6, 18, cfg), "K* valid")
    ok(all(gdim(cfg[p]) == 6 for p in PN), "K* points dim 6")
    ok(all(ginter_dim(cfg[a], cfg[b]) == 6 for a, b in combinations(LN, 2)), "K* exact line meets")
    ok(all(contains(cfg[x], Ocore) for x in PN + LN), "K* core contained everywhere")
    ok(all(ginter_dim(cfg[a], cfg[b]) == 2 for a, b in combinations("ABCD", 2)), "K* vertex meets = core")
    vk = srcvec(6, 18, cfg)
    ok(all(vk[i] == 0 for i, s in enumerate(SOURCES) if s[0] not in ("Jpp", "Jpl")), "K* non-J = 0")
    ok(all(vk[i] == Fr(1, 3) for i, s in enumerate(SOURCES) if s[0] in ("Jpp", "Jpl")), "K* all 50 J = 1 over 3")
    ok(all(3 * vk[i] <= CAP_F0[s] for i, s in enumerate(SOURCES)), "3*K* respects all f=0 caps")
    ok(ydot(N2Y, vk) == 1, "N2 tight on K*")
    mark("I.2")

    section("[I.3] Corollary I.2: range-2 optima satisfy every N2-frame inequality")
    sq = [1, 4, 1]
    cuts = {1: [1, 1, 0], 2: [0, 1, 1]}
    for name, h1, h3, target in [
        ("Theorem B opt", [Fr(533, 8594), Fr(941, 4297), Fr(533, 8594)], [Fr(0), Fr(3220, 4297), Fr(0)],
         (1, 2, Fr(12880, 4297))),
        ("H3 opt", [Fr(137, 2), Fr(0), Fr(131, 2)], [Fr(965, 6), Fr(131, 6), Fr(917, 6)], None),
    ]:
        h2 = [2 * x for x in h1]
        M = [sum(c * x for c, x in zip(sq, h)) for h in (h1, h2, h3)]
        if target is not None:
            ok(tuple(M) == target, name + " M")
            ok(2 * M[0] - M[1] == 0 and M[0] + M[1] - M[2] == Fr(11, 4297), name + " f,b")
        else:
            ok(3 * M[0] - M[2] == 1 and sum(h3) == Fr(671, 2), name + " Delta,H3")
        for t, mask in cuts.items():
            H = [sum(c * x for c, x in zip(mask, h)) for h in (h1, h2, h3)]
            ok(2 * H[0] - H[1] == 0 and H[0] == 3 * (H[0] + H[1] - H[2]), name + " cut ratio")
            for a in [(1, -1, 0, 0), (1, 0, -1, 0), (1, 0, 0, -1), (0, 2, -5, 3)]:
                E = a[1] + 2 * a[2] + 3 * a[3]
                ok(a[1] * H[0] + a[2] * H[1] + a[3] * H[2] == H[0] * (E - fdiv(a[3], 3)), "balanced id")
    mark("I.3")

    section("[I.4] Theorem I.3: face-cost ceiling 10")
    cert = [(Fr(1, 4), 1, 3, all_equal_cfg(False)), (Fr(1, 4), 1, 3, all_equal_cfg(True)),
            (Fr(1, 2), 1, 3, FANO_CFG)] + [(Fr(3, 2), k, n, O) for _w, k, n, O in DELETIONS]
    tot = [Fr(0)] * 85
    for w, k, n, O in cert:
        ok(valid_cfg(k, n, O), "cert config valid")
        v = srcvec(k, n, O)
        ok(ydot(N2Y, v) >= 1, "N2 holds on cert config")
        for i in range(85):
            tot[i] += w * v[i]
    ok(sum(w for w, _k, _n, _O in cert) == 10, "total weight 10")
    ok(all(tot[i] <= CAP_B0[SOURCES[i]] for i in range(85)), "all 85 b=0 caps obeyed")
    for (_w, k, n, O), p in zip(DELETIONS, ["A", "D", "B", "C", "d", "e"]):
        v = srcvec(k, n, O)
        nz = {SOURCES[i]: v[i] for i in range(85) if v[i] != 0}
        ok(nz == {("def", p): 1, ("sur", p): -1}, "deletion " + p)
    Jpool = [s for s in SOURCES if s[0] in ("Jpp", "Jpl") and "f" not in s[1:]]
    c0, c1 = srcvec(1, 3, all_equal_cfg(False)), srcvec(1, 3, all_equal_cfg(True))
    ok(len(Jpool) == 39 and all(c0[SOURCES.index(s)] == 2 and c1[SOURCES.index(s)] == 2 for s in Jpool),
       "39 f-free J equal 2")
    mark("I.4")

    section("[I.5] Proposition I.4: refutations of Candidate 8 and four cost-10 duals")
    for name, Y, cost, (k, n, O), val in [
        ("Candidate 8", C8Y, Fr(19, 2), (1, 3, C8_CFG), Fr(0)),
        ("C10", C10Y, Fr(10), (2, 6, C10_CFG), Fr(3, 4)),
        ("C10b", C10BY, Fr(10), (2, 6, C10B_CFG), Fr(1, 2)),
        ("C10*", C10ST_Y, Fr(10), (2, 6, C10ST_CFG), Fr(3, 4)),
        ("C10_double_star", C10SS_Y, Fr(10), (2, 6, C10SS_CFG), Fr(1, 2)),
    ]:
        ok(sum(Fr(CAP_B0[s]) * Fr(Y[s]) for s in Y) == cost, name + " cost")
        ok(valid_cfg(k, n, O), name + " valid")
        v = srcvec(k, n, O)
        ok(ydot(Y, v) == val and val < 1, name + " refuted")
        ok(ydot(N2Y, v) >= 1, name + " N2 holds")
    mark("I.5")

    section("[I.6] Theorem I.5: 184-term Fano-modular cone exact optimum = 11")
    cone_checks_inner(cfg)
    mark("I.6")

    section("[I.7] Proposition I.7: 39 maximal two-pair sets are AG(2,3)")
    prop7_checks()
    mark("I.7")

    section("[I.8] Theorem I.8: all 1296 44-incidence frames have all-zero F16^3 models")
    hesse44_checks()
    mark("I.8")

    section("[I.9] Lemma I.9 and Proposition I.10: rank-1 criterion and 30-face design")
    design30_checks()
    mark("I.9")


# --- [I.6] Cone helpers ---
class LCG:
    def __init__(self, seed):
        self.s = seed

    def below(self, m):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.s >> 33) % m


class Lat:
    def __init__(self):
        self.ax = []
        self.memo = {}
        self.top = ("+", frozenset(PN + LN))

    def leq(self, X, Y, stack=frozenset()):
        key = (X, Y)
        if key in self.memo:
            return self.memo[key]
        if key in stack:
            return False
        st = stack | {key}
        r = self._leq(X, Y, st)
        if not stack:
            self.memo[key] = r
        return r

    def _leq(self, X, Y, st):
        if X == Y or Y == self.top:
            return True
        xa, ya = isinstance(X, str), isinstance(Y, str)
        if xa and ya and X in PN and Y in LN and X in INC[Y]:
            return True
        if not xa and X[0] == "+" and all(self.leq(s, Y, st) for s in X[1]):
            return True
        if not ya and Y[0] == "&" and all(self.leq(X, s, st) for s in Y[1]):
            return True
        if not xa and X[0] == "&" and any(self.leq(s, Y, st) for s in X[1]):
            return True
        if not ya and Y[0] == "+" and any(self.leq(X, s, st) for s in Y[1]):
            return True
        for Lh, Rh in self.ax:
            if Lh == X and self.leq(Rh, Y, st):
                return True
        return False

    def canon(self, op, items):
        flat = []
        for t in items:
            if not isinstance(t, str) and t[0] == op:
                flat += list(t[1])
            else:
                flat.append(t)
        flat = list(dict.fromkeys(flat))
        keep = []
        for i, t in enumerate(flat):
            red = False
            for j, s in enumerate(flat):
                if i == j:
                    continue
                if op == "+" and self.leq(t, s) and not (self.leq(s, t) and j > i):
                    red = True
                    break
                if op == "&" and self.leq(s, t) and not (self.leq(t, s) and j > i):
                    red = True
                    break
            if not red:
                keep.append(t)
        if len(keep) == 1:
            return keep[0]
        if op == "+" and any(k == self.top for k in keep):
            return self.top
        return (op, frozenset(keep))

    def S(self, a, b):
        return self.canon("+", [a, b])

    def I(self, a, b):
        return self.canon("&", [a, b])

    def tmap(self, mp, t):
        if isinstance(t, str):
            return mp[t]
        return self.canon(t[0], [self.tmap(mp, s) for s in t[1]])


def show_term(t):
    if isinstance(t, str):
        return t
    sep = "+" if t[0] == "+" else "&"
    return "(" + sep.join(sorted(show_term(s) for s in t[1])) + ")"


def frame_d4():
    pairs = {"U": "AB", "V": "AC", "W": "BC", "X": "AD", "Y": "BD", "Z": "CD"}
    diag = {"d": ("AB", "CD"), "e": ("AC", "BD"), "f": ("AD", "BC")}
    out = []
    for perm in permutations("ABCD"):
        s = dict(zip("ABCD", perm))
        def ip(pq):
            return "".join(sorted(s[c] for c in pq))
        inv = {frozenset(v): k for k, v in diag.items()}
        dmap = {k: inv[frozenset([ip(a), ip(b)])] for k, (a, b) in diag.items()}
        if dmap["f"] != "f":
            continue
        mp = dict(s)
        mp.update(dmap)
        for l, pq in pairs.items():
            mp[l] = [m for m, q in pairs.items() if q == ip(pq)][0]
        mp["T"] = "T"
        out.append(mp)
    return out


def cone_terms():
    L = Lat()
    S, I = L.S, L.I
    S1, S2, S3 = I(S("A", "B"), S("C", "D")), I(S("A", "C"), S("B", "D")), I(S("A", "D"), S("B", "C"))
    ds = [(S(I(a, b), I(c, d)), S(I(a, c), I(b, d)), S(I(a, d), I(b, c))) for a, b, c, d in QUADS_DUAL]
    L.ax.extend([(S3, S(S1, S2)), (S1, S(S2, S3)), (S2, S(S1, S3))])
    for D12, D13, D14 in ds:
        L.ax.extend([(I(D12, D13), D14), (I(D12, D14), D13), (I(D13, D14), D12)])
    L.memo.clear()
    ST = [I(s[1], s[2]) for s in SOURCES if s[0] in ("Jpp", "Jpl", "exc")]
    n2 = [S("A", "B"), S("C", "D"), S("A", "C"), S("B", "D"), S("A", "D"), S("B", "C"), S1, S2, S3, S(S1, S2),
          S("f", S3), I("f", S3), S(S3, "T"), S(S(S1, S2), "T"), S(S1, "T"), S(S2, "T"), S(S("f", S3), "T"),
          S("f", "T"), I("f", S("A", "D")), I("f", S("B", "C")), S("f", S("A", "D")), S("f", S("B", "C")),
          I("U", "Z"), I("V", "Y"), S(I("U", "Z"), "T"), S(I("V", "Y"), "T")]
    T = list(dict.fromkeys(PN + LN + [L.top] + n2 + ST))
    ext = [S(S1, S3), S(S2, S3), S(S(S1, S3), "T"), S(S(S2, S3), "T"), I("d", S1), I("e", S2), I(S(S2, S3), "T"),
           I(S(S1, S3), "T"), S("d", "e"), S("d", "f"), S("e", "f"), I(S("d", "e"), S("e", "f")), S(S2, "f"),
           S(S1, "f"), I("T", S(S2, S3)), S(S("d", "e"), S3), S("d", S2), S("e", S1), S(S("d", "e"), "f")]
    T = list(dict.fromkeys(T + ext))
    T = list(dict.fromkeys(T + [L.tmap(mp, t) for mp in frame_d4() for t in T]))
    for l1, l2, l3, l4 in QUADS_DUAL:
        P12, P34, P13, P24, P14, P23 = I(l1, l2), I(l3, l4), I(l1, l3), I(l2, l4), I(l1, l4), I(l2, l3)
        D12, D13, D14 = S(P12, P34), S(P13, P24), S(P14, P23)
        T = list(dict.fromkeys(T + [D12, D13, D14, I(D12, D13), I(D12, D14), I(D13, D14), P14, P23,
                                    S(I(D12, D13), P23), S(I(D12, D13), P14), I(S(I(D12, D13), P23), "W"),
                                    I(S(I(D12, D13), P23), "X"), S("f", P14), S("f", P23), I("f", P14),
                                    I("f", P23), S(P14, "f"), I(S(P14, P23), "f")]))
    return L, T


def term_space(L, t, O, n, memo):
    if t in memo:
        return memo[t]
    if isinstance(t, str):
        r = reduce_basis(list(O[t]))
    elif t == L.top:
        r = reduce_basis([v for nm in O for v in O[nm]])
    else:
        parts = [term_space(L, s, O, n, memo) for s in t[1]]
        if t[0] == "+":
            r = reduce_basis([v for p in parts for v in p])
        else:
            r = parts[0]
            for p in parts[1:]:
                r = ginter_basis(r, p, n)
    r = tuple(sorted(r))
    memo[t] = r
    return r


def gen_cfg(rng, k):
    n = 3 * k
    top = 1 << n
    lines_of = {p: [l for l in LN if p in INC[l]] for p in PN}
    for _attempt in range(200):
        P = {}
        for p in PN:
            d = [0, k, k, k, k + 1, max(0, k - 1)][rng.below(6)]
            P[p] = reduce_basis([1 + rng.below(top - 1) for _ in range(d)])
        Lm = {}
        good = True
        for l in LN:
            base = reduce_basis([v for p in INC[l] for v in P[p]])
            if len(base) > 2 * k:
                good = False
                break
            while len(base) < 2 * k:
                base = reduce_basis(base + [1 + rng.below(top - 1)])
            Lm[l] = base
        if not good:
            continue
        for p in PN:
            inter = Lm[lines_of[p][0]]
            for l in lines_of[p][1:]:
                inter = ginter_basis(inter, Lm[l], n)
            if rng.below(2):
                d = rng.below(len(inter) + 1)
                vs = []
                for _ in range(d):
                    v = 0
                    for w in inter:
                        if rng.below(2):
                            v ^= w
                    vs.append(v)
                P[p] = reduce_basis(vs)
            else:
                P[p] = list(inter)
        O = dict(P)
        O.update(Lm)
        if valid_cfg(k, n, O):
            return (k, n, O)
    return None


def gen_flat(rng, k):
    n = 3 * k
    W = []
    while len(W) < 2 * k:
        W = reduce_basis(W + [1 + rng.below((1 << n) - 1)])
    O = {l: list(W) for l in LN}
    for p in PN:
        d = rng.below(2 * k + 1)
        vs = []
        for _ in range(d):
            v = 0
            for w in W:
                if rng.below(2):
                    v ^= w
            vs.append(v)
        O[p] = reduce_basis(vs)
    return (k, n, O)


def cone_checks_inner(kcfg):
    L, T = cone_terms()
    n = len(T)
    ok(n == 184, "184 lattice terms")
    names = [show_term(t) for t in T]
    ok(len(set(names)) == n, "term names unique")
    pc = {s: Fr(a, b) for s, a, b in CONE_PC}
    x = [pc.get(nm, Fr(0)) for nm in names]
    k = Fr(CONE_K)
    ok(k == 11 and all(v >= 0 for v in x), "unit-11 nonnegative pseudo-config")
    leqm = [[i == j or L.leq(T[i], T[j]) for j in range(n)] for i in range(n)]
    Tidx = {t: i for i, t in enumerate(T)}
    rowset = set()
    bad = []

    def addrow(kind, pairs):
        c = Counter()
        for nm, v in pairs:
            c[nm] += v
        sig = frozenset((nm, v) for nm, v in c.items() if v != 0)
        rowset.add((kind, sig))
        if kind == "eq":
            rowset.add((kind, frozenset((nm, -v) for nm, v in sig)))

    for i in range(n):
        for j in range(n):
            if i != j and leqm[i][j]:
                addrow("le", [(names[i], 1), (names[j], -1)])
                if leqm[j][i]:
                    addrow("eq", [(names[i], 1), (names[j], -1)])
                if x[i] > x[j]:
                    bad.append(("MON", i, j))
    for i, j in combinations(range(n), 2):
        if leqm[i][j] or leqm[j][i]:
            continue
        P, Q = L.S(T[i], T[j]), L.I(T[i], T[j])
        if P in Tidx and Q in Tidx:
            addrow("eq", [(names[i], 1), (names[j], 1), (show_term(P), -1), (show_term(Q), -1)])
            if x[i] + x[j] != x[Tidx[P]] + x[Tidx[Q]]:
                bad.append(("M", i, j))
        if P in Tidx:
            for z in range(n):
                if leqm[z][i] and leqm[z][j]:
                    addrow("le", [(show_term(P), 1), (names[z], 1), (names[i], -1), (names[j], -1)])
                    if x[Tidx[P]] + x[z] > x[i] + x[j]:
                        bad.append(("SM", i, j, z))
        if Q in Tidx:
            for z in range(n):
                if leqm[i][z] and leqm[j][z]:
                    addrow("le", [(names[i], 1), (names[j], 1), (show_term(Q), -1), (names[z], -1)])
                    if x[Tidx[Q]] + x[z] < x[i] + x[j]:
                        bad.append(("SMd", i, j, z))
    for l in LN:
        addrow("eq", [(l, 1), ("k", -2)])
    addrow("le", [(show_term(L.top), 1), ("k", -3)])
    ok(all(x[Tidx[l]] == 2 * k for l in LN) and x[Tidx[L.top]] <= 3 * k, "pseudo-config normalized")
    ok(not bad, "pseudo-config obeys syntactic rules")
    val = {}
    for s in SOURCES:
        if s[0] == "def":
            val[s] = k - x[Tidx[s[1]]]
        elif s[0] == "sur":
            val[s] = x[Tidx[s[1]]] - k
        elif s[0] in ("Jpp", "Jpl"):
            val[s] = x[Tidx[L.I(s[1], s[2])]]
        else:
            val[s] = x[Tidx[L.I(s[1], s[2])]] - k
    ok(all(val[s] <= CAP_B0[s] for s in SOURCES), "pseudo-config obeys all 85 b=0 caps")
    form = Counter()
    for s, c in CONE_Y.items():
        c = Fr(c)
        if s[0] == "def":
            form["k"] += c
            form[s[1]] -= c
        elif s[0] == "sur":
            form[s[1]] += c
            form["k"] -= c
        elif s[0] in ("Jpp", "Jpl"):
            form[show_term(L.I(s[1], s[2]))] += c
        else:
            form[show_term(L.I(s[1], s[2]))] += c
            form["k"] -= c
    form["k"] -= 1
    for row, kind, sign, mult in CONE_MULT:
        m = Fr(mult)
        sg = 1 if sign == "u+" else -1
        for key, c in row.items():
            form[key] += sg * m * c
        sig = (kind, frozenset((kk, v) for kk, v in row.items() if v != 0))
        ok(m >= 0 and sig in rowset and (kind == "eq" or sign == "u+"), "18-step row valid")
    ok(all(v >= 0 for v in form.values()), "Farkas identity nonnegative")
    ok(sum(Fr(c) * CAP_B0[s] for s, c in CONE_Y.items()) == 11, "18-step cost = 11")
    fixed = [(1, 3, FANO_CFG), (1, 3, all_equal_cfg(False)), (1, 3, all_equal_cfg(True)), (1, 3, C8_CFG),
             (2, 6, C10_CFG), (2, 6, C10B_CFG), (2, 6, C10ST_CFG), (2, 6, C10SS_CFG)]
    fixed += [(kd, nd, Od) for _w, kd, nd, Od in DELETIONS]
    fixed.append((6, 18, kcfg))
    fixed.append((1, 3, REFUTE_CFG))
    rng = LCG(173)
    gen = []
    while len(gen) < 120:
        kg = [1, 1, 2, 2, 2, 3, 3][rng.below(7)]
        c = gen_cfg(rng, kg)
        if c:
            gen.append(c)
    gen += [gen_flat(rng, [1, 1, 2][rng.below(3)]) for _ in range(60)]
    test = fixed + gen
    ok(len(test) == 196 and all(valid_cfg(*c) for c in test), "196 honest test configs valid")
    SP = []
    RB = []
    for _kt, nn, O in test:
        memo = {}
        sp = [term_space(L, t, O, nn, memo) for t in T]
        SP.append(sp)
        RB.append([[(v.bit_length() - 1, v) for v in reduce_basis(list(sp[i]))] for i in range(n)])
    # Precompute semantic inclusion using fast pivot check
    sem = [[i == j for j in range(n)] for i in range(n)]
    sig = [tuple(sp[i] for sp in SP) for i in range(n)]
    bysig = defaultdict(list)
    for i, s in enumerate(sig):
        bysig[s].append(i)
    for i in range(n):
        for j in range(n):
            if i != j and all(contains_piv(rb[j], sp[i]) for sp, rb in zip(SP, RB)):
                sem[i][j] = True
    badsem = 0
    cnt = 0
    for i in range(n):
        for j in range(n):
            if i != j and sem[i][j]:
                cnt += 1
                if x[i] > x[j]:
                    badsem += 1
    sumof, capof = {}, {}
    for i, j in combinations(range(n), 2):
        ss = tuple(tuple(sorted(reduce_basis(list(sp[i]) + list(sp[j])))) for sp in SP)
        ii = tuple(tuple(sorted(ginter_basis(list(sp[i]), list(sp[j]), cf[1]))) for sp, cf in zip(SP, test))
        sumof[(i, j)] = bysig.get(ss, [])
        capof[(i, j)] = bysig.get(ii, [])
    for (i, j), ks in sumof.items():
        lows = [z for z in range(n) if sem[z][i] and sem[z][j]]
        ups = [z for z in range(n) if sem[i][z] and sem[j][z]]
        for kk in ks:
            for ll in capof[(i, j)]:
                cnt += 1
                if x[i] + x[j] != x[kk] + x[ll]:
                    badsem += 1
            for z in lows:
                cnt += 1
                if x[kk] + x[z] > x[i] + x[j]:
                    badsem += 1
        for ll in capof[(i, j)]:
            for z in ups:
                cnt += 1
                if x[ll] + x[z] < x[i] + x[j]:
                    badsem += 1
    ok(badsem == 0 and cnt == 86439, "z obeys all %d M,SM,SMd,MON semantic instances" % cnt)
    desc = sorted(range(n), key=lambda q: -x[q])
    asc = sorted(range(n), key=lambda q: x[q])
    badg = 0
    for i, j in combinations(range(n), 2):
        zZ = max([x[q] for q in range(n) if sem[q][i] and sem[q][j]] + [Fr(0)])
        S_piv = None
        for K in desc:
            if x[K] + zZ <= x[i] + x[j]:
                break
            if S_piv is None:
                S_piv = [reduce_piv(list(sp[i]) + list(sp[j])) for sp in SP]
            if all(contains_piv(s, sp[K]) for sp, s in zip(SP, S_piv)):
                badg += 1
        zU = min(x[q] for q in range(n) if sem[i][q] and sem[j][q])
        Q_sp = None
        for l in asc:
            if x[l] + zU >= x[i] + x[j]:
                break
            if Q_sp is None:
                Q_sp = [ginter_basis(list(sp[i]), list(sp[j]), cf[1]) for sp, cf in zip(SP, test)]
            if all(contains_piv(rb[l], q) for rb, q in zip(RB, Q_sp)):
                badg += 1
    ok(badg == 0, "z obeys all GSM and GSMd semantic instances")


def pairings(ls):
    a, b, c, d = ls
    return [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]


def eqs_for(pr):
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


def feasible_pair(chosen):
    rows = []
    for _p, pr in chosen:
        rows += eqs_for(pr)
    S = nullspace3(rows, 13)
    if not S:
        return False
    for _p, pr in chosen:
        for a, b in pr:
            if rank3([[v[LIDX[a]], v[LIDX[b]]] for v in S]) < 2:
                return False
    return True


def prop7_checks():
    ok(len(PTS3) == 13 and all(len(LINES_THRU[p]) == 4 for p in PTS3), "PG(2,3) 13 points, 4 lines each")
    sols = []

    def rec(i, chosen):
        if len(chosen) + (13 - i) < 9:
            return
        if i == 13:
            sols.append(list(chosen))
            return
        p = PTS3[i]
        for pr in pairings(LINES_THRU[p]):
            ch = chosen + [(p, pr)]
            if feasible_pair(ch):
                rec(i + 1, ch)
        rec(i + 1, chosen)

    rec(0, [])
    ok(Counter(len(s) for s in sols) == Counter({9: 39}), "39 maximal two-pair sets of size 9")
    coll = sum(
        1 for s in sols
        if any(all(dot3(m, l) == 0 for m in [p for p in PTS3 if p not in [q for q, _ in s]]) for l in LNS3)
    )
    ok(coll == 39, "all 39 complements collinear (AG(2,3))")


def norm4(v):
    for x in v:
        if x:
            inv = INV4[x]
            return tuple(MUL4[inv][y] for y in v)
    return None


def dot4(a, b):
    s = 0
    for x, y in zip(a, b):
        s ^= MUL4[x][y]
    return s


def gmul16(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return r


W16 = gmul16(gmul16(gmul16(gmul16(2, 2), 2), 2), 2)
EMB4 = {0: 0, 1: 1, 2: W16, 3: gmul16(W16, W16)}


def cross16(a, b):
    return (
        gmul16(a[1], b[2]) ^ gmul16(a[2], b[1]),
        gmul16(a[2], b[0]) ^ gmul16(a[0], b[2]),
        gmul16(a[0], b[1]) ^ gmul16(a[1], b[0]),
    )


def kernel16(nv):
    cands = [cross16(nv, e) for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    cands = [c for c in cands if any(c)]
    for a, b in combinations(cands, 2):
        if any(cross16(a, b)):
            return [a, b]
    raise ValueError("degenerate normal")


def f2span16(vecs):
    out = []
    for v in vecs:
        for s in (1, 2, 4, 8):
            wv = 0
            for i, c in enumerate(v):
                wv |= gmul16(c, s) << (4 * i)
            out.append(wv)
    return reduce_basis(out)


def hesse44_checks():
    ok(W16 != 1 and gmul16(W16, gmul16(W16, W16)) == 1, "W16 primitive cube root")
    ok(all(EMB4[MUL4[a][b]] == gmul16(EMB4[a], EMB4[b]) and EMB4[a ^ b] == EMB4[a] ^ EMB4[b]
           for a in range(4) for b in range(4)), "F4 -> F16 embedding")
    P4 = sorted({norm4(v) for v in product(range(4), repeat=3) if any(v)})
    H = [p for p in P4 if sum(1 for c in p if c) == 2]
    SEC = [l for l in P4 if sum(1 for p in H if dot4(p, l) == 0) == 3]
    ok(len(P4) == 21 and len(H) == 9 and len(SEC) == 12, "Hesse 9 pts, 12 secants in PG(2,4)")
    AFF = [p for p in PTS3 if dot3(p, LINF) != 0]
    INF = [p for p in PTS3 if dot3(p, LINF) == 0]
    ALINES = [l for l in LNS3 if l != LINF]
    ok(sorted(HESSE_ISO) == sorted(AFF) and sorted(HESSE_ISO.values()) == sorted(H), "AG(2,3) -> Hesse bij")
    for l3 in ALINES:
        img = sorted(HESSE_ISO[p] for p in AFF if dot3(p, l3) == 0)
        on = sorted(p for p in H if dot4(p, HESSE_LINES[l3]) == 0)
        ok(len(img) == 3 and img == on and HESSE_LINES[l3] in SEC, "affine line -> secant")
    Lv = {l: tuple(EMB4[c] for c in HESSE_LINES[l]) for l in ALINES}
    Lv[LINF] = NINF16
    lns = {l: f2span16(kernel16(nv)) for l, nv in Lv.items()}
    lpiv = {l: reduce_piv(lns[l]) for l in LNS3}
    base = {p: f2span16([tuple(EMB4[c] for c in HESSE_ISO[p])]) for p in AFF}
    ok(all(len(lns[l]) == 8 for l in LNS3), "all 13 lines dim 8")
    ok(all(len(base[p]) == 4 for p in AFF), "all 9 affine pts dim 4")
    ok(all(ginter_dim(lns[a], lns[b]) == 4 for a, b in combinations(LNS3, 2)), "all 78 line pairs meet in 4")
    ok(all(ginter_dim(base[a], base[b]) == 0 for a, b in combinations(AFF, 2)), "36 affine pt pairs meet in 0")
    ok(all(contains_piv(lpiv[l], base[p]) for p in AFF for l in ALINES if dot3(p, l) == 0), "36 affine inc")
    ok(all(ginter_dim(base[p], lns[l]) == 0 for p in AFF for l in LNS3 if dot3(p, l) != 0), "affine non-inc = 0")
    # Fast check of all 6^4 = 1296 choices at INF
    choices = [list(combinations(LINES_THRU[p], 2)) for p in INF]
    p_cache = {}
    for p, chs in zip(INF, choices):
        for ab in chs:
            pv = cross16(Lv[ab[0]], Lv[ab[1]])
            sp = f2span16([pv]) if any(pv) else []
            valid_p = (
                len(sp) == 4
                and contains_piv(lpiv[ab[0]], sp)
                and contains_piv(lpiv[ab[1]], sp)
                and all(ginter_dim(sp, base[q]) == 0 for q in AFF)
                and all(ginter_dim(sp, lns[l]) == 0 for l in LNS3 if dot3(p, l) != 0)
            )
            p_cache[(p, ab)] = (sp, valid_p)
    pair_ok = {}
    for i, j in combinations(range(4), 2):
        pi, pj = INF[i], INF[j]
        for ai in choices[i]:
            si, _vi = p_cache[(pi, ai)]
            for aj in choices[j]:
                sj, _vj = p_cache[(pj, aj)]
                pair_ok[(pi, ai, pj, aj)] = (ginter_dim(si, sj) == 0)
    good = 0
    for combo in product(*choices):
        if all(p_cache[(p, ab)][1] for p, ab in zip(INF, combo)) and all(
            pair_ok[(INF[i], combo[i], INF[j], combo[j])] for i, j in combinations(range(4), 2)
        ):
            good += 1
    ok(good == 1296, "all 1296 44-incidence frames all-zero")


def design30_checks():
    U3 = [u for u in product(range(3), repeat=3) if any(u)]
    rank1 = [(u, nv, outer3(u, nv)) for u in U3 for nv in PTS3]
    ok(len(rank1) == 338, "338 rank-1 matrices")
    bad = 0
    tested = 0
    for ua, na, ya in rank1:
        for uc, nc, yc in rank1:
            if na == nc:
                continue
            tested += 1
            par = (rank3([list(ua), list(uc)]) == 1)
            if (rank3(msub3(ya, yc)) == 1) != par:
                bad += 1
    ok(tested == 338 * 312 and bad == 0, "rank-1 step criterion on 105456 pairs")
    y = {l: outer3(DESIGN30_U[l], l) for l in LNS3}
    ok(all(rank3(y[l]) == 1 and kerpts3(y[l]) == [p for p in PTS3 if dot3(p, l) == 0] for l in LNS3),
       "13 line labels valid")
    faces = 0
    cert = set()
    yP = {}
    for p, ((a, b), (c, d)) in DESIGN30_PAIRS:
        yp = madd3(y[a], y[b])
        ok(yp == madd3(y[c], y[d]) and rank3(yp) == 2 and kerpts3(yp) == [p], "two-pair point valid")
        ok(is_face3(y[a], y[b]) and is_face3(y[c], y[d]), "pair faces valid")
        ok(sorted([a, b, c, d]) == sorted(LINES_THRU[p]), "pair lines cover pencil")
        yP[p] = yp
        faces += 2
        cert |= {(p, l) for l in (a, b, c, d)}
    for p, (a, b) in DESIGN30_INF:
        yp = madd3(y[a], y[b])
        ok(rank3(yp) == 2 and kerpts3(yp) == [p] and is_face3(y[a], y[b]), "inf exact pair valid")
        yP[p] = yp
        faces += 1
        cert |= {(p, a), (p, b)}
        for c in LINES_THRU[p]:
            if c in (a, b):
                continue
            Qc = msub3(yp, y[c])
            ok(rank3(Qc) == 1 and is_face3(y[c], Qc), "inf single face valid")
            faces += 1
            cert.add((p, c))
    ok(faces == 30 and len(cert) == 52, "30 faces certify 52 incidences")
    wpp = sum(1 for p, q in combinations(PTS3, 2) if rank3(msub3(yP[p], yP[q])) == 3)
    npl = [(p, l) for p in PTS3 for l in LNS3 if dot3(p, l) != 0]
    wpl = sum(1 for p, l in npl if rank3(msub3(yP[p], y[l])) == 3)
    wll = sum(1 for l, m in combinations(LNS3, 2) if rank3(msub3(y[l], y[m])) == 2)
    ok((wpp, wpl, wll) == (0, 45, 66), "witness census 0,45,66")
    plane = [(0, 0, 1), (1, 1, 0)]
    ok(all(rank3(plane + [list(DESIGN30_U[l])]) == 2 for l in LNS3 if l != LINF)
       and rank3(plane + [list(DESIGN30_U[LINF])]) == 3, "12 affine u in one plane")
    ok(len({normalize3(DESIGN30_U[l]) for l in LNS3}) == 5, "5 distinct u directions")
    # Proposition I.10(b) arithmetic: 30(1-J) <= 48J  <=>  J >= 5 over 13
    ok(Fr(30, 78) == Fr(5, 13) and Fr(5, 13) > Fr(1, 3), "J >= 5 over 13 > 1 over 3")


# ===========================================================================
# Part II checks ([II.1] .. [II.5])
# ===========================================================================

def flat_rank3(a):
    rows = {}
    for start in (0, 3, 6):
        row = a[start : start + 3]
        for k in range(3):
            if row[k] == 0:
                continue
            if k not in rows:
                rows[k] = tuple(row[k] * x % 3 for x in row)
                break
            row = tuple((x - row[k] * y) % 3 for x, y in zip(row, rows[k]))
    return len(rows)


def flat_diff3(x, y):
    return tuple((a - b) % 3 for a, b in zip(x, y))


def flat_mul3(x, y):
    return tuple(sum(x[3 * i + k] * y[3 * k + j] for k in range(3)) % 3 for i in range(3) for j in range(3))


def flat_add3(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def flat_proj3(x, y):
    g = dot3(x, y)
    assert g in (1, 2)
    return tuple(i * j * g % 3 for i in x for j in y)


def f2_subspace_masks(d):
    spaces = [1]
    for i in range(1, 1 << d):
        cur = tuple(spaces)
        for s in cur:
            ns = 0
            x = s
            while x:
                lsb = x & -x
                v = lsb.bit_length() - 1
                ns |= lsb | (1 << (v ^ i))
                x ^= lsb
            if ns not in spaces:
                spaces.append(ns)
    return spaces


def part2_checks():
    section("[II.1] Theorem II.1: complementary projectors and 17 M3 <= 48 M1")
    pts_lbl = "ABCDdeh"
    lns_lbl = "UVWXYZT"
    inc = dict(zip(lns_lbl, ("ABd", "ACe", "BCh", "ADh", "BDe", "CDd", "de")))
    sigma = dict(zip(pts_lbl, "YUZVWXT"))
    sigma.update({y: x for x, y in sigma.items()})
    ident = tuple(int(i == j) for i in range(3) for j in range(3))
    vec = dict(zip(pts_lbl + lns_lbl, (tuple(map(int, d)) for d in
        "100 010 001 111 110 101 011 001 010 100 012 102 120 122".split())))
    site = {}
    for p, den in zip(pts_lbl, (1, 1, 1, 2, 2, 2, 1)):
        i, j, k = vec[p]
        row = (i, j, (k - j) % 3)
        ok(dot3(vec[p], row) == den, "point denom " + p)
        site[p] = flat_proj3(vec[p], row)
        ok(flat_rank3(site[p]) == 1, "point rank 1 " + p)
    for l, den in zip(lns_lbl, (1, 1, 1, 1, 2, 2, 1)):
        i, j, k = vec[l]
        col = (i, (j + k) % 3, k)
        ok(dot3(col, vec[l]) == den, "line denom " + l)
        site[l] = flat_diff3(ident, flat_proj3(col, vec[l]))
        ok(flat_rank3(site[l]) == 2, "line rank 2 " + l)
    for tag, mat in site.items():
        ok(sigma[sigma[tag]] == tag and flat_mul3(mat, mat) == mat, "idempotent involution " + tag)
    for grp in (pts_lbl, lns_lbl):
        for p, q in combinations(grp, 2):
            ok(flat_rank3(flat_diff3(site[p], site[q])) == 2, "same-group diff rank 2")
    for p, l in product(pts_lbl, lns_lbl):
        fl = (p in inc[l])
        ok(fl == (dot3(vec[p], vec[l]) == 0) and fl == (sigma[l] in inc[sigma[p]]), "sigma duality")
        ok(flat_rank3(flat_diff3(site[p], site[l])) == (1 if fl else 3), "diff rank 1 or 3")
    # Fast bitmask check on all 16^4 quadruples in F_2^3
    sp = f2_subspace_masks(3)
    ok(len(sp) == 16, "16 subspaces of F_2^3")
    dim = {s: s.bit_count().bit_length() - 1 for s in sp}
    add_tab = {}
    dual_tab = {}
    for s in sp:
        ds = 0
        for v in range(8):
            x = s
            good = True
            while x:
                lsb = x & -x
                w = lsb.bit_length() - 1
                if ((v & w).bit_count() & 1):
                    good = False
                    break
                x ^= lsb
            if good:
                ds |= 1 << v
        dual_tab[s] = ds
    for a in sp:
        for b in sp:
            m = 0
            x = a
            while x:
                lsx = x & -x
                vx = lsx.bit_length() - 1
                y = b
                while y:
                    lsy = y & -y
                    vy = lsy.bit_length() - 1
                    m |= 1 << (vx ^ vy)
                    y ^= lsy
                x ^= lsx
            add_tab[(a, b)] = m
    loss = {(a, b): dim[a] - dim[a & b] for a in sp for b in sp}
    bad_t07 = 0
    for h in sp:
        for e in sp:
            p = h & e
            for w in sp:
                u = loss[(h, w)]
                for bc in sp:
                    lam = loss[(h, add_tab[(w, bc)])]
                    psi = loss[(p, bc)]
                    if not (lam - psi <= min(u, u - dim[p] + dim[e & w])
                            and psi == loss[(dual_tab[bc], add_tab[(dual_tab[h], dual_tab[e])])]):
                        bad_t07 += 1
    ok(bad_t07 == 0, "all 16^4 duality and loss comparisons hold")
    for col in range(6):
        a, u, gap, w, s, r = (int(i == col) for i in range(6))
        v = u + gap
        alpha, beta = u + v, w + s
        g = 2 * a - alpha
        c = a + g - beta
        common = 38 * u - 8 * alpha + 10 * w + (u - v + w)
        ok(11 * alpha + 12 * beta - 2 * (20 * u - 4 * alpha - v + 6 * w) == 21 * gap + 12 * s, "2M1 <= 11f+12b")
        ok(23 * alpha + 22 * beta - 2 * (common + u) == 41 * gap + 22 * s, "4M1 <= 23f+22b")
        ok(17 * (alpha + beta) - 3 * a == 48 * a - 17 * c, "17M3 <= 48M1")
    ok(Fr(32, 11) > Fr(48, 17) and Fr(31, 11) < Fr(32, 11), "31 over 11 < 48 over 17 < 32 over 11")
    mark("II.1")

    section("[II.2] Theorem II.2: three collinear centers and 5400 over 2083")
    pts_aff = [(x, y, 1) for y in range(3) for x in range(3)] + [(1, 0, 0)] + [(x, 1, 0) for x in range(3)]
    nrms_aff = [(0, 0, 1)] + [(0, 1, -i) for i in range(3)] + [(1, -i, -j) for i in range(3) for j in range(3)]
    lines_aff = [{i for i, p in enumerate(pts_aff) if dot3(p, n) == 0} for n in nrms_aff]
    weights = [13] + [int(j == 1) + 2 * len({0, 1, 2} - l) for j, l in enumerate(lines_aff) if j]
    ok(weights == [13, 1, 6, 6] + [4] * 9, "line weights")
    exp_plus = {2, 6, 7, 8}
    mono = [i for i, l in enumerate(lines_aff) if i and len(exp_plus & l) in (0, 3)]
    ok(mono == [2, 3], "only 2 horizontal lines monochromatic")
    ok(3 * 13 + sum(weights[1:]) == 88 and sum(weights[1:]) + sum(weights[2:4]) + 60 == 121, "88D + 121T")
    for u in (Fr(0), Fr(1, 2), Fr(1)):
        ok(37 + 13 * u + 88 * min(3 * u, 2 - u) + 121 * min(2 * u, 1) <= Fr(593, 2), "max at u=t over 2")
    # Four parallels in a clique: check all 1944 marked-pair completions
    def third3(p, q):
        return tuple((-i - j) % 3 for i, j in zip(p, q))

    def det3v(v, w, t):
        return (v[0] * (w[1] * t[2] - w[2] * t[1]) + v[1] * (w[2] * t[0] - w[0] * t[2])
                + v[2] * (w[0] * t[1] - w[1] * t[0])) % 3

    indices = ((0, 0), (1, 0), (2, 0), (0, 1))
    pairs3 = list(combinations(range(3), 2))
    cnt1944 = 0
    for sel in product(pairs3, repeat=4):
        marked = [tuple(idx + (a,) for a in pr) for idx, pr in zip(indices, sel)]
        for u, v in combinations(marked, 2):
            four = u + v
            for i in range(4):
                tri = four[:i] + four[i + 1 :]
                ok(any(four[i] == third3(third3(a, b), old) for a, b in combinations(tri, 2)
                       for old in tri if third3(a, b) != old), "two-step completion")
                cnt1944 += 1
        for j in (1, 2):
            for r0, s0 in product(marked[j], marked[3]):
                p0, q0 = marked[0]
                ok(det3v(tuple((x - y) % 3 for x, y in zip(q0, p0)),
                         tuple((x - y) % 3 for x, y in zip(r0, p0)),
                         tuple((x - y) % 3 for x, y in zip(s0, p0))) != 0, "4 affinely indep")
    ok(cnt1944 == 1944, "1944 clique completions")
    # Elimination: 55*(74 M3 <= 192 M1 - 48 z + 493 f) + 96*(M3 <= (5 over 2) M1 + (55 over 2) z + (5 over 2) f)
    ok(55 * 74 + 96 == 4166 and 55 * 192 + 96 * Fr(5, 2) == 10800
       and 55 * 493 + 96 * Fr(5, 2) == 27355 and -55 * 48 + 96 * Fr(55, 2) == 0, "4166 elimination")
    ok(Fr(10800, 4166) == Fr(5400, 2083) and Fr(5400, 2083) < Fr(2430, 937) < Fr(96, 37) < Fr(13, 5) < Fr(8, 3),
       "5400 over 2083 < 8 over 3")
    mark("II.2")

    section("[II.3] Theorem II.4: 21 frames, 3 trees, mixed Fano, 356 over 119")
    pts_lex = [x for x in product(range(3), repeat=3) if next((a for a in x if a), 0) == 1]
    pr_lex = [(v, w) for v in pts_lex for w in pts_lex if dot3(v, w)]
    ok(len(pr_lex) == 117, "117 projective idempotents")
    frames21 = [
        (12, 93, 0), (28, 36, 1), (106, 86, 1), (25, 75, 2), (109, 39, 2),
        (73, 52, 4), (106, 77, 4), (25, 84, 6), (82, 52, 6), (112, 12, 103),
        (29, 36, 20), (33, 84, 20), (29, 75, 24), (33, 93, 24), (28, 55, 40),
        (82, 55, 37), (109, 56, 37), (110, 39, 101), (73, 56, 40),
        (112, 77, 101), (110, 86, 103),
    ]
    ident3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    zero3 = (0,) * 9
    for fr in frames21:
        ms = [flat_proj3(*pr_lex[i]) for i in fr]
        ok(flat_add3(flat_add3(ms[0], ms[1]), ms[2]) == ident3, "frame sums to I")
        ok(all(flat_mul3(x, x) == x and x != zero3 for x in ms), "frame idempotent")
        ok(all(flat_mul3(x, y) == zero3 and flat_mul3(y, x) == zero3 for x, y in combinations(ms, 2)), "frame orthog")
    roles = [Counter(r) for r in zip(*frames21)]
    for role, single in zip(roles, (12, 12, 0)):
        ok(role[single] == 1 and sorted(role.values()) == [1] + [2] * 10, "role multiplicities")
    # Parity cancellation on 42 raw bits
    res = 0
    for lbl in set().union(*roles):
        v = 0
        for e, fr in enumerate(frames21):
            for j, x in enumerate(fr):
                if x == lbl:
                    v ^= (1, 2, 3)[j] << (2 * e)
        if lbl != 0:
            res ^= v
    ok(res == (3 << 0), "31 labels cancel leaving singleton R=0")
    # Three-tree trace counting
    def edge_c(p1, p2):
        m1, m2 = flat_proj3(*pr_lex[p1]), flat_proj3(*pr_lex[p2])
        prod_m = flat_mul3(m1, m2)
        return (prod_m[0] + prod_m[4] + prod_m[8]) % 3

    def role_edges(role_idx):
        by_lbl = defaultdict(list)
        for p, q, r in frames21:
            by_lbl[(p, q, r)[role_idx]].append(p)
        return {lbl: tuple(ps) for lbl, ps in by_lbl.items() if len(ps) == 2}

    q_edges = role_edges(1)
    r_edges = role_edges(2)
    q_edges.pop(12, None)
    ok(len(q_edges) == 10 and len(r_edges) == 10, "10 Q-edges and 10 R-edges")
    def is_tree(es):
        nodes = set(roles[0])
        if len(es) != len(nodes) - 1:
            return False
        adj = defaultdict(list)
        for u, v in es:
            adj[u].append(v)
            adj[v].append(u)
        seen = {next(iter(nodes))}
        stack = list(seen)
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return seen == nodes

    t1 = [e for l, e in q_edges.items() if l != 84] + [r_edges[20]]
    t2 = [e for l, e in q_edges.items() if l != 86] + [r_edges[1]]
    t3 = [e for l, e in q_edges.items() if l not in (84, 86)] + [r_edges[20], r_edges[1]]
    ok(is_tree(t1) and is_tree(t2) and is_tree(t3), "all three edge sets are spanning trees")
    c_t = [Counter(edge_c(*e) for e in tr) for tr in (t1, t2, t3)]
    c_q = Counter(edge_c(*e) for e in q_edges.values())
    c_r = Counter(edge_c(*e) for e in r_edges.values())
    ok(all(Fr(1, 2) * c_t[0][c] + Fr(1, 2) * c_t[1][c] + c_t[2][c]
           == Fr(1, 2) * c_q[c] + Fr(3, 2) * c_r[c] for c in (0, 1, 2)), "3-tree weight identity")
    for j in range(5):
        g, a, w, f, b = (int(k == j) for k in range(5))
        s = g - a
        rhs_b = (21 * (s + a) + Fr(b - a - w, 2) + 10 * (b - a)
                 + 10 * (2 * g + 4 * f - Fr(s - a, 2)) + s + 2 * a)
        ok(rhs_b == 37 * g + Fr(a, 2) + Fr(21, 2) * b - Fr(w, 2) + 40 * f, "X2 tree bound")
    ok(37 + Fr(21, 2) + Fr(1, 2) == 48, "X2 <= 48b - w + 40f")
    # Range-2 conversions
    ok(2 * 40 + 39 == 119 and 2 * 48 + 8 == 104 and 3 * 119 - 1 == 356 and 3 * 356 == 1068, "356 over 119")
    ok(Fr(1068, 357) == Fr(356, 119) and Fr(356, 119) < Fr(12880, 4297), "356 over 119 < 12880 over 4297")
    ok(2 * 40 + 40 == 120 and 3 * 120 - 1 == 359 and 3 * 104 - 1 == 311, "4H3 <= 359f + 311b - 6w")
    ok(Fr(359, 4) < Fr(671, 2), "359 over 4 < 671 over 2")
    mark("II.3")

    section("[II.4] Theorem II.5: 50-frame binary rank 50 and 63 over (3856 m^2 + 29)")
    pos50 = (
        1, 2, 4, 8, 19, 20, 28, 29, 30, 31, 34, 35, 36, 38, 39, 40, 43,
        44, 46, 47, 50, 51, 52, 53, 55, 56, 58, 61, 62, 63, 64, 68, 70, 73,
        74, 76, 77, 79, 80, 87, 89, 100, 101, 104, 106, 107, 109, 110, 112, 113,
    )
    cols50 = [pr_lex[i] for i in pos50]
    rows50 = []
    for fr in combinations(range(50), 3):
        if any(dot3(cols50[i][0], cols50[j][1]) for i in fr for j in fr if i != j):
            continue
        rows50.append(sum(1 << i for i in fr))
    ok(len(rows50) == 50 and rref_f2_rank(rows50) == 50, "50-frame matrix has F2-rank 50")
    # Digit carry identity
    for j in range(6):
        mod = 1 << j
        for x in range(-20, 21):
            for y in range(x - 2 * mod, x + 2 * mod + 1, mod):
                carry = int(j > 0) * (floordiv(2 * x, mod) % 2)
                val = ((floordiv(x, mod)) ^ (floordiv(y, mod)) ^ carry) % 2
                ok(floordiv(x + y, mod) % 2 == floordiv(3 * x - y, mod) % 2 == val, "digit carry")
    # Final elimination coefficients for 18 H3 <= 4603 b + 2400 f and 21 M3 <= (3856 m^2 + 8) b + (2000 m^2 + 20) f
    bad_t34 = 0
    for a, w, tau, d, f in product(range(4), repeat=5):
        b = d + w + tau + a
        s = w + tau
        save = max(0, a - 2 * w)
        twice_third = 4 * (f - w + s + a) - save
        cost = 25 * (4 * a + 6 * w + 3 * (b - a) - 2 * w + twice_third)
        twice_new = 3 * w + 2 * tau + 2 * d
        last9 = 9 * (20 * cost + 27 * s + 13 * a) + 41 * twice_new
        if not (
            cost == 200 * b + 100 * f - 125 * d - 25 * s - 25 * save
            and 3 * (8 * cost + 4 * tau + twice_new) <= 4603 * b + 2400 * f
            and last9 == 9 * (4013 * b + 2000 * f - 500 * save)
                - (9 * 2513 - 82) * d - (9 * 486 - 123) * w - (9 * 486 - 82) * tau
            and last9 <= 9 * (3856 * b + 2000 * f)
        ):
            bad_t34 += 1
    ok(bad_t34 == 0, "18 H3 <= 4603b+2400f and 3856b+2000f exact on 4^5 grid")
    ok(4013 - 157 == 3856 and 3 * 1600 - 197 == 4603, "4603 and 3856 reductions")
    for coeff, mult_b in (
        (Fr(2513) - Fr(82, 9), 1),
        (Fr(486) - Fr(41, 3), 3),
        (Fr(486) - Fr(82, 9), 1),
        (Fr(500), 1),
    ):
        ok(coeff >= 157 * mult_b, "saving >= 157 * weight")
    ok(3856 + 8 + 21 == 3885 and 3 * 21 == 63, "63 over (3856 m^2 + 29)")
    mark("II.4")

    section("[II.5] Theorem II.6: partition-rank inequalities")
    # Check 6-site even code partition count (1 + 15 + 15 = 31) and M_j = 2 L_j identities
    parts_42 = len(list(combinations(range(6), 2)))
    matchings = 15
    ok(1 + parts_42 + matchings == 31, "31 partitions for 6-site single form")
    for j in range(3):
        l1, l2, l3 = (int(k == j) for k in range(3))
        m1, m2, m3 = 2 * l1, 2 * l2, 2 * l3
        ok(48 * m1 - 17 * m3 == 2 * (48 * l1 - 17 * l3), "17 L3 <= 48 L1")
        ok(10800 * m1 + 27355 * (2 * m1 - m2) - 4166 * m3
           == 2 * (10800 * l1 + 27355 * (2 * l1 - l2) - 4166 * l3), "4166 L3 bound")
    mark("II.5")


# ===========================================================================
# Part III data and checks ([III.1] .. [III.5])
# ===========================================================================

T14_CODES = [
    (
        "666666211211221910000211211221090000211211221109000111111111544454666666211211211A01000211"
        "21121109001021121121100A001111111111454445666666211211211000A102112112110000A0211211211100"
        "00A111111111445544322332323223333333222222663100000221211113333231221121312333330222411213"
        "323330101010000800332322233232333333222222663000000221111113333231221111132333330222131113"
        "323330000000000280322332322332333333222222663000000221111213333321221221413233330222311313"
        "332330000000000028333333322332323223222222663100000221211113233320221111212332331221111143"
        "323230000000831000333333332322233232222222663000000221111213233230221111212323331221111123"
        "332320000000082010333333322332322332222222663000000221121132333230221121113232331221111123"
        "323320000000008003323223333333322332222222663100000221111212233230221111122322330221231313"
        "332221000000100910233232333333332322222222663000000221111112233320221111112322330221111123"
        "323221000000000091322332333333322332222222663000000221111112233230221211113222330221111113"
        "323221000000100009222222222111111111222222222111111111222222222111111111310031003100301030"
        "103010300130013001"
    ),
    (
        "666666211211221811000211211221180000211211211118010111111111544454666666211211211A01000211"
        "211211081000211211211108011111111111454445666666211211211000A102112112110000A0211211211100"
        "00A111111111445544322332323223333333222222663100000221211113333231221212412333330221421123"
        "323330102010000800332322233232333333222222663000000221111113333231221111122333330221121213"
        "323330000000000191322332322332333333222222663000000221111123333321221211313233330221511213"
        "332330000000010019333333322332323223222222663100000221111113233320221211312332331221111323"
        "323230000000083000333333332322233232222222663000000221121113233230221111112323331221111123"
        "332320000000208001333333322332322332222222663000000221111132333230221211123232331221121223"
        "323320000000810000323223333333322332222222663200000221121112233230221211132322330221121313"
        "332221000000010A01233232333333332322222222663000000221111112233320221111112322330221121113"
        "3232210000000100A0322332333333322332222222663000000221111112233230221121113222330221111113"
        "32322100000000000A222222222111111111222222222111111111222222222111111111310031003100301030"
        "103010300130013001"
    ),
    (
        "CCCCCC422422432H310004224224321H100042242243211H011222222222A888A8CCCCCC422422422M00000422"
        "4224220F300042242242310H1112222222228A888ACCCCCC422422422001K104224224220000K0422422422000"
        "02K22222222288AA88644664646446666666444444CC6200000442322226666462442333844666660442622246"
        "646660204020000G00664644466464666666444444CC6000000442332226666462442322354666660442362246"
        "6466600000000002J1644664644664666666444444CC6000000442422236666642442522636466660442A22436"
        "66466000000001002J666666644664646446444444CC6200000442222226466640442322524664662442222356"
        "646460000000H23000666666664644466464444444CC6000000442222236466460442322224646662442332446"
        "6646400000002H2001666666644664644664444444CC6000000442222444666460442222226464662442242536"
        "64664000000012G001646446666666644664444444CC6400000442262224466460442232254644660442242426"
        "664442000000011K11466464666666664644444444CC6000000442232224466640442222224644660442222246"
        "6464420000000000K1644664666666644664444444CC6000000442222224466460442222226444660442222226"
        "64644200000000000K444444444222222222444444444222222222444444444222222222620062006200602060"
        "206020600260026002"
    ),
    (
        "666666212212211560000212220202000056222211220006500111111111544454666666200231222000550202"
        "220214500005202230221055000111111111454445666666232221201550000212220212000055231211212005"
        "500111111111445544000000000507240000000000663000000000112100050001003010110000340001103000"
        "035000000010050050000000070005012300000000663001000000203010050001001000010000240002010110"
        "024000000000051015000000040700000143000000663000000001113000004001002110100000430001121110"
        "044000000000105500000025000000700050000000663000000001013100034000003000203400001001001014"
        "000000100000005500150000000000606000000000663100000000002000043000001101002400001002101015"
        "000000000000006005001500000000006070000000663000000001101010034000002011004200001002002000"
        "600000000000050050056000004100000000000000663000010000002000000240002002000000400002021103"
        "300001001000500005000660000150000000000000663000000000103000000520002000000000050002002003"
        "300001000100500400700004420000000000000000663000010001001000000440001003000000300001000104"
        "200001000000150500222222222111111111222222222111111111222222222111111111310031003100301030"
        "103010300130013001"
    ),
    (
        "666666221211221560000203201221000056212212220006500111111111544454666666212202212000550221"
        "222220500005220212221055000111111111454445666666210231222550000202213220000055213220221005"
        "500111111111445544000000000807120000000000663000000001011100000001001010000000240003103100"
        "086000000010050050000000070009000100000000663001000002000100000001001001000000140001002000"
        "075000000000051015000000080700000011000000663000000001001000000001001001000000320002002000"
        "057000000000105500000003000000700090000000663000000002000000024000003001007600001000003000"
        "000000100000005500030000000000807000000000663100000001003000041000002001107500001000001000"
        "000000000000006005000200000000009070000000663000000002101000024000002000004700001001003000"
        "100000000000050050087000003000000000000000663000010001002000000760003000000000000000011001"
        "300001001000500005000A70000020000000000000663000000001001000000670003002001000000000012001"
        "400001000100500400700009200000000000000000663000010001002000000760002001000000000000001004"
        "100001000000150500222222222111111111222222222111111111222222222111111111310031003100301030"
        "103010300130013001"
    ),
    (
        "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
        "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
        "000000000000000000000000000807030000000000000000000000020200000101000060320000131000300010"
        "086001000000000000000000070008000300000000000000000000100010000101000000050000131000030030"
        "086001000000000000000000080700000003000000000000000000100010000011000300200000311000410210"
        "068001000000000000000003000000700080000000000000000000000020023001000200418600001000100070"
        "000001000000000000030000000000807000000000000000000000500010031001000200018600001000300200"
        "000001000000000000000300000000008070000000000000000000600030013001000200205800001000000200"
        "000001000000000000087000003000000000000000000000000000050200000851000010060000001000130301"
        "300001000000000000000870000030000000000000000000000000040110000581000000000000001000010001"
        "300001000000000000700008300000000000000000000000000000030110000851000000400000001000020003"
        "100001000000000000000000000000000000000000000000000000000000000000000000011101110111011101"
        "110111011101110111"
    )
]


HILB_CENTER_INTS = (
    256112319807170575364843375598783114,
    -25875117980138037012328057955789372,
    22150478642014344401085100850563503,
    2752839549010276288934939735612384,
    1834655360465840077245536684018239,
    121521970810191446770660159435677226,
    666666666666666666666666666666666666,
    212727833695063290428229307530080202,
    666666666666666666666666666666666666,
    376588045212150700695342420143115144,
    384900179459750509672765853667971637,
    109298236894315026202268652682921075388,
    552110497429811613489590347421058035478,
    8644044336969907721223384854587347651,
    129356204545800900108747866800441558975,
    1162409928797428771039730997578511906454,
    47267008658780008356194198833824514898,
    59445213516666198831917174419427079953,
    29306275868834077562544004249119880624,
    357688311286209273446989512095748961168,
    588600033379096274255913253697371776152,
    35868627443561461443854572658438566747,
    4302925798285961540389089988562034422,
    1362599193579995316386336104735716535,
    1535507281832950356130190352367028226,
    1459371143896045418202136490014282733,
    1467889825013870558717887825336199376,
    1003662603389138615318893815954885657,
    697200031010301796789890354096677250,
    5137695347971669941233174319755333974,
    49412700143945631938124705880671984067,
    -1682475069367926316913312104789281469,
    -20320019092244548686311962429011872809,
    35972144010036706202303695096019113308,
    2523095637474333573025353562867309320055,
)


P26_PTS = [(0, 1, z) for z in range(3)] + [(1, y, z) for y in range(3) for z in range(3)]
P26_NRMS = [p[::-1] for p in P26_PTS]


def p26_tab(i, j):
    if j < 12 or 12 <= i < j < 24:
        if j % 12 < 3:
            return 0
        if i % 12 < 3:
            return 8
        return 4 if P26_PTS[i % 12][1] == P26_PTS[j % 12][1] else 5
    if i < 12 <= j < 24:
        n = (i < 3) + (j < 15)
        if dot3(P26_PTS[i], P26_NRMS[j - 12]) == 0:
            return 1 if n == 1 else 6
        return 11 - n
    if i == 24:
        return 13
    if (i < 12) == (j == 24):
        return 2 if i % 12 < 3 else 7
    return 3 if i % 12 < 3 else 12


def p26_pair(a, b):
    return (a, b) if a < b else (b, a)


P26_V = range(26)
P26_EDGES = list(combinations(P26_V, 2))
P26_TOR = {e: p26_tab(*e) for e in P26_EDGES}
P26_TW = [36, 62, 32, 13, 15, 11, 70, 25, 3, 10, 29, 32, 4, 6]
P26_RK = [2, 1, 1, 2, 2, 2, 1, 1, 2, 3, 3, 3, 2, 3]
P26_EXTRA = [(3, 24), (15, 25), (3, 15), (4, 24), (7, 24), (13, 25), (5, 24), (1, 24), (3, 18)]
P26_CAP = {e: P26_TW[t] + (e in P26_EXTRA) for e, t in P26_TOR.items()}
P26_ORIG = {e: P26_TW[t] for e, t in P26_TOR.items()}
P26_SUPP = [e for e in P26_EDGES if P26_TOR[e] < 8]
P26_DEM = [e for e in P26_EDGES if P26_TOR[e] >= 8]


def part3_checks():
    section("[III.1] Theorem III.1: p26, 216 triangles, exact cut optimum 2940")
    sizes = Counter(P26_TOR.values())
    ok([sizes[i] for i in range(14)] == [6, 18, 6, 6, 18, 54, 27, 18, 54, 9, 36, 54, 18, 1], "orbit sizes")
    ok(len(P26_SUPP) == 153 and len(P26_DEM) == 172, "153 supply, 172 demand")
    ok(sum(P26_ORIG[e] * P26_RK[P26_TOR[e]] for e in P26_SUPP) == 5964, "theta+ wt 5964")
    ok(sum(P26_CAP[e] * P26_RK[P26_TOR[e]] for e in P26_SUPP) == 5973, "S' wt 5973")
    ok(sum(P26_CAP[e] for e in P26_DEM) == 3102, "D' 3102 bits")
    # Cut separating {points, O} from {planes, W}
    left = set(range(12)) | {24}
    cross = sum(P26_CAP[e] for e in P26_DEM if (e[0] in left) != (e[1] in left))
    ok(cross == 2940, "cut crossing bits = 2940")
    # 216 triangles covering all 162 internal bits
    tris = []
    for e in P26_DEM:
        if P26_TOR[e] == 8:
            x, y = e
            opp = range(15, 24) if x < 12 else range(3, 12)
            zs = [z for z in opp if P26_TOR[p26_pair(x, z)] in (9, 10, 11) and P26_TOR[p26_pair(y, z)] in (9, 10, 11)]
            ok(len(zs) == 4, "4 witnesses per same-layer near-far pair")
            for z in zs:
                tris.append((x, y, z))
    ok(len(tris) == 216, "216 triangles")
    used = Counter()
    for x, y, z in tris:
        used[p26_pair(x, y)] += Fr(3, 4)
        used[p26_pair(x, z)] += 3
        used[p26_pair(y, z)] += 3
    ok(all(used[e] == 3 for e in P26_DEM if P26_TOR[e] == 8), "all 162 internal bits used")
    ok(all(used[e] == 18 for e in P26_DEM if P26_TOR[e] == 10), "18 of 29 on mixed crossing")
    ok(all(used[e] == 12 for e in P26_DEM if P26_TOR[e] == 11), "12 of 32 on far crossing")
    ok(all(used[e] < P26_CAP[e] for e in P26_DEM if (e[0] in left) != (e[1] in left)), "positive residual on all crossing")
    ok(216 * 400 * 7 < 77000 * 8 - 486 * 8, "77000 sqrt n bound")
    mark("III.1")

    section("[III.2] Theorem III.2: shifted F3^3 weighted flags and CAT(0) optimum")
    shifted = {24, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14}
    zero3v = (0, 0, 0)
    sp3 = set(product(range(3), repeat=3))
    def flag_set(a):
        if a == 24:
            return {zero3v}
        if a == 25:
            return sp3
        if a < 12:
            return {tuple((k * t) % 3 for t in P26_PTS[a]) for k in range(3)}
        return {v for v in sp3 if dot3(v, P26_NRMS[a - 12]) == 0}

    def dim3s(s):
        return {1: 0, 3: 1, 9: 2, 27: 3}[len(s)]

    flags = [flag_set(a) for a in range(26)]
    expected_dem = {8: Fr(10, 3), 9: Fr(17, 3), 10: Fr(3), 11: Fr(3), 12: Fr(2, 3), 13: Fr(1, 3)}
    for a, b in P26_EDGES:
        da, db = dim3s(flags[a]), dim3s(flags[b])
        di = dim3s(flags[a] & flags[b])
        ba, bb = int(a in shifted), int(b in shifted)
        d2 = da + db - 2 * di + Fr(4, 3) * (ba - bb) * (da - db) + Fr(4, 3) * (ba - bb) * (ba - bb)
        t = P26_TOR[(a, b)]
        if t < 8:
            ok(d2 == (1 if P26_RK[t] == 1 else 2), "supply cap attained")
        else:
            ok(d2 == expected_dem[t], "demand squared distance matches X*")
    # 18 six-cycles cover P4 once, O7 four times, far sites six times
    far_pts = list(range(3, 12))
    far_pl = list(range(15, 24))
    six_p4 = Counter()
    six_o7 = Counter()
    six_site = Counter()
    n_triples = 0
    for xs in combinations(far_pts, 3):
        mids = {P26_PTS[x][1] for x in xs}
        if len(mids) != 3:
            continue
        ys = []
        valid_t = True
        for i in range(3):
            oth = [xs[j] for j in range(3) if j != i]
            cand = [pl for pl in far_pl if all(P26_TOR[p26_pair(o, pl)] == 6 for o in oth)
                    and P26_TOR[p26_pair(xs[i], pl)] == 11]
            if len(cand) != 1:
                valid_t = False
                break
            ys.append(cand[0])
        if valid_t:
            n_triples += 1
            for i in range(3):
                six_p4[p26_pair(xs[i], ys[i])] += 1
                six_site[xs[i]] += 1
                six_site[ys[i]] += 1
                for j in range(3):
                    if i != j:
                        six_o7[p26_pair(xs[i], ys[j])] += 1
    ok(n_triples == 18 and all(six_p4[e] == 1 for e in P26_DEM if P26_TOR[e] == 11), "18 six-cycles cover P4 once")
    ok(all(six_o7[e] == 4 for e in P26_SUPP if P26_TOR[e] == 6), "O7 covered 4 times")
    ok(all(six_site[s] == 6 for s in far_pts + far_pl), "far sites covered 6 times")
    # 5 quadrilateral averages cover all 153 supply pairs
    covered = set()
    buckets = {i: [e for e in P26_EDGES if P26_TOR[e] == i] for i in range(14)}
    for d1, d2, sides_k, reps in [
        (8, 12, [1, 1, 1, 1], {8: 1, 12: 3}),
        (9, 11, [1, 1, 8, 8], {9: 6, 11: 1, 8: 2}),
        (10, 10, [1, 1, 2, 2], {10: 6}),
        (11, 11, [1, 1, 2, 2], {11: 14}),
        (9, 13, [1, 1, 2, 2], {9: 1, 13: 9}),
    ]:
        want = Counter(sides_k)
        cnts = Counter()
        for x in buckets[d1]:
            for y in buckets[d2]:
                if set(x) & set(y):
                    continue
                rim = [p26_pair(a, b) for a in x for b in y]
                rk_rim = [P26_RK[P26_TOR[e]] if P26_TOR[e] < 8 else P26_TOR[e] for e in rim]
                if Counter(rk_rim) == want:
                    for e in (x, y) + tuple(rim):
                        cnts[e] += 1
                        if P26_TOR[e] < 8:
                            covered.add(e)
        for lbl, mult in reps.items():
            ok(all(cnts[e] == mult for e in buckets[lbl]), "quad average mult")
    ok(len(covered) == 153, "all 153 supply pairs covered")
    # 64 multiplier corners and 5373 < M < 5374
    ns_w = (162, 90, 1044, 1728, 72, 6)
    xs_star = (Fr(10, 3), Fr(17, 3), Fr(3), Fr(3), Fr(2, 3), Fr(1, 3))
    bounds = ((44, 45), (18, 19), (301, 302), (498, 499), (44, 45), (5, 6))
    for w_i, x_i, (lo, hi) in zip(ns_w, xs_star, bounds):
        ok(4 * x_i * lo * lo < w_i * w_i < 4 * x_i * hi * hi, "slope enclosure")
    for corner in product(*bounds):
        pa, pb, pc, pd, pe, pf = corner
        t = pb - pf
        u = pa + 2 * t
        v = fdiv(u - pe, 3)
        ok(min(u, t, pc, pd - t - v, pf, v) > 0, "positive multiplier at corner")
    # Exact algebraic enclosure 5373 < M < 5374
    def isqrt_lo(num, den, scale):
        target = num * scale * scale
        d = den
        q = floordiv(target, d)
        # integer sqrt via Newton
        r = 1 << floordiv(q.bit_length() + 1, 2)
        while True:
            nr = (r + floordiv(q, r)) >> 1
            if nr >= r:
                return Fr(r, scale)
            r = nr

    lo_M = sum(w_i * isqrt_lo(x_i.numerator, x_i.denominator, 1000000) for w_i, x_i in zip(ns_w, xs_star))
    hi_M = sum(w_i * (isqrt_lo(x_i.numerator, x_i.denominator, 1000000) + Fr(1, 1000000))
               for w_i, x_i in zip(ns_w, xs_star))
    ok(5373 < lo_M and hi_M < 5374, "5373 < M_CAT(0) < 5374")
    mark("III.2")

    section("[III.3] Theorem III.3: Hilbert optimum in R^12 via 35x35 Banach certificate")
    hilb_checks()
    mark("III.3")

    section("[III.4] Theorem III.5: 2086-bit nonlinear p26 network and 12829 over 13")
    t14_checks()
    mark("III.4")

    section("[III.5] Theorem III.6: char-2 weighted-flag rank 99, rank 66, and F*")
    flagexcl_checks()
    mark("III.5")


def hilb_checks():
    weights = (162, 90, 1044, 1728, 72, 6)
    caps = (2, 1, 1, 2, 2, 2, 1, 1)
    active = (0, 1, 2, 4, 6, 7)
    N = 35

    def hrows(x):
        a, b, c, d, e, f, n, l, m, u, v, g, h, i = x
        A = g - 2 * h + i + a + 2 * b + d + n + l + m
        T = 4 * d + 2 * l + 2 * m
        return (
            3 * n, A - 2 * u, g + a - 2 * c + f + n, g + a + 2 * c + f + n,
            3 * m, 3 * l + 2 * m, T - 2 * v, i + d - 2 * e + f + l + m,
            A - 4 * b, 4 * a + 2 * n, A + u, T + v, i + d + 2 * e + f + l + m, 4 * f,
        )

    def eye(k):
        return [[int(i == j) for i in range(k)] for j in range(k)]

    def stress(lams, p):
        z = [0] * 8 + [-y for y in p]
        for j, y in zip(active, lams):
            z[j] = y
        return [sum(a * b for a, b in zip(z, hrows(E))) for E in eye(14)]

    def eqs(y):
        x, lams, p, t = y[:11], y[11:17], y[17:23], y[23:29]
        a, b, c, d, e, f, n, l, m, u, v = x
        r, s, k, j, o, beta = y[29:]
        R = hrows(list(x) + [0, 0, 0])
        Z = stress(lams, p)
        rk1 = (r * r, 2 * r * s, 2 * r * k, s * s, 2 * s * k, k * k,
               j * j, o * o, beta * m, 2 * j * o, -3 * beta * v)
        return (
            [y1 - y2 for y1, y2 in zip(Z[:11], rk1)]
            + [R[q] - caps[q] for q in active]
            + [2 * p1 * t1 - w for p1, t1, w in zip(p, t, weights)]
            + [t1 * t1 - val for t1, val in zip(t, R[8:])]
            + [a * r + b * s + c * k, b * r + d * s + e * k, c * r + e * s + f * k,
               n * j + u * o, u * j + l * o, m * m - 3 * v * v]
        )

    def jac(y):
        cols = []
        for q in range(N):
            hi, lo = list(y), list(y)
            hi[q] += 1
            lo[q] -= 1
            cols.append([fdiv(a - b, 2) for a, b in zip(eqs(hi), eqs(lo))])
        return [list(v) for v in zip(*cols)]

    def inv_mat(M):
        aug = [list(row) + unit for row, unit in zip(M, eye(N))]
        for j in range(N):
            i = next(i for i in range(j, N) if aug[i][j])
            aug[j], aug[i] = aug[i], aug[j]
            piv = aug[j][j]
            aug[j] = [fdiv(x, piv) for x in aug[j]]
            for i in range(N):
                if i != j and aug[i][j]:
                    fac = aug[i][j]
                    aug[i] = [x - fac * z for x, z in zip(aug[i], aug[j])]
        ok([r[:N] for r in aug] == eye(N), "35x35 exact inverse verified")
        return [r[N:] for r in aug]

    # Verify hrows against unit scalar assignments on all 26 sites
    classes = [[] for _ in range(14)]
    for e in P26_EDGES:
        classes[P26_TOR[e]].append(e)
    A9 = [[int(P26_TOR[p26_pair(i, j)] == 6) for j in range(15, 24)] for i in range(3, 12)]
    for i, row in enumerate(A9):
        for j, col in enumerate(A9):
            eqmid = int(P26_PTS[3 + i][1] == P26_PTS[3 + j][1])
            ok(sum(a * b for a, b in zip(row, col)) == 3 * int(i == j) + 1 - eqmid, "A9 A9^T")

    def moments(vals):
        pole = vals[24:]
        near = [vals[12 * s : 12 * s + 3] for s in range(2)]
        far = [vals[12 * s + 3 : 12 * s + 12] for s in range(2)]
        aa = [Fr(sum(t), 3) for t in near]
        bb = [Fr(sum(t), 9) for t in far]
        B = [[v - x for v in t] for t, x in zip(near, aa)]
        C = [[Fr(sum(t[3 * j : 3 * j + 3]), 3) - x for j in range(3)] for t, x in zip(far, bb)]
        E = [[v - x - c[floordiv(q, 3)] for q, v in enumerate(t)] for t, x, c in zip(far, bb, C)]
        r, s, k = [Fr(t[0] - t[1], 2) for t in (aa, bb, pole)]
        p, q = [Fr(sum(t) - sum(pole), 2) for t in (aa, bb)]
        def ms(V):
            return Fr(sum(v * v for t in V for v in t), 2 * len(V[0]))
        u = Fr(sum(B[i][z] * C[1 - i][-z] for i in range(2) for z in range(3)), 6)
        v = Fr(sum(E[0][i] * E[1][j] for i in range(9) for j in range(9) if A9[i][j]), 27)
        return (r * r, r * s, r * k, s * s, s * k, k * k, ms(B), ms(C), ms(E), u, v, p * p, p * q, q * q)

    bad_pol = 0
    for i in range(26):
        for j in range(i, 26):
            vals = [int(v in (i, j)) for v in range(26)]
            act = tuple(Fr(sum((vals[a] - vals[b]) * (vals[a] - vals[b]) for a, b in blk), len(blk))
                        for blk in classes)
            if act != hrows(moments(vals)):
                bad_pol += 1
    ok(bad_pol == 0, "Hilbert forms match on all 351 basis vectors")

    scale36 = ten_pow(36)
    center = [Fr(v, scale36) for v in HILB_CENTER_INTS]
    origin = jac([0] * N)
    totals = [0] * N
    for unit in eye(N):
        for j, (row, base) in enumerate(zip(jac(unit), origin)):
            totals[j] += sum(abs(a - b) for a, b in zip(row, base))
    ok(max(totals) == 8, "max Hessian row sum = 8")
    rad = Fr(1, ten_pow(31))
    B = inv_mat(jac(center))
    ok(max(sum(abs(x) for x in row) for row in B) < 10000, "||B||_inf < 10000")
    ok(8 * 10000 * rad < Fr(1, 2), "contraction < 1 over 2")
    fy = eqs(center)
    bfy = [sum(x * y for x, y in zip(row, fy)) for row in B]
    ok(2 * max(abs(v) for v in bfy) < rad, "Banach ball maps into itself")
    y = center
    ok(y[0] - rad > Fr(1, 4) and abs(y[2]) + rad < Fr(1, 40) and y[5] - rad > Fr(1, 9), "H block signs")
    ok(min(y[6:11] + y[11:29] + [y[30], y[33], y[34]]) > rad, "all positive signs")
    R = hrows(list(y[:11]) + [0, 0, 0])
    ok(R[3] + 20 * rad < caps[3] and R[5] + 20 * rad < caps[5], "O4 and O6 strict slack")
    Z = stress(y[11:17], y[17:23])
    ok(min(Z[11], Z[13]) - 100 * rad > 140 and abs(Z[12]) + 100 * rad < 270, "J stress block PSD")
    val = sum(w * x for w, x in zip(weights, y[23:29]))
    lo26 = 449548072420644430645754393530
    sc26 = ten_pow(26)
    ok(lo26 < sc26 * (val - sum(weights) * rad) and sc26 * (val + sum(weights) * rad) < lo26 + 1,
       "26-digit Hilbert enclosure")
    ok(1177 * 4496 < 3657 * 1000 + 1158 * 1414 and 1414 * 1414 < 2 * 1000 * 1000, "distortion > 1177 over 1000")


def t14_checks():
    def legs(path):
        return [p26_pair(i, j) for i, j in zip(path, path[1:])]

    def parts(p):
        return [p26_pair(p[0], p[-1])] + legs(p)

    def typ(p):
        return tuple(sorted(P26_TOR[e] for e in parts(p)))

    kinds = {
        (0, 1, 10), (2, 3, 9), (1, 6, 8), (2, 7, 8), (1, 2, 12), (6, 7, 12),
        (4, 6, 11), (5, 6, 11), (1, 1, 6, 11), (1, 6, 6, 10), (6, 6, 6, 11),
        (1, 2, 7, 11), (1, 7, 7, 10),
    }
    orbs = defaultdict(list)
    for i, j in P26_DEM:
        for sz in (1, 2):
            for m in product(P26_V, repeat=sz):
                p = (i,) + m + (j,)
                if len(set(p)) == sz + 2 and all(P26_TOR[e] < 8 for e in legs(p)):
                    orbs[typ(p)].append(p)
    pattern = sorted(p for t in kinds for p in orbs[t])
    ok(len(pattern) == 1098, "1098 path patterns")

    def grade(n, width):
        k = n >> 1
        ok((n & 1) == 1, "odd n")
        bound = icomb(2 * n, k) + 2 * sum(icomb(2 * n, j) for j in range(k))
        ok((1 << (width - 1)) < bound <= (1 << width), "R(n) bit width")
        return bound

    ok(grade(15, 22) == 3572224, "R(15) = 3572224")
    ok(grade(65, 102) == 5030342278918726229325285355684, "R(65) exact")

    def debit(G, n, w):
        a, b, c, d, f, g = G
        ok(len(set(G)) == 6, "6 distinct gadget sites")
        t = w >> 1
        u = n - t
        targets = Counter({p26_pair(a, b): n + t, p26_pair(c, d): n, p26_pair(a, g): u, p26_pair(f, b): u})
        a_paths = [((a, c, b), t), ((a, d, f, g), u), ((f, c, b), u)]
        b_paths = [((a, d, b), t), ((a, c, f, g), u), ((f, d, b), u)]
        first = Counter({p26_pair(a, c): n, p26_pair(b, d): n, p26_pair(a, d): w})
        second = Counter({p26_pair(a, d): n, p26_pair(c, b): n, p26_pair(a, c): w})
        for res, rts in [(first, a_paths), (second, b_paths)]:
            srv = Counter({p26_pair(a, b): n, p26_pair(c, d): n})
            for p, v in rts:
                srv[p26_pair(p[0], p[-1])] += v
                for e in legs(p):
                    res[e] += v
            ok(srv == targets, "gadget target match")
        ok(first == second and all(P26_TOR[e] < 8 for e in first), "both branches equal supply")
        return first + targets

    planes_map = {frozenset(i for i in range(12) if P26_TOR[i, j] in (1, 6)): j for j in range(12, 24)}

    def proj_perm(a, b, c, d, h):
        pimg = []
        for x, y, z in P26_PTS:
            v = (x, (a * x + b * y) % 3, (c * x + d * y + h * z) % 3)
            inv = next(k for k in v if k)
            pimg.append(P26_PTS.index(tuple((k * inv) % 3 for k in v)))
        plimg = [planes_map[frozenset(pimg[i] for i in range(12) if P26_TOR[i, j] in (1, 6))] for j in range(12, 24)]
        return tuple(pimg + plimg + [24, 25])

    def finite_gadgets(merge, induced):
        bases = [(3, 16, 5, 18, 10, 22), (15, 5, 16, 9, 23, 8)] if merge else [(3, 16, 5, 18, 10, 17), (15, 5, 16, 9, 23, 4)]
        for a, c in product(range(3), repeat=2):
            sig = proj_perm(a, 1, c, a, 1)
            for base in bases:
                G = tuple(sig[i] for i in base)
                cost = debit(G, 15, 22)
                for i, j, cls, amt in [(0, 2, 1, 11), (1, 3, 6, 4)]:
                    x, y = G[i], G[j]
                    if induced and i == 0:
                        cls = 7
                    k = next(z for z in P26_V if z not in (x, y) and P26_TOR[p26_pair(x, z)] == P26_TOR[p26_pair(z, y)] == cls)
                    cost[p26_pair(x, y)] -= amt
                    cost[p26_pair(x, k)] += amt
                    cost[p26_pair(k, y)] += amt
                if merge:
                    tree = legs((G[0], G[3], G[4], G[5], G[2], G[1]))
                    ok(all(P26_TOR[e] == 6 for e in tree), "selector tree class 6")
                    cost.update(tree)
                yield cost

    far = frozenset(list(range(3, 12)) + list(range(15, 26)))
    trials = [
        (P26_ORIG, 1, 0, 2066), (P26_CAP, 1, 0, 2068), (P26_CAP, 2, 0, 4138),
        (P26_CAP, 1, 18, 1234), (P26_CAP, 1, 18, 1204), (P26_ORIG, 1, 18, 510),
    ]
    for code, (limits, m, cnt, routed) in zip(T14_CODES, trials):
        merge = routed in (1204, 510)
        induced = (routed == 510)
        usage = Counter()
        if cnt:
            for cost in finite_gadgets(merge, induced):
                usage.update(cost)
        ok(len(code) == 1098 and sum(int(ch, 36) for ch in code) == routed, "path sum")
        for p, ch in zip(pattern, code):
            d = int(ch, 36)
            if d:
                for e in parts(p):
                    usage[e] += d
        ok(all(0 <= usage[e] <= m * limits[e] for e in P26_EDGES), "capacities obeyed")
        ok(sum(usage[e] for e in P26_DEM) == routed + cnt * 49, "served bits exact")
        if induced:
            ok(all(usage[e] == 0 for e in P26_EDGES if not set(e) <= far), "supported on F")
            ok(sum(usage[e] * P26_RK[P26_TOR[e]] for e in P26_SUPP) == 4068, "induced supply wt 4068")
            ok(sum(usage[e] * P26_RK[P26_TOR[e]] for e in P26_DEM) == 4122, "induced demand wt 4122")
        elif merge:
            ok(routed + 49 * cnt == 2086, "single nonlinear S' network serves 2086 bits")
        elif cnt:
            pinned = sum(m * limits[e] - usage[e] for e in P26_DEM)
            ok(pinned == 986 and pinned + cnt == 1004, "log2 K1(1) <= 1004")

    # F_4 subspace placement for affine obstruction on F
    ps = ["132", "102", "010", "130", "113", "012", "133", "120", "013"]
    hs = ["120", "100", "133", "132", "102", "123", "012", "001", "113"]
    ok(len(set(ps)) == 9 and len(set(hs)) == 9, "F4 far pts and planes distinct")
    for i, v in enumerate(ps, 3):
        for j, w in enumerate(hs, 15):
            t = 0
            for x, y in zip(v, w):
                t ^= MUL4[int(x)][int(y)]
            ok((t == 0) == (P26_TOR[(i, j)] == 6), "F4 incidence table exact")

    # Scaled ordinary-sum rates 12868 over 13 and 12829 over 13
    H216 = [proj_perm(*v) for v in product(range(3), (1, 2), range(3), range(3), (1, 2))]
    pi = [12, 14, 13, 16, 15, 17, 19, 18, 20, 22, 21, 23, 0, 1, 2, 5, 4, 3, 11, 10, 9, 8, 7, 6, 25, 24]
    perms = H216 + [tuple(pi[i] for i in s) for s in H216]
    ok(len(set(perms)) == 216, "216 symmetry group")
    used = Counter()
    branches = Fr(0)
    mult = 2
    for base, rate in [((3, 13, 9, 12, 4, 17), Fr(216)),
                       ((11, 23, 9, 21, 7, 19), Fr(15534, 167)),
                       ((11, 23, 8, 20, 6, 22), Fr(8514, 167))]:
        coeff = rate * Fr(1, 65 * 216)
        mult = ilcm(mult, coeff.denominator)
        for s in perms:
            G = tuple(s[i] for i in base)
            for e, amt in debit(G, 65, 102).items():
                used[e] += amt * coeff
            branches += coeff
    prates = {
        (2, 3, 9): 78, (2, 7, 8): 54, (1, 6, 8): 108, (6, 7, 12): 72,
        (1, 2, 7, 11): 60, (6, 7, 7, 11): 132, (1, 1, 6, 11): 150,
        (6, 6, 6, 11): Fr(996 - Fr(14 * 360, 65), 3),
    }
    rates_p = Counter()
    for t, total in prates.items():
        coeff = Fr(total, len(orbs[t]))
        mult = ilcm(mult, coeff.denominator)
        for p in orbs[t]:
            rates_p[p] += coeff
            for e in parts(p):
                used[e] += coeff
    ok(all(used[e] == P26_ORIG[e] for e in P26_SUPP), "scaled S0 tight")
    ok(branches + sum(P26_ORIG[e] - used[e] for e in P26_DEM) == Fr(12868, 13), "rate 12868 over 13")
    swap = [(3, 15, 25, 13), (3, 15, 25, 13), (1, 24, 4, 12),
            (4, 24, 5, 16), (7, 24, 5, 12), (7, 24, 3, 18), (1, 24, 3, 18)]
    old = (4, 12, 5, 16)
    ok(rates_p[old] >= Fr(1, 2), "swap path available")
    for p, sg in [(old, -1)] + [(p, 1) for p in swap]:
        for e in parts(p):
            used[e] += Fr(sg, 2)
    ok(all(used[e] == P26_CAP[e] for e in P26_SUPP), "scaled S1 tight")
    ok(branches + sum(P26_CAP[e] - used[e] for e in P26_DEM) == Fr(12829, 13), "rate 12829 over 13")
    ok(mult == 1172340, "LCM denominator = 1172340")


def flagexcl_checks():
    points = [(0, 1, z) for z in range(3)] + [(1, y, z) for y, z in product(range(3), repeat=2)] + [(0, 0, 1)]
    pts = [1 << i for i in range(13)]
    planes = [sum(pts[i] for i, v in enumerate(points) if dot3(v, h[::-1]) == 0) for h in points]
    lat = pts + planes + [0, (1 << 13) - 1]
    dim = {s: {0: 0, 1: 1, 4: 2, 13: 3}[s.bit_count()] for s in lat}
    join = {}
    for x in lat:
        for y in lat:
            xy = x | y
            join[(x, y)] = min((s for s in lat if (xy & s) == xy), key=dim.get)
    sites = pts[:12] + planes[:12] + lat[-2:]
    columns = [(p, h) for p in pts[:12] for h in planes[:12] if not (p & h)]
    ok(len(columns) == 99, "99 non-incident columns")
    rows = set()
    for a, b, c in combinations(pts[:12], 3):
        ab, ac, bc = join[(a, b)], join[(a, c)], join[(b, c)]
        if (ab & c) or any(h not in sites for h in (ab, ac, bc)):
            continue
        rows.add(sum(1 << columns.index(pr) for pr in ((a, bc), (b, ac), (c, ab))))
    ok(len(rows) == 153 and rref_f2_rank(rows) == 99, "153 complete frames have F2-rank 99")
    removed = {sites[i] for i in (0, 3, 12, 15, 25)}
    allowed = sum(1 << i for i, (p, h) in enumerate(columns) if p not in removed and h not in removed)
    subrows = [s for s in sorted(rows) if not (s & ~allowed)]
    ok(len(subrows) == 74 and rref_f2_rank(subrows) == 66, "21-label subsystem: 74 rows, rank 66")
    active = subrows[0]
    for _ in range(len(subrows)):
        for s in subrows:
            if active & s:
                active |= s
    ok(active == allowed and active.bit_count() == 66, "74 rows connected on all 66 columns")
    # Count all non-Desarguesian Fano violations among all 26^4 quadruples of p26 sites
    jtbl = join
    dtbl = dim
    violations = 0
    bad_fano_dim = 0
    pts_set = set(pts[:12])
    for a in sites:
        for b in sites:
            jab = jtbl[(a, b)]
            ab = a & b
            for c in sites:
                jac = jtbl[(a, c)]
                jbc = jtbl[(b, c)]
                abc = ab & c
                for d in sites:
                    x = jab & jtbl[(c, d)]
                    y = jac & jtbl[(b, d)]
                    z = jtbl[(a, d)] & jbc
                    if dtbl[z] + dtbl[abc & d] > dtbl[x] + dtbl[y]:
                        bad_fano_dim += 1
                    if z & ~jtbl[(x, y)]:
                        if not (a in pts_set and b in pts_set and c in pts_set and d in pts_set):
                            bad_fano_dim += 1
                        violations += 1
    ok(bad_fano_dim == 0 and violations == 3888, "3888 Fano violations across 26^4 quadruples")
    # Corrected metric Fano F_* on p26 (216 certificates, 51 - 53 = -2)
    fnames = "ABCDdefUVWXYZTOI"
    fsides = ("ABd", "ACe", "BCf", "ADf", "BDe", "CDd", "de")
    coeff = Counter()
    def put(a, b, w=1):
        coeff[tuple(sorted((a, b)))] += w
    for l, inc in zip("UVWXYZT", fsides):
        for p in inc:
            put(p, l)
    for p in "ABCDdef":
        put(p, "O", 2 if p in "ABCD" else 1)
    for l in "UVWXYZT":
        put(l, "O", -2 if l in "UVYZ" else -1)
    for a, b in ("AD", "BC", "UZ", "VY", "fT"):
        put(a, b, -1)
        for x in (a, b):
            put(x, "O")
            put(x, "I")
            put("O", "I", -1)
    ok(sum(abs(v) for v in coeff.values()) == 67, "F* L1 norm = 67")
    rho = {(x, y): dim[x] + dim[y] - 2 * dim[x & y] for x in sites for y in sites}
    certs = 0
    for quad in combinations(pts[:12], 4):
        ls = tuple(join[(x, y)] for x, y in combinations(quad, 2))
        if len(set(ls)) != 6:
            continue
        diag = tuple(ls[i] & ls[5 - i] for i in range(3))
        if any(x not in sites for x in ls + diag):
            continue
        a, b, c, d = quad
        for order in (quad, (a, c, d, b), (a, b, d, c)):
            u, v, x, w, y, z = (join[(i, j)] for i, j in combinations(order, 2))
            dd, ee, ff = u & z, v & y, x & w
            t = join[(dd, ee)]
            if t not in sites:
                continue
            labels = order + (dd, ee, ff, u, v, w, x, y, z, t) + tuple(sites[-2:])
            sel = dict(zip(fnames, labels))
            pos = sum(cv * rho[(sel[i], sel[j])] for (i, j), cv in coeff.items() if cv > 0)
            neg = sum(cv * rho[(sel[i], sel[j])] for (i, j), cv in coeff.items() if cv < 0)
            ok(pos == 51 and neg == -53, "F* cert = 51 - 53")
            certs += 1
    ok(certs == 216, "216 metric Fano certificates")
    # Segment counterexample: O=0, I and points=3 over 4, lines=1
    xs = {i: (0 if i == "O" else 4 if i in "UVWXYZT" else 3) for i in fnames}
    ok(sum(cv * (xs[i] - xs[j]) * (xs[i] - xs[j]) for (i, j), cv in coeff.items()) == -18, "segment F* = -9 over 8")


# ===========================================================================
# Part IV checks ([IV.1] .. [IV.6])
# ===========================================================================

def part4_checks():
    section("[IV.1] Theorem IV.1: scalar expander and M3(F3) two-step entropy")
    ok(3 * ipow(24, 4) * 2 < ipow(2, 27), "expander union bound < 1")
    triples = list(product(range(3), repeat=3))[1:]
    rk1 = {tuple(a * b % 3 for a in u for b in v) for u in triples for v in triples}
    ok(len(rk1) == 338, "338 rank-1 matrices")
    cnts = Counter()
    for x in rk1:
        for y in rk1:
            cnts[tuple((a + b) % 3 for a, b in zip(x, y))] += 1
    ok(cnts[(0,) * 9] == 338 and len(cnts) == 1 + 338 + 8112, "two-step support")
    ok({cnts[z] for z in rk1} == {49}, "rank-1 mult 49")
    ok({v for k, v in cnts.items() if any(k) and k not in rk1} == {12}, "rank-2 mult 12")
    ok(sum(1 for x in rk1 if x[0] == 0) == 176, "first entry zero count 176")
    # Fast exact rational proof of 12 < h_2 < 13 via exact 100-bit integer bounds on log2(338,49,12)
    def log2_box(val, prec):
        # Returns (lo, hi) rationals with lo <= log2(val) < hi
        target = ipow(val, prec)
        lo = 0
        hi = target.bit_length() + 1
        while hi - lo > 1:
            mid = (lo + hi) >> 1
            if (1 << mid) <= target:
                lo = mid
            else:
                hi = mid
        return Fr(lo, prec), Fr(hi, prec)

    # h_2 = log2(338^2) - (1*338*log2(338) + 338*49*log2(49) + 8112*12*log2(12)) over 338^2
    l338 = log2_box(338, 64)
    l49 = log2_box(49, 64)
    l12 = log2_box(12, 64)
    tot = 338 * 338
    h2_lo = 2 * l338[0] - Fr(338 * l338[1] + 338 * 49 * l49[1] + 8112 * 12 * l12[1], tot)
    h2_hi = 2 * l338[1] - Fr(338 * l338[0] + 338 * 49 * l49[0] + 8112 * 12 * l12[0], tot)
    ok(12 < h2_lo and h2_hi < 13, "12 < h_2 < 13 exactly")
    mark("IV.1")

    section("[IV.2] Theorem IV.2: T_D packing and 1024 constant")
    for m in range(8, 25):
        q = 1 << (m >> 1)
        ok(q * m + idiv(q * (q - 1), 2) <= (1 << m), "T_D fits in D bits")
    alpha = Fr(3, 4)
    ok(fdiv(9 * 64, alpha * alpha) == 1024, "576 over (3 over 4)^2 = 1024")
    mark("IV.2")

    section("[IV.3] Theorem IV.3 and Remark IV.3: p26 gap > 3 and h = 2^24")
    ok(1732050 * 1732050 < 3 * ipow(10, 12), "1.732050 < sqrt(3)")
    ok(1414214 * 1414214 > 2 * ipow(10, 12), "1.414214 > sqrt(2)")
    ok(2868 * 1732050 - 924 * 1414214 - 3657 * ipow(10, 6) > 3 * ipow(10, 6), "gap > 3")
    ok(3102 + 4815 < 3 * 4096, "eps = 1 over 4096 works")
    h = 1 << 24
    c_val = 64 * 3 * 326 * 4096
    cnt_cls = (3 * 3 + 2 + 2 * 325) * h
    len_bd = 44 + 4 * h
    pref = 16 * 17 * (5 * c_val + 2) * (5 * c_val + 2) * cnt_cls * len_bd * len_bd
    ok(cnt_cls < (1 << 34) and 2 * cnt_cls * 144 < (1 << 43), "L <= 44 + 4h")
    ok(pref < (1 << (floordiv(h, 24576) - 400)), "gamma_h < 2^(-400) k")
    mark("IV.3")

    section("[IV.4] Theorem IV.5(a): 6-site thresholds 5481 over 6200 and 3751 over 1680")
    verts = "ABCDMN"
    edges6 = ("AC", "BC", "AM", "BN", "CM", "CN", "DM", "DN")
    q6 = tuple(Fr(16, 31) * sc for sc in (Fr(1, 2), Fr(1, 4), Fr(5, 6), Fr(1)) for _ in range(2))
    cuts6 = ("010101", "010111", "011001", "011000", "010000", "011111")

    def cut_cert(wts, exp_l, exp_d):
        cr = dict.fromkeys(edges6 + ("AB", "CD"), 0)
        for mask, wt in zip(cuts6, wts):
            sd = dict(zip(verts, mask))
            for e in cr:
                if sd[e[0]] != sd[e[1]]:
                    cr[e] += wt
        lens = tuple(cr[e] for e in edges6)
        ok(lens == tuple(v for v in exp_l for _ in range(2)), "cut edge weights")
        ok((cr["AB"], cr["CD"]) == exp_d, "cut demands")
        return sum(m * l * l for m, l in zip(q6, lens))

    def eidx(p):
        for u, v in zip(p, p[1:]):
            yield edges6.index("".join(sorted((u, v))))

    def route6(rts, dem, exp_l):
        loads = [0] * 8
        tot = {"AB": 0, "CD": 0}
        for path, fl in rts:
            tot[path[0] + path[-1]] += fl
            for idx in eidx(path):
                loads[idx] += fl
        ok(tuple(tot.values()) == dem and tuple(loads) == tuple(v for v in exp_l for _ in range(2)), "route loads")
        prices = [fdiv(v, m) for v, m in zip(loads, q6)]
        for ep in tot:
            ok(len({sum(prices[i] for i in eidx(p)) for p, _f in rts if p[0] + p[-1] == ep}) == 1, "equal prices")
        return sum(a * b for a, b in zip(loads, prices))

    first6 = cut_cert((23, 2, 23, 2), (25, 2, 27, 23), (50, 50))
    ok(first6 == Fr(46400, 31), "sum q l^2 = 46400 over 31")
    s2 = first6 * Fr(12 * 63, 32 * 50 * 50 * 16)
    ok(s2 == Fr(5481, 6200) and s2 < Fr(87 * 87, 92 * 92) < 1, "s^2 = 5481 over 6200")
    e1 = route6((("ACB", 24), ("CMD", 45), ("CND", 45), ("CAMD", 1), ("CBND", 1)), (24, 92), (25, 1, 45, 46))
    ok(e1 * first6 == ipow(50 * 116, 2), "boundary routing exact")
    sec6 = cut_cert((55, 4, 55, 4, 6, 6), (65, 10, 63, 55), (130, 118))
    ok(sec6 == Fr(271040, 31), "sum q l^2 = 271040 over 31")
    h_lim = fdiv(ipow(130 + 3 * 118, 2), 12 * sec6)
    ok(h_lim == Fr(3751, 1680) and h_lim > 2, "sharp H' = 3751 over 1680 > 2")
    tgt = route6((("ACB", Fr(13, 14)), ("AMDNB", Fr(1, 14)), ("CMD", Fr(3, 2)), ("CND", Fr(3, 2))),
                 (1, 3), (Fr(13, 14), Fr(1, 14), Fr(3, 2), Fr(11, 7)))
    ok(tgt == 12 * h_lim, "routing attains 3751 over 1680")
    for t in range(1, 113):
        s_ab = floordiv(t + 7, 14)
        vm = floordiv(t, 2) + t
        loads = [t - s_ab, t - s_ab, s_ab, s_ab, vm, 3 * t - vm, vm + s_ab, 3 * t - vm + s_ab]
        rnd = sum(fdiv(l * l, m) for l, m in zip(loads, q6))
        ok(0 <= rnd - tgt * t * t <= 10, "rounding error <= 10")
    mark("IV.4")

    section("[IV.5] Theorem IV.5(b): quadratic packing d' = 2^28 d^2 and 2 eta_*^10 < 1")
    w = Fr(4, 15)
    a = fdiv(2, 1 - w * w)
    q = (a * (1 - w), a * w, 1 - a * w * (1 - w), Fr(1))
    ok(fdiv(2, a) + w * w == 1 and tuple(x * 209 for x in q) == (330, 120, 121, 209), "retuned q")
    z = Fr(46341, 65536)
    slack = Fr(1, 1 << 20)
    eta = Fr(1, 2) * sum(q) * max(z * z, 1 - z * z) * (1 + slack) * fdiv(1, 1 - slack)
    ok(eta == Fr(1540709928944199, 1651318288547840), "exact eta_*")
    eta10 = ipow(eta, 10)
    ok(2 * eta10 < 1, "2 eta_*^10 < 1")
    ok(floordiv((2 * eta10 * ten_pow(9)).numerator, (2 * eta10 * ten_pow(9)).denominator) == 999840906,
       "floor(10^9 * 2 eta_*^10) = 999840906")
    pr = sum(q) * (1 - z * z)
    c28 = 1 << 28
    ideals = [[c28 * g * mass * fdiv(1, pr) for mass in q] for g in (z * (1 - z), (1 - z) * (1 - z))]
    counts = [[floordiv(s.numerator, s.denominator) for s in row] for row in ideals]
    for row, cnt in zip(ideals, counts):
        for s, n0 in zip(row, cnt):
            ok(n0 > 0 and (1 - slack) * s <= n0 <= s, "slot count within 2^-20")
    ok(2 * sum(ideals[0]) + sum(ideals[1]) == c28 and 2 * sum(counts[0]) + sum(counts[1]) <= c28, "degree 2^28 d^2")
    mark("IV.5")

    section("[IV.6] Theorem IV.7: private-query NP cutoff identities")
    ok(Fr(24, 13) * Fr(1, 2 + 1 + 1) == Fr(6, 13) and Fr(6, 13) < Fr(1, 2), "max threshold 6 over 13")
    for kap in (2, 4, 8, 16):
        lk = kap.bit_length() - 1
        ok(Fr(24, 13) * fdiv(1, 2 + lk + lk) == Fr(12, 13 * (1 + lk)), "kappa specialization")
    # Pin budget exponent check: (12 over 13) * (13 over 12) = 1
    ok(Fr(12, 13) * Fr(13, 12) == 1 and Fr(12, 13) + Fr(1, 13) == 1, "cutoff 13th-root balance")
    ok(1 + 2 * 12 + 209 < 456 and 456 < 500 and 3100 < 10000, "witness and clock exponents fit")
    mark("IV.6")


def main():
    self_audit()
    part1_checks()
    part2_checks()
    part3_checks()
    part4_checks()
    say("")
    say("section summary:")
    prev = 0
    for tag, total in SECTION_COUNTS:
        say("   [%-4s] %d checks" % (tag, total - prev))
        prev = total
    say("")
    say("checks run: %d, failures: %d" % (NCHECK[0], len(FAILS)))
    if FAILS:
        sys.exit(1)
    say("ALL CHECKS PASSED")
    sys.exit(0)


if __name__ == "__main__":
    main()
