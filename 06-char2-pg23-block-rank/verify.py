#!/usr/bin/env python3
"""
verify.py -- exact companion verifier for the paper
  "Characteristic-2 Block-Rank Lower Bounds for the Projective Plane PG(2,3)".

Pure Python 3 standard library.  STRICT ZERO-FLOAT POLICY: every computation
uses int, fractions.Fraction, or exact finite-field arithmetic (F_4 is coded
as 0, 1, 2 = w, 3 = w^2 with w^2 = w + 1; F_16 = F_2[t]/(t^4 + t + 1) is coded
by 4-bit integers, bit l <-> t^l).  An AST self-check at start-up
rejects float literals, any use of the name `float`, true division `/`, and
imports of math/cmath/random/decimal/statistics.

Run:   python3 -B -W error verify.py          (exit status 0 on success)

Check tags (e.g. "2.5", "8.4") are this script's own labels. They follow the order of the
paper only roughly, and the paper cites them as "verify.py, Section 2.5" and so on.
"""
import ast
import itertools
import sys
import time
from fractions import Fraction as Fr

T_START = time.perf_counter_ns()
CHECKS = []


def check(tag, ok, msg=""):
    CHECKS.append((tag, bool(ok)))
    print(("[ok]   " if ok else "[FAIL] ") + tag + (": " + msg if msg else ""))
    if not ok:
        raise SystemExit("verification failed at: " + tag)


# ---------------------------------------------------------------------------
# 0. AST self-check (zero-float policy)
# ---------------------------------------------------------------------------
def ast_self_check():
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    bad = []
    banned_mods = {"math", "cmath", "random", "decimal", "statistics", "numpy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append(("float/complex literal", node.lineno))
        if isinstance(node, ast.Name) and node.id == "float":
            bad.append(("use of float", node.lineno))
        if isinstance(node, ast.Attribute) and node.attr in ("__float__", "__truediv__", "fromhex"):
            bad.append(("float attribute", node.lineno))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append(("true division", node.lineno))
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            bad.append(("true division", node.lineno))
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] in banned_mods:
                    bad.append(("banned import " + a.name, node.lineno))
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in banned_mods:
                bad.append(("banned import " + str(node.module), node.lineno))
    return bad


_bad = ast_self_check()
check("0 AST zero-float self-check", not _bad, "no float literals, no float(), no '/', no math/random imports" if not _bad else str(_bad))


def fdiv(a, b):
    """exact quotient of two rationals without the '/' operator"""
    a, b = Fr(a), Fr(b)
    assert b != 0
    return Fr(a.numerator * b.denominator, a.denominator * b.numerator)


def rounded_str(x, digits):
    """exact decimal rounding (half up) of a nonnegative rational"""
    x = Fr(x)
    n = (x.numerator * 10 ** digits * 2 + x.denominator) // (2 * x.denominator)
    s = str(n).rjust(digits + 1, "0")
    return s[:-digits] + "." + s[-digits:]


def decimal_str(x, digits):
    """exact truncated decimal expansion of a nonnegative rational"""
    x = Fr(x)
    ip = x.numerator // x.denominator
    frac = x - ip
    ds = (frac.numerator * 10 ** digits) // frac.denominator
    return str(ip) + "." + str(ds).rjust(digits, "0")


# ---------------------------------------------------------------------------
# 2. The projective plane PG(2,3) and the affine plane AG(2,3)
# ---------------------------------------------------------------------------
def nz3(v):
    v = tuple(x % 3 for x in v)
    for x in v:
        if x:
            inv = 1 if x == 1 else 2
            return tuple((inv * y) % 3 for y in v)
    raise ValueError("zero vector")


PTS = sorted({nz3(v) for v in itertools.product(range(3), repeat=3) if any(v)})
R13 = range(13)
IDX = {v: i for i, v in enumerate(PTS)}
# point i = <PTS[i]>, line j = {x : PTS[j] . x = 0}
INC = [[sum(a * b for a, b in zip(PTS[p], PTS[L])) % 3 == 0 for L in R13] for p in R13]
ON = [[p for p in R13 if INC[p][L]] for L in R13]          # points on line L
THRU = [[L for L in R13 if INC[p][L]] for p in R13]        # lines through point p


def meet(L, M):
    return next(p for p in R13 if INC[p][L] and INC[p][M])


def join(x, y):
    return next(L for L in R13 if INC[x][L] and INC[y][L])


def collinear(x, y, z):
    return any(INC[x][L] and INC[y][L] and INC[z][L] for L in R13)


ok = (len(PTS) == 13 and all(len(ON[L]) == 4 for L in R13) and all(len(THRU[p]) == 4 for p in R13)
      and all(sum(INC[x][L] and INC[y][L] for L in R13) == 1 for x, y in itertools.combinations(R13, 2)))
check("2.1 PG(2,3)", ok, "13 points, 13 lines, 4 points per line, 4 lines per point, 2 points span 1 line")
OPP = [(x, L) for x in R13 for L in R13 if not INC[x][L]]
check("2.1 opposite pairs", len(OPP) == 117 and sum(INC[x][L] for x in R13 for L in R13) == 52, "52 incident and 117 opposite (point, line) pairs")

# AG(2,3): points F_3^2, origin first; directions v1..v4
AP = list(itertools.product(range(3), repeat=2))
DIRS = [(1, 0), (0, 1), (1, 1), (1, 2)]


def dir_index(v):
    v = (v[0] % 3, v[1] % 3)
    assert v != (0, 0)
    for k, w in enumerate(DIRS):
        if v == w or v == ((2 * w[0]) % 3, (2 * w[1]) % 3):
            return k
    raise ValueError


ALINES = sorted({frozenset(((p[0] + t * DIRS[k][0]) % 3, (p[1] + t * DIRS[k][1]) % 3) for t in range(3))
                 for p in AP for k in range(4)}, key=lambda s: sorted(s))
ALDIR = {N: next(k for k in range(4) if all(dir_index((a[0] - b[0], a[1] - b[1])) == k for a in N for b in N if a != b)) for N in ALINES}
check("2.1 AG(2,3)", len(ALINES) == 12 and all(sum(1 for N in ALINES if ALDIR[N] == k) == 3 for k in range(4)),
      "12 affine lines in 4 parallel classes of 3")


def aline(a, b):
    return next(N for N in ALINES if a in N and b in N)


# ---------------------------------------------------------------------------
# Finite field F_4 (codes 0,1,2=w,3=w^2) and packed F_4-vectors (lo, hi)
# ---------------------------------------------------------------------------
F4MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
F4INV = [0, 1, 3, 2]
check("F_4 field table", all(F4MUL[a][F4INV[a]] == 1 for a in (1, 2, 3)) and F4MUL[2][2] == 3 and (2 ^ 1) == 3,
      "w*w = w^2 = w+1, inverses")


def vpack(codes):
    lo = hi = 0
    for i, c in enumerate(codes):
        lo |= (c & 1) << i
        hi |= ((c >> 1) & 1) << i
    return (lo, hi)


def vcoef(v, i):
    return ((v[0] >> i) & 1) | (((v[1] >> i) & 1) << 1)


def vscale(k, v):
    lo, hi = v
    if k == 0:
        return (0, 0)
    if k == 1:
        return v
    if k == 2:
        return (hi, lo ^ hi)
    return (lo ^ hi, lo)


def vadd(u, v):
    return (u[0] ^ v[0], u[1] ^ v[1])


def vlead(v):
    m = v[0] | v[1]
    return (m & -m).bit_length() - 1 if m else -1


class F4Span:
    """reduced row echelon basis of a subspace of F_4^n (packed vectors)"""

    def __init__(self, vecs=()):
        self.B = {}
        for v in vecs:
            self.insert(v)

    def reduce(self, v):
        for c, b in self.B.items():
            k = vcoef(v, c)
            if k:
                v = vadd(v, vscale(k, b))
        return v

    def insert(self, v):
        v = self.reduce(v)
        if v == (0, 0):
            return False
        c = vlead(v)
        v = vscale(F4INV[vcoef(v, c)], v)
        for d in list(self.B):
            k = vcoef(self.B[d], c)
            if k:
                self.B[d] = vadd(self.B[d], vscale(k, v))
        self.B[c] = v
        return True

    def contains(self, v):
        return self.reduce(v) == (0, 0)

    def dim(self):
        return len(self.B)

    def nullspace(self, n):
        """basis of {x in F_4^n : <row, x> = 0 for every row} (rows = this span)"""
        out = []
        for f in range(n):
            if f in self.B:
                continue
            codes = [0] * n
            codes[f] = 1
            for c, b in self.B.items():
                codes[c] = vcoef(b, f)       # char 2: -a = a
            out.append(vpack(codes))
        return out


def f4dot(u, v, n):
    s = 0
    for i in range(n):
        s ^= F4MUL[vcoef(u, i)][vcoef(v, i)]
    return s


# ---------------------------------------------------------------------------
# 2.4 A scalar (r = 1) fitting of rank 4 over F_4
# ---------------------------------------------------------------------------
SCALAR_COLS = {0: (1, 0, 0, 0), 1: (0, 1, 0, 0), 2: (0, 0, 0, 1), 3: (0, 1, 0, 1), 4: (0, 0, 1, 0),
               5: (0, 1, 1, 2), 6: (0, 1, 2, 2), 7: (0, 1, 2, 0), 8: (0, 0, 1, 2), 9: (1, 0, 1, 2),
               10: (1, 0, 1, 3), 11: (1, 0, 3, 2), 12: (1, 1, 3, 0)}
colv = {x: vpack(SCALAR_COLS[x]) for x in R13}
rowv = {}
for L in R13:
    sp = F4Span(colv[x] for x in ON[L])
    ns = sp.nullspace(4)
    assert sp.dim() == 3 and len(ns) == 1
    rowv[L] = ns[0]
Mscal = [[f4dot(rowv[L], colv[x], 4) for x in R13] for L in R13]
pattern = all((Mscal[L][x] == 0) == bool(INC[x][L]) for L in R13 for x in R13)
rk = F4Span(vpack(Mscal[L]) for L in R13).dim()
check("2.4 scalar fitting over F_4", pattern and rk == 4,
      "13x13 matrix over F_4: 52 zero (incident) and 117 nonzero entries, rank 4 -> rank-4 fitting with r=1")

# ---------------------------------------------------------------------------
# 2.5 Block size 2, rank 7 over F_16; block size 3, rank 11 over F_16 (direct sum with 2.4)
# ---------------------------------------------------------------------------
F16_MOD = 0b10011          # F_16 = F_2[t]/(t^4 + t + 1); an element is a 4-bit integer, bit l <-> t^l


def g16(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= F16_MOD
    return r


G16INV = [0] + [next(b for b in range(1, 16) if g16(a, b) == 1) for a in range(1, 16)]


def rref16(rows):
    rows = [list(r) for r in rows]
    rk, piv = 0, []
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[rk], rows[p] = rows[p], rows[rk]
        iv = G16INV[rows[rk][c]]
        rows[rk] = [g16(iv, x) for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x ^ g16(f, y) for x, y in zip(rows[i], rows[rk])]
        piv.append(c)
        rk += 1
    return rows[:rk], piv


def rank16(rows):
    return len(rref16(rows)[0])


def null16(rows, n):
    """basis of {y in F_16^n : sum_k row[k] y[k] = 0 for every row}"""
    R, piv = rref16(rows)
    out = []
    for f in range(n):
        if f in piv:
            continue
        y = [0] * n
        y[f] = 1
        for i, c in enumerate(piv):
            y[c] = R[i][f]              # characteristic 2: -a = a
        out.append(y)
    return out


def dot16(u, v):
    s = 0
    for a, b in zip(u, v):
        s ^= g16(a, b)
    return s


# A_x = span of two vectors of F_16^7 (one hex digit per coordinate); points in normalised F_3 coordinates
WIT2 = {
    (0, 0, 1): ("1000000", "0100000"), (0, 1, 0): ("0000100", "0000010"),
    (0, 1, 1): ("104198d", "011d85e"), (0, 1, 2): ("10419bd", "0168242"),
    (1, 0, 0): ("0010000", "0001000"), (1, 0, 1): ("104891d", "012d6c3"),
    (1, 0, 2): ("104b91d", "014fd9f"), (1, 1, 0): ("0010100", "0000001"),
    (1, 1, 1): ("1060600", "01c0c06"), (1, 1, 2): ("1070700", "019dad4"),
    (1, 2, 0): ("0001010", "0001101"), (1, 2, 1): ("10489bd", "01d4469"),
    (1, 2, 2): ("104b98d", "019ddc4"),
}
check("F_16 field table", all(g16(a, G16INV[a]) == 1 for a in range(1, 16)) and g16(6, 6) == 7 and g16(6, 7) == 1,
      "t^4 = t + 1; w := t^2 + t = 6 satisfies w^2 = w + 1 = 7, so F_4 = {0, 1, 6, 7} inside F_16")
AX = {IDX[p]: [[int(ch, 16) for ch in s] for s in gens] for p, gens in WIT2.items()}
WL = {L: [v for x in ON[L] for v in AX[x]] for L in R13}
LL = {L: null16(WL[L], 7) for L in R13}                     # 2 x 7 matrix with kernel W_L
w2_ok = (sorted(AX) == list(R13) and all(rank16(AX[x]) == 2 for x in R13)
         and all(rank16(WL[L]) == 5 and len(LL[L]) == 2 for L in R13)
         and all(rank16(WL[L] + AX[x]) == 7 for x, L in OPP))
M2 = [[dot16(LL[L][i], AX[x][j]) for x in R13 for j in range(2)] for L in R13 for i in range(2)]


def blk2(L, x):
    return [[M2[2 * L + i][2 * x + j] for j in range(2)] for i in range(2)]


w2_pat = all((blk2(L, x) == [[0, 0], [0, 0]]) if INC[x][L] else
             (g16(blk2(L, x)[0][0], blk2(L, x)[1][1]) ^ g16(blk2(L, x)[0][1], blk2(L, x)[1][0])) != 0
             for L in R13 for x in R13)
check("2.5 size-two fitting over F_16", w2_ok and w2_pat and rank16(M2) == 7,
      "dim W_L = 5 for all 13 lines, A_x + W_L = F_16^7 for all 117 opposite pairs; the 26x26 block matrix "
      "has 52 zero and 117 invertible 2x2 blocks and rank 7, so c_2 <= 7/2")
# the configuration is invariant under the collineation (x1,x2,x3) -> (x2,x1,x3), realised on F_16^7 by
# the linear involution T = diag(sigma, rho): sigma = [[1,1],[0,1]] on X, rho on W_M (Remark 2.6)
TSYM = [[1, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1]]
T2 = [[dot16(TSYM[i], [TSYM[k][j] for k in range(7)]) for j in range(7)] for i in range(7)]
sym_ok = T2 == [[int(i == j) for j in range(7)] for i in range(7)]
for x in R13:
    sx = IDX[nz3((PTS[x][1], PTS[x][0], PTS[x][2]))]
    img = [[dot16(TSYM[i], v) for i in range(7)] for v in AX[x]]
    sym_ok = sym_ok and rank16(AX[sx] + img) == 2
check("2.5 symmetry of the size-two witness", sym_ok,
      "T^2 = 1 and T(A_x) = A_x' for all 13 points, x' = x with the first two coordinates exchanged")
E16 = [0, 1, 6, 7]                                          # F_4 -> F_16
AX3 = {x: [AX[x][0] + [0] * 4, AX[x][1] + [0] * 4, [0] * 7 + [E16[c] for c in SCALAR_COLS[x]]] for x in R13}
LL3 = {L: [LL[L][0] + [0] * 4, LL[L][1] + [0] * 4, [0] * 7 + [E16[vcoef(rowv[L], k)] for k in range(4)]] for L in R13}
M3 = [[dot16(LL3[L][i], AX3[x][j]) for x in R13 for j in range(3)] for L in R13 for i in range(3)]
w3_pat = all(all(M3[3 * L + i][3 * x + j] == 0 for i in range(3) for j in range(3)) if INC[x][L] else
             rank16([[M3[3 * L + i][3 * x + j] for j in range(3)] for i in range(3)]) == 3
             for L in R13 for x in R13)
check("2.5 size-three fitting of rank 11", w3_pat and rank16(M3) == 11,
      "direct sum with the scalar fitting (F_4 inside F_16): 52 zero and 117 invertible 3x3 blocks, rank 11")

# ---------------------------------------------------------------------------
# 3-4. Chart combinatorics used by the Edge Lemma and the face relations
# ---------------------------------------------------------------------------
V = [(1, 0), (0, 1), (1, 1), (1, 2)]


def add2(a, b, sa=1, sb=1):
    return ((sa * a[0] + sb * b[0]) % 3, (sa * a[1] + sb * b[1]) % 3)


edge_ok = True
EDGE = {}
for j, k in itertools.combinations(range(4), 2):
    m = dir_index(add2(V[j], V[k], 1, -1))
    mp = dir_index(add2(V[j], V[k]))
    EDGE[(j, k)] = (m, mp)
    edge_ok &= {m, mp} == set(range(4)) - {j, k}
    # lines used in the proof: {v_j, v_k, -(v_j+v_k)} and {-v_j,-v_k, v_j+v_k} are the two
    # non-central lines of direction m; {v_j,-v_k,v_k-v_j}, {-v_j,v_k,v_j-v_k} those of direction m'
    vj, vk = V[j], V[k]
    mvj, mvk = add2((0, 0), vj, 1, -1), add2((0, 0), vk, 1, -1)
    N1 = aline(vj, vk)
    N2 = aline(mvj, mvk)
    N3 = aline(vj, mvk)
    N4 = aline(mvj, vk)
    edge_ok &= ALDIR[N1] == ALDIR[N2] == m and N1 != N2 and (0, 0) not in N1 | N2
    edge_ok &= ALDIR[N3] == ALDIR[N4] == mp and N3 != N4 and (0, 0) not in N3 | N4
check("4.1 Edge Lemma directions", edge_ok,
      "for every pair {j,k}: dir(v_j - v_k), dir(v_j + v_k) are the two other directions; the four lines used are non-central")
TABLE = {0: [], 1: [], 2: [], 3: []}
for (j, k), (m, mp) in EDGE.items():
    TABLE[m].append(frozenset({"T%d" % (j + 1), "T%d" % (k + 1)}))
    TABLE[mp].append(frozenset({"T%d" % (j + 1), "T%d" % (k + 1), "z"}))
expected = {0: {frozenset({"T2", "T3"}), frozenset({"T2", "T4", "z"}), frozenset({"T3", "T4", "z"})},
            1: {frozenset({"T1", "T3"}), frozenset({"T1", "T4"}), frozenset({"T3", "T4"})},
            2: {frozenset({"T1", "T2", "z"}), frozenset({"T1", "T4", "z"}), frozenset({"T2", "T4"})},
            3: {frozenset({"T1", "T2"}), frozenset({"T1", "T3", "z"}), frozenset({"T2", "T3", "z"})}}
check("4.1 edge table", {k: set(v) for k, v in TABLE.items()} == expected, "the 12 memberships of Table 1")


def fsum(*terms):
    out = set()
    for t in terms:
        out ^= set(t)
    return frozenset(out)


# For each i, on K_i = intersection of the three H_j (j != i): x_j := (the unique element of TABLE[j]
# built from T's with indices != i, j) satisfy x_j in P_j, x_j + x_k in P_i, sum_j x_j = z.
face_ok = True
for i in range(4):
    others = [j for j in range(4) if j != i]
    xs = {}
    for j in others:
        cand = [e for e in expected[j] if "T%d" % (i + 1) not in e and "T%d" % (j + 1) not in e]
        face_ok &= len(cand) == 1
        xs[j] = cand[0]
    face_ok &= fsum(*xs.values()) == frozenset({"z"})
    face_ok &= all(fsum(xs[j], xs[k]) in expected[i] for j, k in itertools.combinations(others, 2))
check("4.3 face relations", face_ok,
      "for each i: on K_i there are x_j in P_j (j != i) with x_j + x_k in P_i and sum x_j = z (characteristic 2)")

# ---------------------------------------------------------------------------
# 5. Triangle injection: the 72/72 census and the Ceva refinement
# ---------------------------------------------------------------------------
LN = ALINES
S_ = [set(N) for N in LN]
par = lambda i, j: i != j and not (S_[i] & S_[j])
cls = lambda i: [j for j in range(12) if j == i or par(i, j)]
thru_par = lambda p, i: next(j for j in cls(i) if p in S_[j])
conc3 = lambda i, j, k: bool(S_[i] & S_[j] & S_[k])
is_tri = lambda i, j, k: not (par(i, j) or par(i, k) or par(j, k) or conc3(i, j, k))
third = lambda X, Y: next(j for j in cls(X) if j not in (X, Y))


def tri_image(A, B, C):
    (p,), (q,), (s,) = S_[A] & S_[B], S_[A] & S_[C], S_[B] & S_[C]
    D, E, F = thru_par(p, C), thru_par(q, B), thru_par(s, A)
    if conc3(D, E, F):
        return None
    return frozenset((third(A, F), third(B, E), third(C, D)))


hit = {tri_image(*t) for t in itertools.permutations(range(12), 3) if is_tri(*t)} - {None}


def ttype(t):
    if is_tri(*t):
        return "triangle"
    if not any(par(a, b) for a, b in itertools.combinations(t, 2)):
        return "concurrent"
    return "parallel pair"


cnt = {}
for t in itertools.combinations(range(12), 3):
    ty = ttype(t)
    a, b = cnt.get(ty, (0, 0))
    cnt[ty] = (a + (frozenset(t) in hit), b + 1)
check("5.2 triangle census", cnt == {"triangle": (72, 72), "concurrent": (0, 36), "parallel pair": (0, 112)},
      "affine line triples reached by dual triangle configurations (hit/total): %s" % cnt)

# Ceva refinement (Prop. 5.4): every configuration A,B,C;D,E,F with Ceva point G has its
# three fourth points pairwise non-collinear with G and non-collinear (a dual-affine triangle),
# and for each G all 72 dual-affine triangles occur.
ceva_ok, seen = True, {g: set() for g in R13}
nconf = 0
for A, B, C in itertools.permutations(R13, 3):
    if collinear(A, B, C):
        continue
    for D in ON[join(A, B)]:
        if D in (A, B):
            continue
        for E in ON[join(A, C)]:
            if E in (A, C):
                continue
            for F in ON[join(B, C)]:
                if F in (B, C) or collinear(D, E, F):
                    continue
                Gs = [g for g in R13 if INC[g][join(A, F)] and INC[g][join(B, E)] and INC[g][join(C, D)]]
                for G in Gs:
                    if G in (A, B, C, D, E, F):
                        continue
                    nconf += 1
                    X = [next(p for p in ON[join(G, a)] if p not in (G, a, b)) for a, b in ((A, F), (B, E), (C, D))]
                    good = (not collinear(*X)) and all(not collinear(G, X[i], X[j]) for i, j in ((0, 1), (0, 2), (1, 2)))
                    ceva_ok &= good
                    seen[G].add(frozenset(X))
ndual = [sum(1 for t in itertools.combinations([p for p in R13 if p != g], 3)
             if not collinear(*t) and all(not collinear(g, a, b) for a, b in itertools.combinations(t, 2))) for g in R13]
check("5.4 Ceva refinement census", ceva_ok and nconf > 0 and all(len(seen[g]) == 72 == ndual[g] for g in R13),
      "%d Ceva configurations; fourth points always form a dual-affine triangle; all 72 per centre occur" % nconf)

# ---------------------------------------------------------------------------
# 6. Lattice lemmas: the (G) ordering argument
# ---------------------------------------------------------------------------
x0, y0 = (0, 0), (1, 0)
wpt = add2((0, 0), add2(x0, y0), 1, -1)
assert wpt == (2, 0)
new = [N for N in ALINES if x0 not in N and y0 not in N]
offl = [p for p in AP if p not in aline(x0, y0)]
G_ok = len(new) == 5 and len(offl) == 6
present = {aline(x0, p) for p in AP if p != x0} | {aline(y0, p) for p in AP if p != y0}
order_found = None
for perm in itertools.permutations(new):
    cur, ranks = set(present), []
    for N in perm:
        best = max(sum(1 for M in cur if p in M) for p in N)
        ranks.append(best)
        cur.add(N)
    if ranks == [2, 3, 3, 3, 3]:
        order_found = perm
        break
check("6.5 ordering for (G)", G_ok and order_found is not None,
      "the 5 lines missing x,y can be added so the first meets a point with 2 present lines, the rest a point with 3")

# ---------------------------------------------------------------------------
# 8. Linear certificates (exact integer arithmetic)
# ---------------------------------------------------------------------------
VARS = ["r", "d", "q", "a", "rho", "tau", "u", "w", "b", "s", "e", "T", "hD", "h1", "m", "f1"]


def lin(**kw):
    return {k: Fr(v) for k, v in kw.items() if v}


def comb(*pairs):
    out = {}
    for c, row in pairs:
        for k, v in row.items():
            out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v}


def ev(row, pt):
    return sum(v * pt.get(k, 0) for k, v in row.items())


# every row is written as "expression <= 0"
ROW = {
    "q<=d": lin(q=1, d=-1),
    "T1: r-d<=u": lin(r=1, d=-1, u=-1),
    "T1': u<=3q-3a+tau": lin(u=1, q=-3, a=3, tau=-1),
    "T1 combined: r-d<=3q-3a+tau": lin(r=1, d=-1, q=-3, a=3, tau=-1),
    "T2: 2tau-rho<=a": lin(tau=2, rho=-1, a=-1),
    "L1: b>=r-3q+2a": lin(r=1, q=-3, a=2, b=-1),
    "L2: 2b+2rho<=5a": lin(b=2, rho=2, a=-5),
    "b<=w": lin(b=1, w=-1),
    "w<=3a-2rho": lin(w=1, a=-3, rho=2),
    "R: r-u<=q-a": lin(r=1, u=-1, q=-1, a=1),
    "C: 8tau<=6a+3rho-w": lin(tau=8, a=-6, rho=-3, w=1),
    "E: e>=a-tau": lin(a=1, tau=-1, e=-1),
    "G: 2T<=9s-12q+5a-2e": lin(T=2, s=-9, q=12, a=-5, e=2),
    "Pair: 26(r-T)<=3r+d+117(8q-2r-s)": lin(r=26 - 3 + 234, T=-26, d=-1, q=-936, s=117),
    "Ch1: hD>=3r-8q": lin(r=3, q=-8, hD=-1),
    "Ch2: h1+m>=hD-4(d-q)": lin(hD=1, d=-4, q=4, h1=-1, m=-1),
    "Ch3: 36h1<=17r-18q+6rho+18f1": lin(h1=36, r=-17, q=18, rho=-6, f1=-18),
    "Ch4: 76h1<=37r-36q+18a": lin(h1=76, r=-37, q=36, a=-18),
}

# 13/4
c134 = comb((1, lin(r=1, q=-4)), (4, ROW["q<=d"]))
check("4.2 bound 13/4", c134 == lin(r=1, d=-4), "r <= 4q and q <= d give r <= 4d, i.e. (3r+d)/r >= 13/4")

# 63/19: 2*T1 + T2 + 10*L1 + 5*L2 + 36*(q<=d)  ==  12r + 9rho - 38d <= 0
c63 = comb((2, ROW["T1 combined: r-d<=3q-3a+tau"]), (1, ROW["T2: 2tau-rho<=a"]), (10, ROW["L1: b>=r-3q+2a"]),
           (5, ROW["L2: 2b+2rho<=5a"]), (36, ROW["q<=d"]))
tight63 = dict(r=19, d=6, q=6, a=2, rho=0, tau=1, b=5)
used63 = ["T1 combined: r-d<=3q-3a+tau", "T2: 2tau-rho<=a", "L1: b>=r-3q+2a", "L2: 2b+2rho<=5a", "q<=d"]
check("8.1 certificate 63/19", c63 == lin(r=12, rho=9, d=-38) and all(ev(ROW[k], tight63) == 0 for k in used63)
      and 3 + Fr(6, 19) == Fr(63, 19) == Fr(13, 4) + Fr(5, 76),
      "2T1+T2+10L1+5L2+36(q-d) = 12r+9rho-38d; all five rows tight at (r,d,q,a,rho,tau,b)=(19,6,6,2,0,1,5); 63/19 = "
      + decimal_str(Fr(63, 19), 8))

# 10738/3231
master = comb((13, ROW["G: 2T<=9s-12q+5a-2e"]), (26, ROW["E: e>=a-tau"]), (1, ROW["Pair: 26(r-T)<=3r+d+117(8q-2r-s)"]))
check("8.2 master inequality", master == lin(r=257, q=-780, d=-1, a=-39, tau=-26), "257r <= 780q + d + 39a + 26tau")
c107 = comb((53, master), (910, ROW["R: r-u<=q-a"]), (910, ROW["T1': u<=3q-3a+tau"]), (286, ROW["C: 8tau<=6a+3rho-w"]),
            (286, ROW["b<=w"]), (1144, ROW["L1: b>=r-3q+2a"]), (429, ROW["L2: 2b+2rho<=5a"]))
fin107 = comb((1, c107), (48412, ROW["q<=d"]))
check("8.2 certificate 10738/3231", c107 == lin(r=15675, q=-48412, d=-53) and fin107 == lin(r=15675, d=-48465)
      and 48465 == 15 * 3231 and 15675 == 15 * 1045 and 3 + Fr(1045, 3231) == Fr(10738, 3231),
      "15675r <= 48412q + 53d <= 48465d, i.e. 1045r <= 3231d; 10738/3231 = " + decimal_str(Fr(10738, 3231), 8))
bw = dict(r=3231, d=1045, q=1045, a=272, rho=40, tau=139, w=640, b=640, u=2458, s=1898, e=133, T=2818)
used107 = ["G: 2T<=9s-12q+5a-2e", "E: e>=a-tau", "Pair: 26(r-T)<=3r+d+117(8q-2r-s)", "R: r-u<=q-a",
           "T1': u<=3q-3a+tau", "C: 8tau<=6a+3rho-w", "b<=w", "L1: b>=r-3q+2a", "L2: 2b+2rho<=5a", "q<=d"]
extra_proved = ["T1: r-d<=u", "T2: 2tau-rho<=a", "w<=3a-2rho"]
check("8.3 barrier point at 10738/3231", all(ev(ROW[k], bw) == 0 for k in used107)
      and all(ev(ROW[k], bw) <= 0 for k in extra_proved) and 2 * bw["a"] - bw["rho"] <= bw["w"]
      and 4 * bw["q"] - 2 * bw["a"] - bw["r"] >= 0,
      "all ten rows of the certificate are tight; T1, T2, 2a-rho<=w<=3a-2rho and r<=4q-2a also hold")

# m = 0 records (Section 10)
CERT1 = [(7392, "q<=d"), (174, "L1: b>=r-3q+2a"), (174, "b<=w"), (168, "w<=3a-2rho"), (48, "R: r-u<=q-a"),
         (48, "T1': u<=3q-3a+tau"), (6, "C: 8tau<=6a+3rho-w"), (1908, "Ch1: hD>=3r-8q"), (1908, "Ch2: h1+m>=hD-4(d-q)"),
         (53, "Ch3: 36h1<=17r-18q+6rho+18f1")]
c501 = comb(*[(c, ROW[k]) for c, k in CERT1])
check("10.2 certificate 50117/15024", c501 == lin(r=5045, d=-15024, m=-1908, f1=-954) and len(CERT1) == 10
      and 3 + Fr(5045, 15024) == Fr(50117, 15024) > Fr(10, 3),
      "10 rows: 5045r <= 15024d + 1908m + 954f1; at m=f1=0: rank/r >= 50117/15024 = " + decimal_str(Fr(50117, 15024), 8))
CERT2 = [(15626, "q<=d"), (90, "L1: b>=r-3q+2a"), (90, "b<=w"), (54, "w<=3a-2rho"), (288, "R: r-u<=q-a"),
         (288, "T1': u<=3q-3a+tau"), (36, "C: 8tau<=6a+3rho-w"), (4028, "Ch1: hD>=3r-8q"), (4028, "Ch2: h1+m>=hD-4(d-q)"),
         (53, "Ch4: 76h1<=37r-36q+18a")]
c105 = comb(*[(c, ROW[k]) for c, k in CERT2])
rec = Fr(105715, 31738)
lo = Fr(46513, 13990)
frac_closed = fdiv(rec - lo, Fr(10, 3) - lo)
mu_star = fdiv(10501 * 3231 - 1045 * 31738, 4028 * 3231)
check("10.3 certificate 105715/31738", c105 == lin(r=10501, d=-31738, m=-4028) and len(CERT2) == 10
      and 3 + Fr(10501, 31738) == rec and Fr(10738, 3231) < rec < Fr(10, 3),
      "10 rows: 10501r <= 31738d + 4028m; at m=0: rank/r >= 105715/31738 = " + decimal_str(rec, 8))
check("10.3 comparisons", rounded_str(100 * frac_closed, 2) == "71.31" and rounded_str(100 * mu_star, 2) == "5.86"
      and frac_closed == Fr(4084884, 5728709) and mu_star == Fr(762521, 13014468),
      "closes %s%% (=4084884/5728709) of the gap 46513/13990 -> 10/3; beats 10738/3231 iff m/r < %s = %s%%"
      % (rounded_str(100 * frac_closed, 2), str(mu_star), rounded_str(100 * mu_star, 2)))
# The multi-centre summation identity behind Ch3 (Section 10.1): summing over all 117 opposite pairs,
#   sum_{(p,L)} [3 h_{p,L} + (3/8) sum_{y != p} h_{y,L}] = 6 sum_{(p,L)} h_{p,L},   and the 2, 2/8 analogue.
hsym = {}
seed = 12345
for (p, L) in OPP:                      # arbitrary integer test data
    seed = (seed * 1103515245 + 12345) % (1 << 31)
    hsym[(p, L)] = seed % 97
lhs6 = sum(3 * hsym[(p, L)] + Fr(3, 8) * sum(hsym[(y, L)] for y in R13 if not INC[y][L] and y != p) for (p, L) in OPP)
lhs4 = sum(2 * hsym[(p, L)] + Fr(2, 8) * sum(hsym[(y, L)] for y in R13 if not INC[y][L] and y != p) for (p, L) in OPP)
tot = sum(hsym.values())
arith36 = all(117 * (12 * h - 4 * r_ + 6 * q_ - 2 * p_ - 6 * f_) <= 195 * r_
              for h, r_, q_, p_, f_ in itertools.product(range(0, 7), range(1, 7), range(0, 4), range(0, 3), range(0, 3))
              if 36 * h <= 17 * r_ - 18 * q_ + 6 * p_ + 18 * f_) and all(
              36 * h <= 17 * r_ - 18 * q_ + 6 * p_ + 18 * f_
              for h, r_, q_, p_, f_ in itertools.product(range(0, 7), range(1, 7), range(0, 4), range(0, 3), range(0, 3))
              if 117 * (12 * h - 4 * r_ + 6 * q_ - 2 * p_ - 6 * f_) <= 195 * r_)
check("10.1 multi-centre averaging", lhs6 == 6 * tot and lhs4 == 4 * tot and arith36,
      "sum of 3h+(3/8)sum h = 6 sum h and of 2h+(2/8)sum h = 4 sum h over all 117 pairs; 117(12h-4r+6q-2rho-6f)<=195r <=> Ch3")

# ---------------------------------------------------------------------------
# 8.4 The 51-orbit AG(2,3) polymatroid barrier at 63/19 (tau := 1)
# ---------------------------------------------------------------------------
PT = list(itertools.product(range(3), repeat=2))
LN2 = sorted({tuple(i for i, (x, y) in enumerate(PT) if (a * x + b * y - c) % 3 == 0)
              for a, b in ((1, 0), (0, 1), (1, 1), (1, 2)) for c in range(3)})
GRP = []
for a, b, c, d in itertools.product(range(3), repeat=4):
    if (a * d - b * c) % 3 == 0:
        continue
    for t, u in PT:
        pm = [PT.index(((a * x + b * y + t) % 3, (c * x + d * y + u) % 3)) for x, y in PT]
        GRP.append([LN2.index(tuple(sorted(pm[i] for i in l))) for l in LN2])
orb, reps = [-1] * 4096, []
for msk in range(4096):
    if orb[msk] < 0:
        reps.append(msk)
        for g in GRP:
            orb[sum(1 << g[i] for i in range(12) if msk >> i & 1)] = len(reps) - 1
check("8.4 orbits", len({tuple(g) for g in GRP}) == 432 and len(reps) == 51,
      "AGL(2,3) acts faithfully on the 12 lines (432 permutations); 4096 line sets form 51 orbits")
F63 = [0, 6, 10, 12, 12, 13, 13, 7, 11, 13, 13, 13, 13, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 7, 11, 13, 13, 13,
       11, 13, 13, 13, 13, 13, 13, 13, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13]
FV = [F63[o] for o in orb]
# Shannon: monotonicity f(E) >= f(E - i) (12) and elemental submodularity (66 * 2^10)
nmono = sum(1 for i in range(12) if FV[4095] < FV[4095 ^ (1 << i)])
nsub, nshan = 0, 12
for K in range(4096):
    free = [i for i in range(12) if not K >> i & 1]
    for i, j in itertools.combinations(free, 2):
        nshan += 1
        if FV[K | 1 << i] + FV[K | 1 << j] < FV[K | 1 << i | 1 << j] + FV[K]:
            nsub += 1
check("8.4 Shannon", nshan == 67596 and nmono == 0 and nsub == 0 and FV[0] == 0,
      "all 67,596 elemental Shannon inequalities hold for the barrier vector (r = 19)")


def ingleton(A, B, C, D):
    return (FV[A | B] + FV[A | C] + FV[A | D] + FV[B | C] + FV[B | D]
            - FV[A] - FV[B] - FV[C | D] - FV[A | B | C] - FV[A | B | D])


def submasks(mask):
    out, s = [], mask
    while True:
        out.append(s)
        if s == 0:
            break
        s = (s - 1) & mask
    return out


ning, minv = 0, None
for a_, b_ in ((0, 1), (0, 10)):            # the two orbits of line pairs: intersecting, parallel
    A1, B1 = 1 << a_, 1 << b_
    rest = 4095 ^ A1 ^ B1
    restl = [i for i in range(12) if rest >> i & 1]
    for c_, d_ in itertools.combinations(restl, 2):
        for Sm in submasks(rest ^ (1 << c_) ^ (1 << d_)):
            v = ingleton(A1 | Sm, B1 | Sm, (1 << c_) | Sm, (1 << d_) | Sm)
            ning += 1
            minv = v if minv is None or v < minv else minv
    for X in submasks(rest):
        for Y in submasks(rest ^ X):
            v1, v2 = ingleton(A1, B1, X, Y), ingleton(X, Y, A1, B1)
            ning += 2
            minv = min(minv, v1, v2)
state = 2026
for _ in range(200000):                      # deterministic pseudo-random block Ingleton instances
    state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
    lab = [(state >> (2 * i + 20)) % 7 for i in range(12)]      # block 0..3, base 4, unused 5,6
    blk = [sum(1 << i for i in range(12) if lab[i] == k) for k in range(5)]
    v = ingleton(blk[0] | blk[4], blk[1] | blk[4], blk[2] | blk[4], blk[3] | blk[4])
    ning += 1
    minv = min(minv, v)
check("8.4 Ingleton", minv >= 0 and ning > 450000,
      "%d Ingleton instances (all base-extended singleton families, all line-pair/set families, 200000 block samples): min slack %d"
      % (ning, minv))
q_, f2, f3c, ftri = F63[orb[1]], F63[orb[3]], F63[orb[7]], F63[orb[19]]
al = 2 * q_ - f2
rr, dd, rho_, bb, ww, tau_rep, tau_orig = 19, 6, 0, 5, 5, 1, 2
loc = {
    "q<=d": q_ <= dd, "triangle r-d<=f_tri": rr - dd <= ftri, "f_all<=r": FV[4095] <= rr,
    "T1' f_tri<=3q-3a+tau": ftri <= 3 * q_ - 3 * al + tau_rep, "T2 2tau-rho<=a": 2 * tau_rep - rho_ <= al,
    "L1": bb >= rr - 3 * q_ + 2 * al, "L2": 2 * bb + 2 * rho_ <= 5 * al, "b<=w": bb <= ww,
    "basic": tau_rep <= al and rho_ <= al and max(bb, ww, 2 * al - rho_) <= q_ and f3c <= 3 * q_ - 3 * al + rho_,
    "w<=3a-2rho": ww <= 3 * al - 2 * rho_, "edge r<=4q-2a": rr <= 4 * q_ - 2 * al,
}
check("8.4 barrier local rows (tau := 1)", all(loc.values()) and (q_, al, ftri) == (6, 2, 13),
      "q=6, a=2, f_tri=13=r-d, rho=0, tau=1, b=w=5 satisfy every row of the 63/19 system; d/r = 6/19")
check("8.4 repair", 2 * tau_orig - rho_ > al, "the unrepaired value tau = 2 violates T2 (2tau - rho <= alpha)")

# ---------------------------------------------------------------------------
# 9. Hesse charts over F_4, the pairing, and the weighing matrix W(13,9)
# ---------------------------------------------------------------------------
def labels(t):
    t2 = F4MUL[t][t]
    d1 = [t, 0, 1, t2, t]
    d2 = [0, t, 0, t2, 1]
    d3 = [F4MUL[t][a ^ b] for a, b in zip(d1, d2)]
    d4 = [a ^ F4MUL[t][b] for a, b in zip(d1, d2)]
    e = [[int(i == j) for i in range(5)] for j in range(5)]
    ej0 = [[e[j][i] ^ e[0][i] for i in range(5)] for j in range(1, 5)]
    return [e[0]] + e[1:] + ej0 + [d1, d2, d3, d4]


LV = {t: labels(t) for t in (2, 3)}
LVP = {t: [vpack(c) for c in LV[t]] for t in (2, 3)}


def chart(inf, o):
    on = [i for i in R13 if INC[i][inf]]
    c0, c1 = PTS[on[0]], PTS[on[1]]
    c2 = PTS[next(i for i in R13 if not INC[i][inf])]
    mp = lambda u, v, w: IDX[nz3([c0[k] * u + c1[k] * v + c2[k] * w for k in range(3)])]
    lab = [None] * 13
    lab[mp(o[0], o[1], 1)] = 0
    for j, (dx, dy) in enumerate(V):
        lab[mp(o[0] + dx, o[1] + dy, 1)] = 1 + j
        lab[mp(o[0] - dx, o[1] - dy, 1)] = 5 + j
        lab[mp(dx, dy, 0)] = 9 + j
    assert sorted(lab) == list(range(13))
    return lab


CH = {(L, oi): chart(L, o) for L in R13 for oi, o in enumerate(PT)}


def outer(a, b):
    codes = [F4MUL[a[i]][b[j]] for i in range(5) for j in range(5)]
    return vpack(codes)


OUT = {(t, s): [[outer(LV[t][i], LV[s][j]) for j in range(13)] for i in range(13)] for t in (2, 3) for s in (2, 3)}


def pairing(L, t, x, s, o=0, om=0):
    lp, ld, O = CH[(L, o)], CH[(x, om)], OUT[(t, s)]
    sp = F4Span(O[lp[p]][ld[M]] for p in R13 for M in R13 if INC[p][M])
    return sp.dim(), sp.contains(O[lp[x]][ld[L]])


S = [[0] * 13 for _ in R13]
well = True
for x, L in OPP:
    res = {(t, s): pairing(L, t, x, s) for t in (2, 3) for s in (2, 3)}
    a23, a22 = res[(2, 3)] == (24, True), res[(2, 2)] == (24, True)
    well &= (a23 != a22) and res[(2, 3)] == res[(3, 2)] and res[(2, 2)] == res[(3, 3)]
    S[x][L] = 1 if a23 else -1
check("9.1 frustration matrix well defined", well,
      "for each of the 117 opposite pairs exactly one root relation (equal / opposite) gives a 1-dim pairing space vanishing at (x,L)")
cent = [(L, x) for L, x in itertools.product(R13, R13) if not INC[x][L]][::13]
cent_ok = all(pairing(L, 2, x, (5 + S[x][L]) // 2, o, om) == (24, True) for L, x in cent for o in (0, 4, 8) for om in (0, 3, 7))
check("9.1 centre change", cent_ok, "sampled centre pairs reproduce the same frustrated relation")


def chi(a):
    a %= 3
    return 0 if a == 0 else (1 if a == 1 else -1)


CHI = [[chi(sum(a * b for a, b in zip(PTS[x], PTS[L]))) for L in R13] for x in R13]
DSIGN = [1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1]
check("9.2 S = D Chi D", all(S[x][L] == DSIGN[x] * CHI[x][L] * DSIGN[L] for x in R13 for L in R13),
      "S is diagonally equivalent to the quadratic-character matrix chi(x.L)")
mm = lambda A, B: [[sum(A[i][k] * B[k][j] for k in R13) for j in R13] for i in R13]
ST = [list(c) for c in zip(*S)]
I9 = [[9 * (i == j) for j in R13] for i in R13]
check("9.2 W(13,9)", mm(S, ST) == I9 and mm(ST, S) == I9 and mm(CHI, [list(c) for c in zip(*CHI)]) == I9,
      "S S^T = S^T S = 9 I_13 (and the same for chi)")
cyc = {}
for x, y in itertools.combinations(R13, 2):
    lines = [L for L in R13 if not INC[x][L] and not INC[y][L]]
    for L, M in itertools.combinations(lines, 2):
        key = (bool(INC[meet(L, M)][join(x, y)]), S[x][L] * S[x][M] * S[y][L] * S[y][M])
        cyc[key] = cyc.get(key, 0) + 1
check("9.3 4-cycle sign law", cyc == {(True, 1): 468, (False, -1): 702},
      "1170 opposite 4-cycles: product +1 iff L^M lies on xy (468 / 702)")
best, nbest, sq_ok = None, 0, True
for l in itertools.product((1, -1), repeat=13):
    Sl = [sum(S[x][L] * l[L] for L in R13) for x in R13]
    sq_ok &= sum(v * v for v in Sl) == 117
    tot1 = sum(abs(v) for v in Sl)
    if best is None or tot1 > best:
        best, nbest = tot1, 1
    elif tot1 == best:
        nbest += 1
check("9.4 frustration minimum", best == 39 and (117 - best) // 2 == 39 and nbest == 288 and sq_ok and 39 * 39 == 13 * 117,
      "max x^T S l = 39 = sqrt(13*117); min |F| = 39, attained by 288 of the 8192 line-sign vectors l; |Sl|^2 = 117 always")
dbar = [Fr(k, 13) for k in range(39, 79)]
tv_ok = all(Fr(1, 32) - Fr(9, 2) * (fdiv(1, db) - Fr(1, 4)) ** 2 == fdiv((db - 3) * (6 - db), 4 * db * db)
            and fdiv((db - 3) * (6 - db), 4 * db * db) <= Fr(1, 32) for db in dbar)
check("9.5 TV bound", tv_ok and 45 * 45 == 2025 < 2048 == 32 * 8 * 8 and Fr(1, 32) < Fr(8, 45) ** 2,
      "TV^2 <= (dbar-3)(6-dbar)/(4 dbar^2) = 1/32 - (9/2)(1/dbar - 1/4)^2 <= 1/32 < (8/45)^2  (2025 < 2048)")

# 9.6 Hesse centre independence (PGL_3(F_4)-equivalence of the nine Hesse labels across centres)
HES = {}
for t in (2, 3):
    ann = F4Span([LVP[t][9], LVP[t][10]]).nullspace(5)
    assert len(ann) == 3
    HES[t] = ann


def hesse_label(t, idx):
    return [f4dot(phi, LVP[t][idx], 5) for phi in HES[t]]


def proj_equiv(U, W):
    eqs = []
    for k, (u, w) in enumerate(zip(U, W)):
        for j in range(3):
            codes = [0] * 18
            for i in range(3):
                codes[3 * i + j] = u[i]
            codes[9 + k] = w[j]
            eqs.append(vpack(codes))
    N = F4Span(eqs).nullspace(18)
    if len(N) != 1:
        return False
    n = N[0]
    if not all(vcoef(n, 9 + k) for k in range(9)):
        return False
    g = [vpack([vcoef(n, 3 * i + j) for j in range(3)]) for i in range(3)]
    return F4Span(g).dim() == 3


hc = 0
for L in R13:
    aff = [p for p in R13 if not INC[p][L]]
    for t in (2, 3):
        base = [hesse_label(t, CH[(L, 0)][p]) for p in aff]
        for oo in range(9):
            hc += proj_equiv(base, [hesse_label(t, CH[(L, oo)][p]) for p in aff])
check("9.6 Hesse centre independence", hc == 234,
      "234/234 (line, root, centre): the nine Hesse labels are PGL_3(F_4)-equivalent to those at the base centre")

# 9.7 pointed 4-caps
C4 = [c for c in itertools.combinations(R13, 4)
      if all(len({meet(a, b) for a, b in itertools.combinations(tr, 2)}) == 3 for tr in itertools.combinations(c, 3))]
PC = {}
for c in C4:
    for x in R13:
        if any(INC[x][L] for L in c):
            continue
        for L4 in c:
            PC.setdefault((x, L4), []).append(frozenset(L for L in c if L != L4))
pen = set(THRU[0])
ks = {k: [len(pen & H) for H in v] for k, v in PC.items()}
mxs, mns = sum(max(v) for v in ks.values()), sum(min(v) for v in ks.values())
cp = (Fr(mxs, 351) - Fr(4, 13)) * Fr(13, 9)
cn = (Fr(4, 13) - Fr(mns, 351)) * Fr(13, 9)
tvb = fdiv(cp * cn, cp + cn)


def marg(sel):
    g = []
    for L in R13:
        tot2 = Fr(0)
        for k, v in PC.items():
            am = [H for H, kk in zip(v, ks[k]) if kk == sel(ks[k])]
            tot2 += sum(Fr(1, 351 * len(am)) for H in am if L in H)
        g.append(tot2)
    return {g[L] for L in pen}, {g[L] for L in R13 if L not in pen}


check("9.7 pointed 4-caps", len(C4) == 234 and len(PC) == 117 and {len(v) for v in PC.values()} == {24}
      and (mxs, mns) == (180, 0) and (cp, cn, tvb) == (Fr(8, 27), Fr(4, 9), Fr(8, 45))
      and marg(max) == ({Fr(5, 39)}, {Fr(19, 351)}) and marg(min) == ({Fr(0)}, {Fr(1, 9)}),
      "234 four-caps; 24 pointed triples per opposite pair; pencil extremes 180/0; budget 8/27*4/9/(8/27+4/9) = 8/45")

# ---------------------------------------------------------------------------
# 7. Size three: finite combinatorics of the closing argument
# ---------------------------------------------------------------------------
check("7.4 counting", [h for h in range(14) if h * (13 - h) <= 39] == [0, 1, 2, 3, 4, 9, 10, 11, 12, 13],
      "h(13-h) <= 39 iff h <= 4 or h >= 9")


def no_exact_two(Hset):
    return all(sum(1 for p in ON[L] if p in Hset) != 2 for L in R13)


small_ok = True
for k in range(1, 5):
    for Hset in itertools.combinations(R13, k):
        if no_exact_two(set(Hset)):
            small_ok &= any(all(INC[p][L] for p in Hset) for L in R13)
check("7.4 triangle argument", small_ok, "every set of at most 4 points meeting no line in exactly 2 points is collinear")
cyc_ok = True
for I in R13:
    for k in range(0, 5):
        for Dl in itertools.combinations(R13, k):
            Hl = [L for L in R13 if L not in Dl]
            found = False
            for L, M in itertools.combinations([L for L in Hl if L != I], 2):
                if meet(L, I) == meet(M, I):
                    continue
                o = meet(L, M)
                others = [N for N in THRU[o] if N not in (L, M)]
                xs = [p for p in ON[others[0]] if p != o and not INC[p][I]]
                ys = [p for p in ON[others[1]] if p != o and not INC[p][I]]
                if xs and ys and not INC[o][I]:
                    x, y = xs[0], ys[0]
                    if (not INC[x][L] and not INC[x][M] and not INC[y][L] and not INC[y][M]
                            and not INC[o][join(x, y)] and INC[meet(L, M)][join(x, y)] is False):
                        found = True
                        break
            cyc_ok &= found
check("7.4 forbidden 4-cycle", cyc_ok,
      "for every line I and every set of >= 9 lines, a cycle x,L,y,M with points off I, all pairs opposite, L^M not on xy exists")



def perm_parity(perm):
    seen, par_ = set(), 0
    for a0 in perm:
        if a0 in seen:
            continue
        n_, b0 = 0, a0
        while b0 not in seen:
            seen.add(b0)
            b0 = perm[b0]
            n_ += 1
        par_ += n_ - 1
    return par_ % 2


pp = {}
for x, y in itertools.permutations(R13, 2):
    for L, M in itertools.permutations([L for L in R13 if not INC[x][L] and not INC[y][L]], 2):
        comp = {N: join(meet(join(meet(N, L), y), M), x) for N in THRU[x]}
        key = (bool(INC[meet(L, M)][join(x, y)]), perm_parity(comp), CHI[x][L] * CHI[x][M] * CHI[y][L] * CHI[y][M])
        pp[key] = pp.get(key, 0) + 1
check("7.3 perspectivity parity", pp == {(True, 0, 1): 1872, (False, 1, -1): 2808},
      "rays(x)->L->rays(y)->M->rays(x) is odd iff L^M not on xy iff the chi-product is -1 (ordered cycles)")

# 9.6' the nine Hesse labels of every chart form a Hesse configuration: three are dependent iff collinear
hes_ok = True
for L in R13:
    aff = [p for p in R13 if not INC[p][L]]
    for t in (2, 3):
        for oo in range(9):
            hl = {p: vpack(hesse_label(t, CH[(L, oo)][p])) for p in aff}
            for a0, b0, c0 in itertools.combinations(aff, 3):
                dep = F4Span([hl[a0], hl[b0], hl[c0]]).dim() < 3
                hes_ok &= dep == collinear(a0, b0, c0)
check("9.6 Hesse configuration", hes_ok,
      "in all 234 charts, three of the nine Hesse labels are linearly dependent iff the points are collinear")

# ---------------------------------------------------------------------------
elapsed_ms = (time.perf_counter_ns() - T_START) // 1000000
print("ALL %d CHECKS PASSED in %d ms" % (len(CHECKS), elapsed_ms))
sys.exit(0)
