"""verify.py -- exact verification script for the monograph

  Kernel-Star Fano Designs and Joint Lattice Bounds on M_3(F_3), Incompatible
  Rectangle Flags, and Distributed-Control Network Complexity   (G. Naik, December 2026)

Run:   python3 -B -W error verify.py          (exit status 0 means every check passed)

Pure standard library and strictly zero-float.  All arithmetic uses int, bool and
fractions.Fraction.  Section [0] audits this file: the raw source contains no slash
character and no double star at all, and the syntax tree contains no float or complex
literal, no true division, floor division or power operator, none of the names float,
complex, round, pow, eval, exec, compile, __import__, and no import outside
{ast, sys, itertools, fractions, collections}.  Exact quotients are formed with Fraction
and the helper fdiv; integer quotients with divmod.  Pseudo-randomness comes from fixed
integer linear congruential generators, so every run is identical.

Sections (paper sections in brackets):
  [0]  self-audit
  [1]  M_3(F_3): rank shells, explicit normal forms a x b = diag(I_r, 0)          [Sec. 5]
  [2]  Fano law and dual Fano law in characteristic 2, failure over F_3          [Sec. 2]
  [3]  flag calculus on random binary flags: two-flag lemma, sum flags, duality,
       quadrangle identity, doubled levels, regradings                           [Secs. 4-5]
  [4]  inequality N2: Fano plane, PG(2,3), random binary configurations, all 18
       steps of the proof and the exact bookkeeping identity                    [Sec. 3]
  [5]  the 14-matrix kernel-star design and its 13 half-faces                    [Sec. 6]
  [6]  Theorem A and the range-one consequences                                  [Sec. 6]
  [7]  ranges two and three: certificates, robust primal histograms              [Sec. 7]
  [8]  nested 13:6 level caps: exact relaxation value                           [Sec. 8]
  [9]  binary realization lemma; rectangle flags (Walsh analysis)                [Secs. 9-10]
  [9b] genuine range-2 and range-3 rectangle-flag placements                     [Sec. 10]
  [10] the regular monoid module F_2[M_3(F_3)]                                   [Sec. 11]
  [11] window regime: parameters, matched-window entropy, bookkeeping           [Sec. 12]
  [12] store-and-forward routing                                                 [Sec. 13]
  [13] witness parity in F_2 tensor contractions                                 [Sec. 13]
  [14] pinning lemma and the fixed-control circuit                               [Sec. 13]
  [15] priced ports: Kraft, direct wires, fixed matchings, the centre            [Sec. 14]
  [16] the form cap                                                              [Sec. 14]
"""
import ast
import sys
import itertools
from fractions import Fraction
from collections import Counter

NCHK = [0]


def ok(cond, what):
    if not cond:
        print("CHECK FAILED:", what)
        sys.exit(1)
    NCHK[0] += 1


def section(tag, title):
    print("[%s] %s" % (tag, title), flush=True)


def Fr(a, b=1):
    return Fraction(a, b)


def fdiv(a, b):
    """Exact quotient of a by b (int or Fraction), formed without a division operator."""
    b = Fraction(b)
    return Fraction(a) * Fraction(b.denominator, b.numerator)


def floordiv(a, b):
    return divmod(a, b)[0]


def ipow(base, e):
    """base to the power e (integer e >= 0) by square and multiply."""
    result = base - base + 1
    while e > 0:
        if e & 1:
            result = result * base
        base = base * base
        e >>= 1
    return result


def sq(x):
    return x * x


def neg1(k):
    """(-1) to the power k for an integer k."""
    return -1 if k & 1 else 1


# ---------------------------------------------------------------------------
# [0] self-audit
# ---------------------------------------------------------------------------
def self_audit():
    section("0", "self-audit: no slash, no double star, no float, restricted names and imports")
    with open(__file__, encoding="utf-8") as fh:
        src = fh.read()
    ok(src.count(chr(47)) == 0, "the source contains no slash character")
    ok(src.count(chr(42) + chr(42)) == 0, "the source contains no double star")
    tree = ast.parse(src)
    banned = {"float", "complex", "round", "pow", "eval", "exec", "compile", "__import__"}
    allowed = {"ast", "sys", "itertools", "fractions", "collections"}
    nconst = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            nconst += 1
            ok(type(node.value).__name__ not in ("float", "complex"), "float or complex literal")
        if isinstance(node, (ast.BinOp, ast.AugAssign)):
            ok(type(node.op).__name__ not in ("Div", "FloorDiv", "Pow"), "division or power operator")
        if isinstance(node, ast.Name):
            ok(node.id not in banned, "banned name " + node.id)
        if isinstance(node, ast.Attribute):
            ok(node.attr not in banned, "banned attribute " + node.attr)
        if isinstance(node, ast.Import):
            for al in node.names:
                ok(al.name.split(".")[0] in allowed, "import " + al.name)
        if isinstance(node, ast.ImportFrom):
            ok((node.module or "").split(".")[0] in allowed, "from-import " + str(node.module))
    ok(nconst > 500, "the audit walked the whole file")


# ---------------------------------------------------------------------------
# [1] M_3(F_3)
# ---------------------------------------------------------------------------
def rank3(rows):
    """Rank over F_3; every nonzero element of F_3 is its own inverse."""
    rows = [[v % 3 for v in r] for r in rows]
    ncol = len(rows[0]) if rows else 0
    r = 0
    for c in range(ncol):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c]:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = rows[r][c]
        rows[r] = [(v * inv) % 3 for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                fct = rows[i][c]
                rows[i] = [(rows[i][j] - fct * rows[r][j]) % 3 for j in range(ncol)]
        r += 1
    return r


def M(rows):
    return tuple(tuple(x % 3 for x in r) for r in rows)


def madd(a, b):
    return tuple(tuple((a[i][j] + b[i][j]) % 3 for j in range(3)) for i in range(3))


def msub(a, b):
    return tuple(tuple((a[i][j] - b[i][j]) % 3 for j in range(3)) for i in range(3))


def mmul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))


def transpose(a):
    return tuple(tuple(a[j][i] for j in range(3)) for i in range(3))


def rk(a):
    return rank3(a)


ALL = [tuple(tuple(v[3 * i:3 * i + 3]) for i in range(3)) for v in itertools.product(range(3), repeat=9)]
VECS3 = list(itertools.product(range(3), repeat=3))
I3 = M([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
ZERO3 = M([[0, 0, 0], [0, 0, 0], [0, 0, 0]])


def kernel(a):
    return frozenset(v for v in VECS3 if all(sum(a[i][k] * v[k] for k in range(3)) % 3 == 0 for i in range(3)))


def det3(a):
    return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
            - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])) % 3


def normal_form(x):
    """Invertible a, b and r with a x b = diag(I_r, 0), by row and column operations."""
    X = [list(r) for r in x]
    A = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    B = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    r = 0
    while True:
        piv = None
        for i in range(r, 3):
            for j in range(r, 3):
                if X[i][j] % 3 and piv is None:
                    piv = (i, j)
        if piv is None:
            break
        i, j = piv
        X[r], X[i] = X[i], X[r]
        A[r], A[i] = A[i], A[r]
        for row in X:
            row[r], row[j] = row[j], row[r]
        for row in B:
            row[r], row[j] = row[j], row[r]
        s = X[r][r]
        X[r] = [(v * s) % 3 for v in X[r]]
        A[r] = [(v * s) % 3 for v in A[r]]
        for i2 in range(3):
            if i2 != r and X[i2][r] % 3:
                fct = X[i2][r]
                X[i2] = [(X[i2][k] - fct * X[r][k]) % 3 for k in range(3)]
                A[i2] = [(A[i2][k] - fct * A[r][k]) % 3 for k in range(3)]
        for j2 in range(3):
            if j2 != r and X[r][j2] % 3:
                fct = X[r][j2]
                for row in X:
                    row[j2] = (row[j2] - fct * row[r]) % 3
                for row in B:
                    row[j2] = (row[j2] - fct * row[r]) % 3
        r += 1
    return M(A), M(B), r


def sec1():
    section("1", "M_3(F_3): rank shells (1, 338, 8112, 11232); a x b = diag(I_r,0) for all 19683 x")
    cnt = Counter(rk(x) for x in ALL)
    ok([cnt[r] for r in range(4)] == [1, 338, 8112, 11232], "shell sizes")
    ok(26 * 24 * 18 == 11232 and floordiv(26 * 26, 2) == 338 and 19683 - 1 - 338 - 11232 == 8112,
       "shell sizes by counting")
    for x in ALL:
        a, b, r = normal_form(x)
        ok(det3(a) != 0 and det3(b) != 0, "normal form matrices invertible")
        C = M([[1 if (i == j and i < r) else 0 for j in range(3)] for i in range(3)])
        ok(mmul(mmul(a, x), b) == C and r == rk(x), "a x b = C_r")


# ---------------------------------------------------------------------------
# [2] subspace lattices over F_2 (bitmask vectors) and over F_3; Fano laws
# ---------------------------------------------------------------------------
def span2(gens):
    s = {0}
    for g in gens:
        if g not in s:
            s = s | {x ^ g for x in s}
    return frozenset(s)


def dim2(S):
    return len(S).bit_length() - 1


def add2(A, B):
    return span2(list(A) + list(B))


def span3(gens):
    s = {(0, 0, 0)}
    for g in gens:
        s = {tuple((a[i] + c * g[i]) % 3 for i in range(3)) for a in s for c in range(3)}
    return frozenset(s)


def dim3(S):
    k = 0
    while ipow(3, k) < len(S):
        k += 1
    return k


def add3(A, B):
    return span3(list(A) + list(B))


class LCG:
    def __init__(self, seed):
        self.s = seed

    def next(self, n):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.s >> 33) % n


def fano_sides(A1, A2, A3, A4, add):
    lhs = add(A1, A4) & add(A2, A3)
    rhs = add(add(A1, A2) & add(A3, A4), add(A1, A3) & add(A2, A4))
    return lhs, rhs


def dual_fano_sides(A1, A2, A3, A4, add):
    small = add(A1 & A2, A3 & A4) & add(A1 & A3, A2 & A4)
    big = add(A1 & A4, A2 & A3)
    return small, big


def sec2():
    section("2", "Fano and dual Fano laws: all 16^4 quadruples in F_2^3, 3000 random in F_2^5; failure over F_3")
    subs = sorted({span2([v for v in range(1, 8) if (mask >> (v - 1)) & 1]) for mask in range(128)}, key=sorted)
    ok(len(subs) == 16, "16 subspaces of F_2^3")
    for A1, A2, A3, A4 in itertools.product(subs, repeat=4):
        l, r = fano_sides(A1, A2, A3, A4, add2)
        ok(l <= r, "Fano law in F_2^3")
        s, b = dual_fano_sides(A1, A2, A3, A4, add2)
        ok(s <= b, "dual Fano law in F_2^3")
    rng = LCG(167)
    for _ in range(3000):
        quad = [span2([rng.next(32) for _ in range(rng.next(4))]) for _ in range(4)]
        l, r = fano_sides(*quad, add2)
        ok(l <= r, "Fano law in F_2^5")
        s, b = dual_fano_sides(*quad, add2)
        ok(s <= b, "dual Fano law in F_2^5")
    e1, e2, e3, d = (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)
    l, r = fano_sides(span3([e1]), span3([e2]), span3([e3]), span3([d]), add3)
    ok((not l <= r) and l == span3([(0, 1, 1)]) and r == span3([(1, 1, 0), (1, 0, 1)]),
       "Fano law fails for the frame of PG(2,3)")

    def line(nrm):
        return frozenset(v for v in VECS3 if sum(nrm[i] * v[i] for i in range(3)) % 3 == 0)
    s, b = dual_fano_sides(line(e1), line(e2), line(e3), line(d), add3)
    ok(not s <= b, "dual Fano law fails for the dual frame of PG(2,3)")


# ---------------------------------------------------------------------------
# [3] flag calculus over F_2
# ---------------------------------------------------------------------------
ZERO2 = frozenset([0])


def full2(n):
    return frozenset(range(1 << n))


def cut(F, i, n):
    """Cut F_i of a flag stored as the tuple (F_1, ..., F_M)."""
    if i <= 0:
        return full2(n)
    if i > len(F):
        return ZERO2
    return F[i - 1]


def hist(F, G, n):
    m1, m2 = len(F), len(G)
    g = {(i, j): dim2(cut(F, i, n) & cut(G, j, n)) for i in range(m1 + 2) for j in range(m2 + 2)}
    return {(i, j): g[i, j] - g[i + 1, j] - g[i, j + 1] + g[i + 1, j + 1] for i in range(m1 + 1) for j in range(m2 + 1)}


def d2f(F, G, n):
    return sum(v * sq(i - j) for (i, j), v in hist(F, G, n).items())


def rhof(F, G, n):
    return sum(v * abs(i - j) for (i, j), v in hist(F, G, n).items())


def delta2(R, S):
    return dim2(add2(R, S)) - dim2(R & S)


def trace(F):
    return sum(dim2(S) for S in F)


def pairing(F, G, n):
    return sum(dim2(cut(F, s, n) & cut(G, t, n)) for s in range(1, len(F) + 1) for t in range(1, len(G) + 1))


def flagsum(F, G, n):
    out = []
    for h in range(1, len(F) + len(G) + 1):
        acc = ZERO2
        for i in range(0, h + 1):
            acc = add2(acc, cut(F, i, n) & cut(G, h - i, n))
        out.append(acc)
    return tuple(out)


def restrict_trace(F, U):
    return sum(dim2(S & U) for S in F)


def perp2(S, n):
    return frozenset(v for v in range(1 << n) if all(bin(v & s).count("1") % 2 == 0 for s in S))


def opflag(F, n):
    m = len(F)
    return tuple(perp2(cut(F, m + 1 - i, n), n) for i in range(1, m + 1))


def rand_flag(rng, n, m):
    F = []
    pool = list(range(1 << n))
    for _ in range(m):
        S = span2([pool[rng.next(len(pool))] for _ in range(rng.next(n + 1))])
        F.append(S)
        pool = sorted(S)
    return tuple(F)


def regrade(F, c, n):
    """Regraded flag G_s = F_{t(s)}, t(s) = min{t : phi(t) >= s}, of range phi(m)."""
    ph = [0]
    for t in c:
        ph.append(ph[-1] + t)
    out = []
    for s in range(1, ph[-1] + 1):
        t = min(t for t in range(len(ph)) if ph[t] >= s)
        out.append(cut(F, t, n))
    return tuple(out), ph


def sec3():
    section("3", "flag calculus on 1600 random binary flag quadruples (ranges 1 and 2)")
    rng = LCG(31337)
    for trial in range(1600):
        m = 1 + trial % 2
        n = 3 + rng.next(2)
        A, As, B, Bs = [rand_flag(rng, n, m) for _ in range(4)]
        quad = (A, As, B, Bs)
        for X in quad:
            for Y in quad:
                h = hist(X, Y, n)
                ok(all(v >= 0 for v in h.values()), "two-flag histogram nonnegative")
                ok(sum(h.values()) == n, "total mass is the dimension")
                ok(d2f(X, Y, n) == pairing(X, X, n) + pairing(Y, Y, n) - 2 * pairing(X, Y, n),
                   "d^2 = [F,F] + [G,G] - 2[F,G]")
                ok(rhof(X, Y, n) == sum(delta2(cut(X, t, n), cut(Y, t, n)) for t in range(1, m + 1)),
                   "rho = sum of cut distances")
        # two-flag lemma (a) for the upper sets {s + t >= h}; sum-flag lemma (a), (b)
        h = hist(A, B, n)
        S = flagsum(A, B, n)
        for k in range(0, 2 * m + 2):
            ok(dim2(cut(S, k, n)) == sum(v for (x, y), v in h.items() if x + y >= k), "|(F+G)_k| = mass of x+y >= k")
            inter = full2(n)
            for i in range(-1, m + 3):
                inter = inter & add2(cut(A, i, n), cut(B, k + 1 - i, n))
            ok(cut(S, k, n) == inter, "(F+G)_k = intersection of F_i + G_(k+1-i)")
        ok(trace(S) == trace(A) + trace(B), "trace is additive under flag sums")
        # duality
        for X, Y in ((A, B), (As, Bs)):
            hx = hist(X, Y, n)
            ho = hist(opflag(X, n), opflag(Y, n), n)
            ok(all(ho[(x, y)] == hx[(m - x, m - y)] for (x, y) in ho), "m_xy(X^op,Y^op) = m_(M-x,M-y)(X,Y)")
            ok(d2f(opflag(X, n), opflag(Y, n), n) == d2f(X, Y, n), "d^2 invariant under duality")
        DA, DB = flagsum(A, As, n), flagsum(B, Bs, n)
        ok(opflag(DA, n) == flagsum(opflag(A, n), opflag(As, n), n), "(A + A*)^op = A^op + A*^op")
        # quadrangle identity with explicit eta terms
        lhs = d2f(A, B, n) + d2f(B, As, n) + d2f(As, Bs, n) + d2f(Bs, A, n) - d2f(A, As, n) - d2f(B, Bs, n)
        eta_AB = pairing(DA, B, n) - pairing(A, B, n) - pairing(As, B, n)
        eta_ABs = pairing(DA, Bs, n) - pairing(A, Bs, n) - pairing(As, Bs, n)
        eta_BDA = pairing(DB, DA, n) - pairing(B, DA, n) - pairing(Bs, DA, n)
        dd = d2f(DA, DB, n)
        ok(lhs == dd + 2 * (eta_AB + eta_ABs + eta_BDA), "quadrangle identity")
        ok(eta_AB >= 0 and eta_ABs >= 0 and eta_BDA >= 0, "eta terms nonnegative")
        for U in list(B) + list(Bs):
            ok(restrict_trace(DA, U) >= restrict_trace(A, U) + restrict_trace(As, U), "eta_A(U) >= 0 cutwise")
        rr = rhof(DA, DB, n)
        ok(rr <= dd, "rho <= d^2")
        ok(rr == sum(delta2(DA[k], DB[k]) for k in range(2 * m)), "rho(D_A, D_B) = sum of level distances")
        ok(DA[0] == add2(A[0], As[0]) and DA[2 * m - 1] == (A[m - 1] & As[m - 1]), "bottom and top cuts of D_A")
        # doubled category: level h of the A^op component is the perp of level 2m+1-h
        oA, oB = opflag(DA, n), opflag(DB, n)
        for k in range(1, 2 * m + 1):
            ok(oA[k - 1] == perp2(DA[2 * m - k], n), "A^op level h = perp of level 2m+1-h")
            ok(delta2(oA[k - 1], oB[k - 1]) == delta2(DA[2 * m - k], DB[2 * m - k]), "perp preserves delta")
        twice_top = delta2(DA[2 * m - 1], DB[2 * m - 1]) + delta2(oA[2 * m - 1], oB[2 * m - 1])
        twice_rho = rr + rhof(oA, oB, n)
        ok(2 * twice_top <= twice_rho, "doubled level-2m distance <= half the doubled rho")
        # regradings are push-forwards; bottom and top cuts
        c = tuple(rng.next(3) for _ in range(m))
        if any(c):
            GA, ph = regrade(A, c, n)
            GB, _ = regrade(B, c, n)
            hg = hist(GA, GB, n)
            push = Counter()
            for (x, y), v in hist(A, B, n).items():
                push[(ph[x], ph[y])] += v
            ok(all(hg[key] == push[key] for key in hg), "regraded histogram is the push-forward")
            sup = [i + 1 for i, ci in enumerate(c) if ci > 0]
            ok(GA[0] == cut(A, min(sup), n) and GA[-1] == cut(A, max(sup), n), "bottom and top cuts of a regrading")


# ---------------------------------------------------------------------------
# [4] the characteristic-2 inequality N2 and every step of its proof
# ---------------------------------------------------------------------------
INC = {'U': 'ABd', 'V': 'ACe', 'W': 'BCf', 'X': 'ADf', 'Y': 'BDe', 'Z': 'CDd', 'T': 'de'}
PTS = 'ABCDdef'
LNS = 'UVWXYZT'


class Lat:
    def __init__(self, add, dim):
        self.add = add
        self.dim = dim

    def J(self, a, b):
        return self.dim(a & b)

    def F(self, a, b):
        return self.dim(a) - self.dim(a & b)


def N2(p, l, L):
    s = sum(L.F(p[q], l[k]) for k, qs in INC.items() for q in qs)
    s += L.J(p['f'], l['T']) + L.J(p['A'], p['D']) + L.J(p['B'], p['C'])
    s += L.dim(l['X']) + L.dim(l['W']) + L.dim(l['U'] & l['Z']) + L.dim(l['V'] & l['Y'])
    s -= sum(L.dim(p[q]) for q in PTS)
    return s


def n2_steps(p, l, L):
    """The 18 inequalities (I1)-(I18) of the proof; their slacks add up to N2 exactly."""
    A, B, C, D, d, e, f = [p[q] for q in PTS]
    U, V, W, X, Y, Z, T = [l[k] for k in LNS]
    ad, F, J, dm = L.add, L.F, L.J, L.dim
    S1 = ad(A, B) & ad(C, D)
    S2 = ad(A, C) & ad(B, D)
    S3 = ad(A, D) & ad(B, C)
    ok(S3 <= ad(S1, S2), "Fano law: S3 lies in S1 + S2")
    UZ, VY = U & Z, V & Y
    steps = [
        (F(f, T), F(f, S3) + F(S3, T)),                                              # I1  (R1)
        (F(S3, T), F(ad(S1, S2), T)),                                                # I2  (Fano, R2)
        (F(ad(S1, S2), T), F(S1, T) + F(S2, T)),                                     # I3  (R3)
        (F(f, S3), F(f, ad(A, D)) + F(f, ad(B, C))),                                 # I4  (R4)
        (F(f, ad(A, D)), F(f, X) + F(X, ad(A, D))),                                  # I5  (R1)
        (F(X, ad(A, D)), dm(X) - dm(A) - dm(D) + F(A, X) + F(D, X) + J(A, D)),       # I6  (R5)
        (F(f, ad(B, C)), F(f, W) + F(W, ad(B, C))),                                  # I7  (R1)
        (F(W, ad(B, C)), dm(W) - dm(B) - dm(C) + F(B, W) + F(C, W) + J(B, C)),       # I8  (R5)
        (F(S1, T), F(S1, UZ) + F(UZ, T)),                                            # I9  (R1)
        (F(S1, UZ), F(ad(A, B), U) + F(ad(C, D), Z)),                                # I10 (R4, R2)
        (F(ad(A, B), U) + F(ad(C, D), Z), F(A, U) + F(B, U) + F(C, Z) + F(D, Z)),    # I11 (R3)
        (F(UZ, T), F(UZ, d) + F(d, T)),                                              # I12 (R1)
        (F(UZ, d), dm(UZ) - dm(d) + F(d, U) + F(d, Z)),                              # I13 (R6, R4)
        (F(S2, T), F(S2, VY) + F(VY, T)),                                            # I14 (R1)
        (F(S2, VY), F(ad(A, C), V) + F(ad(B, D), Y)),                                # I15 (R4, R2)
        (F(ad(A, C), V) + F(ad(B, D), Y), F(A, V) + F(C, V) + F(B, Y) + F(D, Y)),    # I16 (R3)
        (F(VY, T), F(VY, e) + F(e, T)),                                              # I17 (R1)
        (F(VY, e), dm(VY) - dm(e) + F(e, V) + F(e, Y)),                              # I18 (R6, R4)
    ]
    ok(len(steps) == 18, "eighteen steps")
    for idx, (lo, hi) in enumerate(steps):
        ok(lo <= hi, "step I%d of the proof of N2" % (idx + 1))
    ok(dm(f) == J(f, T) + F(f, T), "identity |f| = J(f,T) + F(f,T)")
    ok(sum(hi - lo for lo, hi in steps) == N2(p, l, L), "the 18 slacks add up to N2")
    for (P, Q, Lx) in ((A, D, X), (B, C, W)):
        ok(dm(Lx & ad(P, Q)) >= dm(ad(P & Lx, Q & Lx)), "modular containment in (R5)")


def sec4():
    section("4", "N2: 0 on the Fano plane, -1 on PG(2,3), >= 0 on 6000 random binary configurations, all 18 steps")
    L2 = Lat(add2, dim2)
    pts = {'A': 4, 'B': 2, 'C': 1, 'D': 7, 'd': 6, 'e': 5, 'f': 3}
    P = {k: span2([v]) for k, v in pts.items()}
    fano_lines = {'U': 'ABd', 'V': 'ACe', 'W': 'BCf', 'X': 'ADf', 'Y': 'BDe', 'Z': 'CDd', 'T': 'def'}
    for k, qs in fano_lines.items():
        ok(pts[qs[0]] ^ pts[qs[1]] == pts[qs[2]], "Fano plane line " + k)
    Lg = {k: span2([pts[q] for q in qs]) for k, qs in fano_lines.items()}
    ok(N2(P, Lg, L2) == 0, "N2 = 0 on the Fano plane")
    n2_steps(P, Lg, L2)
    rng = LCG(2026)
    mn = None
    for _ in range(6000):
        n = 3 + rng.next(3)
        p = {}
        for q in PTS:
            k = (0, 1, 1, 1, 2)[rng.next(5)]
            p[q] = span2([1 + rng.next((1 << n) - 1) for _ in range(k)])
        l = {}
        for k, qs in INC.items():
            gens = []
            for q in qs:
                if rng.next(100) < 85:
                    gens += list(p[q])
            if rng.next(100) < 30:
                gens.append(1 + rng.next((1 << n) - 1))
            l[k] = span2(gens)
        v = N2(p, l, L2)
        ok(v >= 0, "N2 >= 0 on a random binary configuration")
        n2_steps(p, l, L2)
        mn = v if mn is None else min(mn, v)
    ok(mn == 0, "N2 attains 0 on the random sample")
    L3 = Lat(add3, dim3)
    p3 = {'A': (1, 0, 0), 'B': (0, 1, 0), 'C': (0, 0, 1), 'D': (1, 1, 1), 'd': (1, 1, 0), 'e': (1, 0, 1), 'f': (0, 1, 1)}
    P3 = {k: span3([v]) for k, v in p3.items()}
    L3s = {k: span3([p3[q] for q in qs]) for k, qs in INC.items()}
    ok(N2(P3, L3s, L3) == -1, "N2 = -1 on PG(2,3)")
    ok(p3['f'] not in L3s['T'], "over F_3 the point f is not on the line T = de")
    print("   N2 minimum on the random binary sample:", mn)


# ---------------------------------------------------------------------------
# [5] the kernel-star design in M_3(F_3)
# ---------------------------------------------------------------------------
PROJ_PT = {'A': (1, 0, 0), 'B': (0, 1, 0), 'C': (0, 0, 1), 'D': (1, 1, 1), 'd': (1, 1, 0), 'e': (1, 0, 1), 'f': (0, 1, 1)}
NORMAL = {'U': (0, 0, 1), 'V': (0, 1, 0), 'W': (1, 0, 0), 'X': (0, 1, 2), 'Y': (1, 0, 2), 'Z': (1, 2, 0), 'T': (1, 2, 2)}
DESIGN = {
    'U': M([[0, 0, 1], [0, 0, 0], [0, 0, 0]]),
    'V': M([[0, 0, 0], [0, 0, 0], [0, 1, 0]]),
    'W': M([[0, 0, 0], [1, 0, 0], [0, 0, 0]]),
    'X': M([[0, 1, 2], [0, 0, 0], [0, 1, 2]]),
    'Y': M([[2, 0, 1], [2, 0, 1], [0, 0, 0]]),
    'Z': M([[0, 0, 0], [2, 1, 0], [1, 2, 0]]),
    'T': M([[1, 2, 2], [1, 2, 2], [2, 1, 1]]),
    'A': M([[0, 1, 2], [0, 0, 0], [0, 2, 2]]),
    'B': M([[2, 0, 2], [2, 0, 1], [0, 0, 0]]),
    'C': M([[0, 0, 0], [1, 0, 0], [0, 1, 0]]),
    'D': M([[2, 0, 1], [1, 1, 1], [1, 2, 0]]),
    'd': M([[0, 0, 1], [2, 1, 0], [1, 2, 0]]),
    'e': M([[1, 2, 2], [1, 2, 2], [2, 2, 1]]),
    'f': M([[0, 1, 2], [1, 0, 0], [0, 1, 2]]),
}
SP = {'A': 'XUV', 'B': 'UWY', 'C': 'VWZ', 'D': 'XYZ', 'd': 'UZT', 'e': 'VYT', 'f': 'XW'}
PAIRS = {'A': ('X', 'V'), 'B': ('U', 'Y'), 'C': ('V', 'W'), 'D': ('Y', 'Z'), 'd': ('U', 'Z'), 'e': ('V', 'T'), 'f': ('X', 'W')}
SINGLE = {'A': 'U', 'B': 'W', 'C': 'Z', 'D': 'X', 'd': 'T', 'e': 'Y'}
QMAT = {'A': M([[0, 1, 1], [0, 0, 0], [0, 2, 2]]), 'B': M([[2, 0, 2], [1, 0, 1], [0, 0, 0]]),
        'C': M([[0, 0, 0], [2, 2, 0], [2, 2, 0]]), 'D': M([[2, 2, 2], [1, 1, 1], [1, 1, 1]]),
        'd': M([[2, 1, 2], [1, 2, 1], [2, 1, 2]]), 'e': M([[2, 2, 1], [2, 2, 1], [2, 2, 1]])}


def is_face(P, Q):
    """{0, P, Q, P+Q}: P, Q of rank 1; P+Q and P-Q of rank 2."""
    return rk(P) == 1 and rk(Q) == 1 and rk(madd(P, Q)) == 2 and rk(msub(P, Q)) == 2


def sec5():
    section("5", "kernel-star design: kernels, incidences, 13 half-faces, rank-2 and rank-3 witnesses")
    y = DESIGN
    for q, v in PROJ_PT.items():
        ok(rk(y[q]) == 2 and kernel(y[q]) == span3([v]), "point label " + q)
    for k, nrm in NORMAL.items():
        ok(rk(y[k]) == 1 and kernel(y[k]) == frozenset(v for v in VECS3 if sum(nrm[i] * v[i] for i in range(3)) % 3 == 0),
           "line label " + k)
    for k, qs in INC.items():
        for q in PTS:
            on = sum(NORMAL[k][i] * PROJ_PT[q][i] for i in range(3)) % 3 == 0
            ok(on == (q in qs), "the N2 incidences are those of PG(2,3): " + q + k)
    ok(sum(NORMAL['T'][i] * PROJ_PT['f'][i] for i in range(3)) % 3 != 0, "f is not on T")
    for q in PTS:
        ok(set(SP[q]) == {k for k in LNS if q in INC[k]}, "label set of " + q + " is the set of all N2-lines through it")
    ok(sum(len(SP[q]) for q in PTS) == 20, "20 incidences")
    total = 0
    for q, ls in SP.items():
        l1, l2 = PAIRS[q]
        ok(l1 in ls and l2 in ls and madd(y[l1], y[l2]) == y[q], "face pair sums to the point label at " + q)
        ok(is_face(y[l1], y[l2]), "face rank pattern of the pair at " + q)
        faces = 1
        if q in SINGLE:
            l3 = SINGLE[q]
            ok({l1, l2, l3} == set(ls), "pair and single cover all labels at " + q)
            Q = QMAT[q]
            ok(Q == msub(y[q], y[l3]) and is_face(y[l3], Q) and madd(y[l3], Q) == y[q], "single face at " + q)
            faces += 1
        else:
            ok({l1, l2} == set(ls), "pair covers all labels at " + q)
        total += faces
    ok(total == 13, "13 face applications (13 half-faces)")
    ok(rk(msub(y['U'], y['Z'])) == 2 and rk(msub(y['V'], y['Y'])) == 2, "rk(y_U - y_Z) = rk(y_V - y_Y) = 2")
    ok(rk(msub(y['f'], y['T'])) == 3, "rk(y_f - y_T) = 3")
    ok(rk(msub(y['A'], y['Y'])) == 3 and rk(msub(y['B'], y['V'])) == 3, "rk(y_A - y_Y) = rk(y_B - y_V) = 3")
    ok('Y' in SP['D'] and 'V' in SP['C'], "D' lies in K_Y and C' lies in K_V")
    # in the F_3 graph model U_x = {(v, xv)}, the kernel star U_0 cap U_y is ker y
    for q, mat in y.items():
        star = [v for v in VECS3 if all(sum(mat[i][k] * v[k] for k in range(3)) % 3 == 0 for i in range(3))]
        ok(frozenset(star) == kernel(mat), "graph-model kernel star of " + q)


# ---------------------------------------------------------------------------
# linear forms
# ---------------------------------------------------------------------------
def lin(*terms):
    out = {}
    for co, dct in terms:
        for k, v in dct.items():
            out[k] = out.get(k, 0) + co * v
    return {k: v for k, v in out.items() if v != 0}


def ev(dct, x):
    return sum(v * x.get(k, 0) for k, v in dct.items())


# ---------------------------------------------------------------------------
# [6] Theorem A (range one)
# ---------------------------------------------------------------------------
def sec6():
    section("6", "Theorem A: 24 M1 - 8 M2 - 3 M3 >= 0; Lambda_1 <= 32 over 11; H_3 <= 32 Delta; exactness")
    a = {1: 2, 2: 2 - 7, 3: 3}
    ok(sum(a.values()) == 0, "the coefficients (2, -5, 3) of kappa_1, kappa_2, kappa_3 sum to 0")
    phi = Fr(13, 2)
    form = lin((-1, {r: a[r] for r in a}), (2 * phi, {1: 2, 2: -1}))
    ok(form == {1: 24, 2: -8, 3: -3}, "transfer at m = 1 gives 24 M1 - 8 M2 - 3 M3")
    bform = {1: 1, 2: 1, 3: -1}
    fform = {1: 2, 2: -1}
    ok(form == lin((11, fform), (3, bform), (-1, {1: 1})), "Theorem A is M1 <= 11 f + 3 b")
    ok(lin((1, form), (8, bform)) == {1: 32, 3: -11}, "Farkas: (Theorem A) + 8 b = 32 M1 - 11 M3")
    ok(lin((32, {1: 3, 3: -1}), (-1, {3: 1})) == lin((3, form), (24, bform)), "32 Delta - H3 = 3 (Theorem A) + 24 b")
    Mx = {1: Fr(1), 2: Fr(21, 11), 3: Fr(32, 11)}
    ok(ev(form, Mx) == 0 and ev(bform, Mx) == 0 and ev(fform, Mx) == Fr(1, 11), "the point (1, 21, 32) over 11")
    LL = 268 * ev(bform, Mx) + 100 * ev(fform, Mx)
    ok(Mx[2] <= LL, "Theorem R holds at the extremal point")
    ok(lin((268, bform), (100, fform), (-1, {2: 1})) == lin((2, form), (262, bform), (79, fform)),
       "at m = 1: 268 b + 100 f - M2 = 2 (Theorem A) + 262 b + 79 f")
    ok(ev(form, {1: Fr(12, 13), 2: Fr(22, 13), 3: Fr(2)}) == Fr(34, 13), "13:6 example satisfies Theorem A")
    ok(ev(form, {1: 2, 2: 4, 3: 6}) == -2, "the F_3 graph model violates Theorem A")
    ok(-(2 * a[1] + 4 * a[2] + 6 * a[3]) == 2 * (-1), "F_3 graph model: sum a_r kappa_r = -1 = N2(PG(2,3))")
    ok(Fr(13, 6) < Fr(32, 11) < Fr(401, 134) < 3, "13:6 < 32:11 < 401:134 < 3")
    ok(Fr(32, 11) == 3 - Fr(1, 11) and Fr(401, 134) == 3 - fdiv(2, 268), "32:11 = 3 - 1:11; Theorem R at m = 1")
    ok(fdiv(3 * 32, 32 + 1) == Fr(32, 11), "3k:(k+1) = 32:11 at k = 32")


# ---------------------------------------------------------------------------
# [7] histogram linear programs at ranges two and three
# ---------------------------------------------------------------------------
def hv(r, i, j):
    return ('h', r, min(i, j), max(i, j))


def M_phi(r, ph):
    """M_r of a regrading, as a linear form in the symmetric histogram h_r(i, j) = h_r(j, i)."""
    out = {}
    for i in range(len(ph)):
        for j in range(len(ph)):
            if ph[i] != ph[j]:
                k = hv(r, i, j)
                out[k] = out.get(k, 0) + sq(ph[i] - ph[j])
    return out


def H_phi(r, ph):
    out = {}
    for i in range(len(ph)):
        for j in range(len(ph)):
            if ph[i] != ph[j]:
                k = hv(r, i, j)
                out[k] = out.get(k, 0) + 1
    return out


def phi_of(c):
    ph = [0]
    for t in c:
        ph.append(ph[-1] + t)
    return ph


def Qthr(t, m):
    ph = [0 if i < t else 1 for i in range(m + 1)]
    return lin((2, H_phi(1, ph)), (-5, H_phi(2, ph)), (3, H_phi(3, ph)))


def constraint(name, c, m):
    """Linear form g of an input g >= 0 at the regrading c."""
    ph = phi_of(c)
    M1, M2, M3 = M_phi(1, ph), M_phi(2, ph), M_phi(3, ph)
    b = lin((1, M1), (1, M2), (-1, M3))
    f = lin((2, M1), (-1, M2))
    L = lin((268, b), (100, f))
    if name == 'b':
        return b
    if name == 'f':
        return f
    if name == 'R':
        return lin((1, L), (-1, H_phi(2, ph)))
    if name in ('Ap', 'cutAp'):
        sup = [i + 1 for i, ci in enumerate(c) if ci > 0]
        if name == 'cutAp' and len(sup) > 1:
            return {}
        return lin((26, f), (-1, Qthr(min(sup), m)), (-1, Qthr(max(sup), m)))
    raise ValueError(name)


def residual(base, lam, m):
    res = dict(base)
    for (name, c), co in lam.items():
        ok(co > 0, "multiplier positive")
        res = lin((1, res), (-co, constraint(name, c, m)))
    return res


def show(res):
    return ", ".join("h%d{%d,%d}: %s" % (k[1], k[2], k[3], v) for k, v in sorted(res.items()))


def check_primal(h, names, m=2, pm=None, value=None, rho=None, objective=None):
    """h: symmetric histogram (keys hv). Feasibility for every regrading c in Z_{>=0}^2 minus 0."""
    if pm is not None:
        for r in (1, 2, 3):
            for i in range(3):
                ok(sum(h.get(hv(r, i, j), 0) for j in range(3)) == pm[i], "marginal r=%d i=%d" % (r, i))
        ok(all(v >= 0 for v in pm.values()), "nonnegative marginals")
    ok(all(v >= 0 for v in h.values()), "nonnegative histogram")
    ph = [0, 1, 2]
    if value is not None:
        if objective is None:
            ok(ev(M_phi(1, ph), h) == 1 and ev(M_phi(3, ph), h) == value, "M1 = 1 and M3 = value")
        else:
            D = lin((3, M_phi(1, ph)), (-1, M_phi(3, ph)))
            ok(ev(D, h) == 1 and ev(H_phi(3, ph), h) == value, "Delta = 1 and H3 = value")
    for c in itertools.product(range(9), repeat=2):
        if any(c):
            for nm in names:
                ok(ev(constraint(nm, c, m), h) >= 0, "primal feasible: %s at %s" % (nm, c))
    for nm in names:
        if nm != 'cutAp':
            # for c1, c2 >= 1:  q(c) = al c1^2 + be c1 c2 + ga c2^2 - K
            q11, q21, q12, q22 = [ev(constraint(nm, c, m), h) for c in ((1, 1), (2, 1), (1, 2), (2, 2))]
            s = (q22 - q11) * Fr(1, 3)
            be = 3 * s - (q21 - q11) - (q12 - q11)
            al = (q21 - q11 - be) * Fr(1, 3)
            ga = (q12 - q11 - be) * Fr(1, 3)
            K = al + be + ga - q11
            for c in ((3, 1), (1, 3), (3, 2), (5, 4), (7, 2), (11, 6)):
                ok(ev(constraint(nm, c, m), h) == al * sq(c[0]) + be * c[0] * c[1] + ga * sq(c[1]) - K,
                   "quadratic-form reconstruction " + nm)
            ok(al >= 0 and ga >= 0 and 2 * al + be >= 0 and 2 * ga + be >= 0 and q11 >= 0,
               "feasible for all regradings with c1, c2 >= 1: " + nm)
        for t in ((1, 0), (0, 1)):
            q1 = ev(constraint(nm, t, m), h)
            q2 = ev(constraint(nm, (2 * t[0], 2 * t[1]), m), h)
            q3 = ev(constraint(nm, (3 * t[0], 3 * t[1]), m), h)
            ok(q3 - q2 == 5 * (q2 - q1) * Fr(1, 3), "single support is a k^2 law: " + nm)
            ok(q1 >= 0 and q2 - q1 >= 0, "feasible for (k,0) and (0,k), all k >= 1: " + nm)
    if rho is not None:
        for t in (1, 2):
            phv = [0 if i < t else 1 for i in range(3)]
            ok(ev(lin((rho, H_phi(1, phv)), (-1, H_phi(3, phv))), h) >= 0, "level %d ratio <= rho" % t)


def offdiag(entries):
    """Symmetric histogram from the off-diagonal masses hhat_j{x,y} = 2 h_j(x,y)."""
    return {hv(r, x, y): v * Fr(1, 2) for (r, x, y), v in entries.items() if v != 0}


P2 = {hv(1, 0, 0): Fr(4025, 17188), hv(1, 0, 1): Fr(533, 17188), hv(1, 0, 2): Fr(941, 8594),
      hv(1, 1, 1): Fr(533, 8594), hv(1, 1, 2): Fr(533, 17188), hv(1, 2, 2): Fr(4025, 17188),
      hv(2, 0, 0): Fr(805, 8594), hv(2, 0, 1): Fr(533, 8594), hv(2, 0, 2): Fr(941, 4297),
      hv(2, 1, 2): Fr(533, 8594), hv(2, 2, 2): Fr(805, 8594),
      hv(3, 0, 2): Fr(1610, 4297), hv(3, 1, 1): Fr(533, 4297)}
PM2 = {0: Fr(1610, 4297), 1: Fr(533, 4297), 2: Fr(1610, 4297)}


def sec7():
    section("7", "ranges 2 and 3: Theorem B identity, certificates, robust primal histograms")
    ph = [0, 1, 2]
    M1, M2, M3 = M_phi(1, ph), M_phi(2, ph), M_phi(3, ph)
    H2, H3 = H_phi(2, ph), H_phi(3, ph)
    b = lin((1, M1), (1, M2), (-1, M3))
    f = lin((2, M1), (-1, M2))
    Lg = lin((268, b), (100, f), (-1, H2))

    def thr(r, t):
        return H_phi(r, [0 if i < t else 1 for i in range(3)])
    Acut = {t: lin((24, thr(1, t)), (-8, thr(2, t)), (-3, thr(3, t))) for t in (1, 2)}
    ok(Acut[1] == lin((Fr(1, 2), constraint('Ap', (1, 0), 2))) and Acut[2] == lin((Fr(1, 2), constraint('Ap', (0, 1), 2))),
       "single-support Theorem A' = 2 (Theorem A for the cut placement)")
    four = lin((4, H3), (-1, M3))
    ok(four == lin((6, {hv(3, 0, 1): 1, hv(3, 1, 2): 1})), "4 H3 - M3 = 3 (hhat_3{0,1} + hhat_3{1,2})")
    # Theorem B, unconditional form
    lhs = lin((Fr(12880, 4297), M1), (-1, M3), (-Fr(16, 4297), Lg))
    rhs = lin((Fr(6, 55861), Acut[1]), (Fr(6, 55861), Acut[2]), (Fr(72, 55861), constraint('Ap', (1, 1), 2)),
              (Fr(2552, 4297), f), (Fr(3, 4297), four))
    ok(lhs == rhs, "Theorem B identity")
    ok(55861 == 13 * 4297 and Fr(12880, 4297) == 3 - Fr(11, 4297), "12880:4297 = 3 - 11:4297")
    print("   Theorem B, coefficient of hhat_j{x,y} (hhat = 2h) in the left side:",
          show({k: v * Fr(1, 2) for k, v in lhs.items()}))
    for nm, form in (("M1", M1), ("M2", M2), ("M3", M3), ("H2", H2), ("H3", H3), ("A[1]", Acut[1]), ("A[2]", Acut[2]),
                     ("26f-Q1-Q2", constraint('Ap', (1, 1), 2))):
        print("      %-10s" % nm, show({k: v * Fr(1, 2) for k, v in form.items()}))
    lam2 = {('Ap', (0, 1)): Fr(3, 55861), ('Ap', (1, 0)): Fr(3, 55861), ('f', (1, 1)): Fr(2552, 4297),
            ('R', (1, 1)): Fr(16, 4297), ('Ap', (1, 1)): Fr(72, 55861)}
    res = residual(lin((Fr(12880, 4297), M1), (-1, M3)), lam2, 2)
    ok(all(v >= 0 for v in res.values()), "Theorem B certificate residual nonnegative")
    ok(res == lin((Fr(3, 4297), four)), "the residual is (3:4297)(4 H3 - M3)")
    ok(ev(res, P2) == 0, "complementary slackness at the primal")
    check_primal(P2, ['b', 'f', 'R', 'Ap'], pm=PM2, value=Fr(12880, 4297))
    # without Theorem R the inputs of the paper give nothing at m = 2: robust primal with ratio 3
    P3noR = offdiag({(1, 0, 1): Fr(1, 16), (1, 0, 2): Fr(7, 32), (1, 1, 2): Fr(1, 16),
                     (2, 0, 1): Fr(1, 8), (2, 0, 2): Fr(7, 16), (2, 1, 2): Fr(1, 8), (3, 0, 2): Fr(3, 4)})
    check_primal(P3noR, ['b', 'f', 'Ap'], value=Fr(3))
    # Theorem A' on the cut placements only (with Theorem R): value 1607:536, Theorem R's own bound
    Pcut = offdiag({(1, 0, 1): Fr(1, 42), (1, 0, 2): Fr(5, 21), (1, 1, 2): Fr(1, 42), (2, 0, 2): Fr(1, 2),
                    (3, 0, 1): Fr(557, 22512), (3, 0, 2): Fr(16595, 22512), (3, 1, 2): Fr(557, 22512)})
    check_primal(Pcut, ['b', 'f', 'R', 'cutAp'], value=Fr(1607, 536))
    rcut = residual(lin((Fr(1607, 536), M1), (-1, M3)), {('f', (1, 1)): Fr(671, 1072), ('R', (1, 1)): Fr(1, 268)}, 2)
    ok(all(v >= 0 for v in rcut.values()), "1607:536 certificate (Theorem R alone)")
    ok(Fr(1607, 536) == 3 - fdiv(2, 268 * 4), "1607:536 = 3 - 2:(268 m^2) at m = 2")
    # H3 <= (671:2) Delta, unconditional form and robust primal
    Delta = lin((3, M1), (-1, M3))
    lamk = {('Ap', (1, 0)): Fr(1, 52), ('Ap', (0, 1)): Fr(1, 52), ('f', (1, 1)): Fr(795, 4),
            ('R', (1, 1)): Fr(5, 4), ('Ap', (1, 1)): Fr(6, 13)}
    resk = residual(lin((Fr(671, 2), Delta), (-1, H3)), lamk, 2)
    ok(all(v >= 0 for v in resk.values()), "certificate: H3 <= (671:2) Delta at m = 2")
    print("   H3 certificate residual:", show({k: v * Fr(1, 2) for k, v in resk.items()}))
    PH3 = offdiag({(1, 0, 1): Fr(137, 2), (1, 1, 2): Fr(131, 2), (2, 0, 1): Fr(137), (2, 1, 2): Fr(131),
                   (3, 0, 1): Fr(965, 6), (3, 0, 2): Fr(131, 6), (3, 1, 2): Fr(917, 6)})
    check_primal(PH3, ['b', 'f', 'R', 'Ap'], value=Fr(671, 2), objective='H3')
    ok(ev(resk, PH3) == 0, "complementary slackness for the H3 primal")
    # range 3, regradings in {0,1}^3
    ph3 = [0, 1, 2, 3]
    lam3 = {('f', (0, 0, 1)): Fr(21, 83686), ('b', (0, 1, 0)): Fr(36, 41843), ('f', (1, 0, 0)): Fr(21, 83686),
            ('f', (1, 0, 1)): Fr(54, 41843), ('f', (1, 1, 1)): Fr(25011, 41843), ('R', (1, 1, 1)): Fr(156, 41843),
            ('Ap', (1, 1, 1)): Fr(93, 83686)}
    res3 = residual(lin((Fr(125484, 41843), M_phi(1, ph3)), (-1, M_phi(3, ph3))), lam3, 3)
    ok(all(v >= 0 for v in res3.values()), "range-3 certificate residual nonnegative")
    print("   range-3 certificate residual:", show({k: v * Fr(1, 2) for k, v in res3.items()}))
    ok(Fr(125484, 41843) == 3 - Fr(45, 41843) and Fr(125484, 41843) < Fr(3617, 1206) == 3 - fdiv(2, 268 * 9),
       "125484:41843 = 3 - 45:41843 < 3 - 2:(268 9)")
    P3h = offdiag({(1, 0, 1): Fr(1603, 83686), (1, 0, 3): Fr(4427, 41843), (1, 1, 2): Fr(397, 41843),
                   (1, 2, 3): Fr(1603, 83686), (2, 0, 1): Fr(18869, 543959), (2, 0, 2): Fr(1970, 543959),
                   (2, 0, 3): Fr(8854, 41843), (2, 1, 3): Fr(4412, 1631877), (2, 2, 3): Fr(58105, 1631877),
                   (3, 0, 3): Fr(41828, 125529)})
    ok(ev(M_phi(1, ph3), P3h) == 1 and ev(M_phi(3, ph3), P3h) == Fr(125484, 41843), "range-3 primal value")
    for c in itertools.product(range(2), repeat=3):
        if any(c):
            for nm in ('b', 'f', 'R', 'Ap'):
                ok(ev(constraint(nm, c, 3), P3h) >= 0, "range-3 primal feasible at 0-1 regrading %s" % (c,))
    ok(ev(res3, P3h) == 0, "complementary slackness at range 3")
    ok(Fr(9039, 3016) < Fr(12880, 4297) < Fr(1607, 536), "ordering of the range-2 values")


# ---------------------------------------------------------------------------
# [8] nested 13:6 level caps
# ---------------------------------------------------------------------------
def sec8():
    section("8", "nested range-2 flags with both levels capped at 13:6: relaxation value exactly 209300:69833")
    h = {hv(1, 0, 0): Fr(28175, 139666), hv(1, 0, 1): Fr(26767, 279332), hv(1, 0, 2): Fr(21533, 279332),
         hv(1, 1, 2): Fr(26767, 279332), hv(1, 2, 2): Fr(28175, 139666),
         hv(2, 0, 0): Fr(5635, 69833), hv(2, 0, 1): Fr(12277, 139666), hv(2, 0, 2): Fr(14389, 69833),
         hv(2, 1, 1): Fr(2213, 139666), hv(2, 1, 2): Fr(12277, 139666), hv(2, 2, 2): Fr(5635, 69833),
         hv(3, 0, 2): Fr(52325, 139666), hv(3, 1, 1): Fr(26767, 139666)}
    pm = {0: Fr(52325, 139666), 1: Fr(26767, 139666), 2: Fr(52325, 139666)}
    value = Fr(209300, 69833)
    check_primal(h, ['b', 'f', 'R', 'Ap'], pm=pm, value=value, rho=Fr(13, 6))
    ph = [0, 1, 2]
    res = lin((value, M_phi(1, ph)), (-1, M_phi(3, ph)),
              (-Fr(41782, 69833), constraint('f', (1, 1), 2)), (-Fr(260, 69833), constraint('R', (1, 1), 2)),
              (-Fr(78, 69833), constraint('Ap', (1, 1), 2)))
    for t in (1, 2):
        phv = [0 if i < t else 1 for i in range(3)]
        res = lin((1, res), (-Fr(72, 69833), lin((Fr(13, 6), H_phi(1, phv)), (-1, H_phi(3, phv)))))
    print("   nested-relaxation residual:", show({k: v * Fr(1, 2) for k, v in res.items()}))
    ok(all(v >= 0 for v in res.values()), "dual certificate of the nested relaxation")
    ok(res == lin((Fr(51, 69833), lin((4, H_phi(3, ph)), (-1, M_phi(3, ph))))), "residual is (51:69833)(4H3 - M3)")
    ok(ev(res, h) == 0, "complementary slackness (nested)")
    ok(Fr(5, 2) < value < Fr(12880, 4297), "5:2 < 209300:69833 < 12880:4297")
    print("   offdiagonal primal hhat:", show({k: v * 2 for k, v in h.items() if k[2] != k[3]}))


# ---------------------------------------------------------------------------
# [9] binary realization lemma; rectangle flags
# ---------------------------------------------------------------------------
GF16_EXP = []
GF16_LOG = {}


def gf16_setup():
    x = 1
    for i in range(15):
        GF16_EXP.append(x)
        GF16_LOG[x] = i
        x <<= 1
        if x & 16:
            x ^= 0b10011          # X^4 + X + 1 is primitive over F_2
    ok(len(set(GF16_EXP)) == 15, "X is a generator of order 15 in GF(16)")


def gmul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[(GF16_LOG[a] + GF16_LOG[b]) % 15]


def ginv(a):
    return GF16_EXP[(15 - GF16_LOG[a]) % 15]


def grank(rows):
    rows = [list(r) for r in rows]
    ncol = len(rows[0])
    r = 0
    for c in range(ncol):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c]:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        iv = ginv(rows[r][c])
        rows[r] = [gmul(v, iv) for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                fct = rows[i][c]
                rows[i] = [rows[i][j] ^ gmul(fct, rows[r][j]) for j in range(ncol)]
        r += 1
    return r


def realization_matrices(n, edges):
    """R_i e_x = c^(i s_i(x)) e_(x + e_i) on GF(16)^(F_2^n), s_i(x) = (-1)^((Bx)_i), c of order 15."""
    Bm = [[0 if (i != j and (min(i, j), max(i, j)) in edges) else 1 for j in range(n)] for i in range(n)]
    mats = []
    for i in range(n):
        R = [[0] * (1 << n) for _ in range(1 << n)]
        for x in range(1 << n):
            par = sum(Bm[i][j] * ((x >> j) & 1) for j in range(n)) % 2
            s = neg1(par)
            expo = ((i + 1) * s) % 15
            R[x ^ (1 << i)][x] = GF16_EXP[expo]
        mats.append(R)
    return mats


def sec9_realization():
    section("9", "binary realization lemma on all 64 graphs with 4 vertices over GF(16)")
    gf16_setup()
    n = 4
    allpairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(allpairs)):
        edges = {allpairs[k] for k in range(len(allpairs)) if (mask >> k) & 1}
        mats = realization_matrices(n, edges)
        for R in mats:
            sqm = [[0] * 16 for _ in range(16)]
            for a in range(16):
                for c in range(16):
                    acc = 0
                    for k in range(16):
                        acc ^= gmul(R[a][k], R[k][c])
                    sqm[a][c] = acc
            ok(all(sqm[a][c] == (1 if a == c else 0) for a in range(16) for c in range(16)), "R_i^2 = 1")
        for (i, j) in allpairs:
            diff = [[mats[i][a][c] ^ mats[j][a][c] for c in range(16)] for a in range(16)]
            want = 8 if (i, j) in edges else 16
            ok(grank(diff) == want, "rank(R_i - R_j) = 2^(n-1) on edges and 2^n on non-edges")


def coord_proj_rank(kind, idx, z):
    if kind == 'r':
        rows = [z[i] for i in range(3) if i != idx]
    else:
        rows = [tuple(z[i][j] for j in range(3) if j != idx) for i in range(3)]
    return rank3(rows)


def general_projections():
    """26 maps z -> P z and z -> P z^T, P of size 2x3 and rank 2 with kernel a line (13 lines each)."""
    lines = []
    for v in VECS3:
        if any(v):
            S = span3([v])
            if S not in lines:
                lines.append(S)
    ok(len(lines) == 13, "13 points of PG(2,3)")
    out = []
    for S in lines:
        v = sorted(x for x in S if any(x))[0]
        ann = [w for w in VECS3 if any(w) and sum(w[i] * v[i] for i in range(3)) % 3 == 0]
        basis = [ann[0]]
        for w in ann:
            if rank3(basis + [w]) == 2:
                basis.append(w)
                break
        P = tuple(basis)
        ok(rank3(P) == 2 and all(sum(P[r][i] * v[i] for i in range(3)) % 3 == 0 for r in range(2)), "P_l")
        out.append(('row', P))
        out.append(('col', P))
    return out


def gp_rank(proj, z):
    kind, P = proj
    zz = z if kind == 'row' else transpose(z)
    prod = [tuple(sum(P[r][k] * zz[k][j] for k in range(3)) % 3 for j in range(3)) for r in range(2)]
    return rank3(prod)


def sec9():
    section("9", "rectangle flags: M3 <= (13:6) M1 for monotone Phi and incompatible row and column projections")
    R1 = [z for z in ALL if rk(z) == 1]
    R2 = [z for z in ALL if rk(z) == 2]
    R3 = [z for z in ALL if rk(z) == 3]
    ok(len(R1) == 338, "338 rank-1 matrices")
    gps = general_projections()
    for pj in gps:
        r1 = Counter(gp_rank(pj, z) for z in R1)
        ok(set(r1) <= {0, 1} and r1[0] == 26, "rank-1 images: ranks 0 or 1, exactly 26 zeros (P = 1:13)")
        ok(all(gp_rank(pj, z) == 2 for z in R3), "rank-3 images have rank 2")
    ok(2 * Fraction(13, 12) == Fr(13, 6), "single-mode ratio 2:(1 - 1:13) = 13:6")
    # the 13:6 example (single row deletion): M = (12, 22, 26) over 13 in units of N
    m1 = fdiv(sum(coord_proj_rank('r', 2, z) for z in R1), 338)
    m2 = fdiv(sum(coord_proj_rank('r', 2, z) for z in R2), 8112)
    m3 = fdiv(sum(coord_proj_rank('r', 2, z) for z in R3), 11232)
    ok((m1, m2, m3) == (Fr(12, 13), Fr(22, 13), Fr(2)), "the 13:6 example has M = (12:13, 22:13, 2) N")
    projs = [('r', 0), ('r', 1), ('r', 2), ('c', 0), ('c', 1), ('c', 2)]
    cvec1 = [tuple(coord_proj_rank(k, i, z) for (k, i) in projs) for z in R1]
    best = Fr(0)
    for size in range(1, 7):
        for S in itertools.combinations(range(6), size):
            PS = Fraction(sum(1 for cv in cvec1 if all(cv[i] == 0 for i in S)), len(R1))
            A1 = 1 - PS
            A3 = 1 - neg1(size)
            ok(A1 > 0 and PS <= Fr(1, 13), "rank-1 mode weight 1 - P(S) >= 12:13")
            best = max(best, A3 * fdiv(1, A1))
    ok(best == Fr(13, 6), "maximum over Walsh modes of the six coordinate projections is 13:6")
    pr = [('r', 2), ('c', 2)]
    a1 = Counter(tuple(1 - Fr(coord_proj_rank(k, i, z), 2) for (k, i) in pr) for z in R1)
    types = [(1, 1), (1, 0), (0, 1), (0, 0)]

    def w(a, t):
        return a if t in ((1, 1), (0, 0)) else 1 - a

    def d2(Phi, a):
        tot = Fr(0)
        for tt in itertools.product(types, repeat=2):
            wt = w(a[0], tt[0]) * w(a[1], tt[1])
            al = (tt[0][0], tt[1][0])
            be = (tt[0][1], tt[1][1])
            tot += wt * sq(Phi[al] - Phi[be])
        return tot

    def walsh_d2(Phi, a):
        tot = Fr(0)
        cube = list(itertools.product((0, 1), repeat=2))
        for S in itertools.product((0, 1), repeat=2):
            coef = sum(Phi[p] * neg1(S[0] * p[0] + S[1] * p[1]) for p in cube)
            theta = 1
            for i in range(2):
                if S[i]:
                    theta *= (2 * a[i] - 1)
            tot += coef * coef * (1 - theta)
        return tot * Fr(2, 4)
    cnt = 0
    for vals in itertools.product(range(4), repeat=4):
        Phi = dict(zip(itertools.product((0, 1), repeat=2), vals))
        for a in list(a1) + [(Fr(0), Fr(0)), (Fr(1, 2), Fr(1)), (Fr(1), Fr(1, 2))]:
            ok(d2(Phi, a) == walsh_d2(Phi, a), "type-sum formula = Walsh formula")
        mono = all(Phi[p] <= Phi[q] for p in Phi for q in Phi if p[0] <= q[0] and p[1] <= q[1])
        if mono and len(set(vals)) > 1:
            M1 = sum(nn * d2(Phi, a) for a, nn in a1.items()) * Fraction(1, len(R1))
            M3 = d2(Phi, (Fr(0), Fr(0)))
            ok(M1 > 0 and M3 <= Fr(13, 6) * M1, "monotone Phi: ratio <= 13:6")
            affine = Phi[(1, 1)] - Phi[(1, 0)] - Phi[(0, 1)] + Phi[(0, 0)] == 0
            ok((M3 == Fr(13, 6) * M1) == affine, "equality exactly for affine Phi (distinct projections)")
            cnt += 1
    ok(cnt > 0, "monotone rectangle flags enumerated")
    zero_sets = [frozenset(i for i, z in enumerate(R1) if gp_rank(pj, z) == 0) for pj in gps]
    for i1, i2 in itertools.combinations(range(len(gps)), 2):
        ok(len(zero_sets[i1] & zero_sets[i2]) * 169 <= len(R1), "distinct projections: P(S) <= 1:169 for |S| = 2")
    ok(338 * 84 == 168 * 169 and Fr(338, 168) < Fr(13, 6), "odd modes with |S| >= 3: ratio <= 169:84 < 13:6")
    PhiN = {(0, 0): 0, (1, 0): 1, (0, 1): 0, (1, 1): 2}
    M1n = sum(nn * d2(PhiN, a) for a, nn in a1.items()) * Fraction(1, len(R1))
    ok(d2(PhiN, (Fr(0), Fr(0))) == Fr(845, 432) * M1n, "nested example Phi = a1 + a1 a2 has ratio 845:432")


def rect_shell_dist(projs):
    dist = {1: Counter(), 2: Counter(), 3: Counter()}
    for z in ALL:
        r = rk(z)
        if r > 0:
            dist[r][tuple(1 - Fr(coord_proj_rank(k, i, z), 2) for (k, i) in projs)] += 1
    return dist


def rect_pair_stats(Phi, a, top):
    k = len(a)
    types = [(1, 1), (1, 0), (0, 1), (0, 0)]
    d2 = Fr(0)
    H = Fr(0)
    thr = {t: Fr(0) for t in range(1, top + 1)}
    for tt in itertools.product(types, repeat=k):
        wt = Fr(1)
        for i in range(k):
            wt *= a[i] if tt[i] in ((1, 1), (0, 0)) else 1 - a[i]
        if wt == 0:
            continue
        x = Phi[tuple(t[0] for t in tt)]
        yv = Phi[tuple(t[1] for t in tt)]
        d2 += wt * sq(x - yv)
        if x != yv:
            H += wt
        for t in thr:
            if (x >= t) != (yv >= t):
                thr[t] += wt
    return d2, H, thr


def sec9b():
    section("9b", "Theorem A', b, f >= 0 and Theorem R on genuine range-2 and range-3 rectangle-flag placements")
    fams = [([('r', 2), ('c', 2)], 3), ([('r', 2), ('r', 0)], 3), ([('r', 2), ('c', 2), ('c', 0)], 2), ([('r', 2)], 3)]
    ntest = 0
    worst = None
    for projs, mmax in fams:
        dist = rect_shell_dist(projs)
        k = len(projs)
        cube = list(itertools.product((0, 1), repeat=k))
        for vals in itertools.product(range(mmax + 1), repeat=len(cube)):
            Phi = dict(zip(cube, vals))
            if not all(Phi[p] <= Phi[q] for p in cube for q in cube if all(x <= y for x, y in zip(p, q))):
                continue
            top = max(vals)
            if Phi[tuple([0] * k)] != 0 or top == 0:
                continue
            Mr, Hr, Tr = {}, {}, {}
            for r in (1, 2, 3):
                tot = sum(dist[r].values())
                md = Fr(0)
                hd = Fr(0)
                td = {t: Fr(0) for t in range(1, top + 1)}
                for a, nn in dist[r].items():
                    dd, hh, tt = rect_pair_stats(Phi, a, top)
                    md += nn * dd
                    hd += nn * hh
                    for t in td:
                        td[t] += nn * tt[t]
                Mr[r] = md * Fraction(1, tot)
                Hr[r] = hd * Fraction(1, tot)
                Tr[r] = {t: v * Fraction(1, tot) for t, v in td.items()}
            b = Mr[1] + Mr[2] - Mr[3]
            f = 2 * Mr[1] - Mr[2]
            ok(b >= 0 and f >= 0, "b, f >= 0 on a rectangle flag")
            ok(Hr[2] <= 268 * b + 100 * f, "Theorem R on a rectangle flag")

            def Q(t):
                return 2 * Tr[1][t] - 5 * Tr[2][t] + 3 * Tr[3][t]
            slack = 26 * f - Q(1) - Q(top)
            ok(slack >= 0, "Theorem A' on a rectangle flag")
            ok(Mr[3] <= Fr(13, 6) * Mr[1], "rectangle flag ratio <= 13:6")
            rel = fdiv(slack, Mr[1])
            worst = rel if worst is None else min(worst, rel)
            ntest += 1
    print("   rectangle-flag placements tested:", ntest, "; min (26f - Q[1] - Q[top]) : M1 =", worst)
    ok(ntest == 208 and worst == Fr(121, 27), "208 placements, smallest relative slack 121:27")


# ---------------------------------------------------------------------------
# [10] the regular monoid module F_2[M_3(F_3)]
# ---------------------------------------------------------------------------
NREG = 19683
VIDX = {v: v[0] + 3 * v[1] + 9 * v[2] for v in VECS3}
O_COLS = []
for _o in range(NREG):
    _q1, _c0 = divmod(_o, 27)
    _c2, _c1 = divmod(_q1, 27)
    O_COLS.append((_c0, _c1, _c2))


def ltab(x):
    return [VIDX[tuple(sum(x[i][k] * v[k] for k in range(3)) % 3 for i in range(3))] for v in VECS3]


def graph_rank(x, y):
    """rank over F_2 of T_x + T_y (T_x e_o = e_(xo)): the number of union-find merges of the edges {xo, yo}."""
    Lx, Ly = ltab(x), ltab(y)
    parent = list(range(NREG))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    merges = 0
    for c0, c1, c2 in O_COLS:
        ra = find(Lx[c0] + 27 * Lx[c1] + 729 * Lx[c2])
        rb = find(Ly[c0] + 27 * Ly[c1] + 729 * Ly[c2])
        if ra != rb:
            parent[ra] = rb
            merges += 1
    return merges


def block(a, b, s):
    out = [[0, 0, 0] for _ in range(3)]
    for i in range(s):
        for j in range(s):
            out[i][j] = a[i][j]
    for i in range(3 - s):
        for j in range(3 - s):
            out[s + i][s + j] = b[i][j]
    return M(out)


def small_gl_gens(k):
    if k == 0:
        return [()]
    if k == 1:
        return [((2,),)]
    if k == 2:
        return [((2, 0), (0, 1)), ((0, 1), (1, 0)), ((1, 1), (0, 1))]
    return [((2, 0, 0), (0, 1, 0), (0, 0, 1)), ((0, 1, 0), (1, 0, 0), (0, 0, 1)),
            ((0, 1, 0), (0, 0, 1), (1, 0, 0)), ((1, 1, 0), (0, 1, 0), (0, 0, 1))]


def inv3(g):
    for h in ALL:
        if mmul(g, h) == I3:
            return h
    raise ValueError("singular")


def stab_gens(s):
    """Pairs (g, h) with g C_s h = C_s."""
    I = {k: tuple(tuple(1 if i == j else 0 for j in range(k)) for i in range(k)) for k in range(4)}
    gens = []
    for a in small_gl_gens(s):
        if s > 0:
            ga = block(a, I[3 - s], s)
            gens.append((ga, inv3(ga)))
    for b in small_gl_gens(3 - s):
        if s < 3:
            gens.append((block(I[s], b, s), I3))
            gens.append((I3, block(I[s], b, s)))
    for i in range(s):
        for j in range(s, 3):
            X = [[1 if p == q else 0 for q in range(3)] for p in range(3)]
            X[i][j] = 1
            gens.append((M(X), I3))
            Y = [[1 if p == q else 0 for q in range(3)] for p in range(3)]
            Y[j][i] = 1
            gens.append((I3, M(Y)))
    return gens


def sec10():
    section("10", "regular monoid module F_2[M_3(F_3)], graph placement: exact (M1, M2, M3)")
    shell = Counter(rk(x) for x in ALL)
    rng = LCG(99)
    GLl = [g for g in ALL if det3(g) != 0]
    for _ in range(3):
        x, y = ALL[rng.next(NREG)], ALL[rng.next(NREG)]
        g, h = GLl[rng.next(len(GLl))], GLl[rng.next(len(GLl))]
        ok(graph_rank(x, y) == graph_rank(mmul(mmul(g, x), h), mmul(mmul(g, y), h)), "GL x GL invariance spot check")
    ok(graph_rank(ZERO3, M([[1, 0, 0], [0, 0, 0], [0, 0, 0]])) == 26, "rank(T_0 + T_E11) = 27 - 1")
    tot = {1: 0, 2: 0, 3: 0}
    norb = {}
    for s in range(4):
        Cs = M([[1 if (i == j and i < s) else 0 for j in range(3)] for i in range(3)])
        gens = stab_gens(s)
        for g, h in gens:
            ok(mmul(mmul(g, Cs), h) == Cs, "stabilizer element")
        seen = set()
        cntorb = 0
        for z in ALL:
            if z in seen:
                continue
            cntorb += 1
            seen.add(z)
            orb = [z]
            stack = [z]
            while stack:
                w = stack.pop()
                for g, h in gens:
                    w2 = mmul(mmul(g, w), h)
                    if w2 not in seen:
                        seen.add(w2)
                        orb.append(w2)
                        stack.append(w2)
            r = rk(z)
            ok(all(rk(w) == r for w in orb), "orbit preserves rank")
            if r > 0:
                tot[r] += shell[s] * len(orb) * 2 * graph_rank(Cs, madd(Cs, z))
        norb[s] = cntorb
    ok(norb == {0: 4, 1: 15, 2: 37, 3: 39}, "orbit counts 4, 15, 37, 39 (39 similarity classes)")
    Mr = {r: Fraction(tot[r], NREG * shell[r]) for r in (1, 2, 3)}
    print("   orbits per s:", norb, "; M =", {r: str(v) for r, v in Mr.items()})
    ok(Mr == {1: Fr(461851234, 19683), 2: Fr(192945272, 6561), 3: Fr(68669642, 2187)}, "exact M1, M2, M3")
    ok(fdiv(Mr[3], Mr[1]) == Fr(309013389, 230925617), "M3 : M1 = 309013389 : 230925617")
    ok(Mr[3] < Fr(13, 6) * Mr[1] and 1000 * Mr[3] < 1339 * Mr[1] and 1000 * Mr[3] > 1338 * Mr[1], "ratio 1.338...")
    ok(24 * Mr[1] - 8 * Mr[2] - 3 * Mr[3] > 0 and 2 * Mr[1] - Mr[2] > 0 and Mr[1] + Mr[2] - Mr[3] > 0,
       "Theorem A, f > 0 and b > 0 hold")


# ---------------------------------------------------------------------------
# Part IV helpers: the window regime
# ---------------------------------------------------------------------------
def ceil_log2(t):
    """Smallest l >= 0 with 2^l >= t, for t >= 1."""
    return (t - 1).bit_length()


def floor_log3(n):
    """(R, 3^R) with 3^R <= n < 3^(R+1), for n >= 1."""
    r, p = 0, 1
    while p * 3 <= n:
        p *= 3
        r += 1
    return r, p


def regime(d):
    """D = 2^d, k = floor(D : 2d), b = d, N = D + 2kd."""
    D = 1 << d
    k = floordiv(D, 2 * d)
    b = d
    N = D + 2 * k * d
    return D, k, b, N


def window(a, d, D):
    return [(a + t) % D for t in range(d)]


def union_size(A, d, D):
    covered = set()
    for a in A:
        covered.update(window(a, d, D))
    return len(covered)


def exact_U(d):
    D, k, b, N = regime(d)
    return D - D * ipow(Fraction(D - d, D), k)


def binom2(k):
    return floordiv(k * (k - 1), 2)


LCG_STATE = [20261219]


def lcg():
    LCG_STATE[0] = (1103515245 * LCG_STATE[0] + 12345) % (1 << 31)
    return LCG_STATE[0] >> 8


# ---------------------------------------------------------------------------
# [11] parameters, Lemma on matched windows, bookkeeping
# ---------------------------------------------------------------------------
def sec11():
    section("11", "window regime: parameters, U = D(1 - (1 - d:D)^k), bookkeeping (3 <= d < 400)")
    for d in range(3, 400):
        D, k, b, N = regime(d)
        ok(k >= 1, "k >= 1")
        ok(2 * D - 2 * d < N <= 2 * D, "2D - 2d < N <= 2D")
        ok(D - 2 * d < 2 * k * d <= D, "D - 2d < 2kd <= D")
        ok(2 * k * b <= D, "kb <= D:2")
        if d >= 4:
            ok(N >= 6 * d, "N >= 6d for d >= 4")
        ok((1 << (d - 1)) < N <= (1 << (d + 1)), "d - 1 < log2 N <= d + 1")
    for d in (3, 4, 5):
        D, k, b, N = regime(d)
        total = 0
        count = 0
        for A in itertools.product(range(D), repeat=k):
            total += union_size(A, d, D)
            count += 1
        ok(count == ipow(D, k), "enumeration size")
        avg = Fraction(total, count)
        ok(avg == exact_U(d), "E|union of windows| = D(1 - (1 - d:D)^k)")
        print("   d=%d D=%d k=%d: U = %s over all %d address tuples; kb = %d" % (d, D, k, avg, count, k * b))
    ok([exact_U(d) for d in (3, 4, 5)] == [Fr(3), Fr(7), Fr(13085, 1024)], "U = 3, 7, 13085:1024")
    for d in range(3, 17):
        D, k, b, N = regime(d)
        U = exact_U(d)
        bonf = k * d - binom2(k) * Fraction(d * d, D)
        ok(bonf <= U <= k * d, "Bonferroni sandwich")
    for d in range(3, 400):
        D, k, b, N = regime(d)
        bonf = k * d - binom2(k) * Fraction(d * d, D)
        ok(2 * (k - 1) * d <= D, "2(k-1)d <= D")
        ok(bonf >= Fraction(3, 4) * k * d, "Bonferroni bound >= 3kd:4")
        ok(D <= 3 * k * d, "D <= 3kd")
        ok(Fraction(3, 4) * k * d > Fraction(3, 16) * N - Fraction(3, 8) * d, "3kd:4 > 3N:16 - 3d:8")
        if d >= 4:
            ok(Fraction(3, 16) * N - Fraction(3, 8) * d >= Fraction(N, 8), "3N:16 - 3d:8 >= N:8 for d >= 4")
        ok(6 * k * b * D > (D + k * b) * (D + k * b), "phi = kbD : (D + kb)^2 > 1:6")
    ok(Fraction(24, 121) > Fr(1, 6) and Fraction(2, 9) > Fr(1, 6) and 6 * 352 > 1849, "phi at d = 3, 4 and d >= 5")
    for d in (3, 4, 5):
        D, k, b, N = regime(d)
        for t in range(b):
            for i in range(D):
                ok(sum(1 for a in range(D) if (a + t) % D == i) == 1, "Pr[a + t = i] = 1:D")
    for d in (3, 4, 5):
        D, k, b, N = regime(d)
        seen = set()
        for A in itertools.product(range(D), repeat=k):
            lst = tuple(((A[j] + t) % D, j, t) for j in range(k) for t in range(b))
            seen.add(lst)
            first = set()
            per_x = {}
            for (i, j, t) in lst:
                h = 0 if i in first else 1
                first.add(i)
                per_x[i] = per_x.get(i, 0) + h
            ok(sum(per_x.values()) == union_size(A, d, D), "chain-rule increments add up to |union|")
            ok(all(v <= 1 for v in per_x.values()), "per-site increments <= 1")
        ok(len(seen) == ipow(D, k), "A -> L(A) is injective")
    cases = [(3, (a,)) for a in range(8)]
    cases += [(4, (0, 0)), (4, (0, 2)), (4, (0, 4)), (4, (0, 8)), (4, (14, 1))]
    for (d, A) in cases:
        D, k, b, N = regime(d)
        counts = {}
        for x in range(1 << D):
            vec = tuple((x >> ((A[j] + t) % D)) & 1 for j in range(k) for t in range(b))
            counts[vec] = counts.get(vec, 0) + 1
        u = union_size(A, d, D)
        ok(len(counts) == (1 << u), "2^|union| values")
        ok(all(c == (1 << (D - u)) for c in counts.values()), "uniform matched vector")


# ---------------------------------------------------------------------------
# [12] store-and-forward routing
# ---------------------------------------------------------------------------
def bfs_rows(adj):
    n = len(adj)
    rows = []
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        frontier = [s]
        while frontier:
            nxt = []
            for u in frontier:
                for v in adj[u]:
                    if dist[v] < 0:
                        dist[v] = dist[u] + 1
                        nxt.append(v)
            frontier = nxt
        rows.append(dist)
    return rows


def route_bound(n):
    R, p = floor_log3(n)
    return R - Fraction(p - 1 - R, n), R, p


def random_permutation(n):
    perm = list(range(n))
    for i in range(n - 1, 0, -1):
        j = lcg() % (i + 1)
        perm[i], perm[j] = perm[j], perm[i]
    return perm


def sec12():
    section("12", "routing: |ball(rho)| <= 2 3^rho - 1 at degree 4; E dist >= R - (3^R - 1 - R):n >= R - 1")
    for rho in range(60):
        ok(1 + sum(4 * ipow(3, i) for i in range(rho)) == 2 * ipow(3, rho) - 1, "ball count closed form")
        ok(sum(2 * ipow(3, i) - 1 for i in range(rho)) == ipow(3, rho) - 1 - rho, "sum of ball bounds")
    for n in list(range(1, 5000)) + [1 << d for d in range(3, 400)]:
        bnd, R, p = route_bound(n)
        ok(p <= n < 3 * p, "3^R <= n < 3^(R+1)")
        ok(bnd >= R - 1, "R - (3^R - 1 - R):n >= R - 1")
    graphs = []
    for n in range(16, 65, 8):
        adj = [[(i + 1) % n, (i - 1) % n, (i + 3) % n, (i - 3) % n] for i in range(n)]
        graphs.append(("circulant C_%d(1,3)" % n, adj))
    for n in (16, 27, 32, 50, 64, 81, 100, 128):
        p1 = random_permutation(n)
        p2 = random_permutation(n)
        q1 = [0] * n
        q2 = [0] * n
        for i in range(n):
            q1[p1[i]] = i
            q2[p2[i]] = i
        adj = [[p1[i], q1[i], p2[i], q2[i]] for i in range(n)]
        graphs.append(("two-permutation graph, n=%d" % n, adj))
    worst = None
    for (name, adj) in graphs:
        n = len(adj)
        ok(all(len(set(nb)) <= 4 for nb in adj), "at most 4 distinct neighbours")
        rows = bfs_rows(adj)
        ok(all(x >= 0 for row in rows for x in row), "connected")
        for row in rows:
            for rho in range(max(row) + 1):
                ok(sum(1 for x in row if x <= rho) <= 2 * ipow(3, rho) - 1, "ball bound")
        mean = Fraction(sum(sum(row) for row in rows), n * n)
        bnd, R, p = route_bound(n)
        ok(mean >= bnd, "exact mean distance >= bound")
        gap = mean - bnd
        if worst is None or gap < worst[0]:
            worst = (gap, name)
    print("   %d explicit graphs; smallest slack %s (%s)" % (len(graphs), worst[0], worst[1]))


# ---------------------------------------------------------------------------
# [13] witness parity
# ---------------------------------------------------------------------------
def witness_counts(F, G):
    return [[sum(F[u][w] * G[v][w] for w in range(4)) for v in range(2)] for u in range(2)]


def implements_eq_mod2(cnt):
    return all(cnt[u][v] % 2 == (1 if u == v else 0) for u in range(2) for v in range(2))


def sec13():
    section("13", "witness parity: one width-2 wire, F_2 implementations of EQ")
    F = ((1, 1, 0, 0), (0, 1, 1, 0))
    G = ((1, 0, 0, 0), (1, 1, 0, 1))
    cnt = witness_counts(F, G)
    ok(cnt == [[1, 2], [0, 1]], "explicit witness counts")
    ok(implements_eq_mod2(cnt), "the explicit example implements EQ over F_2")
    rows = list(itertools.product((0, 1), repeat=4))
    total = 0
    unsound = 0
    for f0 in rows:
        for f1 in rows:
            for g0 in rows:
                for g1 in rows:
                    c = witness_counts((f0, f1), (g0, g1))
                    if implements_eq_mod2(c):
                        total += 1
                        if c[0][1] >= 2 or c[1][0] >= 2:
                            unsound += 1
    ok(total == 3360 and unsound == 2764, "3360 implementations, 2764 with a rejected input with >= 2 witnesses")
    ok((16 - 1) * (16 - 2) * 16 == 3360, "3360 = (number of rank-2 F) x (number of G with F G^T = I)")
    print("   implementations of EQ:", total, "; with a rejected input having >= 2 witnesses:", unsound)


# ---------------------------------------------------------------------------
# [14] pinning lemma; fixed-control circuit
# ---------------------------------------------------------------------------
def permeq(X, Y, A, D, b):
    return all(Y[j][t] == X[(A[j] + t) % D] for j in range(len(A)) for t in range(b))


def fixed_A_circuit(A, d, D, b):
    gates = []
    for j in range(len(A)):
        for t in range(b):
            gates.append(("XNOR", ("x", (A[j] + t) % D), ("y", j, t)))
    m = len(gates)
    acc = ("g", 0)
    for g in range(1, m):
        gates.append(("AND", acc, ("g", g)))
        acc = ("g", len(gates) - 1)
    return gates, acc


def eval_circuit(gates, out, X, Y):
    val = []

    def get(ref):
        if ref[0] == "x":
            return X[ref[1]]
        if ref[0] == "y":
            return Y[ref[1]][ref[2]]
        return val[ref[1]]
    for op, u, v in gates:
        if op == "XNOR":
            val.append(1 if get(u) == get(v) else 0)
        else:
            val.append(get(u) & get(v))
    return get(out)


def sec14():
    section("14", "pinning lemma (shifted windows), restriction identity, F_2 annihilation; fixed-control circuit")
    for d in range(3, 13):
        D, k, b, N = regime(d)
        cover = {}
        for m in range(D):
            pos = [(m + j * b + t) % D for j in range(k) for t in range(b)]
            ok(len(set(pos)) == k * b, "shifted windows pairwise disjoint")
            for j in range(k):
                for t in range(b):
                    key = ((m + j * b + t) % D, j, t)
                    cover[key] = cover.get(key, 0) + 1
        ok(len(cover) == D * k * b and all(v == 1 for v in cover.values()), "every pair matched exactly once over m")
    for (d, ms) in ((3, None), (4, (0, 5))):
        D, k, b, N = regime(d)
        mlist = range(D) if ms is None else ms
        for m in mlist:
            A = tuple((m + j * b) % D for j in range(k))
            pos = [(m + j * b + t) % D for j in range(k) for t in range(b)]
            for bits in range(1 << (2 * k * b)):
                xw = [(bits >> r) & 1 for r in range(k * b)]
                yv = [(bits >> (k * b + r)) & 1 for r in range(k * b)]
                for fill in (0, 1):
                    X = [fill] * D
                    for r in range(k * b):
                        X[pos[r]] = xw[r]
                    Y = [[yv[j * b + t] for t in range(b)] for j in range(k)]
                    ok(permeq(X, Y, A, D, b) == all(yv[r] == xw[r] for r in range(k * b)),
                       "restriction is a product of equalities")
    for g0 in (0, 1):
        for g1 in (0, 1):
            g = (g0, g1)
            for u in (0, 1):
                ok((g[u] + g[u]) % 2 == 0, "summing a free binary leg gives 2T = 0 over F_2")
    for d in range(3, 9):
        D, k, b, N = regime(d)
        A = tuple((j * b) % D for j in range(k))
        gates, out = fixed_A_circuit(A, d, D, b)
        ok(len(gates) == 2 * k * b - 1, "gate count 2kb - 1")
    d = 3
    D, k, b, N = regime(d)
    for a0 in range(D):
        A = (a0,)
        gates, out = fixed_A_circuit(A, d, D, b)
        for xbits in range(1 << D):
            X = [(xbits >> i) & 1 for i in range(D)]
            for ybits in range(1 << (k * b)):
                Y = [[(ybits >> (j * b + t)) & 1 for t in range(b)] for j in range(k)]
                ok(eval_circuit(gates, out, X, Y) == (1 if permeq(X, Y, A, D, b) else 0), "fixed-control circuit, d = 3")
    d = 4
    D, k, b, N = regime(d)
    for A in [(0, 4), (3, 5), (15, 14), (7, 7)]:
        gates, out = fixed_A_circuit(A, d, D, b)
        for trial in range(3000):
            X = [lcg() & 1 for i in range(D)]
            if trial % 2 == 0:
                Y = [[X[(A[j] + t) % D] for t in range(b)] for j in range(k)]
                if trial % 4 == 0:
                    jj = lcg() % k
                    tt = lcg() % b
                    Y[jj][tt] ^= 1
            else:
                Y = [[lcg() & 1 for t in range(b)] for j in range(k)]
            ok(eval_circuit(gates, out, X, Y) == (1 if permeq(X, Y, A, D, b) else 0), "fixed-control circuit, d = 4")


# ---------------------------------------------------------------------------
# [15] priced ports
# ---------------------------------------------------------------------------
def sec15():
    section("15", "priced ports: Kraft for all port codes, direct wires k_e <= d + 1:2, fixed matching, centre")
    for delta in range(1, 5):
        ok(Fraction(delta, 4) <= 1, "ports of length 2 satisfy Kraft at degree <= 4")
    for T in range(2, 1 << 14):
        L = ceil_log2(T)
        ok(T <= (1 << L) < 2 * T, "T <= 2^ceil(log2 T) < 2T")
    for d in range(3, 400):
        D, k, b, N = regime(d)
        lx = ceil_log2(k * b)
        ok(k * b <= (1 << lx), "Kraft at a data site (kb possible partners)")
        ok(D * Fraction(1, 1 << d) == 1, "Kraft at a target site (D possible partners, length d)")
        ok(lx <= d - 1, "ceil(log2 kb) <= d - 1")
        ok(2 + lx + d <= 2 * d + 1, "k_e = 1 + (ceil(log2 kb) + d):2 <= d + 1:2")
        ok(D * D >= 2 * D * k * b, "fixed matching: D^2 B : U = D^2 : kb >= 2D")
        LN = ceil_log2(N)
        ok(N <= (1 << LN) < 2 * N, "centre ports: Kraft at the centre")
        Bw = Fraction(1, D)
        bonf = k * d - binom2(k) * Fraction(d * d, D)
        ok(D * D * Bw <= 4 * bonf, "uniform addresses: D^2 B : U <= D : (3kd:4) <= 4")
    for d in (3, 4, 5):
        D, k, b, N = regime(d)
        for t in range(b):
            partner_counts = [0] * D
            for a in range(D):
                partner_counts[(a + t) % D] += 1
            ok(all(c == 1 for c in partner_counts), "uniform partner (min-entropy exactly d)")


# ---------------------------------------------------------------------------
# [16] the form cap
# ---------------------------------------------------------------------------
def sec16():
    section("16", "form cap: 4 N_x N_y <= N^2; N <= 2D and N <= D^2 in the window regime")
    for N in range(1, 120):
        best = 0
        for nx in range(0, N + 1):
            for ny in range(0, N - nx + 1):
                ok(4 * nx * ny <= N * N, "AM-GM")
                if nx * ny > best:
                    best = nx * ny
        ok(best == floordiv(N * N, 4), "max N_x N_y = floor(N^2 : 4)")
    for d in range(4, 400):
        D, k, b, N = regime(d)
        ok(6 * k * d >= N, "6kd >= N")
        ok(8 * Fraction(3 * k * d, 4) >= N, "3kd:4 >= N:8")
        ok(N <= 2 * D and N <= D * D, "N <= 2D and N <= D^2")
        ok(N.bit_length() <= 2 * d, "log2 N < 2d")


def main():
    self_audit()
    sec1()
    sec2()
    sec3()
    sec4()
    sec5()
    sec6()
    sec7()
    sec8()
    sec9_realization()
    sec9()
    sec9b()
    sec10()
    sec11()
    sec12()
    sec13()
    sec14()
    sec15()
    sec16()
    print("ALL CHECKS PASSED:", NCHK[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
