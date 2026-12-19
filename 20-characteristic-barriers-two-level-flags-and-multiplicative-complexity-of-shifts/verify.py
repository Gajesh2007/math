#!/usr/bin/env python3
"""verify.py -- exact verifier for the paper

  "Characteristic Barriers and Two-Level Extremals on M_3(F_3), Two-Level Affine
   Network Tests, and Multiplicative Complexity of Shifted Equality".

Pure Python 3 standard library.  All arithmetic is exact: only int, bool and
fractions.Fraction are used.  Before any computation the script parses its own
source (section [0]) and stops unless the source contains no float or complex
literal, no true division, no exponentiation operator, no forbidden name
(float, complex, math, cmath, random, decimal, statistics, pow, eval, exec,
compile, __import__, sqrt, log, exp, ...) and no import outside
{ast, sys, operator, fractions, itertools}.  Pseudo-random choices come from a
fixed-seed linear congruential generator, so every run is identical.

Run:  python3 -B -W error verify.py
Exit status 0 and the final line "ALL CHECKS PASSED" mean that every check passed.

Sections (lettered theorems and named lemmas refer to the paper):
  [0]  self-audit of this source
  Part I: flags indexed by M_3(F_3)
  [1]  rank shells and the character table P_j(r); Delsarte's closed form
  [2]  Theorem A (characteristic-3 isometric placement); quadrangle averaging
  [3]  Theorem B (the 13/9 ceiling): certificate, sharpness, coefficient -76/3
  [4]  Theorem C (two-level placements): binary realization lemma, Delsarte
       certificate for 26/9, clique lemma, the 13/6 example, coset survey
  Part II: affine networks
  [5]  Theorems D-F: the 26-projection instance (rank formula, weights, all
       2^25 - 1 cuts, price gap, W+ = 4815, W- = 3102, deficit 1389, degree 695);
       uniform widths on M_3(F_3); the K_{4,4} example
  Part III: circuits
  [6]  Theorem G: the 16 binary gate arrays versus GHZ_2 and W
  [7]  degree lemma for ShiftEq_D (full algebraic normal forms)
  [8]  explicit circuits for ShiftEq_D, evaluated on all inputs
  [9]  bilinear algorithms: Karatsuba, GF(2^m), Kronecker segmentation
  [10] Theorem H: the recursion R(n) <= 7 4^L(n) n and numerical tables
  [11] cyclic shift as a product with a one-hot polynomial
  [12] Theorem I: switching circuits for the cyclic shift
  [13] Theorem J: shifted table lookup reduced to polynomial products
"""
import ast
import sys
import operator
from fractions import Fraction
from itertools import combinations

Fr = Fraction
NCHECK = [0]


def check(cond, msg):
    if not cond:
        sys.stdout.write("CHECK FAILED: " + msg + "\n")
        raise SystemExit(1)
    NCHECK[0] += 1


def say(msg):
    sys.stdout.write(msg + "\n")
    sys.stdout.flush()


def fdiv(a, b):
    """Exact quotient a/b as a Fraction, without the true-division operator."""
    b = Fraction(b)
    check(b != 0, "division by zero")
    return Fraction(a) * Fraction(b.denominator, b.numerator)


def ipow(a, e):
    r = 1
    for _ in range(e):
        r *= a
    return r


# ---------------------------------------------------------------------------
# [0] Self-audit
# ---------------------------------------------------------------------------
FORBIDDEN_NAMES = {"float", "complex", "math", "cmath", "random", "decimal", "numpy",
                   "statistics", "pow", "eval", "exec", "compile", "__import__",
                   "truediv", "itruediv", "__truediv__", "__itruediv__", "__pow__",
                   "__ipow__", "sqrt", "log", "log2", "exp"}
ALLOWED_IMPORTS = {"ast", "sys", "operator", "fractions", "itertools"}


def self_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append(("float or complex literal", node.lineno))
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, (ast.Div, ast.Pow)):
            bad.append(("true division or power operator", node.lineno))
        if isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            bad.append(("forbidden name " + node.id, node.lineno))
        if isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_NAMES:
            bad.append(("forbidden attribute " + node.attr, node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                    bad.append(("import " + alias.name, node.lineno))
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                bad.append(("import from " + str(node.module), node.lineno))
    check(not bad, "self-audit: " + repr(bad[:5]))
    say("[0] self-audit passed: no float/complex literal, no true division, no power operator, "
        "no forbidden name, imports within {ast, sys, operator, fractions, itertools}")


# ===========================================================================
# PART I.  Flags indexed by M_3(F_3)
# ===========================================================================
# A matrix is an int 0 <= i < 3^9; DIG[i][p] is its entry at position p = 3*row + col.
P3 = [1]
for _ in range(9):
    P3.append(P3[-1] * 3)
NG = P3[9]                      # 19683 = |M_3(F_3)|
DIG = []
RK = []
VJ = []
SHELL = []


def rank_mod3(rows):
    m = [list(r) for r in rows]
    rk = 0
    ncol = len(m[0]) if m else 0
    for c in range(ncol):
        piv = None
        for r in range(rk, len(m)):
            if m[r][c] % 3:
                piv = r
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = 1 if m[rk][c] % 3 == 1 else 2
        m[rk] = [(x * inv) % 3 for x in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][c] % 3:
                f = m[r][c]
                m[r] = [(a - f * b) % 3 for a, b in zip(m[r], m[rk])]
        rk += 1
    return rk


def rows_of(i):
    d = DIG[i]
    return [d[0:3], d[3:6], d[6:9]]


def idx_of(d):
    return sum((d[p] % 3) * P3[p] for p in range(9))


def sub(a, b):
    da, db = DIG[a], DIG[b]
    return sum(((da[p] - db[p]) % 3) * P3[p] for p in range(9))


def setup_matrices():
    DIG.extend([[(i // P3[p]) % 3 for p in range(9)] for i in range(NG)])
    RK.extend([rank_mod3(rows_of(i)) for i in range(NG)])
    VJ.extend([RK.count(r) for r in range(4)])
    SHELL.extend([[i for i in range(NG) if RK[i] == r] for r in range(4)])


def gauss_binom(a, b, q):
    if b < 0 or b > a:
        return 0
    num = 1
    den = 1
    for i in range(b):
        num *= ipow(q, a - i) - 1
        den *= ipow(q, i + 1) - 1
    check(num % den == 0, "Gaussian binomial coefficient is an integer")
    return num // den


def delsarte_P(k, x):
    """Generalized Krawtchouk polynomial of the bilinear forms scheme on 3 x 3 matrices over F_3."""
    s = 0
    for j in range(k + 1):
        sign = 1 if (k - j) % 2 == 0 else -1
        e = 3 * j + (k - j) * (k - j - 1) // 2
        s += sign * ipow(3, e) * gauss_binom(3 - j, 3 - k, 3) * gauss_binom(3 - x, j, 3)
    return s


# ---------------------------------------------------------------------------
# [1] Shells and the character table
# ---------------------------------------------------------------------------
def section1():
    say("[1] rank shells of M_3(F_3) and the character table P_j(r)")
    check(VJ == [1, 338, 8112, 11232], "shell sizes 1, 338, 8112, 11232")
    reps = {1: [0], 2: [0, 4], 3: [0, 4, 8]}       # positions of E11, E11 + E22, I
    P = [[0] * 4 for _ in range(4)]
    for j in range(4):
        P[j][0] = VJ[j]
    for r in (1, 2, 3):
        pos = reps[r]
        check(RK[sum(P3[p] for p in pos)] == r, "representative of rank %d" % r)
        for j in range(4):
            cnt = [0, 0, 0]
            for z in SHELL[j]:
                cnt[sum(DIG[z][p] for p in pos) % 3] += 1
            check(cnt[1] == cnt[2], "character sum over a shell is real")
            P[j][r] = cnt[0] - cnt[1]          # n0 + (n1 + n2) Re(zeta), Re(zeta) = -1/2
    expect = [[1, 1, 1, 1], [338, 95, 14, -13], [8112, 336, -69, 39], [11232, -432, 54, -27]]
    check(P == expect, "character table P_j(r)")
    check(all(delsarte_P(j, r) == P[j][r] for j in range(4) for r in range(4)),
          "character table agrees with Delsarte's generalized Krawtchouk polynomials")
    for r in (1, 2, 3):
        check(sum(P[j][r] for j in range(4)) == 0, "orthogonality to the trivial character")
    Mt = [[P[j][r] for j in range(4)] for r in range(4)]
    sq = [[sum(Mt[r][s] * Mt[s][j] for s in range(4)) for j in range(4)] for r in range(4)]
    check(sq == [[NG if r == j else 0 for j in range(4)] for r in range(4)],
          "the table squares to 3^9 I (self-duality)")
    a = [[fdiv(P[j][r], VJ[j]) for r in (1, 2, 3)] for j in (1, 2, 3)]
    check(a[0] == [Fr(95, 338), Fr(7, 169), Fr(-1, 26)], "shell means of characters, j = 1")
    check(a[2] == [Fr(-1, 26), Fr(1, 208), Fr(-1, 416)], "shell means of characters, j = 3")
    rks = [sum(j * P[j][r] for j in range(4)) for r in (1, 2, 3)]
    check(rks == [-529, 38, -16], "Fourier coefficients of the rank function")
    say("    shells 1/338/8112/11232; P_j(r) by enumeration = Delsarte closed form; "
        "sum_j j P_j(r) = -529, 38, -16")
    return P


# ---------------------------------------------------------------------------
# [2] Theorem A: the characteristic-3 graph placement
# ---------------------------------------------------------------------------
VEC3 = [[a, b, c] for a in range(3) for b in range(3) for c in range(3)]


def section2():
    say("[2] Theorem A: the graph placement over F_3 and the characteristic barrier")
    # dim(Gamma_x cap Gamma_y) = dim ker(x - y) = 3 - rk(x - y): |ker z| = 3^(3 - rk z) for all z
    for z in range(NG):
        rws = rows_of(z)
        k = 0
        for v in VEC3:
            if all((r[0] * v[0] + r[1] * v[1] + r[2] * v[2]) % 3 == 0 for r in rws):
                k += 1
        check(k == P3[3 - RK[z]], "kernel size")
    # flags V > Gamma_x = ... = Gamma_x > 0 of range m: joint histogram at difference rank r
    for m in (1, 2, 3, 4, 6, 8, 12, 16):
        M = [0]
        H = [0]
        for r in (1, 2, 3):
            hist = {(m, m): 3 - r, (m, 0): r, (0, m): r, (0, 0): 3 - r}
            check(sum(hist.values()) == 6, "histogram total = dim F_3^6")
            d2 = sum(c * (s - t) * (s - t) for (s, t), c in hist.items())
            hh = sum(c for (s, t), c in hist.items() if s != t)
            M.append(d2)
            H.append(hh)
            check(d2 == 2 * m * m * r and hh == 2 * r, "d^2 = 2 m^2 rk and H = 2 rk")
        b = M[1] + M[2] - M[3]
        f = 2 * M[1] - M[2]
        check(b == 0 and f == 0 and M[3] == 3 * M[1], "b = f = 0 and M_3 = 3 M_1")
        check(H[2] == 4, "H_2 = 4 > 0 = b = f")
    # rank facts behind the quadrangle averaging (b >= 0 and f >= 0)
    def mat(entries):
        d = [0] * 9
        for (i, j), v in entries.items():
            d[3 * i + j] = v % 3
        return idx_of(d)
    E11 = mat({(0, 0): 1})
    E22 = mat({(1, 1): 1})
    V23 = mat({(1, 1): 1, (2, 2): 1})
    check(RK[E11] == 1 and RK[V23] == 2, "u = E11 has rank 1, v = E22 + E33 has rank 2")
    check(RK[mat({(0, 0): 1, (1, 1): 1, (2, 2): 1})] == 3 and RK[mat({(0, 0): -1, (1, 1): 1, (2, 2): 1})] == 3,
          "u + v and v - u have rank 3")
    check(RK[mat({(0, 0): 1, (1, 1): 1})] == 2 and RK[mat({(0, 0): 1, (1, 1): -1})] == 2 and RK[E22] == 1,
          "E11 + E22 and E11 - E22 have rank 2")
    say("    all 3^9 kernels; d^2 = 2 m^2 rk, H = 2 rk, b = f = 0, M_3 = 3 M_1, H_2 = 4 for m in {1,2,3,4,6,8,12,16}")


# ---------------------------------------------------------------------------
# [3] Theorem B: negative-type placements
# ---------------------------------------------------------------------------
def section3(P):
    say("[3] Theorem B: the 13/9 ceiling for negative-type placements")
    comb = [39 * P[j][2] + 69 * P[j][3] for j in (1, 2, 3)]
    check(comb == [-351, 0, 243], "certificate 39 (r = 2) + 69 (r = 3)")
    check(fdiv(351, 243) == Fr(13, 9), "351/243 = 13/9")
    # sharpness: one-hot coding of the third row
    e = [0, 0, 0, 0]
    for z in range(NG):
        if DIG[z][6] or DIG[z][7] or DIG[z][8]:
            e[RK[z]] += 1
    check(e[1] == 234 and e[3] == 11232, "234 rank-one and all 11232 invertible matrices have a nonzero third row")
    M1 = 2 * fdiv(e[1], 338)
    M3 = 2 * fdiv(e[3], 11232)
    check(M1 == Fr(18, 13) and M3 == 2 and fdiv(M3, M1) == Fr(13, 9), "13/9 attained")
    # the kernel c - (2/3) rk is not PSD for any constant c
    for c in (0, 1, 2, 5):
        coef = [sum((c - Fr(2 * j, 3)) * P[j][r] for j in range(4)) for r in range(4)]
        check(coef[2] == Fr(-76, 3), "rank-2 Fourier coefficient of c - (2/3) rk is -76/3")
    coef1 = [sum((1 - Fr(2 * j, 3)) * P[j][r] for j in range(4)) for r in range(4)]
    check(coef1[1] == Fr(1058, 3) and coef1[3] == Fr(32, 3), "rank-1 and rank-3 coefficients are positive")
    check(coef1[0] == Fr(-41467, 3), "trivial coefficient of 1 - (2/3) rk")
    say("    -351 M_1 + 243 M_3 <= 0; one-hot third row: M_1 = 18/13, M_3 = 2; coefficient -76/3 at rank 2")


# ---------------------------------------------------------------------------
# [4] Theorem C: two-level placements
# ---------------------------------------------------------------------------
def gf_tables(e, poly):
    q = 1 << e
    exp_t = [0] * (2 * q)
    log_t = [0] * q
    x = 1
    for i in range(q - 1):
        exp_t[i] = x
        log_t[x] = i
        x <<= 1
        if x & q:
            x ^= poly
    check(x == 1, "generator order")
    check(len(set(exp_t[:q - 1])) == q - 1, "primitive polynomial")
    for i in range(q - 1, 2 * q):
        exp_t[i] = exp_t[i - (q - 1)]
    return exp_t, log_t


def gf_rank(mat, exp_t, log_t, o):
    m = [list(r) for r in mat]
    rk = 0
    n = len(m[0])
    for c in range(n):
        piv = None
        for r in range(rk, len(m)):
            if m[r][c]:
                piv = r
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        li = (o - log_t[m[rk][c]]) % o
        m[rk] = [exp_t[log_t[a] + li] if a else 0 for a in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][c]:
                lf = log_t[m[r][c]]
                m[r] = [a ^ (exp_t[log_t[b] + lf] if b else 0) for a, b in zip(m[r], m[rk])]
        rk += 1
    return rk


def binary_realization_check(n, e, poly):
    """Binary realization lemma: rk_K(R_i - R_j) = 2^(n-1) on edges and 2^n on non-edges."""
    exp_t, log_t = gf_tables(e, poly)
    o = (1 << e) - 1
    check(o % 2 == 1 and o > 2 * n, "odd multiplicative order > 2n")
    pairs = list(combinations(range(n), 2))
    dim = 1 << n
    ngraphs = 0
    for gmask in range(1 << len(pairs)):
        edges = {pairs[t] for t in range(len(pairs)) if gmask >> t & 1}
        B = [[0 if (min(i, j), max(i, j)) in edges else 1 for j in range(n)] for i in range(n)]
        R = []
        for i in range(n):
            M = [[0] * dim for _ in range(dim)]
            for x in range(dim):
                par = sum(B[i][j] * (x >> j & 1) for j in range(n)) % 2
                ex = ((i + 1) * (1 if par == 0 else -1)) % o
                M[x ^ (1 << i)][x] = exp_t[ex]
            R.append(M)
        for (i, j) in pairs:
            S = [[R[i][a][b] ^ R[j][a][b] for b in range(dim)] for a in range(dim)]
            rk = gf_rank(S, exp_t, log_t, o)
            want = dim >> 1 if (i, j) in edges else dim
            check(rk == want, "binary realization rank, n = %d" % n)
        ngraphs += 1
    return ngraphs


def coset_survey_one(gens):
    """Classes = cosets of Z = span(gens).  Returns (rank counts in Z, [(n_1, n_3) of each nonzero coset])."""
    rows = [list(DIG[g]) for g in gens]
    m = [list(r) for r in rows]
    pivcols = []
    rk = 0
    for c in range(9):
        piv = None
        for r in range(rk, len(m)):
            if m[r][c] % 3:
                piv = r
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = 1 if m[rk][c] == 1 else 2
        m[rk] = [(x * inv) % 3 for x in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][c] % 3:
                f = m[r][c]
                m[r] = [(a - f * b) % 3 for a, b in zip(m[r], m[rk])]
        pivcols.append(c)
        rk += 1
    free = [c for c in range(9) if c not in pivcols]
    basis = []
    for fc in free:
        v = [0] * 9
        v[fc] = 1
        for r, pc in enumerate(pivcols):
            v[pc] = (-m[r][fc]) % 3
        basis.append(v)
    for v in basis:
        for g in rows:
            check(sum(a * b for a, b in zip(v, g)) % 3 == 0, "annihilator of Z")
    vals = []
    for v in basis:
        lst = [0]
        for p in range(9):
            bp = v[p]
            lst = lst + [(y + bp) % 3 for y in lst] + [(y + 2 * bp) % 3 for y in lst]
        vals.append(lst)
    key = [0] * NG
    for t, lst in enumerate(vals):
        w = P3[t]
        key = [k + w * y for k, y in zip(key, lst)]
    cnt = {}
    for z in range(NG):
        c = cnt.get(key[z])
        if c is None:
            c = [0, 0, 0, 0]
            cnt[key[z]] = c
        c[RK[z]] += 1
    zero = cnt[0]
    others = [(c[1], c[3]) for k, c in cnt.items() if k != 0]
    check(sum(zero) == P3[9 - len(basis)], "|Z| = 3^dim Z")
    return zero, others


def coset_ratio(others):
    """Exact maximum of M_3/M_1 over two-level weights in [1, 2] on G/Z (Dinkelbach in Q)."""
    if all(n1 == 0 for n1, n3 in others):
        return None
    lam = Fr(0)
    while True:
        num = 0
        den = 0
        for n1, n3 in others:
            g = n3 * 338 - lam * n1 * 11232
            c = 2 if g > 0 else 1
            num += c * n3
            den += c * n1
        new = fdiv(num * 338, den * 11232)
        if new <= lam:
            return lam
        lam = new


def section4(P):
    say("[4] Theorem C: two-level placements")
    g3 = binary_realization_check(3, 3, 0b1011)
    g4 = binary_realization_check(4, 4, 0b10011)
    check(g3 == 8 and g4 == 64, "all 8 graphs on 3 vertices and all 64 graphs on 4 vertices")
    # Delsarte certificate for the fibre kernel tau (PSD): 69 (r = 3) + 39 (r = 2)
    comb = [69 * P[j][3] + 39 * P[j][2] for j in range(4)]
    check(comb == [108, -351, 0, 243], "certificate (108, -351, 0, 243)")
    check(108 == 4 * 27 and 351 == 13 * 27 and 243 == 9 * 27, "13 p_1 <= 4 + 9 p_3")
    check(fdiv(2, Fr(9, 13)) == Fr(26, 9), "2 (13/9) = 26/9")
    # tightness at the partition into cosets of the 2 x 3 block: p = (1, 4/13, 1/13, 0)
    pz = [Fr(1), fdiv(104, 338), fdiv(624, 8112), Fr(0)]
    check(pz[1] == Fr(4, 13) and pz[2] == Fr(1, 13), "p for the 2 x 3 block")
    check(sum(pz[j] * P[j][3] for j in range(4)) == 0, "Delsarte inequality at r = 3 is tight")
    check(sum(pz[j] * comb[j] for j in range(4)) == 0, "combined certificate is tight")
    # clique lemma: distinct rank-one A, B have rk(A - B) <= 1 iff they share a column or a row line

    def norm(v):
        for a in v:
            if a:
                inv = 1 if a == 1 else 2
                return tuple((x * inv) % 3 for x in v)
        return None
    col = {}
    row = {}
    for A in SHELL[1]:
        r = rows_of(A)
        row[A] = norm(next(x for x in r if any(x)))
        cols = [[r[0][k], r[1][k], r[2][k]] for k in range(3)]
        col[A] = norm(next(x for x in cols if any(x)))
    for A in SHELL[1]:
        for B in SHELL[1]:
            if A != B:
                share = col[A] == col[B] or row[A] == row[B]
                check((RK[sub(A, B)] <= 1) == share, "clique lemma on a pair of rank-one matrices")
    lines = {norm(v) for v in VEC3 if any(v)}
    check(len(lines) == 13, "13 projective points of F_3^3")
    for U in lines:
        cl = [A for A in SHELL[1] if col[A] == U]
        rw = [A for A in SHELL[1] if row[A] == U]
        check(len(cl) == 26 and len(rw) == 26, "26 nonzero elements in each maximal clique through 0")
    check(fdiv(26, 338) == Fr(1, 13) and fdiv(2, 1 - Fr(1, 13)) == Fr(13, 6), "13/6 when p_1 <= 1/13")
    # the 13/6 example: d^2 = N * rank of the first two rows of x - y
    tot = [0, 0, 0, 0]
    for z in range(NG):
        r = rows_of(z)
        tot[RK[z]] += rank_mod3([r[0], r[1]])
    M = [fdiv(tot[j], VJ[j]) for j in range(4)]
    check(M[1] == Fr(12, 13) and M[2] == Fr(22, 13) and M[3] == 2, "M_1, M_2, M_3 = 12/13, 22/13, 2 (times N)")
    check(fdiv(M[3], M[1]) == Fr(13, 6), "ratio 13/6")
    check(M[1] + M[2] - M[3] == Fr(8, 13) and 2 * M[1] - M[2] == Fr(2, 13), "b = 8/13, f = 2/13 (times N)")
    # survey of 64 subspaces: coset inequality and exact optimal two-level ratio

    def E(i, j):
        d = [0] * 9
        d[3 * i + j] = 1
        return idx_of(d)
    fams = []
    fams.append(("third-row subspace (the 13/6 example)", [E(2, 0), E(2, 1), E(2, 2)]))
    fams.append(("first-column subspace", [E(0, 0), E(1, 0), E(2, 0)]))
    fams.append(("2x3 block (rows 1, 2)", [E(i, j) for i in (0, 1) for j in range(3)]))
    fams.append(("diagonal", [E(0, 0), E(1, 1), E(2, 2)]))
    fams.append(("strictly upper triangular", [E(0, 1), E(0, 2), E(1, 2)]))
    fams.append(("upper triangular", [E(i, j) for i in range(3) for j in range(3) if i <= j]))
    sym = [E(0, 0), E(1, 1), E(2, 2)] + [idx_of([1 if p in (3 * i + j, 3 * j + i) else 0 for p in range(9)])
                                          for i in range(3) for j in range(3) if i < j]
    fams.append(("symmetric", sym))
    fams.append(("2x2 block", [E(i, j) for i in (0, 1) for j in (0, 1)]))
    fams.append(("line spanned by E11", [E(0, 0)]))
    fams.append(("line spanned by I", [idx_of([1, 0, 0, 0, 1, 0, 0, 0, 1])]))
    fams.append(("span of E11, E22", [E(0, 0), E(1, 1)]))
    fams.append(("span of E11, E21", [E(0, 0), E(1, 0)]))
    state = [12345]

    def rnd(k):
        state[0] = (state[0] * 1103515245 + 12345) % 2147483648
        return state[0] % k
    for t in range(40):
        dim = 1 + t % 6
        gens = [rnd(NG - 1) + 1 for _ in range(dim)]
        fams.append(("pseudo-random #%d (%d generators)" % (t, dim), gens))
    for t in range(12):
        dim = 1 + t % 4
        gens = [SHELL[1][rnd(338)] for _ in range(dim)]
        fams.append(("rank-one span #%d" % t, gens))
    check(len(fams) == 64, "64 subspaces")
    best = Fr(0)
    bestname = None
    results = []
    for name, gens in fams:
        zero, others = coset_survey_one(gens)
        lhs = sum(max(Fr(0), Fr(n3, 72) - n1) for n1, n3 in others)
        rhs = 182 - zero[1] + Fr(zero[3], 72)
        check(lhs <= rhs, "coset inequality (S) for " + name)
        rat = coset_ratio(others)
        if rat is not None:
            check(rat <= Fr(13, 6), "optimal coset ratio <= 13/6 for " + name)
            if rat > best:
                best = rat
                bestname = name
        results.append((name, sum(zero), rat, lhs, rhs))
    check(best == Fr(13, 6), "the best surveyed coset ratio is 13/6")
    z27 = [r for r in results if r[0].startswith("third-row")][0]
    check(z27[3] == 156 and z27[4] == 156, "coset inequality is an equality (156 = 156) at the third-row subspace")
    blk = [r for r in results if r[0].startswith("2x3 block")][0]
    check(blk[1] == 729 and blk[2] == Fr(13, 9), "2 x 3 block: optimal ratio 13/9")
    say("    binary realization on all 8 + 64 graphs; certificate (108, -351, 0, 243); clique lemma on 338^2 pairs;")
    say("    13/6 example M = (12/13, 22/13, 2); survey of %d subspaces: maximum %s (%s)" % (len(fams), best, bestname))


# ===========================================================================
# PART II.  Affine networks
# ===========================================================================
def mat_mul3(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]


def section5(P):
    say("[5] Theorems D-F: the 26-projection instance and uniform widths")
    K = [[1, 0, 1], [0, 1, 0], [2, 0, 0]]
    Kinv = [[0, 0, 2], [0, 1, 0], [1, 0, 1]]
    I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    check(mat_mul3(K, Kinv) == I3, "K K^{-1} = I")
    pts = [(0, 1, z) for z in range(3)] + [(1, y, z) for y in range(3) for z in range(3)]
    nrm = [tuple(reversed(p)) for p in pts]
    A = []
    for x in pts:
        xKx = sum(x[i] * K[i][j] * x[j] for i in range(3) for j in range(3)) % 3
        check(xKx == (x[0] * x[0] + x[1] * x[1]) % 3 and xKx != 0, "x^T K x = x_1^2 + x_2^2 != 0")
        inv = 1 if xKx == 1 else 2
        xK = [sum(x[i] * K[i][j] for i in range(3)) % 3 for j in range(3)]
        A.append([[(x[i] * xK[j] * inv) % 3 for j in range(3)] for i in range(3)])
    for a in nrm:
        Kia = [sum(Kinv[i][j] * a[j] for j in range(3)) % 3 for i in range(3)]
        aKa = sum(a[i] * Kia[i] for i in range(3)) % 3
        check(aKa == (a[1] * a[1] + a[2] * a[2]) % 3 and aKa != 0, "a^T K^{-1} a = a_2^2 + a_3^2 != 0")
        inv = 1 if aKa == 1 else 2
        A.append([[(I3[i][j] - Kia[i] * a[j] * inv) % 3 for j in range(3)] for i in range(3)])
    A.append([[0] * 3 for _ in range(3)])
    A.append([row[:] for row in I3])
    check(len(A) == 26, "26 labels")
    for t in range(24):
        check(mat_mul3(A[t], A[t]) == A[t], "projections are idempotent")
    dims = [1] * 12 + [2] * 12 + [0, 3]

    def inc(p, a):
        return sum(p[i] * a[i] for i in range(3)) % 3 == 0

    def sdist(u, v):
        du, dv = dims[u], dims[v]
        if u == v:
            return 0
        if u < 12 and v < 12:
            return 2
        if 12 <= u < 24 and 12 <= v < 24:
            return 2
        if u < 12 and 12 <= v < 24:
            return 1 if inc(pts[u], nrm[v - 12]) else 3
        if v < 12 and 12 <= u < 24:
            return 1 if inc(pts[v], nrm[u - 12]) else 3
        if u == 24 or v == 24:
            return du + dv
        return 6 - du - dv
    rk = {}
    for u, v in combinations(range(26), 2):
        D = [[(A[u][i][j] - A[v][i][j]) % 3 for j in range(3)] for i in range(3)]
        rk[(u, v)] = rank_mod3(D)
        check(rk[(u, v)] == sdist(u, v), "rank formula rk(A_U - A_V) = dim U + dim V - 2 dim(U cap V)")
    cnt = [0, 0, 0, 0]
    for e in rk:
        cnt[rk[e]] += 1
    check(cnt == [0, 69, 156, 100], "69 / 156 / 100 pairs of rank 1 / 2 / 3")
    for i in range(3):
        for j in range(12, 15):
            check(not inc(pts[i], nrm[j - 12]), "a near point and a near plane are never incident")

    def near(u):
        return u < 3 or 12 <= u < 15

    def mid(u):
        return pts[u][1] if u < 12 else nrm[u - 12][1]

    def wval(u, v):
        if u > v:
            u, v = v, u
        if v < 24:
            same = (u < 12) == (v < 12)
            if same:
                if near(u) and near(v):
                    return 36
                if near(u) or near(v):
                    return -3
                return 15 if mid(u) == mid(v) else 11
            p, q = (u, v) if u < 12 else (v, u)
            nn = near(p) + near(q)
            if inc(pts[p], nrm[q - 12]):
                return 62 if nn == 1 else 70
            return {2: -10, 1: -29, 0: -32}[nn]
        if u == 24 and v == 25:
            return -6
        if v == 24:
            if u < 12:
                return 32 if near(u) else 25
            return 13 if near(u) else -4
        if 12 <= u < 24:
            return 32 if near(u) else 25
        return 13 if near(u) else -4
    W = [[0] * 26 for _ in range(26)]
    for u, v in combinations(range(26), 2):
        W[u][v] = W[v][u] = wval(u, v)
    bysum = [0, 0, 0, 0]
    pos = 0
    neg = 0
    for (u, v), r in rk.items():
        bysum[r] += W[u][v]
        if W[u][v] > 0:
            pos += W[u][v]
        else:
            neg += W[u][v]
    check(bysum[1:] == [3648, 924, -2868], "w sums by rank: 3648, 924, -2868")
    check(pos == 4806 and neg == -3102, "positive and negative parts of w: 4806, -3102")
    nine = [(3, 24), (15, 25), (3, 15), (4, 24), (7, 24), (13, 25), (5, 24), (1, 24), (3, 18)]
    W2 = [row[:] for row in W]
    for (u, v) in nine:
        check(rk[(min(u, v), max(u, v))] == 1, "the nine repair pairs have rank one")
        check(W[u][v] > 0, "the nine repair pairs have positive weight")
        W2[u][v] += 1
        W2[v][u] += 1
    # all 2^25 - 1 nontrivial cuts, as sides C avoiding slot 24: C = (point set) u (plane set, slot 25)
    side_p = list(range(12))
    side_q = list(range(12, 24)) + [25]

    def cut_scan(Wt):
        Dg = [sum(Wt[u]) for u in range(26)]
        nq = len(side_q)
        bQ = [0] * (1 << nq)
        for mask in range(1, 1 << nq):
            low = mask & (-mask)
            k = low.bit_length() - 1
            rest = mask ^ low
            v = side_q[k]
            bQ[mask] = bQ[rest] + Dg[v] - 2 * sum(Wt[v][side_q[t]] for t in range(nq) if rest >> t & 1)
        npp = len(side_p)
        aP = [0] * (1 << npp)
        X = [[0] * nq for _ in range(1 << npp)]
        for mask in range(1, 1 << npp):
            low = mask & (-mask)
            k = low.bit_length() - 1
            rest = mask ^ low
            u = side_p[k]
            aP[mask] = aP[rest] + Dg[u] - 2 * sum(Wt[u][side_p[t]] for t in range(npp) if rest >> t & 1)
            X[mask] = [X[rest][t] + Wt[u][side_q[t]] for t in range(nq)]
        mn = None
        tight = 0
        for Pm in range(1 << npp):
            lin = [0]
            for t in range(nq):
                c = -2 * X[Pm][t]
                lin = lin + [y + c for y in lin]
            s = list(map(operator.add, bQ, lin))
            a = aP[Pm]
            if Pm == 0:
                cur = min(s[1:]) + a
                tight += s[1:].count(-a)
            else:
                cur = min(s) + a
                tight += s.count(-a)
            if mn is None or cur < mn:
                mn = cur
        return mn, tight
    mn, tight = cut_scan(W)
    check(mn == 0 and tight == 431, "w: every cut value >= 0, exactly 431 tight nontrivial cuts")
    mn2, tight2 = cut_scan(W2)
    check(mn2 >= 1 and tight2 == 0, "w': every nontrivial cut has slack >= 1")
    # price gap 2868 sqrt3 - 924 sqrt2 - 3657 in (3, 4) by integer enclosures
    r3lo, r3hi, r2lo, r2hi = 1732050, 1732051, 1414213, 1414214
    t12 = ipow(10, 12)
    t6 = ipow(10, 6)
    check(r3lo * r3lo < 3 * t12 < r3hi * r3hi and r2lo * r2lo < 2 * t12 < r2hi * r2hi, "root enclosures")
    check(3 * t6 < 2868 * r3lo - 924 * r2hi - 3657 * t6, "price gap > 3")
    check(2868 * r3hi - 924 * r2lo - 3657 * t6 < 4 * t6, "price gap < 4")
    s1 = sum(W2[u][v] for (u, v), r in rk.items() if r == 1)
    check(s1 == 3657, "w' rank-one sum 3657")
    # the two-level surplus test
    Wp = sum(W2[u][v] for (u, v) in rk if W2[u][v] > 0)
    Wm = -sum(W2[u][v] for (u, v) in rk if W2[u][v] < 0)
    check(Wp == 4815 and Wm == 3102, "W+ = 4815, W- = 3102")
    deficit = 2 * Wm - Wp
    check(deficit == 1389 and 2 * Wm == 6204, "2 W- = 6204, deficit 1389")
    mu_w = sum((1 if W2[u][v] > 0 else 2) * W2[u][v] for (u, v) in rk)
    check(mu_w == -1389, "(2 - 1_Gamma) . w' = -1389 for Gamma = {w' > 0}")
    check(mu_w == sum(min(W2[u][v], 2 * W2[u][v]) for (u, v) in rk), "Gamma = {w' > 0} is the optimal graph")
    need = (deficit + 1) // 2
    check(need == 695 and 2 * need >= deficit and 2 * (need - 1) < deficit, "lost bits >= 695")
    check(3657 + 2 * 924 - 3 * 2868 == -3099, "rank price of w' is -3099")
    # field for the binary realization on 26 labels
    check(63 > 2 * 26 and 63 % 2 == 1, "GF(64) has an element of odd order 63 > 52")
    # uniform widths on the full matrix space: L_r = v_r I - A_r has eigenvalue v_r - P_r(h)
    for h in range(4):
        L1 = VJ[1] - P[1][h]
        L2 = VJ[2] - P[2][h]
        L3 = VJ[3] - P[3][h]
        check(L3 <= 48 * L1 and L2 <= 32 * L1, "L_3 <= 48 L_1 and L_2 <= 32 L_1 at characters of rank %d" % h)
    check(VJ[3] - P[3][1] == 48 * (VJ[1] - P[1][1]) and VJ[2] - P[2][1] == 32 * (VJ[1] - P[1][1]),
          "equality at rank-one characters")

    def wmin_for(vr):
        for Wd in range(1, 400):
            if 338 * Wd >= 2 * vr:
                return Wd
        return None
    w3 = wmin_for(11232)
    w2 = wmin_for(8112)
    check(w3 == 67 and 338 * 66 < 22464 <= 338 * 67, "r = 3: affine networks need width >= 67")
    check(w2 == 48 and 338 * 48 == 16224, "r = 2: affine networks need width >= 48 (equality at 48)")
    check(57 * 57 * 338 * 338 < 11232 * 11232 * 3 < 58 * 58 * 338 * 338, "r = 3: price saving iff width <= 57")
    check(33 * 33 * 338 * 338 < 8112 * 8112 * 2 < 34 * 34 * 338 * 338, "r = 2: price saving iff width <= 33")
    check(48 <= 57 < w3 and 32 <= 33 < w2, "saving widths pass all cut tests but fail the two-level test")
    # the K_{4,4} example: uniform 5B per cross pair meets W+ = 2 W- exactly
    for B in range(1, 7):
        Wp_ = 16 * (5 * B - 2 * B)
        Wm_ = 12 * 2 * B
        check(Wp_ == 2 * Wm_ and 16 * 5 * B == 80 * B, "K_{4,4}: W+ = 2 W- at total supply 80B")
    say("    ranks 69/156/100; sums 3648/924/-2868; parts 4806/-3102; 2^25 - 1 cuts: min 0 with 431 tight (w),")
    say("    slack >= %d (w'); gap in (3, 4); W+ = %d < 2 W- = %d, deficit %d, lost bits >= %d;"
        % (mn2, Wp, 2 * Wm, deficit, need))
    say("    uniform widths: affine needs width >= %d (r = 3), >= %d (r = 2); widths 48..57 (r = 3) and 32..33 (r = 2) "
        "pass all cuts and save price" % (w3, w2))


# ===========================================================================
# PART III.  Circuits
# ===========================================================================
def bits(x):
    out = []
    i = 0
    while x:
        if x & 1:
            out.append(i)
        x >>= 1
        i += 1
    return out


def popcount(x):
    return bin(x).count("1")


def ceil_log2(x):
    """Least integer c >= 0 with 2^c >= x (x >= 1)."""
    return (x - 1).bit_length()


def cdiv(a, b):
    return -((-a) // b)


# Bit-sliced Boolean circuits.  A truth table on n free variables is an int with 2^n
# bits; bit p is the value at the assignment whose variable i equals bit i of p.
# References are pairs (node, neg); node -1 is the constant 0.  Negations are
# absorbed into the consuming gates, as is free in a B_2 circuit.
def var_tt(i, n):
    total = 1 << n
    half = 1 << i
    x = ((1 << half) - 1) << half
    length = half << 1
    while length < total:
        x |= x << length
        length <<= 1
    return x


class Circ:
    """Circuit builder that evaluates every gate on all assignments at once.  Inputs
    listed in `fixed` are held constant but remain input nodes, so gate structure and
    gate counts do not depend on which inputs vary."""

    def __init__(self, names, fixed=None):
        fixed = fixed or {}
        self.free = [v for v in names if v not in fixed]
        self.nfree = len(self.free)
        self.full = (1 << (1 << self.nfree)) - 1
        self.vals = []
        self.kind = []
        self.preds = []
        self.and_gates = 0
        self.xor_gates = 0
        self.ref = {}
        pos = {v: i for i, v in enumerate(self.free)}
        for v in names:
            if v in fixed:
                tt = self.full if fixed[v] else 0
            else:
                tt = var_tt(pos[v], self.nfree)
            self.vals.append(tt)
            self.kind.append(("in", v))
            self.preds.append(())
            self.ref[v] = (len(self.vals) - 1, 0)

    def lit(self, r):
        node, neg = r
        if node < 0:
            return self.full if neg else 0
        v = self.vals[node]
        return (v ^ self.full) if neg else v

    def _new(self, val, kind, preds):
        self.vals.append(val)
        self.kind.append(kind)
        self.preds.append(preds)
        return (len(self.vals) - 1, 0)

    def NOT(self, r):
        return (r[0], r[1] ^ 1)

    def XOR(self, p, q):
        if p[0] < 0:
            return (q[0], q[1] ^ p[1])
        if q[0] < 0:
            return (p[0], p[1] ^ q[1])
        self.xor_gates += 1
        val = self.vals[p[0]] ^ self.vals[q[0]]
        out = self._new(val, "XOR", (p[0], q[0]))
        return (out[0], p[1] ^ q[1])

    def AND(self, p, q):
        if p[0] < 0:
            return q if p[1] else (-1, 0)
        if q[0] < 0:
            return p if q[1] else (-1, 0)
        self.and_gates += 1
        return self._new(self.lit(p) & self.lit(q), "AND", (p[0], q[0]))

    def OR(self, p, q):
        return self.NOT(self.AND(self.NOT(p), self.NOT(q)))

    def ngates(self):
        return self.and_gates + self.xor_gates


ZERO = (-1, 0)
ONE = (-1, 1)


def xor_all(c, refs):
    acc = ZERO
    for r in refs:
        acc = c.XOR(acc, r)
    return acc


def and_tree(c, refs):
    """Balanced AND of a nonempty list: len(refs) - 1 AND-type gates."""
    layer = list(refs)
    while len(layer) > 1:
        nxt = []
        for i in range(0, len(layer) - 1, 2):
            nxt.append(c.AND(layer[i], layer[i + 1]))
        if len(layer) % 2:
            nxt.append(layer[-1])
        layer = nxt
    return layer[0]


# Bilinear algorithms for multiplication in F_2[X]_{<n}: lists of triples
# (alpha, beta, gamma); alpha, beta are bit masks of input coefficient indices (two
# linear forms) and gamma a bit mask of output indices 0..2n-2.
def pairwise_bil(n):
    """n(n+1)/2 products a_i b_i and (a_i + a_j)(b_i + b_j)."""
    alg = []
    for i in range(n):
        gam = 1 << (2 * i)
        for j in range(n):
            if j != i:
                gam ^= 1 << (i + j)
        alg.append((1 << i, 1 << i, gam))
    for i in range(n):
        for j in range(i + 1, n):
            alg.append(((1 << i) | (1 << j), (1 << i) | (1 << j), 1 << (i + j)))
    return alg


KARA_MEMO = {}


def kara_bil(n):
    """Recursive Karatsuba with U(n) = 2 U(ceil(n/2)) + U(floor(n/2)) products; pairwise for n <= 3."""
    if n in KARA_MEMO:
        return KARA_MEMO[n]
    if n <= 3:
        alg = pairwise_bil(n)
    else:
        h = cdiv(n, 2)
        n1 = n - h
        low = (1 << n1) - 1
        alg = []
        for (al, be, ga) in kara_bil(h):
            alg.append((al, be, ga ^ (ga << h)))
        for (al, be, ga) in kara_bil(n1):
            alg.append((al << h, be << h, (ga << (2 * h)) ^ (ga << h)))
        for (al, be, ga) in kara_bil(h):
            alg.append((al | ((al & low) << h), be | ((be & low) << h), ga << h))
    KARA_MEMO[n] = alg
    return alg


def bil_tensor(alg, n):
    T = [0] * (n * n)
    for (al, be, ga) in alg:
        bj = bits(be)
        for i in bits(al):
            base = i * n
            for j in bj:
                T[base + j] ^= ga
    return T


def check_polymul_alg(alg, n, label):
    T = bil_tensor(alg, n)
    ok = all(T[i * n + j] == (1 << (i + j)) for i in range(n) for j in range(n))
    check(ok, "bilinear algorithm %s computes products in F_2[X]_<%d" % (label, n))


def clmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def poly_mod(a, Pm):
    dp = Pm.bit_length() - 1
    while a.bit_length() - 1 >= dp:
        a ^= Pm << (a.bit_length() - 1 - dp)
    return a


def gf_mul(a, b, Pm):
    return poly_mod(clmul(a, b), Pm)


def gf_power(a, e, Pm):
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, Pm)
        a = gf_mul(a, a, Pm)
        e >>= 1
    return r


def gf_inv(a, Pm):
    m = Pm.bit_length() - 1
    return gf_power(a, (1 << m) - 2, Pm)


def is_irreducible(Pm):
    m = Pm.bit_length() - 1
    if m < 1:
        return False
    for d in range(1, m // 2 + 1):
        for low in range(1 << d):
            Q = (1 << d) | low
            if poly_mod(Pm, Q) == 0:
                return False
    return True


def find_irreducible(m):
    for low in range(1, 1 << m, 2):
        Pm = (1 << m) | low
        if is_irreducible(Pm):
            return Pm
    raise SystemExit("no irreducible polynomial found")


def field_alg(m, Pm, polyalg):
    """Bilinear algorithm for GF(2^m) = F_2[X]/(Pm): polynomial product, then reduction."""
    red = [poly_mod(1 << r, Pm) for r in range(2 * m - 1)]
    out = []
    for (al, be, ga) in polyalg:
        g = 0
        for r in bits(ga):
            g ^= red[r]
        out.append((al, be, g))
    return out


def check_field_alg(alg, m, Pm, label):
    T = bil_tensor(alg, m)
    ok = all(T[i * m + j] == poly_mod(1 << (i + j), Pm) for i in range(m) for j in range(m))
    check(ok, "field multiplication algorithm %s over GF(2^%d)" % (label, m))


def fpoly_mul(f, g, Pm):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                if y:
                    out[i + j] ^= gf_mul(x, y, Pm)
    return out


def eval_scheme(n, b, m, Pm, inner_field, alg_b0, alg_binf):
    """Bilinear algorithm for F_2[X]_<n by Kronecker segmentation into ell = ceil(n/b)
    blocks, evaluation at 0, at 2 ell - 3 nonzero points of GF(2^m) and at infinity,
    pointwise products, and Lagrange interpolation (requires ell >= 2, m >= 2b - 1,
    2 ell - 2 <= 2^m)."""
    ell = cdiv(n, b)
    binf = n - (ell - 1) * b
    check(ell >= 2 and m >= 2 * b - 1 and 2 * ell - 2 <= (1 << m),
          "segmentation parameters n=%d b=%d m=%d" % (n, b, m))
    points = [0] + list(range(1, 2 * ell - 2))
    check(len(points) == 2 * ell - 2 and len(set(points)) == len(points), "distinct points")

    def eval_rows(th):
        rows = [0] * m
        thp = 1
        for j in range(ell):
            for q in range(b):
                p = j * b + q
                if p >= n:
                    break
                e = gf_mul(1 << q, thp, Pm)
                for beta in bits(e):
                    rows[beta] |= 1 << p
            thp = gf_mul(thp, th, Pm)
        return rows
    Pi = [1]
    for th in points:
        Pi = fpoly_mul(Pi, [th, 1], Pm)
    lag = []
    for s, th in enumerate(points):
        num = [1]
        den = 1
        for s2, th2 in enumerate(points):
            if s2 != s:
                num = fpoly_mul(num, [th2, 1], Pm)
                den = gf_mul(den, th ^ th2, Pm)
        inv = gf_inv(den, Pm)
        lag.append([gf_mul(cf, inv, Pm) for cf in num])
    deg_out = 2 * ell - 2
    qmax = min(2 * b - 1, m)

    def out_mask(elem, coeffs):
        mask = 0
        for r in range(min(len(coeffs), deg_out + 1)):
            if coeffs[r] == 0:
                continue
            v = gf_mul(elem, coeffs[r], Pm)
            for q in bits(v):
                if q < qmax:
                    pos = r * b + q
                    if pos <= 2 * n - 2:
                        mask ^= 1 << pos
        return mask
    alg = []
    for s, th in enumerate(points):
        if th == 0:
            for (al, be, ga) in alg_b0:
                elem = 0
                for q in bits(ga):
                    elem ^= 1 << q
                alg.append((al, be, out_mask(elem, lag[s])))
            continue
        rows = eval_rows(th)
        for (al, be, ga) in inner_field:
            Av = 0
            for beta in bits(al):
                Av ^= rows[beta]
            Bv = 0
            for beta in bits(be):
                Bv ^= rows[beta]
            elem = 0
            for q in bits(ga):
                elem ^= 1 << q
            alg.append((Av, Bv, out_mask(elem, lag[s])))
    shift = (ell - 1) * b
    for (al, be, ga) in alg_binf:
        elem = 0
        for q in bits(ga):
            elem ^= 1 << q
        alg.append((al << shift, be << shift, out_mask(elem, Pi)))
    return alg


# ShiftEq_D on x_0..x_{D-1}, y_0..y_{D-1}, a_0..a_{k-1} (a = sum a_j 2^j), D = 2^k:
# ShiftEq(x, y, a) = 1 iff x_i = y_{(i + a) mod D} for all i.
def shifteq_names(D, k):
    return (["x%d" % i for i in range(D)] + ["y%d" % i for i in range(D)]
            + ["a%d" % j for j in range(k)])


def shifteq_tt(D, k):
    n = 2 * D + k
    full = (1 << (1 << n)) - 1
    X = [var_tt(i, n) for i in range(D)]
    Y = [var_tt(D + i, n) for i in range(D)]
    A = [var_tt(2 * D + j, n) for j in range(k)]
    f = 0
    for v in range(D):
        sel = full
        for j in range(k):
            sel &= A[j] if (v >> j) & 1 else (A[j] ^ full)
        eq = full
        for i in range(D):
            eq &= (X[i] ^ Y[(i + v) % D]) ^ full
        f |= sel & eq
    return f


def mobius(tt, n):
    """Algebraic normal form: bit p of the result is the coefficient of prod_{i in p} v_i."""
    full = (1 << (1 << n)) - 1
    for i in range(n):
        tt ^= (tt & (var_tt(i, n) ^ full)) << (1 << i)
    return tt


def anf_degree(anf):
    s = bin(anf)[2:]
    top = len(s) - 1
    deg = -1
    for idx, ch in enumerate(s):
        if ch == "1":
            d = popcount(top - idx)
            if d > deg:
                deg = d
    return deg


def build_barrel_mand(c, D, k):
    """Barrel stages z <- z + a_j (I + P^{2^j}) z with D - 2^j ANDs per stage."""
    X = [c.ref["x%d" % i] for i in range(D)]
    Y = [c.ref["y%d" % i] for i in range(D)]
    A = [c.ref["a%d" % j] for j in range(k)]
    z = list(Y)
    for j in range(k):
        s = 1 << j
        w = [c.XOR(z[i], z[(i + s) % D]) for i in range(D)]
        t = [None] * D
        for i in range(D - s):
            t[i] = c.AND(A[j], w[i])
        for i in range(D - s, D):
            acc = ZERO
            q = i % s
            while q < D - s:
                acc = c.XOR(acc, t[q])
                q += s
            t[i] = acc
        z = [c.XOR(z[i], t[i]) for i in range(D)]
    eqs = [c.NOT(c.XOR(X[i], z[i])) for i in range(D)]
    return and_tree(c, eqs)


def build_barrel_switch(c, D, k):
    """Selector barrel: z'_i = (not a_j and z_i) or (a_j and z_{i + 2^j})."""
    X = [c.ref["x%d" % i] for i in range(D)]
    Y = [c.ref["y%d" % i] for i in range(D)]
    A = [c.ref["a%d" % j] for j in range(k)]
    z = list(Y)
    for j in range(k):
        s = 1 << j
        z = [c.OR(c.AND(c.NOT(A[j]), z[i]), c.AND(A[j], z[(i + s) % D])) for i in range(D)]
    eqs = [c.NOT(c.XOR(X[i], z[i])) for i in range(D)]
    return and_tree(c, eqs), z


def onehot_monomials(c, A, k):
    """All monomials of degree >= 2 in a_0..a_{k-1}, one AND each."""
    mono = {0: ONE}
    for j in range(k):
        mono[1 << j] = A[j]
    order = sorted(range(1, 1 << k), key=popcount)
    for S in order:
        if popcount(S) >= 2:
            low = S & (-S)
            mono[S] = c.AND(mono[S ^ low], mono[low])
    return mono


def onehot_value(c, mono, k, w):
    """[a == w] as an F_2-linear combination of the monomials (no further ANDs)."""
    acc = ZERO
    for S in range(1 << k):
        coeff = 1
        for j in range(k):
            if not (S >> j) & 1:
                coeff &= 1 ^ ((w >> j) & 1)
        if coeff:
            acc = c.XOR(acc, mono[S])
    return acc


def bilinear_product(c, alg, left, right, nout):
    out = [ZERO] * nout
    for (al, be, ga) in alg:
        L1 = xor_all(c, [left[i] for i in bits(al)])
        L2 = xor_all(c, [right[i] for i in bits(be)])
        p = c.AND(L1, L2)
        for r in bits(ga):
            out[r] = c.XOR(out[r], p)
    return out


def build_poly_route(c, D, k, alg):
    """ShiftEq via z = X^{-a} y mod (X^D - 1), computed by a bilinear algorithm."""
    X = [c.ref["x%d" % i] for i in range(D)]
    Y = [c.ref["y%d" % i] for i in range(D)]
    A = [c.ref["a%d" % j] for j in range(k)]
    mono = onehot_monomials(c, A, k)
    e = [onehot_value(c, mono, k, (D - v) % D) for v in range(D)]
    prod = bilinear_product(c, alg, e, Y, 2 * D - 1)
    z = [c.XOR(prod[i], prod[i + D]) if i + D < 2 * D - 1 else prod[i] for i in range(D)]
    eqs = [c.NOT(c.XOR(X[i], z[i])) for i in range(D)]
    return and_tree(c, eqs), z


def prefix_minterms(c, sb):
    """All 2^h minterms of the bits sb by prefix extension: 2^(h+1) - 4 ANDs (h >= 2)."""
    layer = [c.NOT(sb[0]), sb[0]]
    for p in range(1, len(sb)):
        half = len(layer)
        nxt = [None] * (2 * half)
        for v in range(half):
            nxt[v] = c.AND(layer[v], c.NOT(sb[p]))
            nxt[v + half] = c.AND(layer[v], sb[p])
        layer = nxt
    return layer


def build_poly_route_full(c, D, k, alg):
    """Theorem J(a): prefix decoder, product, fold, compare.  Returns (output, shifted word, product gates)."""
    X = [c.ref["x%d" % i] for i in range(D)]
    Y = [c.ref["y%d" % i] for i in range(D)]
    A = [c.ref["a%d" % j] for j in range(k)]
    mins = prefix_minterms(c, A)
    e = [mins[(D - v) % D] for v in range(D)]
    g0 = c.ngates()
    prod = bilinear_product(c, alg, e, Y, 2 * D - 1)
    pg = c.ngates() - g0
    z = [c.XOR(prod[i], prod[i + D]) if i + D < 2 * D - 1 else prod[i] for i in range(D)]
    eqs = [c.NOT(c.XOR(X[i], z[i])) for i in range(D)]
    return and_tree(c, eqs), z, pg


# ---------------------------------------------------------------------------
# [6] Theorem G: gate arrays
# ---------------------------------------------------------------------------
def outer3(u, v, w, du, dv, dw):
    T = 0
    for p in bits(u):
        for q in bits(v):
            for r in bits(w):
                T ^= 1 << (p * dv * dw + q * dw + r)
    return T


def local_image(T, A, B, C, d=2):
    """A, B, C: tuples of the images of the basis vectors (bit masks)."""
    out = 0
    for idx in bits(T):
        x = idx // (d * d)
        y = (idx // d) % d
        z = idx % d
        out ^= outer3(A[x], B[y], C[z], d, d, d)
    return out


def gate_array(tt):
    T = 0
    for x in range(2):
        for y in range(2):
            T |= 1 << (x * 4 + y * 2 + ((tt >> (2 * x + y)) & 1))
    return T


def section6():
    say("[6] Theorem G: the 16 binary gate arrays versus GHZ_2 and W")
    GHZ = (1 << 0) | (1 << 7)
    W = (1 << 4) | (1 << 2) | (1 << 1)
    mats = [(c0, c1) for c0 in range(4) for c1 in range(4)]
    inv = [M for M in mats if M[0] and M[1] and M[0] != M[1]]
    check(len(inv) == 6, "GL_2(F_2) has 6 elements")
    nondeg = []
    n_and = 0
    n_xor = 0
    for tt in range(16):
        f = [(tt >> (2 * x + y)) & 1 for x in range(2) for y in range(2)]
        dcoef = f[0] ^ f[1] ^ f[2] ^ f[3]
        bcoef = f[0] ^ f[2]
        ccoef = f[0] ^ f[1]
        T = gate_array(tt)
        if dcoef == 1:
            hit = any(local_image(GHZ, A, B, C) == T for A in inv for B in inv for C in inv)
            check(hit, "AND-type gate %d is an invertible local image of GHZ_2" % tt)
            nondeg.append(T)
            n_and += 1
        elif bcoef == 1 and ccoef == 1:
            hit = any(local_image(W, A, B, C) == T for A in inv for B in inv for C in inv)
            check(hit, "XOR-type gate %d is an invertible local image of W" % tt)
            nondeg.append(T)
            n_xor += 1
        else:
            hit = any(local_image(GHZ, A, B, C) == T for A in mats for B in mats for C in mats)
            check(hit, "degenerate gate %d is a local image of GHZ_2" % tt)
    check(n_and == 8 and n_xor == 2 and len(nondeg) == 10, "8 AND-type, 2 XOR-type, 6 degenerate gates")
    simple = [outer3(u, v, w, 2, 2, 2) for u in (1, 2, 3) for v in (1, 2, 3) for w in (1, 2, 3)]
    check(W not in simple and all((s ^ t) != W for s in simple for t in simple),
          "W has tensor rank 3 over F_2, hence is not a local image of GHZ_2")
    hitg = any(local_image(W, A, B, C) == GHZ for A in mats for B in mats for C in mats)
    check(not hitg, "GHZ_2 is not a local image of W (all 16^3 triples of maps)")
    ok = True
    for T in nondeg:
        for leg in range(3):
            found = False
            for phi in (1, 2, 3):
                M = [[0, 0], [0, 0]]
                for idx in bits(T):
                    co = [idx // 4, (idx // 2) % 2, idx % 2]
                    if (phi >> co[leg]) & 1:
                        rest = [co[i] for i in range(3) if i != leg]
                        M[rest[0]][rest[1]] ^= 1
                if (M[0][0] & M[1][1]) ^ (M[0][1] & M[1][0]):
                    found = True
            if not found:
                ok = False
    check(ok, "every leg of every nondegenerate gate contracts to an invertible 2 x 2 matrix")
    # W^{(x) r} = sum over i + j + k = r of local images of the diagonal tensor of size 2^r
    for r in (1, 2, 3):
        d = 1 << r

        def leg_coeffs(word):
            vec = {0: 1}
            for p in range(r):
                nv = {}
                pieces = [(0, 1)] if word[p] == "B" else [(0, 1), (1, 2)]
                for deg, v in vec.items():
                    for (dd, local) in pieces:
                        bitpos = bits(local)[0]
                        val = 0
                        for q in bits(v):
                            val ^= 1 << (q | (bitpos << p))
                        nv[deg + dd] = nv.get(deg + dd, 0) ^ val
                vec = nv
            return vec
        words = []
        for wmask in range(1 << r):
            words.append(["A" if (wmask >> p) & 1 else "B" for p in range(r)])
        total = 0
        nonzero = 0
        for i in range(r + 1):
            for j in range(r + 1 - i):
                kk = r - i - j
                Tijk = 0
                for wd in words:
                    lc = leg_coeffs(wd)
                    if lc.get(i, 0) and lc.get(j, 0) and lc.get(kk, 0):
                        Tijk ^= outer3(lc[i], lc[j], lc[kk], d, d, d)
                if Tijk:
                    nonzero += 1
                total ^= Tijk
        Wr = 0
        for choice in range(1 << (3 * r)):
            ok_term = True
            xs = ys = zs = 0
            for p in range(r):
                c3 = (choice >> (3 * p)) & 7
                if c3 not in (4, 2, 1):
                    ok_term = False
                    break
                xs |= ((c3 >> 2) & 1) << p
                ys |= ((c3 >> 1) & 1) << p
                zs |= (c3 & 1) << p
            if ok_term:
                Wr ^= 1 << (xs * d * d + ys * d + zs)
        check(total == Wr, "W^(x)%d is the sum of the pieces T_ijk" % r)
        check(nonzero <= (r + 1) * (r + 2) // 2, "at most (r+1)(r+2)/2 nonzero pieces for r = %d" % r)
    say("    8 AND-type gates ~ GHZ_2, 2 XOR-type ~ W, 6 degenerate below GHZ_2; rank W = 3; "
        "W^(x)r decomposition for r <= 3")


# ---------------------------------------------------------------------------
# [7] degree of ShiftEq_D
# ---------------------------------------------------------------------------
def section7():
    say("[7] degree lemma: deg ShiftEq_D = D + k via the full algebraic normal form")
    degs = {}
    for k in (1, 2, 3):
        D = 1 << k
        n = 2 * D + k
        anf = mobius(shifteq_tt(D, k), n)
        deg = anf_degree(anf)
        check(deg == D + k, "deg ShiftEq_%d = %d, expected %d" % (D, deg, D + k))
        amask = ((1 << k) - 1) << (2 * D)
        check((anf >> (amask | ((1 << D) - 1))) & 1 == 0, "coefficient of a_all x_all is D mod 2 = 0")
        wit = amask | 1 | ((((1 << D) - 1) ^ 1) << D)
        check((anf >> wit) & 1 == 1, "a_all x_0 y_1 ... y_{D-1} has coefficient 1")
        ok = True
        cnt_pairs = 0
        for S in range(1 << D):
            Sc = ((1 << D) - 1) ^ S
            for T in range(1 << D):
                if popcount(S) + popcount(T) != D:
                    continue
                cnt_pairs += 1
                cnt = 0
                for v in range(D):
                    rot = 0
                    for i in bits(Sc):
                        rot |= 1 << ((i + v) % D)
                    if rot == T:
                        cnt += 1
                if ((anf >> (amask | S | (T << D))) & 1) != (cnt & 1):
                    ok = False
        check(ok, "top coefficients equal #{v : T = S^c + v} mod 2 for D = %d" % D)
        say("    D=%d k=%d: deg = %d = D + k; %d top coefficients match; M_and >= %d" % (D, k, deg, cnt_pairs, deg - 1))
        degs[D] = deg
    return degs


# ---------------------------------------------------------------------------
# [8] explicit circuits for ShiftEq_D
# ---------------------------------------------------------------------------
def section8(degs):
    say("[8] explicit circuits for ShiftEq_D on all inputs (barrels, polynomial route, decoder route)")
    for k in (1, 2, 3):
        D = 1 << k
        f = shifteq_tt(D, k)
        names = shifteq_names(D, k)
        c1 = Circ(names)
        out1 = build_barrel_mand(c1, D, k)
        check(c1.lit(out1) == f, "rank-form barrel computes ShiftEq_%d" % D)
        check(c1.and_gates == k * D, "rank-form barrel uses kD AND gates")
        c2 = Circ(names)
        out2, _z = build_barrel_switch(c2, D, k)
        check(c2.lit(out2) == f, "selector barrel computes ShiftEq_%d" % D)
        check(c2.ngates() == 3 * k * D + 2 * D - 1, "selector barrel has 3kD + 2D - 1 gates")
        alg = kara_bil(D)
        c3 = Circ(names)
        out3, _z3 = build_poly_route(c3, D, k, alg)
        check(c3.lit(out3) == f, "polynomial route computes ShiftEq_%d" % D)
        want = ((1 << k) - k - 1) + len(alg) + (D - 1)
        check(c3.and_gates == want, "polynomial route uses (D - k - 1) + U(D) + (D - 1) AND gates")
        c4 = Circ(names)
        out4, _z4, pg = build_poly_route_full(c4, D, k, alg)
        check(c4.lit(out4) == f, "decoder route computes ShiftEq_%d" % D)
        dec = (1 << (k + 1)) - 4 if k >= 2 else 0
        check(c4.ngates() == pg + dec + (D - 1) + D + (D - 1),
              "decoder route: product + decoder + fold + XNOR + AND tree")
        check(c4.ngates() <= pg + 5 * D, "decoder route has at most S(D) + 5D gates")
        if D == 2:
            check(c1.and_gates == degs[2] - 1, "M_and(ShiftEq_2) = 2 = deg - 1")
        say("    D=%d: rank-form barrel %d ANDs (= kD); selector barrel %d gates; polynomial route %d ANDs; "
            "lower bound %d; decoder route %d gates = %d (product) + %d"
            % (D, c1.and_gates, c2.ngates(), c3.and_gates, degs[D] - 1, c4.ngates(), pg, c4.ngates() - pg))


# ---------------------------------------------------------------------------
# [9] bilinear algorithms
# ---------------------------------------------------------------------------
def kara_size(n):
    if n <= 3:
        return (1, 3, 6)[n - 1]
    return 2 * kara_size(cdiv(n, 2)) + kara_size(n // 2)


def section9():
    say("[9] bilinear algorithms verified on all basis pairs (Karatsuba, GF(2^m), Kronecker segmentation)")
    for n in (1, 2, 3):
        check_polymul_alg(pairwise_bil(n), n, "pairwise(%d)" % n)
    for n in list(range(1, 25)) + [32, 64]:
        alg = kara_bil(n)
        check(len(alg) == kara_size(n), "Karatsuba size U(%d)" % n)
        check_polymul_alg(alg, n, "Karatsuba(%d)" % n)
    check([kara_size(n) for n in range(1, 23)] ==
          [1, 3, 6, 9, 15, 18, 24, 27, 39, 45, 51, 54, 66, 72, 78, 81, 105, 117, 129, 135, 147, 153],
          "Karatsuba counts U(1), ..., U(22)")
    irr = {}
    for m in (3, 5, 7, 9):
        Pm = find_irreducible(m)
        check(is_irreducible(Pm), "irreducible polynomial of degree %d" % m)
        irr[m] = Pm
        check_field_alg(field_alg(m, Pm, kara_bil(m)), m, Pm, "GF(2^%d)" % m)
    say("    irreducibles: " + ", ".join("m=%d: %s" % (m, bin(irr[m])) for m in (3, 5, 7, 9)))
    cases = [(64, 4, 7), (30, 4, 7), (23, 5, 9), (12, 2, 5), (20, 3, 5), (9, 2, 3)]
    for (n, b, m) in cases:
        Pm = irr[m]
        inner = field_alg(m, Pm, kara_bil(m))
        ell = cdiv(n, b)
        binf = n - (ell - 1) * b
        alg = eval_scheme(n, b, m, Pm, inner, kara_bil(b), kara_bil(binf))
        want = (2 * ell - 3) * kara_size(m) + kara_size(b) + kara_size(binf)
        check(len(alg) == want, "segmentation scheme size for n = %d" % n)
        check_polymul_alg(alg, n, "segmentation n=%d b=%d m=%d" % (n, b, m))
        say("    n=%d b=%d m=%d: %d products = (2l-3) U(m) + U(b) + U(b_inf) (Karatsuba alone: %d)"
            % (n, b, m, len(alg), kara_size(n)))


# ---------------------------------------------------------------------------
# [10] Theorem H: the recursion
# ---------------------------------------------------------------------------
BEST = {}


def best_R(n):
    """Upper bound on R(n) from Karatsuba splits and Kronecker segmentation (b <= 200)."""
    if n in BEST:
        return BEST[n]
    if n <= 3:
        val = (1, 3, 6)[n - 1]
    else:
        val = 2 * best_R(cdiv(n, 2)) + best_R(n // 2)
        for b in range(2, min(n // 2, 200) + 1):
            ell = cdiv(n, b)
            m = 2 * b - 1
            while (1 << m) < 2 * ell - 2:
                m += 1
            binf = n - (ell - 1) * b
            cand = (2 * ell - 3) * best_R(m) + best_R(b) + best_R(binf)
            if cand < val:
                val = cand
    BEST[n] = val
    return val


def g_step(n):
    return 2 * ceil_log2(n) - 1


def L_iter(n):
    cnt = 0
    while n > 22:
        n = g_step(n)
        cnt += 1
    return cnt


def log_star(n):
    cnt = 0
    while n > 1:
        n = ceil_log2(n)
        cnt += 1
    return cnt


def section10():
    say("[10] Theorem H: the recursion R(n) <= 7 * 4^L(n) * n and numerical tables")
    rho0 = max(Fraction(kara_size(n), n) for n in range(1, 23))
    check(rho0 == 7 and Fraction(kara_size(21), 21) == 7, "max_{n <= 22} U(n)/n = 7, attained at n = 21")
    ok = True
    for n in range(23, 1 << 13):
        b = ceil_log2(n)
        if b * (2 * b - 1) > 2 * n:
            ok = False
    check(ok, "b(2b - 1) <= 2n for 23 <= n < 2^13, b = ceil(log2 n)")
    check(5 * 9 > 2 * 22, "the threshold 23 is needed (n = 22 fails)")
    ok = True
    for b in range(6, 600):
        if b * (2 * b - 1) > (1 << b) + 2:
            ok = False
        if 4 * b + 1 > (1 << b):
            ok = False
    check(ok, "b(2b - 1) <= 2^b + 2 and 4b + 1 <= 2^b for 6 <= b < 600")
    check(6 * 11 == 64 + 2 and 4 * 5 + 1 <= 32, "base cases b = 6 (66 = 66) and 4b + 1 <= 2^b at b = 5")
    ok = True
    for n in range(4, 1 << 13):
        b = ceil_log2(n)
        if (1 << (2 * b - 1)) < 2 * cdiv(n, b) - 2:
            ok = False
    check(ok, "field size 2^(2b - 1) >= 2 ceil(n/b) - 2 for 4 <= n < 2^13")
    ok = True
    for c in range(9, 20000):
        if 2 * ceil_log2(c) + 1 > c:
            ok = False
    check(ok, "2 ceil(log2 c) + 1 <= c for 9 <= c < 20000")
    check(all(4 * e <= (1 << e) for e in range(4, 200)), "4e <= 2^e for 4 <= e < 200")
    check(g_step(2048) == 21 and L_iter(2048) == 1, "L(n) <= 1 for n <= 2^11")
    check(g_step(1 << 1024) == 2047 and L_iter(1 << 1024) == 2, "L(n) <= 2 for n <= 2^1024")
    ok = True
    for n in list(range(1, 3000)) + [1 << j for j in range(12, 70)]:
        if L_iter(n) > 2 * log_star(n) + 1:
            ok = False
    check(ok, "L(n) <= 2 log* n + 1 on the sample")
    ok = True
    for n in list(range(1, 300)) + [1 << j for j in range(9, 41)]:
        if best_R(n) > 7 * (1 << (2 * L_iter(n))) * n:
            ok = False
    check(ok, "computed upper bounds respect R(n) <= 7 * 4^L(n) * n on the sample")
    rows = []
    cross = None
    for k in range(2, 61):
        D = 1 << k
        poly_and = (D - k - 1) + best_R(D) + (D - 1)
        if cross is None and poly_and < k * D:
            cross = k
        if k in (8, 10, 16, 20, 24, 32, 40, 48, 60):
            rows.append((k, best_R(D), poly_and))
    check(best_R(64) <= 714 and best_R(256) <= 3955, "table entries at n = 64 and 256")
    for (k, r, p) in rows:
        say("    D=2^%d: R(D) <= %d = %s D; polynomial route %s D ANDs; barrel kD = %d D"
            % (k, r, str(Fraction(r, 1 << k)), str(Fraction(p, 1 << k)), k))
    check(cross == 32, "first k with polynomial-route AND count below kD is k = 32")
    say("    first k with polynomial route below the barrel: k = %d" % cross)


# ---------------------------------------------------------------------------
# [11] cyclic shift as a product with a one-hot polynomial
# ---------------------------------------------------------------------------
def section11():
    say("[11] cyclic shift lemma: z = X^{(m - s) mod m} x mod (X^m - 1) for all m <= 11")
    ok = True
    for m in range(1, 12):
        mask = (1 << m) - 1
        for s in range(m):
            e = 1 << ((m - s) % m)
            for x in range(1 << m):
                pr = clmul(e, x)
                z = (pr & mask) ^ (pr >> m)
                rot = 0
                for i in range(m):
                    if (x >> ((i + s) % m)) & 1:
                        rot |= 1 << i
                if z != rot:
                    ok = False
    check(ok, "z_i = x_{(i + s) mod m} for all m <= 11, s < m and x")


# ---------------------------------------------------------------------------
# [12] Theorem I: switching circuits
# ---------------------------------------------------------------------------
def gf2_rank(rows):
    basis = {}
    for r in rows:
        while r:
            hb = r.bit_length() - 1
            if hb in basis:
                r ^= basis[hb]
            else:
                basis[hb] = r
                break
    return len(basis)


def section12():
    say("[12] Theorem I: switching circuits for the cyclic shift, and the escape by coding")
    ok = True
    for n in range(1, 5000):
        s = sum(ceil_log2(r) for r in range(1, n + 1))
        c = ceil_log2(n)
        if s != n * c - (1 << c) + 1:
            ok = False
    check(ok, "sum_{r <= n} ceil(log2 r) = n ceil(log2 n) - 2^ceil(log2 n) + 1 for n < 5000")
    for k in range(1, 17):
        D = 1 << k
        direct = 0
        for r in range(1, D + 1):
            direct += ceil_log2(r)
        check(direct == (k - 1) * D + 1, "sum_{r <= 2^%d} ceil(log2 r) = (k - 1) 2^k + 1" % k)
    for k in (2, 3):
        D = 1 << k
        names = shifteq_names(D, k)
        for a in range(D):
            fixed = {"a%d" % j: (a >> j) & 1 for j in range(k)}
            for i in range(D):
                fixed["x%d" % i] = 0
            c = Circ(names, fixed)
            _out, z = build_barrel_switch(c, D, k)
            lits = set([0, c.full])
            for i in range(D):
                lits.add(var_tt(i, D))
                lits.add(var_tt(i, D) ^ c.full)
            body = c.vals[len(names):]
            zvals = [c.lit(z[i]) for i in range(D)]
            check(zvals == [var_tt((i + a) % D, D) for i in range(D)], "selector barrel shifts by a")
            stage_vals = body[: 3 * k * D]
            check(len(stage_vals) == 3 * k * D, "selector barrel has 3kD gates in its shift part")
            check(all(v in lits for v in stage_vals), "selector barrel is switching at D = %d, a = %d" % (D, a))
        mixed = []
        for a in range(D):
            fixed = {"a%d" % j: (a >> j) & 1 for j in range(k)}
            for i in range(D):
                fixed["x%d" % i] = 0
            c = Circ(names, fixed)
            _o, z = build_poly_route(c, D, k, kara_bil(D))
            check([c.lit(z[i]) for i in range(D)] == [var_tt((i + a) % D, D) for i in range(D)],
                  "polynomial route shifts by a")
            lits = set([0, c.full])
            for i in range(D):
                lits.add(var_tt(i, D))
                lits.add(var_tt(i, D) ^ c.full)
            last = max(r[0] for r in z)
            shift_part = c.vals[len(names): last + 1]
            nonlit = sum(1 for v in shift_part if v not in lits)
            check(nonlit > 0, "polynomial route has a coded (non-literal) wire at D = %d, a = %d" % (D, a))
            mixed.append(nonlit)
        say("    D=%d: selector barrel switching for every shift; polynomial route has %s coded wires per shift"
            % (D, mixed))
    for k in range(1, 8):
        D = 1 << k
        for j in range(k):
            s = 1 << j
            rows = [(1 << i) | (1 << ((i + s) % D)) for i in range(D)]
            check(gf2_rank(rows) == D - s, "rank(I + P^%d) = D - %d over F_2 at D = %d" % (s, s, D))


# ---------------------------------------------------------------------------
# [13] Theorem J: shifted table lookup
# ---------------------------------------------------------------------------
def lt_const(c, sb, m):
    res = ZERO
    prefix = ONE
    for p in range(len(sb) - 1, -1, -1):
        if (m >> p) & 1:
            res = c.OR(res, c.AND(prefix, c.NOT(sb[p])))
            prefix = c.AND(prefix, sb[p])
        else:
            prefix = c.AND(prefix, c.NOT(sb[p]))
    return res


def mux_tree(c, sel, data):
    layer = list(data)
    for p in range(len(sel)):
        nxt = []
        for e in range(len(layer) // 2):
            u = layer[2 * e]
            v = layer[2 * e + 1]
            nxt.append(c.XOR(u, c.AND(sel[p], c.XOR(u, v))))
        layer = nxt
    return layer[0]


def sl_names(kb, m, b, h, dtab):
    names = []
    for j in range(kb):
        for l in range(m):
            for q in range(b):
                names.append("B%d_%d_%d" % (j, l, q))
    for j in range(kb):
        for p in range(h):
            names.append("S%d_%d" % (j, p))
    for i in range(m):
        for e in range(dtab):
            names.append("T%d_%d" % (i, e))
    return names


def build_sl(c, kb, m, b, t, h):
    """Theorem J(b): comparator, prefix decoder, one product and fold per bit plane,
    multiplexer lookups, final AND.  Returns (output, product gates)."""
    dtab = 1 << (kb * t)
    alg = kara_bil(m)
    parts = []
    z = {}
    prod_gates = 0
    for j in range(kb):
        sb = [c.ref["S%d_%d" % (j, p)] for p in range(h)]
        parts.append(lt_const(c, sb, m))
        mins = prefix_minterms(c, sb)
        e = [mins[(m - v) % m] for v in range(m)]
        for q in range(b):
            xs = [c.ref["B%d_%d_%d" % (j, l, q)] for l in range(m)]
            g0 = c.ngates()
            prod = bilinear_product(c, alg, e, xs, 2 * m - 1)
            prod_gates += c.ngates() - g0
            for i in range(m):
                z[(j, q, i)] = c.XOR(prod[i], prod[i + m]) if i + m < 2 * m - 1 else prod[i]
    for i in range(m):
        for a in range(b // t):
            sel = []
            for j in range(kb):
                for u in range(t):
                    sel.append(z[(j, a * t + u, i)])
            data = [c.ref["T%d_%d" % (i, e)] for e in range(dtab)]
            parts.append(mux_tree(c, sel, data))
    return and_tree(c, parts), prod_gates


def sl_direct(kb, m, b, t, h, tables, nfree):
    """Bit-sliced definition; the free variables are the bank bits, then the shift bits."""
    full = (1 << (1 << nfree)) - 1
    bank = {}
    pos = 0
    for j in range(kb):
        for l in range(m):
            for q in range(b):
                bank[(j, l, q)] = var_tt(pos, nfree)
                pos += 1
    sh = {}
    for j in range(kb):
        for p in range(h):
            sh[(j, p)] = var_tt(pos, nfree)
            pos += 1
    f = 0
    shifts_all = [[]]
    for j in range(kb):
        shifts_all = [s + [v] for s in shifts_all for v in range(m)]
    for shifts in shifts_all:
        sel = full
        for j in range(kb):
            for p in range(h):
                sel &= sh[(j, p)] if (shifts[j] >> p) & 1 else (sh[(j, p)] ^ full)
        pred = full
        for i in range(m):
            for a in range(b // t):
                idxbits = []
                for j in range(kb):
                    blk = (i + shifts[j]) % m
                    for u in range(t):
                        idxbits.append(bank[(j, blk, a * t + u)])
                look = 0
                for e in range(1 << (kb * t)):
                    if (tables[i] >> e) & 1:
                        term = full
                        for p, vbits in enumerate(idxbits):
                            term &= vbits if (e >> p) & 1 else (vbits ^ full)
                        look |= term
                pred &= look
        f |= sel & pred
    return f


def prod_size_check(m):
    """Gate count of one product circuit for kara_bil(m) on generic operands."""
    names = ["l%d" % i for i in range(m)] + ["r%d" % i for i in range(m)]
    c = Circ(names, {v: 0 for v in names})
    bilinear_product(c, kara_bil(m), [c.ref["l%d" % i] for i in range(m)],
                     [c.ref["r%d" % i] for i in range(m)], 2 * m - 1)
    return c.ngates()


def section13():
    say("[13] Theorem J: shifted table lookup through one-hot polynomial products")
    configs = [(2, 3, 2, 1, 2), (2, 5, 1, 1, 3), (3, 3, 1, 1, 2)]
    seed = 12345
    for (kb, m, b, t, h) in configs:
        check(h == ceil_log2(m), "shift codes have h = ceil(log2 m) bits")
        dtab = 1 << (kb * t)
        names = sl_names(kb, m, b, h, dtab)
        nfree = kb * m * b + kb * h
        patterns = [[(1 << dtab) - 1] * m]
        for _rep in range(7):
            tabs = []
            for _i in range(m):
                seed = (seed * 1103515245 + 12345) % (1 << 31)
                tabs.append((seed >> 7) & ((1 << dtab) - 1) | (1 << (seed % dtab)))
            patterns.append(tabs)
        patterns.append([1] * m)
        for tabs in patterns:
            fixed = {}
            for i in range(m):
                for e in range(dtab):
                    fixed["T%d_%d" % (i, e)] = (tabs[i] >> e) & 1
            c = Circ(names, fixed)
            out, pg = build_sl(c, kb, m, b, t, h)
            check(c.lit(out) == sl_direct(kb, m, b, t, h, tabs, nfree),
                  "lookup circuit (q=%d, m=%d, b=%d, t=%d) matches its definition" % (kb, m, b, t))
            rb = b // t
            planes = kb * b
            bound_all = (pg + planes * (m - 1) + kb * (1 << (h + 1)) + 3 * kb * h
                         + 3 * m * rb * (dtab - 1) + m * rb + kb - 1)
            check(c.ngates() <= bound_all, "gate count bound of Theorem J(b)")
            check(pg == planes * prod_size_check(m), "product gates = kb times one product circuit")
            bound_and = planes * kara_size(m) + kb * (1 << (h + 1)) + 3 * kb * h + m * rb * dtab + kb - 1
            check(c.and_gates <= bound_and, "AND count bound of Theorem J(c)")
        say("    q=%d banks, m=%d blocks, b=%d, t=%d, h=%d: %d table patterns x 2^%d inputs agree; "
            "%d gates <= %d, %d ANDs <= %d"
            % (kb, m, b, t, h, len(patterns), nfree, c.ngates(), bound_all, c.and_gates, bound_and))


# ---------------------------------------------------------------------------
def main():
    self_audit()
    setup_matrices()
    P = section1()
    section2()
    section3(P)
    section4(P)
    section5(P)
    section6()
    degs = section7()
    section8(degs)
    section9()
    section10()
    section11()
    section12()
    section13()
    say("checks passed: %d" % NCHECK[0])
    say("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
