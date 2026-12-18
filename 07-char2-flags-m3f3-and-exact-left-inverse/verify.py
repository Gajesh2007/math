#!/usr/bin/env python3
"""Exact verifier for the paper

  Characteristic-2 Weighted Flag Spectral Gaps on M_3(F_3), Exact Minimum Binary
  Left-Inverse Weight W_min(B_3 mod 2) = 21, and Pool-Adjacent-Violators Rigidity.

Every finite computation, exact rational constant, integer certificate and
exhaustive search used in the paper is re-derived here from scratch using only
the Python 3 standard library, with integers, fractions.Fraction and exact
finite-field arithmetic.  The file checks its own syntax tree first: it
contains no floating-point literals, no calls to float/complex, no true
division operator and no floating-point library imports.

Usage:
    python3 -B -W error verify.py            # full verification (about 10-15 s)
    python3 -B -W error verify.py --deep     # adds the rooted searches W <= 17, W <= 19 and the
                                             # symmetry-free search W <= 13 (about 11 minutes)
    python3 -B -W error verify.py --deeper   # additionally the symmetry-free search W <= 19
                                             # (612,755,437 nodes, about one hour)
"""

import ast
import sys
import time
from fractions import Fraction as Fr
from functools import reduce
from itertools import combinations, product

START_NS = time.perf_counter_ns()
NCHECK = [0]


def check(cond, label):
    """Abort with a message unless cond holds."""
    if not cond:
        print("FAIL: " + label)
        sys.exit(1)
    NCHECK[0] += 1
    print("  [ok] " + label)


def section(title):
    ms = (time.perf_counter_ns() - START_NS) // 1000000
    print("\n== " + title + "   (t = " + str(ms) + " ms)")


def inv(x):
    """Exact reciprocal of a nonzero rational (no division operator needed)."""
    x = Fr(x)
    return Fr(x.denominator, x.numerator)


def sci(x, digits=4):
    """Exact scientific notation of a positive rational, truncated (no floats)."""
    x = Fr(x)
    if x <= 0:
        return "nonpositive"
    e = 0
    while x >= 10:
        x = x * Fr(1, 10)
        e += 1
    while x < 1:
        x = x * 10
        e -= 1
    m = x.numerator * 10 ** (digits - 1) // x.denominator
    s = str(m)
    return s[0] + "." + s[1:] + "e" + str(e)


# ---------------------------------------------------------------------------
# 0. Self-check of the syntax tree (zero-float policy)
# ---------------------------------------------------------------------------
def ast_self_check():
    section("0. AST self-check: zero float literals, zero float()/complex() calls")
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    banned_mods = {"math", "cmath", "decimal", "random", "statistics", "numpy"}
    problems = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            problems.append("float literal at line " + str(node.lineno))
        if isinstance(node, ast.Name) and node.id in ("float", "complex"):
            problems.append("float/complex name at line " + str(node.lineno))
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            problems.append("true division at line " + str(node.lineno))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                problems.append("negative power at line " + str(node.lineno))
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in banned_mods:
                    problems.append("banned import " + al.name)
        if isinstance(node, ast.ImportFrom) and node.module is not None:
            if node.module.split(".")[0] in banned_mods:
                problems.append("banned import " + node.module)
    check(not problems, "AST: no float literals / float() / complex() / '/' / float libraries " + str(problems))


# ---------------------------------------------------------------------------
# Finite fields and projective planes
# ---------------------------------------------------------------------------
def make_field(q):
    """Return (add, mul) tables of F_q for q in {2,3,4,5,7,8,9,11,13}.
    Elements are 0..q-1; for q = p^e, element a <-> polynomial sum d_i x^i with
    a = sum d_i p^i.  Moduli: x^2+x+1 (q=4), x^3+x+1 (q=8), x^2+1 (q=9)."""
    p = next(r for r in range(2, q + 1) if q % r == 0)
    e = 0
    t = q
    while t > 1:
        t //= p
        e += 1
    if e == 1:
        add = [[(a + b) % p for b in range(q)] for a in range(q)]
        mul = [[(a * b) % p for b in range(q)] for a in range(q)]
        return add, mul
    modulus = {4: [1, 1, 1], 8: [1, 1, 0, 1], 9: [1, 0, 1]}[q]

    def digits(a):
        return [(a // p ** i) % p for i in range(e)]

    def undigits(d):
        return sum(c * p ** i for i, c in enumerate(d))

    def pmul(a, b):
        da, db = digits(a), digits(b)
        prod_ = [0] * (2 * e - 1)
        for i in range(e):
            for j in range(e):
                prod_[i + j] = (prod_[i + j] + da[i] * db[j]) % p
        for k in range(2 * e - 2, e - 1, -1):
            c = prod_[k]
            if c:
                for i in range(e + 1):
                    prod_[k - e + i] = (prod_[k - e + i] - c * modulus[i]) % p
        return undigits(prod_[:e])

    add = [[undigits([(x + y) % p for x, y in zip(digits(a), digits(b))]) for b in range(q)] for a in range(q)]
    mul = [[pmul(a, b) for b in range(q)] for a in range(q)]
    return add, mul


def field_ok(q, add, mul):
    zero_ok = all(add[0][a] == a and mul[1][a] == a for a in range(q))
    inv_ok = all(any(mul[a][b] == 1 for b in range(q)) for a in range(1, q))
    assoc = all(mul[mul[a][b]][c] == mul[a][mul[b][c]] for a in range(q) for b in range(q) for c in range(q))
    dist = all(mul[a][add[b][c]] == add[mul[a][b]][mul[a][c]] for a in range(q) for b in range(q) for c in range(q))
    return zero_ok and inv_ok and assoc and dist


class Plane:
    """PG(2,q): normalized points (first nonzero coordinate 1); lines are encoded by
    normalized normal vectors w, incidence w.v = 0.  Anti-flags (v,w), w.v != 0,
    encode the rank-one idempotents v w^T/(w^T v)."""

    def __init__(self, q):
        self.q = q
        self.add, self.mul = make_field(q)
        add, mul = self.add, self.mul
        pts = []
        for v in product(range(q), repeat=3):
            nz = [c for c in v if c]
            if nz and nz[0] == 1:
                pts.append(v)
        self.pts = pts
        self.n = len(pts)
        self.pidx = {v: i for i, v in enumerate(pts)}

        def dot(u, v):
            return add[add[mul[u[0]][v[0]]][mul[u[1]][v[1]]]][mul[u[2]][v[2]]]

        self.dot = dot
        n = self.n
        self.I = [[dot(pts[l], pts[x]) == 0 for x in range(n)] for l in range(n)]  # I[line][point]
        self.on_line = [[x for x in range(n) if self.I[l][x]] for l in range(n)]
        self.thru = [[l for l in range(n) if self.I[l][x]] for x in range(n)]
        self.af = [(x, l) for x in range(n) for l in range(n) if not self.I[l][x]]
        self.afi = {a: i for i, a in enumerate(self.af)}

    def neighbours(self, i):
        x, l = self.af[i]
        out = []
        for x2 in self.on_line[l]:
            for l2 in self.thru[x]:
                if not self.I[l2][x2]:
                    out.append(self.afi[(x2, l2)])
        return out

    def frames(self):
        fr = set()
        for i in range(len(self.af)):
            nb = self.neighbours(i)
            nbs = set(nb)
            for j in nb:
                if j > i:
                    for k in self.neighbours(j):
                        if k > j and k in nbs:
                            fr.add((i, j, k))
        return sorted(fr)


# ---------------------------------------------------------------------------
# 1. Spectrum of the frame Gram matrix B_q^T B_q for all q
# ---------------------------------------------------------------------------
def Qmat(q):
    d = Fr(q * (q + 1), 2)
    return [
        [d, 0, q * (q + 1), 0, 0, 0],
        [0, d, q, q * q, 0, 0],
        [1, 2 * (q - 1), d + 1, 2 * (q - 1), 0, (q - 1) * (q - 2)],
        [0, q, 1, d + 2 * q - 2, q - 1, (q - 1) * (q - 2)],
        [0, 0, 0, 2 * q, d + q, q * (q - 2)],
        [0, 0, 1, 2 * (q - 1), q - 1, d + q * q - 2 * q + 2],
    ]


def det_fr(M):
    M = [[Fr(x) for x in row] for row in M]
    n = len(M)
    det = Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] * inv(M[c][c])
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return det


def classify(P, i):
    """Class 0..5 of anti-flag i relative to P_0 = (e_1, e_1); C5 also returns c = y.x."""
    x, l = P.af[i]
    v, w = P.pts[x], P.pts[l]
    e1 = P.pidx[(1, 0, 0)]
    if x == e1 and l == e1:
        return 0, None
    if x == e1 or l == e1:
        return 1, None
    alpha = v[0] == 0          # v on ell_0
    beta = w[0] == 0           # v_0 on ell
    if alpha and beta:
        return 2, None
    if alpha or beta:
        return 3, None
    add, mul = P.add, P.mul
    c = add[mul[w[1]][v[1]]][mul[w[2]][v[2]]]
    if c == 0:
        return 4, None
    return 5, c


def spectrum_checks():
    section("1. Frame Gram matrix: equitable six-class partition and spectrum, all q")
    # 1a. polynomial identity det(xI - Q(q)) = product formula, checked on a grid
    ok = True
    for q in range(0, 21):
        for x in range(0, 7):
            M = Qmat(q)
            A = [[(Fr(x) if r == c else Fr(0)) - Fr(M[r][c]) for c in range(6)] for r in range(6)]
            lhs = det_fr(A)
            l1, l2 = Fr(q * (q - 1), 2), Fr(q * q + q + 2, 2)
            l3, l4 = Fr(q * (q + 3), 2), Fr(3 * q * (q + 1), 2)
            rhs = (x - l1) * (x - l2) * (x - l3) * (x - l4) * (x * x - q * (q + 1) * x + l1 * l1)
            ok = ok and lhs == rhs
    check(ok, "det(xI-Q(q)) = (x-q(q-1)/2)(x-(q^2+q+2)/2)(x-q(q+3)/2)(x-3q(q+1)/2)(x^2-q(q+1)x+(q(q-1)/2)^2) on 21x7 grid")
    disc_ok = all((q * (q + 1)) ** 2 - 4 * Fr(q * (q - 1), 2) ** 2 == 4 * q ** 3 for q in range(0, 40))
    check(disc_ok, "discriminant of the quadratic factor equals 4q^3 (roots q(sqrt q -+ 1)^2/2)")
    # 1b. full enumeration for q in {2,3,4,5,7,8,9}
    for q in (2, 3, 4, 5, 7, 8, 9):
        P = Plane(q)
        check(field_ok(q, P.add, P.mul), "F_%d field axioms" % q)
        n_id = len(P.af)
        d = q * (q + 1) // 2
        cls = [classify(P, i) for i in range(n_id)]
        sizes = [sum(1 for c in cls if c[0] == a) for a in range(6)]
        exp_sizes = [1, 2 * (q * q - 1), q * (q + 1), 2 * q * (q * q - 1), (q - 1) * (q * q - 1), q * (q - 2) * (q * q - 1)]
        check(n_id == (q * q + q + 1) * q * q and sizes == exp_sizes,
              "q=%d: %d idempotents, class sizes %s" % (q, n_id, sizes))
        Q = Qmat(q)
        eq_ok = True
        five_ok = True
        gammas = [g for g in range(q) if g != 0 and P.add[g][1] != 0]   # F_q minus {0,-1}
        invs = {g: next(h for h in range(q) if P.mul[g][h] == 1) for g in gammas}
        for i in range(n_id):
            a, ca = cls[i]
            nb = P.neighbours(i)
            if len(nb) != q * (q + 1):
                eq_ok = False
            cnt = [0] * 6
            sub = {g: 0 for g in gammas}
            for j in nb:
                b, cb = cls[j]
                cnt[b] += 1
                if b == 5:
                    sub[cb] += 1
            for b in range(6):
                expect = Q[a][b] - (d if a == b else 0)
                if sizes[b] == 0:
                    expect = 0
                if cnt[b] != expect:
                    eq_ok = False
            if a == 5:
                for g in gammas:
                    if sub[g] != (q - 1) + (q if invs[ca] == g else 0):
                        five_ok = False
            else:
                if len(set(sub.values())) > 1:
                    five_ok = False
        check(eq_ok, "q=%d: six-class partition is equitable with quotient Q(q) - d I off the diagonal" % q)
        check(five_ok, "q=%d: inside class 5, #nbrs in O_g = (q-1) + q[g = 1/c]; other classes see all O_g equally" % q)
        # 1c. p(G) e_{P0} = 0 for the annihilating polynomial (one column suffices by transitivity)
        nbl = [P.neighbours(i) for i in range(n_id)]

        def G(vec):
            return [d * vec[i] + sum(vec[j] for j in nbl[i]) for i in range(n_id)]

        def shift(vec, lam2):   # 2*G - lam2   (lam2 = 2*lambda keeps integers)
            g = G(vec)
            return [2 * g[i] - lam2 * vec[i] for i in range(n_id)]

        vec = [0] * n_id
        vec[P.afi[(P.pidx[(1, 0, 0)], P.pidx[(1, 0, 0)])]] = 1
        lams2 = [q * (q - 1), q * q + q + 2, 3 * q * (q + 1)] + ([q * (q + 3)] if q > 2 else [])
        for l2 in lams2:
            vec = shift(vec, l2)
        g1 = G(vec)
        g2 = G(g1)
        c0 = (q * (q - 1)) ** 2   # 4 * (q(q-1)/2)^2
        quad = [4 * g2[i] - 4 * q * (q + 1) * g1[i] + c0 * vec[i] for i in range(n_id)]
        check(all(t == 0 for t in quad), "q=%d: prod (G - lambda) annihilates G = B^T B (spectrum within the %d listed values)"
              % (q, len(lams2) + 2))
    # 1d. q = 2: the 5x5 quotient (class 5 is empty) has characteristic polynomial (x-1)(x-4)(x-9)(x^2-6x+1)
    M5 = [row[:5] for row in Qmat(2)[:5]]
    q2_ok = all(det_fr([[(Fr(x) if r == c else Fr(0)) - Fr(M5[r][c]) for c in range(5)] for r in range(5)])
                == (x - 1) * (x - 4) * (x - 9) * (x * x - 6 * x + 1) for x in range(-3, 10))
    check(q2_ok, "q=2: spectrum {3-2sqrt2, 1, 4, 9, 3+2sqrt2} (five values; q(q+3)/2 = 5 does not occur)")


# ---------------------------------------------------------------------------
# 2. Integer certificates and modular ranks for q = 2, 3, 4
# ---------------------------------------------------------------------------
def solve_mod_p_comb(frames, n_id, p):
    piv = {}
    nulls = []
    for idx_f, f in enumerate(frames):
        row = {c: 1 for c in f}
        comb = {idx_f: 1}
        while row:
            c = min(row)
            val = row[c] % p
            if val == 0:
                del row[c]
                continue
            if c in piv:
                prow, pcomb = piv[c]
                m = (val * pow(prow[c], p - 2, p)) % p
                for k, v in prow.items():
                    nv = (row.get(k, 0) - m * v) % p
                    if nv:
                        row[k] = nv
                    elif k in row:
                        del row[k]
                for k, v in pcomb.items():
                    nv = (comb.get(k, 0) - m * v) % p
                    if nv:
                        comb[k] = nv
                    elif k in comb:
                        del comb[k]
            else:
                invp = pow(val, p - 2, p)
                row = {k: (v * invp) % p for k, v in row.items()}
                comb = {k: (v * invp) % p for k, v in comb.items()}
                piv[c] = (row, comb)
                break
        else:
            nulls.append(comb)
    return piv, nulls


def backsub_e0(piv, n_id, n_frames, p):
    row = dict(piv[0][0])
    comb = dict(piv[0][1])
    for c in range(1, n_id):
        if c in row and row[c] % p:
            m = row[c] % p
            prow, pcomb = piv[c]
            for k, v in prow.items():
                nv = (row.get(k, 0) - m * v) % p
                if nv:
                    row[k] = nv
                elif k in row:
                    del row[k]
            for k, v in pcomb.items():
                nv = (comb.get(k, 0) - m * v) % p
                if nv:
                    comb[k] = nv
                elif k in comb:
                    del comb[k]
    assert row == {0: 1}
    return [comb.get(i, 0) for i in range(n_frames)]


def solve_frac(A, b):
    n = len(A)
    M = [[Fr(x) for x in A[i]] + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x * inv(pv) for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * bb for a, bb in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def egcd(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x1, y1 = egcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def lcm(a, b):
    return a * b // egcd(a, b)[0]


def bt(frames, y, n_id):
    out = [0] * n_id
    for f, (i, j, k) in enumerate(frames):
        out[i] += y[f]
        out[j] += y[f]
        out[k] += y[f]
    return out


def certificates():
    section("2. Integer left-inverse certificates and modular ranks (q = 2, 3, 4)")
    results = {}
    for q, bad, expected in ((2, (2, 3), 6), (3, (3,), 27), (4, (2, 3), 36)):
        P = Plane(q)
        frames = P.frames()
        n_id = len(P.af)
        check(len(frames) == (q * q + q + 1) * q ** 3 * (q + 1) // 6,
              "q=%d: %d frames, each idempotent in q(q+1)/2 = %d frames" % (q, len(frames), q * (q + 1) // 2))
        cls0 = [classify(P, i)[0] for i in range(n_id)]
        Q = Qmat(q)
        present = sorted(set(cls0))
        Qp = [[Q[a][b] for b in present] for a in present]
        u = solve_frac(Qp, [1 if a == 0 else 0 for a in present])
        umap = {present[i]: u[i] for i in range(len(present))}
        e1 = P.pidx[(1, 0, 0)]
        i0 = P.afi[(e1, e1)]
        # rational solution of (B^T B) x = e_{P_0}, constant on the classes relative to P_0
        x0 = [umap[cls0[j]] for j in range(n_id)]
        yfr = [x0[i] + x0[j] + x0[k] for i, j, k in frames]
        D = 1
        for v in yfr:
            D = lcm(D, v.denominator)
        y = [int(v * D) for v in yfr]
        chk = bt(frames, y, n_id)
        check(chk[i0] == D and all(chk[t] == 0 for t in range(n_id) if t != i0),
              "q=%d: rational Gram solution gives B^T y = %d e_0" % (q, D))
        ps = set()
        t = D
        r = 2
        while r * r <= t:
            while t % r == 0:
                ps.add(r)
                t //= r
            r += 1
        if t > 1:
            ps.add(t)
        cur_g, cur_y = D, y
        # column order with P_0 first, for the modular solver
        perm = [i0] + [j for j in range(n_id) if j != i0]
        pos = {perm[k]: k for k in range(n_id)}
        frames_p = [tuple(sorted(pos[a] for a in f)) for f in frames]
        for pe in sorted(ps - set(bad)):
            check(D % (pe * pe) != 0, "q=%d: the extra prime %d divides D = %d exactly once" % (q, pe, D))
            piv, _ = solve_mod_p_comb(frames_p, n_id, pe)
            vp = backsub_e0(piv, n_id, len(frames_p), pe)
            btv = bt(frames_p, vp, n_id)
            ok = btv[0] % pe == 1 and all(btv[k] % pe == 0 for k in range(1, n_id))
            check(ok, "q=%d: mod-%d certificate B^T v = e_0 (mod %d)" % (q, pe, pe))
            # (D/p) v - sum_t (btv_t/p) * D B x_t has B^T-image (D/p) btv_0 e_0
            yf = [(D // pe) * c for c in vp]
            for k in range(1, n_id):
                if btv[k]:
                    xt = gram_solution_at(P, perm[k], umap)
                    qt = btv[k] // pe
                    for f, (a, b, c) in enumerate(frames):
                        yf[f] -= qt * int((xt[a] + xt[b] + xt[c]) * D)
            chkf = bt(frames, yf, n_id)
            okf = all(chkf[k] == 0 for k in range(n_id) if k != i0) and chkf[i0] % pe != 0
            check(okf, "q=%d: corrected integer vector has B^T y' = %d e_0 (prime to %d)" % (q, chkf[i0], pe))
            g0, s_b, t_b = egcd(cur_g, chkf[i0])
            cur_y = [s_b * a + t_b * b for a, b in zip(cur_y, yf)]
            cur_g = g0
        fin = bt(frames, cur_y, n_id)
        check(cur_g == expected and fin[i0] == expected and all(fin[k] == 0 for k in range(n_id) if k != i0),
              "q=%d: integer certificate B_q^T y = %d e_0" % (q, expected))
        results[q] = (P, frames, cur_y)
        r2 = len(solve_mod_p_comb(frames_p, n_id, 2)[0])
        check(r2 == {2: 20, 3: 117, 4: 320}[q], "q=%d: rank over F_2 = %d (kernel dimension %d)" % (q, r2, n_id - r2))
        if q in (2, 4):
            piv3, nulls3 = solve_mod_p_comb(frames_p, n_id, 3)
            check(len(piv3) == n_id - 1, "q=%d: rank over F_3 = %d = n - 1 (kernel = all-ones vector)" % (q, len(piv3)))
            z = None
            for nb in nulls3:
                s = sum(nb.values()) % 3
                if s:
                    zinv = 1 if s == 1 else 2
                    z = {k: (v * zinv) % 3 for k, v in nb.items()}
                    break
            btz = [0] * n_id
            for f, val in z.items():
                for a in frames_p[f]:
                    btz[a] = (btz[a] + val) % 3
            check(all(v == 0 for v in btz) and sum(z.values()) % 3 == 1,
                  "q=%d: z in ker_F3(B^T) with sum(z) = 1 mod 3, so the all-ones vector is not in im_F3(B)" % q)
    return results


def gram_solution_at(P, t, umap):
    """Solution x of G x = e_t with x_j = u[class of j relative to t], computed by
    transporting the anti-flag t to P_0 = (e1,e1) with an explicit matrix g:
    v_t -> e1 and w_t -> e1 under (v,w) -> (g v, g^{-T} w)."""
    q = P.q
    add, mul = P.add, P.mul
    x, l = P.af[t]
    v, w = P.pts[x], P.pts[l]
    neg = [next(b for b in range(q) if add[a][b] == 0) for a in range(q)]
    inv = [None] + [next(b for b in range(q) if mul[a][b] == 1) for a in range(1, q)]
    # choose a basis (v, b2, b3) with w.b2 = w.b3 = 0; then g = inverse of [v b2 b3]
    ker = [u for u in product(range(q), repeat=3) if any(u) and P.dot(w, u) == 0]
    b2 = ker[0]

    def indep(a, b):
        return any(mul[a[i]][b[j]] != mul[a[j]][b[i]] for i in range(3) for j in range(3))

    b3 = next(u for u in ker if indep(u, b2))
    Mcols = [v, b2, b3]
    # invert 3x3 matrix with columns Mcols over F_q
    A = [[Mcols[c][r] for c in range(3)] + [1 if r == k else 0 for k in range(3)] for r in range(3)]
    for c in range(3):
        pr = next(r for r in range(c, 3) if A[r][c])
        A[c], A[pr] = A[pr], A[c]
        iv = inv[A[c][c]]
        A[c] = [mul[iv][a] for a in A[c]]
        for r in range(3):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [add[A[r][k]][neg[mul[f][A[c][k]]]] for k in range(6)]
    g = [row[3:] for row in A]
    # g^{-T} = transpose of [v b2 b3]
    gmt = [[Mcols[r][c] for c in range(3)] for r in range(3)]

    def apply(Mx, u):
        out = []
        for r in range(3):
            s = 0
            for c in range(3):
                s = add[s][mul[Mx[r][c]][u[c]]]
            out.append(s)
        nz = next(c for c in out if c)
        iv2 = inv[nz]
        return tuple(mul[iv2][c] for c in out)

    def image(j):
        xj, lj = P.af[j]
        return P.afi[(P.pidx[apply(g, P.pts[xj])], P.pidx[apply(gmt, P.pts[lj])])]

    assert image(t) == P.afi[(P.pidx[(1, 0, 0)], P.pidx[(1, 0, 0)])]
    return [umap[classify(P, image(j))[0]] for j in range(len(P.af))]


# ---------------------------------------------------------------------------
# 3. M_3(F_3): idempotents, frames, cubes, the 21-frame inverse, Stab(P_0)
# ---------------------------------------------------------------------------
def n3(v):
    x = next(c for c in v if c)
    return tuple(c * x % 3 for c in v)


PTS3 = list(dict.fromkeys(n3(v) for v in product(range(3), repeat=3) if any(v)))


def dot3(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


ID3 = [(v, w) for v in PTS3 for w in PTS3 if dot3(w, v)]
IX3 = {p: i for i, p in enumerate(ID3)}
FR3 = [f for f in combinations(range(117), 3)
       if all(dot3(ID3[a][1], ID3[b][0]) == 0 for a in f for b in f if a != b)]
FM3 = [sum(1 << i for i in f) for f in FR3]
FX3 = {f: i for i, f in enumerate(FR3)}
FMI3 = {m: i for i, m in enumerate(FM3)}
CERT21 = (1, 6, 11, 14, 15, 28, 29, 38, 40, 71, 105, 106, 120, 121, 138, 162, 163, 170, 172, 229, 233)
CERT21_TRIPLES = [(0, 12, 93), (1, 28, 36), (1, 86, 106), (2, 25, 75), (2, 39, 109), (4, 52, 73), (4, 77, 106),
                  (6, 25, 84), (6, 52, 82), (12, 103, 112), (20, 29, 36), (20, 33, 84), (24, 29, 75), (24, 33, 93),
                  (28, 40, 55), (37, 55, 82), (37, 56, 109), (39, 101, 110), (40, 56, 73), (77, 101, 112),
                  (86, 103, 110)]


def mat_of(i):
    v, w = ID3[i]
    s = dot3(w, v)
    inv = 1 if s == 1 else 2
    return tuple(tuple((v[r] * w[c] * inv) % 3 for c in range(3)) for r in range(3))


def rank_mod(M, p):
    A = [list(r) for r in M]
    rk = 0
    cols = len(A[0])
    for c in range(cols):
        pr = next((r for r in range(rk, len(A)) if A[r][c] % p), None)
        if pr is None:
            continue
        A[rk], A[pr] = A[pr], A[rk]
        iv = pow(A[rk][c], p - 2, p)
        A[rk] = [(a * iv) % p for a in A[rk]]
        for r in range(len(A)):
            if r != rk and A[r][c] % p:
                f = A[r][c]
                A[r] = [(a - f * b) % p for a, b in zip(A[r], A[rk])]
        rk += 1
    return rk


def madd(A, B, p=3):
    return tuple(tuple((a + b) % p for a, b in zip(ra, rb)) for ra, rb in zip(A, B))


def msub(A, B, p=3):
    return tuple(tuple((a - b) % p for a, b in zip(ra, rb)) for ra, rb in zip(A, B))


def frames_and_cubes():
    section("3. M_3(F_3): rank-one idempotents, frames and frame cubes")
    check((len(PTS3), len(ID3), len(FR3)) == (13, 117, 234), "13 points, 117 rank-one idempotents, 234 frames")
    check(ID3[0] == ((0, 0, 1), (0, 0, 1)), "P_0 = idempotent number 0 = e_3 e_3^T")
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    Z3 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
    mats = [mat_of(i) for i in range(117)]
    idem_ok = all(rank_mod(m, 3) == 1 for m in mats) and len(set(mats)) == 117
    for m in mats:
        sq = tuple(tuple(sum(m[r][k] * m[k][c] for k in range(3)) % 3 for c in range(3)) for r in range(3))
        idem_ok = idem_ok and sq == m
    check(idem_ok, "the 117 matrices v w^T/(w^T v) are distinct rank-one idempotents")
    ham_ok = True
    for f in FR3:
        Pm = [mats[i] for i in f]
        total = reduce(madd, Pm, Z3)
        prods = all(tuple(tuple(sum(Pm[a][r][k] * Pm[b][k][c] for k in range(3)) % 3 for c in range(3))
                          for r in range(3)) == Z3 for a in range(3) for b in range(3) if a != b)
        ham_ok = ham_ok and total == I3 and prods
        verts = {}
        for bits in product((0, 1), repeat=3):
            verts[bits] = reduce(madd, [Pm[i] for i in range(3) if bits[i]], Z3)
        for b1 in verts:
            for b2 in verts:
                hd = sum(x != y for x, y in zip(b1, b2))
                ham_ok = ham_ok and rank_mod(msub(verts[b1], verts[b2]), 3) == hd
    check(ham_ok, "each frame: pairwise products 0, sum I, and rank(v_S - v_T) = |S xor T| on the cube")
    # face / body quadrangle bookkeeping
    faces = []
    for fixed in range(3):
        for val in (0, 1):
            fv = [b for b in product((0, 1), repeat=3) if b[fixed] == val]
            faces.append(fv)
    pairs = {0: [(0, 0, 0), (1, 1, 1)], 1: [(1, 0, 0), (0, 1, 1)], 2: [(0, 1, 0), (1, 0, 1)], 3: [(0, 0, 1), (1, 1, 0)]}

    def shifted_count(face, moving):
        return sum(1 for b in face if any(b in pairs[m] for m in moving))

    rounds = {1: (1, 2, 3), 2: (2, 3), 3: (3,)}
    exp = {1: 3, 2: 2, 3: 1}
    cnt_ok = all(shifted_count(fc, rounds[t]) == exp[t] for fc in faces for t in rounds)
    face_cost = {t: 3 * (exp[t] * (4 - exp[t])) + 6 * (exp[t] * (exp[t] - 1) // 2) for t in rounds}
    check(cnt_ok and face_cost == {1: 27, 2: 18, 3: 9},
          "faces contain exactly 3, 2, 1 moved vertices in rounds 1, 2, 3; face costs 27b, 18b, 9b")
    check(4 * 6 + 2 * 2 == 28, "body quadrangle with both pairs moved: 4 two-ended sides (6b) + 2 diagonals (2b) = 28b")
    # defect identity: 6 faces (4 edges - 2 face diagonals), 6 body quads (2 edges + 2 face diags - 2 body diags)
    coeff = {1: 0, 2: 0, 3: 0}
    for fc in faces:
        for a, b in combinations(fc, 2):
            hd = sum(x != y for x, y in zip(a, b))
            coeff[hd] += 1 if hd == 1 else -1
    for d1, d2 in combinations(range(4), 2):
        A, W = pairs[d1]
        Y, Zv = pairs[d2]
        for a, b in ((A, Y), (A, Zv), (W, Y), (W, Zv)):
            coeff[sum(x != y for x, y in zip(a, b))] += 1
        for a, b in ((A, W), (Y, Zv)):
            coeff[sum(x != y for x, y in zip(a, b))] -= 1
    # per cube: 12 edges, 12 face diagonals, 4 body diagonals; means M1, M2, M3:
    check(coeff == {1: 36, 2: 0, 3: -12}, "sum of the 12 quadrangle defects of a cube = 36 M_1 - 12 M_3 = 12(3M_1 - M_3) in mean")
    return mats


def stabiliser_and_inverse():
    section("4. Binary left inverses of B_3: the 21-frame certificate, Stab(P_0), hulls")
    x21 = reduce(lambda a, f: a ^ FM3[f], CERT21, 0)
    check(len(CERT21) == 21 and x21 == 1, "the 21 listed frames XOR to the unit vector e_0 (B_3^T y = e_0 over F_2)")
    rows = []
    for f in CERT21:
        rows.append(tuple(ID3[i] for i in FR3[f]))
    c0 = sum(1 for f in CERT21 if FM3[f] & 1)
    check(c0 == 1, "the certificate contains exactly c_0 = 1 frame through P_0")
    # Stab(P_0): g = diag(A, 1) acting by (v, w) -> (g v, g^{-T} w), A in GL_2(F_3) on coordinates (1,2),
    # composed optionally with the transpose (v, w) -> (w, v).
    G = []

    def mv(g, v):
        return n3(tuple(sum(g[r][c] * v[c] for c in range(3)) % 3 for r in range(3)))

    for a, b, c, d in product(range(3), repeat=4):
        t = (a * d - b * c) % 3
        if t:
            g = ((a, b, 0), (c, d, 0), (0, 0, 1))
            gi_t = ((t * d % 3, -t * c % 3, 0), (-t * b % 3, t * a % 3, 0), (0, 0, 1))
            p_ = [IX3[(mv(g, v), mv(gi_t, w))] for v, w in ID3]
            G.append(p_)
            G.append([IX3[ID3[i][::-1]] for i in p_])
    GF = [[FX3.get(tuple(sorted(p_[i] for i in f)), -1) for f in FR3] for p_ in G]
    check(len({tuple(p_) for p_ in G}) == 96 and all(p_[0] == 0 for p_ in G) and min(map(min, GF)) >= 0,
          "|Stab(P_0)| = 96 (GL_2(F_3) x transpose), all frame-preserving and fixing P_0")
    orbits = {frozenset(GF[g][f] for g in range(96)) for f in range(234)}
    F0 = [f for f in range(234) if FM3[f] & 1]
    check(sorted(map(len, orbits)) == [6, 12, 24, 48, 48, 48, 48] and frozenset(F0) in orbits,
          "frame orbits of Stab(P_0): 6, 12, 24, 48, 48, 48, 48; the 6 frames through P_0 form one orbit")
    # no invariant inverse: an invariant row is a union of orbits, so c_0 in {0, 6}
    check(all(len(o & frozenset(F0)) in (0, 6) for o in orbits), "no Stab(P_0)-invariant left inverse (c_0 would be 0 or 6)")
    orb_of = {}
    for k, o in enumerate(sorted(orbits, key=lambda s: (len(s), min(s)))):
        for f in o:
            orb_of[f] = k
    dist = [0] * 7
    for f in CERT21:
        dist[orb_of[f]] += 1
    reps = [min(o) for o in sorted(orbits, key=lambda s: (len(s), min(s)))]
    check(dist == [1, 4, 0, 2, 6, 4, 4] and reps == [0, 56, 110, 6, 7, 58, 62],
          "orbits (size, least frame index) = (6,0),(12,56),(24,110),(48,6),(48,7),(48,58),(48,62); "
          "certificate meets them in 1,4,0,2,6,4,4 frames")
    triples = [FR3[f] for f in CERT21]
    check(triples == CERT21_TRIPLES, "the certificate frames are the 21 idempotent triples listed in the paper")
    occ = {}
    for t in triples:
        for i in t:
            occ[i] = occ.get(i, 0) + 1
    check(occ[0] == 1 and all(v % 2 == 0 for i, v in occ.items() if i != 0),
          "in the listed triples, idempotent 0 occurs once and every other idempotent an even number of times")
    # hull computations
    def rank2(R):
        piv = {}
        for x in R:
            while x:
                h = x.bit_length() - 1
                if h in piv:
                    x ^= piv[h]
                else:
                    piv[h] = x
                    break
        return len(piv)

    def pc(x):
        return bin(x).count("1")

    cols = [sum(1 << f for f in range(234) if FM3[f] >> i & 1) for i in range(117)]
    gram_cols = [sum((pc(x & y) & 1) << j for j, y in enumerate(cols)) for x in cols]
    gram_rows = [sum((pc(x & y) & 1) << j for j, y in enumerate(FM3)) for x in FM3]
    hull = (rank2(FM3), rank2(FM3) - rank2(gram_cols), rank2(FM3) - rank2(gram_rows))
    allones = (1 << 234) - 1
    in_col = rank2(cols + [allones]) == 117
    orth = all(pc(allones & c) % 2 == 0 for c in cols)
    check(hull == (117, 1, 0) and in_col and orth,
          "rank B_3 = 117 over F_2; column code in F_2^234 has hull <all-ones> (dim 1); row code F_2^117 has hull 0")
    # c_0 = 5 lemma
    NB = reduce(lambda a, f: a | FM3[f], F0, 0) & ~1
    ext_max = max(pc(FM3[f] & NB) for f in range(234) if f not in F0)
    check(all(pc(m) == 3 for m in FM3) and pc(NB) == 12 and ext_max == 1,
          "12 distinct neighbours of P_0 in its 6 frames; every other frame meets at most one of them")
    return G, GF, F0


# ---------------------------------------------------------------------------
# 5. Branch-and-bound: no binary left inverse of weight <= 19
# ---------------------------------------------------------------------------
PF3 = [[(f, FM3[f]) for f in range(234) if FM3[f] >> x & 1] for x in range(117)]
NODES = [0]


def dfs(s, dec, R):
    """Can at most R frames outside 'dec' XOR to the residual s?  Complete search:
    branch on the odd point with fewest available frames (first-used-frame branching)."""
    NODES[0] += 1
    if not s:
        return True
    if R == 1:
        f = FMI3.get(s)
        return f is not None and not dec >> f & 1
    cnt = blk = n = 0
    t = s
    best = None
    while t:
        low = t & -t
        t ^= low
        n += 1
        av = [fm for fm in PF3[low.bit_length() - 1] if not dec >> fm[0] & 1]
        if not av:
            return False
        if best is None or len(av) < len(best):
            best = av
        if not blk & low:
            cnt += 1
            blk |= reduce(lambda a, fm: a | fm[1], av, 0)
    lb = max(cnt, (n + 2) // 3)
    lb += (lb - n) & 1
    if lb > R:
        return False
    for f, m in best:
        if dfs(s ^ m, dec | 1 << f, R - 1):
            return True
        dec |= 1 << f
    return False


def wmin_search(F0):
    section("5. Exhaustive branch-and-bound: minimum weight of a binary left inverse")
    sys.setrecursionlimit(10000)
    f0 = F0[0]
    NODES[0] = 0
    t0 = time.perf_counter_ns()
    found = dfs(1 ^ FM3[f0], 1 << f0, 14)
    ms = (time.perf_counter_ns() - t0) // 1000000
    check(not found and NODES[0] == 1158514,
          "no left inverse of weight <= 15 containing the root frame (1,158,514 nodes, %d ms) => W_min >= 17" % ms)
    deep = [W for W in (17, 19) if "--deep" in sys.argv or "--deeper" in sys.argv]
    if deep:
        NODES[0] = 0
        t0 = time.perf_counter_ns()
        found = dfs(1, 0, 13)
        ms = (time.perf_counter_ns() - t0) // 1000000
        check(not found and NODES[0] == 669440,
              "symmetry-free search: no left inverse of weight <= 13 at all (669,440 nodes, %d ms)" % ms)
    expect = {17: 11187711, 19: 114191948}
    for W in deep:
        NODES[0] = 0
        t0 = time.perf_counter_ns()
        found = dfs(1 ^ FM3[f0], 1 << f0, W - 1)
        ms = (time.perf_counter_ns() - t0) // 1000000
        check(not found and NODES[0] == expect[W],
              "no left inverse of weight <= %d containing the root frame (%d nodes, %d ms)" % (W, NODES[0], ms))
    if "--deeper" in sys.argv:
        NODES[0] = 0
        t0 = time.perf_counter_ns()
        found = dfs(1, 0, 19)
        ms = (time.perf_counter_ns() - t0) // 1000000
        check(not found and NODES[0] == 612755437,
              "symmetry-free search: no left inverse of weight <= 19 at all (%d nodes, %d ms)" % (NODES[0], ms))
    if not deep:
        print("  (run with --deep for W <= 17 and W <= 19: 11,187,711 and 114,191,948 nodes; this proves W_min >= 21)")


# ---------------------------------------------------------------------------
# 6. The one-level ceiling 20/7: the fifteen-site configuration
# ---------------------------------------------------------------------------
def levels_configuration():
    section("6. Fifteen-site configuration for 16 M_1 - 4 M_2 - 3 M_3 >= 0 (odd q)")
    pts = {"A": (1, 0, 0), "B": (0, 1, 0), "C": (0, 0, 1), "D": (1, 1, 1), "d": (1, 1, 0), "e": (1, 0, 1), "f": (0, 1, 1)}
    lines = {"U": (0, 0, 1), "V": (0, 1, 0), "W": (1, 0, 0), "X": (0, 1, -1), "Y": (1, 0, -1), "Z": (1, -1, 0), "T": (1, -1, -1)}
    expected_sets = {"U": "ABd", "V": "ACe", "W": "BCf", "X": "ADf", "Y": "BDe", "Z": "CDd", "T": "de"}
    inc_ok = all(set(k for k, v in pts.items() if sum(a * b for a, b in zip(v, lines[L])) == 0) == set(expected_sets[L])
                 for L in lines)
    tests = [sum(a * b for a, b in zip(pts[P], lines[L])) for P in pts for L in lines]
    check(inc_ok and all(abs(t) in (0, 1, 2) for t in tests),
          "incidences over Z: U=ABd, V=ACe, W=BCf, X=ADf, Y=BDe, Z=CDd, T=de; nonzero tests are +-1, +-2")
    all_ok = True
    for p in (3, 5, 7, 11, 13):
        Mm = [[1, 0, 0], [0, 1, 0], [0, -1 if p == 3 else 0, 1]]
        MinvT = [[1, 0, 0], [0, 1, 1 if p == 3 else 0], [0, 0, 1]]

        def mv(Mx, v):
            return [sum(Mx[r][c] * v[c] for c in range(3)) % p for r in range(3)]

        sites = {"0": [[0] * 3 for _ in range(3)]}
        for k, v in pts.items():
            Mv = mv(Mm, v)
            den = sum(a * b for a, b in zip(v, Mv)) % p
            if den == 0:
                all_ok = False
                continue
            iv = pow(den, p - 2, p)
            sites[k] = [[(v[r] * Mv[c] * iv) % p for c in range(3)] for r in range(3)]
        for k, l in lines.items():
            ml = mv(MinvT, l)
            den = sum(a * b for a, b in zip(l, ml)) % p
            if den == 0:
                all_ok = False
                continue
            iv = pow(den, p - 2, p)
            sites[k] = [[((1 if r == c else 0) - ml[r] * l[c] * iv) % p for c in range(3)] for r in range(3)]
        for a, b in combinations(sites, 2):
            r = rank_mod([[(x - y) % p for x, y in zip(ra, rb)] for ra, rb in zip(sites[a], sites[b])], p)
            if a == "0":
                exp_r = 1 if b in pts else 2
            elif a in pts and b in pts:
                exp_r = 2
            elif a in lines and b in lines:
                exp_r = 2
            else:
                P_, L_ = (a, b) if a in pts else (b, a)
                exp_r = 1 if P_ in expected_sets[L_] else 3
            if r != exp_r:
                all_ok = False
    check(all_ok, "over F_p, p = 3,5,7,11,13: P_v, Q_l idempotents; ranks: 0-point 1, 0-line 2, point-point 2, "
                  "line-line 2, point-line 1 (incident) / 3 (not)")
    # symbolic bookkeeping of inequality (2) and (3)
    terms = {}

    def addt(key, c):
        terms[key] = terms.get(key, 0) + c

    # |f| <= J(f,T) + F(f,S3) + F(S1,T) + F(S2,T); F(f,S3) <= sum over (W,B,C), (X,A,D)
    addt(("J", "f", "T"), 1)
    for L, P1, P2 in (("W", "B", "C"), ("X", "A", "D")):
        addt(("F", "f", L), 1)
        addt(("dim", L), 1)
        addt(("dim", P1), -1)
        addt(("dim", P2), -1)
        addt(("J", P1, P2), 1)
        addt(("F", P1, L), 1)
        addt(("F", P2, L), 1)
    # S1 with H = U cap (Z + C), S2 by B<->C, U<->V, Z<->Y, d<->e
    for (A_, B_, C_, D_, U_, Z_, d_) in (("A", "B", "C", "D", "U", "Z", "d"), ("A", "C", "B", "D", "V", "Y", "e")):
        addt(("F", A_, U_), 1)
        addt(("F", B_, U_), 1)
        addt(("F", D_, Z_), 1)
        addt(("dim", Z_), 1)
        addt(("F", C_, Z_), 1)
        addt(("dim", C_), -1)
        addt(("J", C_, U_), 1)
        addt(("dim", d_), -1)
        addt(("F", d_, U_), 1)
        addt(("F", d_, Z_), 1)
        addt(("F", d_, "T"), 1)
    incid = {(P_, L_) for L_, s in expected_sets.items() for P_ in s}
    Fkeys = {(k[1], k[2]) for k in terms if k[0] == "F"}
    ok2 = Fkeys == incid and all(terms[("F",) + k] == 1 for k in incid) and len(incid) == 20
    Jkeys = {(k[1], k[2]): terms[k] for k in terms if k[0] == "J"}
    ok2 = ok2 and Jkeys == {("f", "T"): 1, ("B", "C"): 1, ("A", "D"): 1, ("C", "U"): 1, ("B", "V"): 1}
    dims = {k[1]: terms[k] for k in terms if k[0] == "dim" and terms[k] != 0}
    ok2 = ok2 and dims == {"W": 1, "X": 1, "Y": 1, "Z": 1, "A": -1, "B": -2, "C": -2, "D": -1, "d": -1, "e": -1}
    check(ok2, "inequality (2): 20 incidence losses, J(f,T)+J(B,C)+J(A,D)+J(C,U)+J(B,V), |W|+|X|+|Y|+|Z|-|A|-2|B|-2|C|-|D|-|d|-|e|")
    # evaluation: F(P,L) = u (incident), J(P,Q) = v (points), J(P,L) <= D3 (non-incident), |pt| = a, |line| = b
    # coefficients of a <= 20u + 2v + 3 D3 + 4b - 8a with u + v = D2 = 2a - b:
    # check 20u + 2v + 4b - 8a == 7 D2 - 9(v - u) - ... identically in (u, v, a, b) with u + v = 2a - b
    ok3 = True
    for u in range(-3, 4):
        for a in range(-3, 4):
            for b in range(-3, 4):
                v = 2 * a - b - u
                lhs = 20 * u + 2 * v + 4 * b - 8 * a
                rhs = 7 * (2 * a - b) - 9 * (v - u)
                ok3 = ok3 and lhs == rhs
    ok3 = ok3 and all(7 * (2 * a - b) + 3 * (a + b - c) - a == 16 * a - 4 * b - 3 * c
                      for a in range(-3, 4) for b in range(-3, 4) for c in range(-3, 4))
    check(ok3, "a <= 20u + 2v + 3D_3 - 4D_2 = 7D_2 + 3D_3 - 9(v-u), hence 16 M_1 - 4 M_2 - 3 M_3 >= 0")


# ---------------------------------------------------------------------------
# 7. Quantitative constants
# ---------------------------------------------------------------------------
def gap_constants(c, tau, gam, R):
    """Return (e, data): the explicit gap of the master theorem (units of delta)."""
    h = 2 * inv(tau * tau)
    J = (3 + 4 * c) * h
    g2 = gam * gam
    b1 = Fr(5, 2) * J * inv(g2)
    D1b = 9 * J + 28 * b1
    D1f = 28 * J + 27 * b1
    b2 = D1b * inv(2 * g2)
    D2b = D1b + 28 * b2
    D2f = D1f + 18 * b2
    b3 = D2b * inv(2 * g2)
    D3f = D2f + 9 * b3
    T = 6 * D3f * inv(g2)
    Ef = 2 * (2 * b2 + b3) + T
    Theta = 6 * J + 3 * b1 + R * Ef - Fr(1, 9)
    e = Fr(2, 3) * inv(Theta)
    return e, dict(h=h, J=J, b1=b1, D1b=D1b, D1f=D1f, b2=b2, D2b=D2b, D2f=D2f, b3=b3, D3f=D3f, T=T, Ef=Ef, Theta=Theta)


def multiplier(W, widths):
    r = 0
    for p_ in widths:
        r = r + p_ * W * (3 * r + 1)
    return r


def quantitative():
    section("7. Quantitative gaps: q_{1/2}, e_4, the 4-branch e_3, and Omega(k^{-17})")
    W = 21
    check([multiplier(W, [1] * s) for s in (1, 2, 3)] == [21, 1365, 87381], "r_1, r_2, r_3 = 21, 1365, 87381 (W = 21)")
    check(all(multiplier(W, [1] * s) == (64 ** s - 1) // 3 for s in range(1, 30)), "r_s = (64^s - 1)/3")
    check(multiplier(W, [2, 2]) == 5376, "two rounds of two parallel maps: multiplier 5376")
    q, dq = gap_constants(4, Fr(1, 2), Fr(1, 2), 87381)
    table = [dq[k] for k in ("h", "J", "b1", "D1b", "D1f", "b2", "D2b", "D2f", "b3", "D3f", "T", "Ef")]
    check(table == [8, 152, 1520, 43928, 45296, 87856, 2503896, 1626704, 5007792, 46696832, 1120723968, 1131090976],
          "L = {0,1/2,1}: h, J, b1, D1b, D1f, b2, D2b, D2f, b3, D3f, T, E_frame = 8, 152, 1520, ..., 1131090976")
    check(q > Fr(674, 10 ** 17) and q > Fr(1, 10 ** 15), "q_{1/2} = (2/3)/Theta > 6.74e-15 > 1e-15   [q = %s]" % sci(q))
    e4, _ = gap_constants(6, Fr(1, 3), Fr(1, 3), multiplier(W, [1] * 4))
    check(Fr(1, 10 ** 18) < e4 < Fr(2, 10 ** 18), "e_4^eq in (1e-18, 2e-18)   [e_4 = %s]" % sci(e4))
    # four branches for L = {0, a, 1}, a <= 1/2
    check(Fr(2, 199) < Fr(1, 90) and Fr(91, 90) * Fr(20, 7) == Fr(26, 9), "branch 1 (a < 1/200): 2a/(1-a) < 1/90 and (91/90)(20/7) = 3 - 1/9")
    e2b, _ = gap_constants(5, Fr(1, 1000), Fr(1, 200), 5376)
    check(e2b > Fr(397, 10 ** 37), "branch 2 (1/200 <= a <= 999/2000): tau >= 1/1000, gamma >= 1/200, gap > 3.97e-35   [%s]" % sci(e2b))
    eps = q * Fr(1, 25)
    e3b, _ = gap_constants(5, eps, Fr(999, 2000), 5376)
    check(Fr(999, 2000) < Fr(1, 2) - eps * Fr(1, 2) and e3b > Fr(261, 10 ** 46),
          "branch 3 (999/2000 <= a <= 1/2 - eps/2, eps = q/25): gap > 2.61e-44   [%s]" % sci(e3b))
    lhs = 3 * (1 - eps) ** 2 - (3 - q) * (1 + eps) ** 2
    check(lhs > (q * Fr(1, 2)) * (1 + eps) ** 2, "branch 4 (|1-2a| < eps): 3(1-eps)^2 - (3-q)(1+eps)^2 > (q/2)(1+eps)^2")
    e3 = min(Fr(1, 9), e2b, e3b, q * Fr(1, 2))
    check(e3 == e3b and e3 > Fr(261, 10 ** 46), "uniform two-step gap e_3 = min of the four branches > 2.61e-44")
    # labels for {0,a,1}: c1 + c2 a with |c_i| <= 3
    label_set = {(3 * (lp == 2) - 2 * (l0 == 2) - (li == 2), 3 * (lp == 1) - 2 * (l0 == 1) - (li == 1))
            for lp, l0, li in product((0, 1, 2), repeat=3)}
    check(all(abs(x) <= 3 and abs(y) <= 3 for x, y in label_set), "labels for {0,a,1} are c1 + c2 a with |c1|, |c2| <= 3 (two rounds of two maps)")
    # equal-weight levels L_k: tau = gamma = 1/K, c = 2K, s(k) = bitlength(3K)
    labels_ok = all({3 * a - 2 * b - c for a in range(K + 1) for b in range(K + 1) for c in range(K + 1)} == set(range(-3 * K, 3 * K + 1))
                 for K in range(1, 25))
    check(labels_ok, "(k-1) r = 3 j_P - 2 j_0 - j_I fills [-3(k-1), 3(k-1)] (checked k <= 25; proof in text)")
    s_ok = all(2 ** (3 * K).bit_length() > 3 * K >= 2 ** ((3 * K).bit_length() - 1) for K in range(1, 10 ** 4))
    r_ok = all((64 ** (3 * K).bit_length() - 1) // 3 <= 15552 * K ** 6 for K in range(1, 10 ** 4))
    check(s_ok and r_ok, "2^{s(k)} > 3(k-1) >= 2^{s(k)-1} and r_{s(k)} <= 15552 (k-1)^6 (k <= 10^4; proof in text)")

    # explicit polynomials in K for tau = gamma = 1/K, c = 2K
    def Ef_poly(K):
        return (1170 * K ** 4 + 3120 * K ** 5 + 8820 * K ** 6 + 23520 * K ** 7 + 60312 * K ** 8
                + 160832 * K ** 9 + 158760 * K ** 10 + 423360 * K ** 11)

    def C_poly(K):
        return 36 * K ** 2 + 96 * K ** 3 + 45 * K ** 4 + 120 * K ** 5

    poly_ok = True
    for K in range(1, 40):
        _, dd = gap_constants(2 * K, Fr(1, K), Fr(1, K), 0)
        poly_ok = poly_ok and dd["Ef"] == Ef_poly(K) and 6 * dd["J"] + 3 * dd["b1"] == C_poly(K)
    check(poly_ok, "E_frame(K) = 1170K^4 + ... + 423360K^11 and 6J + 3b_1 = 36K^2 + 96K^3 + 45K^4 + 120K^5 (K = k-1)")
    P1 = 15552 * Ef_poly(1) + C_poly(1)
    check(P1 == 13062031785 and P1 < Fr(4, 3) * 10 ** 11, "P(1) = 15552 E(1) + 297 = 13,062,031,785 < (4/3) 10^11")
    P1b = (64 * 15552 + 21) * Ef_poly(1) + C_poly(1)
    check(P1b < 64 * Fr(4, 3) * 10 ** 11, "with s(k)+1 rounds: P'(1) = 995349 E(1) + 297 = %d < 64 (4/3) 10^11" % P1b)
    ek_ok = True
    worst = None
    for k in range(2, 301):
        K = k - 1
        s = (3 * K).bit_length()
        e, _ = gap_constants(2 * K, Fr(1, K), Fr(1, K), multiplier(W, [1] * s))
        e1, _ = gap_constants(2 * K, Fr(1, K), Fr(1, K), multiplier(W, [1] * (s + 1)))
        bound = Fr(1, 10 ** 11 * (2 * k - 1) * K ** 16)
        ek_ok = ek_ok and e > bound and e1 > bound * Fr(1, 64)
        ratio = e * inv(bound)
        worst = ratio if worst is None or ratio < worst else worst
        if k == 3:
            ek_ok = ek_ok and e == q
    check(ek_ok, "e_k^eq > 1/(10^11 (2k-1)(k-1)^16) for 2 <= k <= 300 (and > that bound / 64 with s(k)+1 rounds)")
    small = []
    for k in (2, 3, 4, 5, 6, 8, 10, 16, 32, 100):
        K = k - 1
        s = (3 * K).bit_length()
        e, _ = gap_constants(2 * K, Fr(1, K), Fr(1, K), multiplier(W, [1] * s))
        small.append((k, s, sci(e, 3)))
    check(small == [(2, 2, "5.81e-10"), (3, 3, "6.74e-15"), (4, 4, "1.35e-18"), (5, 4, "5.99e-20"),
                    (6, 4, "5.28e-21"), (8, 5, "2.09e-24"), (10, 5, "1.33e-25"), (16, 6, "7.74e-30"),
                    (32, 7, "4.17e-35"), (100, 9, "2.91e-44")],
          "table of (k, s(k), e_k^eq truncated to 3 digits): " + str(small))


# ---------------------------------------------------------------------------
# 8. Additive characters on [-M, M] and carry counts
# ---------------------------------------------------------------------------
def characters():
    section("8. Additive characteristic-2 frame characters and carry defects")
    ok = True
    for M in range(1, 31):
        idx = {a: i for i, a in enumerate(range(-M, M + 1))}
        rows = []
        for a in range(-M, M + 1):
            for b in range(-M, M + 1):
                c = -a - b
                if -M <= c <= M:
                    rows.append((1 << idx[a]) ^ (1 << idx[b]) ^ (1 << idx[c]))
        piv = {}
        for x in rows:
            while x:
                h = x.bit_length() - 1
                if h in piv:
                    x ^= piv[h]
                else:
                    piv[h] = x
                    break
        dim_sol = (2 * M + 1) - len(piv)
        parity = sum(1 << idx[a] for a in range(-M, M + 1) if a % 2)
        par_ok = all(bin(r & parity).count("1") % 2 == 0 for r in rows)
        ok = ok and dim_sol == 1 and par_ok
    check(ok, "for 1 <= M <= 30 the zero-sum-triple system on [-M,M] has a 1-dimensional solution space: parity")
    binom_ok = all((n * (n - 1) // 2) % 2 == (n // 2) % 2 for n in range(-200, 201))
    check(binom_ok, "binom(n,2) = floor(n/2) mod 2 for all |n| <= 200")
    counts = {}
    for M in (6, 9, 12, 21):
        tot = fail = 0
        for a in range(-M, M + 1):
            for b in range(-M, M + 1):
                c = -a - b
                if -M <= c <= M:
                    tot += 1
                    s = (a * (a - 1) // 2 + b * (b - 1) // 2 + c * (c - 1) // 2) % 2
                    fail += s
        counts[M] = (fail, tot)
    check(counts == {6: (90, 127), 9: (210, 271), 12: (342, 469), 21: (1056, 1387)},
          "carry defect of binom(.,2) mod 2 on zero-sum triples: 90/127, 210/271, 342/469, 1056/1387 (M = 6, 9, 12, 21)")
    cf = all(3 * M * M + 3 * M + 1 - (3 * (M // 2) ** 2 + 3 * (M // 2) + 1) ==
             sum(1 for a in range(-M, M + 1) for b in range(-M, M + 1)
                 if -M <= -a - b <= M and (a % 2) + (b % 2) + ((-a - b) % 2) == 2)
             for M in range(1, 40))
    check(cf, "failing triples = (3M^2+3M+1) - (3M'^2+3M'+1), M' = floor(M/2), exactly the triples with two odd entries")


# ---------------------------------------------------------------------------
# 9-11. The Hermitian unital in PG(2,4), the chart record, PAV rigidity
# ---------------------------------------------------------------------------
F4MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
F4INV = [0, 1, 3, 2]


def f4dot(u, v):
    return F4MUL[u[0]][v[0]] ^ F4MUL[u[1]][v[1]] ^ F4MUL[u[2]][v[2]]


def f4norm(v):
    nz = next(c for c in v if c)
    iv = F4INV[nz]
    return tuple(F4MUL[iv][c] for c in v)


def f4cross(u, v):
    return f4norm((F4MUL[u[1]][v[2]] ^ F4MUL[u[2]][v[1]],
                   F4MUL[u[2]][v[0]] ^ F4MUL[u[0]][v[2]],
                   F4MUL[u[0]][v[1]] ^ F4MUL[u[1]][v[0]]))


def f4rank(A):
    M = [list(r) for r in A]
    rk = 0
    for col in range(3):
        pr = next((r for r in range(rk, 3) if M[r][col]), None)
        if pr is None:
            continue
        M[rk], M[pr] = M[pr], M[rk]
        iv = F4INV[M[rk][col]]
        M[rk] = [F4MUL[iv][x] for x in M[rk]]
        for r in range(3):
            if r != rk and M[r][col]:
                fa = M[r][col]
                M[r] = [M[r][c] ^ F4MUL[fa][M[rk][c]] for c in range(3)]
        rk += 1
    return rk


def build_unital():
    allpts = sorted({f4norm(v) for v in product(range(4), repeat=3) if any(v)})
    U = [p for p in allpts if sum(1 for c in p if c) == 2]
    cube_ok = all((F4MUL[F4MUL[p[0]][p[0]]][p[0]] ^ F4MUL[F4MUL[p[1]][p[1]]][p[1]] ^ F4MUL[F4MUL[p[2]][p[2]]][p[2]]) == 0
                  for p in U)
    cube_ok = cube_ok and all((F4MUL[F4MUL[p[0]][p[0]]][p[0]] ^ F4MUL[F4MUL[p[1]][p[1]]][p[1]]
                               ^ F4MUL[F4MUL[p[2]][p[2]]][p[2]]) != 0 for p in allpts if p not in U)
    lines = allpts
    sec = [l for l in lines if sum(1 for p in U if f4dot(p, l) == 0) == 3]
    tan = [l for l in lines if sum(1 for p in U if f4dot(p, l) == 0) == 1]
    secsets = [frozenset(p for p in U if f4dot(p, l) == 0) for l in sec]
    classes = []
    used = set()
    for i in range(len(sec)):
        if i in used:
            continue
        cl = [i]
        for j in range(i + 1, len(sec)):
            if j not in used and all(secsets[c].isdisjoint(secsets[j]) for c in cl):
                cl.append(j)
        for c in cl:
            used.add(c)
        classes.append(cl)
    tris = []
    for cl in classes:
        l0, l1, l2 = (sec[c] for c in cl)
        tris.append([f4cross(l0, l1), f4cross(l1, l2), f4cross(l2, l0)])
    coll = []
    for combo in product(*tris):
        for l in lines:
            if all(f4dot(p, l) == 0 for p in combo):
                coll.append((combo, l, sum(1 for p in U if f4dot(p, l) == 0)))
    inf_pts, linf, _ = coll[0]
    pts13 = list(U) + list(inf_pts)
    lines13 = list(sec) + [linf]
    inc = set()
    for i in range(9):
        for j in range(12):
            if f4dot(pts13[i], lines13[j]) == 0:
                inc.add((i, j))
    for c in range(4):
        for j in classes[c]:
            inc.add((9 + c, j))
        inc.add((9 + c, 12))
    actual = {(i, j) for i in range(13) for j in range(13) if f4dot(pts13[i], lines13[j]) == 0}
    info = dict(allpts=allpts, U=U, sec=sec, tan=tan, classes=classes, tris=tris, coll=coll, cube_ok=cube_ok)
    return pts13, lines13, inc, actual, info


def pg23_obstructions(inc):
    """The 234 quadrangles of the abstract plane defined by 'inc' and their 702 oriented obstructions."""
    lines_pts = [frozenset(i for i in range(13) if (i, j) in inc) for j in range(13)]
    p2l = {}
    for li, lp in enumerate(lines_pts):
        for a, b in combinations(sorted(lp), 2):
            p2l[(a, b)] = p2l[(b, a)] = li
    quads = [Q for Q in combinations(range(13), 4) if all(len(set(Q) & lp) <= 2 for lp in lines_pts)]
    obs = []
    for A, B, C, D in quads:
        side_AB, side_CD, side_AC, side_BD, side_BC, side_AD = p2l[(A, B)], p2l[(C, D)], p2l[(A, C)], p2l[(B, D)], p2l[(B, C)], p2l[(A, D)]
        d = next(iter(lines_pts[side_AB] & lines_pts[side_CD]))
        e = next(iter(lines_pts[side_AC] & lines_pts[side_BD]))
        f = next(iter(lines_pts[side_BC] & lines_pts[side_AD]))
        for p1, p2, p3 in ((d, e, f), (d, f, e), (e, f, d)):
            T = p2l[(p1, p2)]
            req = [(A, side_AB), (B, side_AB), (d, side_AB), (A, side_AC), (C, side_AC), (e, side_AC), (B, side_BC), (C, side_BC), (f, side_BC),
                   (A, side_AD), (D, side_AD), (f, side_AD), (B, side_BD), (D, side_BD), (e, side_BD), (C, side_CD), (D, side_CD), (d, side_CD),
                   (p1, T), (p2, T)]
            obs.append((req, (p3, T)))
    return quads, obs


def unital_section():
    section("9. The Hermitian unital U(2) = AG(2,3) in PG(2,4) and the hitting-set bound")
    pts13, lines13, inc, actual, info = build_unital()
    check(info["cube_ok"] and len(info["U"]) == 9 and len(info["allpts"]) == 21,
          "U(2) = {X^3+Y^3+Z^3 = 0} consists of the 9 points with exactly two nonzero coordinates")
    check(len(info["sec"]) == 12 and len(info["tan"]) == 9 and len(info["classes"]) == 4,
          "12 secants (3 unital points each), 9 tangents, 4 parallel classes of 3 pairwise disjoint secants")
    # AG(2,3) structure: any two unital points on exactly one secant
    two_ok = all(sum(1 for l in info["sec"] if f4dot(a, l) == 0 and f4dot(b, l) == 0) == 1
                 for a, b in combinations(info["U"], 2))
    check(two_ok, "any two unital points lie on exactly one secant: (U, secants) is the affine plane AG(2,3)")
    check(all(len(set(t)) == 3 for t in info["tris"]) and len(info["coll"]) == 9 and {c[2] for c in info["coll"]} == {1},
          "each class spans a non-degenerate exterior triangle; of the 81 vertex choices exactly 9 are collinear, "
          "each on a tangent line")
    check(len(inc) == 52 and len(inc & actual) == 48 and len(inc - actual) == 4 and len(actual - inc) == 1,
          "the PG(2,3) model: 48 of 52 incidences realized, 4 broken, 1 false incidence")
    print("  points at infinity:", pts13[9:], " line at infinity (normal):", lines13[12])
    print("  broken:", sorted(inc - actual), " false:", sorted(actual - inc))
    check(len(set(pts13)) == 13 and len(set(lines13)) == 13, "the point map and the line map are injective")
    # the tables of the paper (omega = 2, omega^2 = 3): points p_0..p_12, line normals l_0..l_12,
    # the points of Pi on each line, and the four parallel classes
    paper_pts = [(0, 1, 1), (0, 1, 2), (0, 1, 3), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 2, 0), (1, 3, 0),
                 (1, 0, 0), (1, 2, 3), (1, 3, 1), (1, 1, 2)]
    paper_lines = [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 2, 3),
                   (1, 3, 1), (1, 3, 2), (1, 3, 3), (0, 1, 3)]
    paper_inc = [(6, 7, 8, 9), (3, 4, 5, 9), (0, 1, 2, 9), (0, 3, 6, 10), (2, 5, 6, 11), (1, 4, 6, 12), (1, 3, 8, 11),
                 (0, 5, 8, 12), (2, 4, 8, 10), (2, 3, 7, 12), (1, 5, 7, 10), (0, 4, 7, 11), (9, 10, 11, 12)]
    check(pts13 == paper_pts and lines13 == paper_lines
          and inc == {(i, j) for j, row in enumerate(paper_inc) for i in row}
          and sorted(sorted(c) for c in info["classes"]) == [[0, 1, 2], [3, 8, 10], [4, 6, 11], [5, 7, 9]],
          "points, lines, incidences of Pi and parallel classes agree with the tables of the paper")
    check(inc - actual == {(9, 2), (10, 10), (11, 6), (12, 5)} and actual - inc == {(1, 12)},
          "broken incidences (p9,l2), (p10,l10), (p11,l6), (p12,l5); false incidence (p1,l12)")
    # the abstract incidence structure 'inc' is a projective plane of order 3
    lines_pts = [frozenset(i for i in range(13) if (i, j) in inc) for j in range(13)]
    plane_ok = all(len(lp) == 4 for lp in lines_pts) and all(
        sum(1 for lp in lines_pts if a in lp and b in lp) == 1 for a, b in combinations(range(13), 2))
    check(plane_ok, "the completed incidence structure is a projective plane of order 3")
    quads, obs = pg23_obstructions(inc)
    hit_inc, hit_non = {}, {}
    for req, non in obs:
        for pr in req:
            hit_inc[pr] = hit_inc.get(pr, 0) + 1
        hit_non[non] = hit_non.get(non, 0) + 1
    check(len(quads) == 234 and len(obs) == 702 and set(hit_inc.values()) == {270} and len(hit_inc) == 52
          and set(hit_non.values()) == {6} and len(hit_non) == 117 and all(nn not in inc for nn in hit_non),
          "234 quadrangles, 702 oriented non-Fano obstructions; each flag in 270, each anti-flag in 6")
    b_, f_ = len(inc - actual), len(actual - inc)
    violated = sum(1 for req, non in obs if any(pr not in actual for pr in req) or non in actual)
    check(violated == 702 and 270 * b_ + 6 * f_ >= 702 and 270 * 2 < 702,
          "every obstruction is violated by the model; 270 b + 6 f >= 702 (here 270*4 + 6 = 1086); f = 0 forces b >= 3")
    # scores
    E_O = Fr(6)
    E_inc = Fr(sum(6 if pr in actual else 24 for pr in inc), 52)
    E_non = Fr(sum(6 if (i, j) in actual else 24 for i in range(13) for j in range(13) if (i, j) not in inc), 117)
    R = 2 * E_non * inv(5 * E_O + 3 * E_inc)
    check((E_inc, E_non, R) == (Fr(96, 13), Fr(310, 13), Fr(310, 339)), "E_O = 6, E_inc = 96/13, E_non = 310/13, R = 310/339")
    E_inc_ip = Fr(sum(3 if pr in actual else -6 for pr in inc), 52)
    E_non_ip = Fr(sum(3 if (i, j) in actual else -6 for i in range(13) for j in range(13) if (i, j) not in inc), 117)
    psi = 5 * E_O + 3 * E_inc - 2 * E_non
    check(psi == 7 * E_O - 6 * E_inc_ip + 4 * E_non_ip == Fr(58, 13), "Psi = 5E_O + 3E_inc - 2E_non = 7E_O - 6E_inc[,] + 4E_non[,] = 58/13")
    fp, fl = next(iter(actual - inc))
    bps = {p for p, _ in inc - actual}
    bls = {l for _, l in inc - actual}
    a = [Fr(22, 25) if i == fp else (Fr(37, 50) if i in bps else Fr(1)) for i in range(13)]
    b = [Fr(22, 25) if j == fl else (Fr(37, 50) if j in bls else Fr(1)) for j in range(13)]

    def d2(i, j):
        return 6 * (a[i] ** 2 + b[j] ** 2 + (-a[i] * b[j] if (i, j) in actual else 2 * a[i] * b[j]))

    EOs = Fr(6, 26) * (sum(x * x for x in a) + sum(y * y for y in b))
    Einc = Fr(1, 52) * sum(d2(i, j) for i, j in inc)
    Enon = Fr(1, 117) * sum(d2(i, j) for i in range(13) for j in range(13) if (i, j) not in inc)
    Rs = 2 * Enon * inv(5 * EOs + 3 * Einc)
    check(Rs == Fr(324112, 349167), "scaled witness (22/25 on the false pair, 37/50 on broken sites): R = 324112/349167")
    return pts13, lines13, inc, actual, info


def chart_section(pts13, lines13, inc, actual, info):
    section("10. The 236-site chart realized in M_3(F_4): chart moments 702/253")
    non = [(i, j) for i in range(13) for j in range(13) if (i, j) not in inc]
    frames = []
    for x in range(117):
        p1, l1 = non[x]
        for y in range(x + 1, 117):
            p2, l2 = non[y]
            if (p1, l2) in inc and (p2, l1) in inc:
                for z in range(y + 1, 117):
                    p3, l3 = non[z]
                    if (p1, l3) in inc and (p3, l1) in inc and (p2, l3) in inc and (p3, l2) in inc:
                        frames.append((x, y, z))
    check(len(frames) == 234, "117 anti-flags of PG(2,3), 234 frames (triangles with opposite sides)")
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    Z3 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
    mats = {}
    bad = None
    for idx, (pi, lj) in enumerate(non):
        v, w = pts13[pi], lines13[lj]
        dd = f4dot(v, w)
        if dd:
            iv = F4INV[dd]
            mats[idx] = tuple(tuple(F4MUL[F4MUL[v[r]][w[c]]][iv] for c in range(3)) for r in range(3))
        else:
            bad = idx
            mats[idx] = Z3
    nbad = sum(1 for f in frames if bad in f)
    check(bad is not None and nbad == 6, "exactly one anti-flag (the false incidence) is not realized; it lies in 6 frames")

    def add4(A, B):
        return tuple(tuple(x ^ y for x, y in zip(ra, rb)) for ra, rb in zip(A, B))

    def cube_sums(Pa, Pb, Pc):
        Qa, Qb, Qc = add4(I3, Pa), add4(I3, Pb), add4(I3, Pc)
        r1 = [(Z3, Pa), (Z3, Pb), (Z3, Pc), (Qa, I3), (Qb, I3), (Qc, I3),
              (Pa, Qb), (Pa, Qc), (Pb, Qa), (Pb, Qc), (Pc, Qa), (Pc, Qb)]
        r2 = [(Z3, Qa), (Z3, Qb), (Z3, Qc), (Pa, I3), (Pb, I3), (Pc, I3),
              (Pa, Pb), (Pa, Pc), (Pb, Pc), (Qa, Qb), (Qa, Qc), (Qb, Qc)]
        r3 = [(Z3, I3), (Pa, Qa), (Pb, Qb), (Pc, Qc)]
        return (sum(f4rank(add4(X, Y)) for X, Y in r1), sum(f4rank(add4(X, Y)) for X, Y in r2),
                sum(f4rank(add4(X, Y)) for X, Y in r3))

    base = [0, 0, 0]
    for f in frames:
        if bad not in f:
            s = cube_sums(*(mats[i] for i in f))
            base = [x + y for x, y in zip(base, s)]

    def moments(fill):
        s1, s2, s3 = base
        for f in frames:
            if bad in f:
                s = cube_sums(*((fill if i == bad else mats[i]) for i in f))
                s1, s2, s3 = s1 + s[0], s2 + s[1], s3 + s[2]
        return Fr(s1, 234 * 12), Fr(s2, 234 * 12), Fr(s3, 234 * 4)

    m0 = moments(Z3)
    ratio = m0[2] * inv(m0[0])
    check(m0 == (Fr(253, 234), Fr(467, 234), Fr(3)) and ratio == Fr(702, 253) and ratio < Fr(20, 7)
          and 16 * m0[0] - 4 * m0[1] - 3 * m0[2] == Fr(37, 117),
          "zero fill: chart moments (253/234, 467/234, 3), ratio 702/253 < 20/7, 16M1-4M2-3M3 = 37/117")
    p_false, l_false = pts13[non[bad][0]], lines13[non[bad][1]]
    cands, special = [Z3, I3], []
    for v in info["allpts"]:
        for w in info["allpts"]:
            dd = f4dot(v, w)
            if dd:
                ivv = F4INV[dd]
                Mx = tuple(tuple(F4MUL[F4MUL[v[r]][w[c]]][ivv] for c in range(3)) for r in range(3))
                cands.append(Mx)
                if v == p_false or w == l_false:
                    special.append(Mx)
    all_m = [moments(Mx) for Mx in cands]
    sp_m = [moments(Mx) for Mx in special]
    check(len(special) == 32 and all(m == (Fr(13, 12), Fr(2), Fr(3)) for m in sp_m)
          and 16 * Fr(13, 12) - 4 * 2 - 3 * 3 == Fr(1, 3) and Fr(3) * inv(Fr(13, 12)) == Fr(36, 13),
          "the 32 rank-one fills with image p_1 or kernel l_12: moments (13/12, 2, 3), ratio 36/13, 16M1-4M2-3M3 = 1/3")
    check(Fr(27747035, 10 ** 7) <= Fr(702, 253) < Fr(27747045, 10 ** 7)
          and Fr(2774703, 10 ** 6) < Fr(702, 253) < Fr(2774704, 10 ** 6),
          "702/253 = 2.7747035.. (rounds to 2.774704)")
    ratios = [m[2] * inv(m[0]) for m in all_m]
    best = max(ratios)
    check(len(cands) == 338 and best == Fr(702, 253) and [i for i, x in enumerate(ratios) if x == best] == [0],
          "among 338 fills (0, I, 336 rank-one idempotents of M_3(F_4)) the best ratio 702/253 is attained only by the zero fill")


def pav(slopes):
    blocks = [[s, 1] for s in slopes]
    i = 0
    while i < len(blocks) - 1:
        if blocks[i][0] * blocks[i + 1][1] < blocks[i + 1][0] * blocks[i][1]:
            blocks[i] = [blocks[i][0] + blocks[i + 1][0], blocks[i][1] + blocks[i + 1][1]]
            blocks.pop(i + 1)
            if i > 0:
                i -= 1
        else:
            i += 1
    out = []
    for val, cnt in blocks:
        out.extend([val * Fr(1, cnt)] * cnt)
    return out


KKT_COUNT = [0]


def pav_checked(g):
    """PAV output, certified to be the Euclidean projection onto {w1 >= w2 >= w3} by the KKT conditions."""
    iso = pav(g)
    res = [a - b for a, b in zip(g, iso)]
    ok = all(iso[i] >= iso[i + 1] for i in range(len(iso) - 1))
    ok = ok and sum(r * s for r, s in zip(res, iso)) == 0 and sum(res) == 0
    ok = ok and all(sum(res[:j]) <= 0 for j in range(1, len(res)))
    if not ok:
        print("FAIL: KKT certificate for PAV output")
        sys.exit(1)
    KKT_COUNT[0] += 1
    return iso


def pav_section(pts13, lines13, inc, actual, info):
    section("11. Pool-adjacent-violators: single-site one-level rigidity in F_4^3")
    allp = info["allpts"]
    # PAV = Euclidean projection onto the nonincreasing cone: brute-force cross-check on small vectors
    cone_ok = True
    for g in product(range(-3, 4), repeat=3):
        g = [Fr(x) for x in g]
        iso = pav(g)
        # optimality: iso nonincreasing, and <g - iso, iso> = 0, and <g - iso, w> <= 0 for generators w
        gens = [[1, 0, 0], [1, 1, 0], [1, 1, 1], [-1, -1, -1]]
        res = [a - b for a, b in zip(g, iso)]
        cone_ok = cone_ok and all(iso[i] >= iso[i + 1] for i in range(2))
        cone_ok = cone_ok and sum(r * s for r, s in zip(res, iso)) == 0
        cone_ok = cone_ok and all(sum(r * s for r, s in zip(res, w)) <= 0 for w in gens)
    check(cone_ok, "PAV output is the projection onto {w1 >= w2 >= w3} (KKT conditions, all g in [-3,3]^3)")
    coef = {}
    for i in range(13):
        for j in range(13):
            coef[(i, j)] = Fr(6, 52) if (i, j) in inc else Fr(-4, 117)

    def Lpt(p, U):   # U = ('pt', v) or ('ln', w) subspace of F_4^3, dim 1 or 2
        tot = Fr(0)
        for l in range(13):
            W = lines13[l]
            if U[0] == "pt":
                cap = 1 if f4dot(U[1], W) == 0 else 0
                tot += coef[(p, l)] * (cap - Fr(2, 3))
            else:
                cap = 2 if U[1] == W else 1
                tot += coef[(p, l)] * (cap - Fr(4, 3))
        return tot

    def Lln(l, U):
        tot = Fr(0)
        for p in range(13):
            v = pts13[p]
            if U[0] == "pt":
                cap = 1 if U[1] == v else 0
                tot += coef[(p, l)] * (cap - Fr(1, 3))
            else:
                cap = 1 if f4dot(v, U[1]) == 0 else 0
                tot += coef[(p, l)] * (cap - Fr(2, 3))
        return tot

    flags = [(v, w) for v in allp for w in allp if f4dot(v, w) == 0]
    check(len(flags) == 105, "105 complete flags (point in line) of F_4^3")
    concave = 0
    beating = 0
    p9 = []
    for p in range(13):
        s = Lpt(p, ("pt", pts13[p]))
        base = sum(x * x for x in pav_checked([s, -s * Fr(1, 2), -s * Fr(1, 2)]))
        best = base
        for v, w in flags:
            g = [Lpt(p, ("pt", v)), Lpt(p, ("ln", w)) - Lpt(p, ("pt", v)), -Lpt(p, ("ln", w))]
            if v == pts13[p]:
                if g[0] > g[1] > g[2]:
                    concave += 1
                if p == 9:
                    p9.append(tuple(g))
            best = max(best, sum(x * x for x in pav_checked(g)))
        if best > base:
            beating += 1
    for l in range(13):
        s2 = Lln(l, ("ln", lines13[l]))
        base = sum(x * x for x in pav_checked([s2 * Fr(1, 2), s2 * Fr(1, 2), -s2]))
        best = base
        for v, w in flags:
            g = [Lln(l, ("pt", v)), Lln(l, ("ln", w)) - Lln(l, ("pt", v)), -Lln(l, ("ln", w))]
            if w == lines13[l]:
                if g[0] > g[1] > g[2]:
                    concave += 1
            best = max(best, sum(x * x for x in pav_checked(g)))
        if best > base:
            beating += 1
    check(concave == 0, "0 of the 130 two-step refinements of current sites has strictly decreasing gains")
    check(beating == 0 and KKT_COUNT[0] == 2756,
          "0 of the 26 sites improves on its one-level flag over all 2,730 (site, complete flag) pairs "
          "(2,756 PAV outputs certified by KKT)")
    s1 = (Fr(19, 78), Fr(-14, 78), Fr(-5, 78))
    s2 = (Fr(19, 78), Fr(-23, 78), Fr(4, 78))
    check(len(p9) == 5 and p9.count(s1) == 3 and p9.count(s2) == 2,
          "point 9 (first point at infinity): gains (19,-14,-5)/78 on 3 refinements, (19,-23,4)/78 on 2")
    s9 = Lpt(9, ("pt", pts13[9]))
    check(s9 == Fr(19, 78) and all(pav_checked(list(g)) == [Fr(19, 78), Fr(-19, 156), Fr(-19, 156)] for g in (s1, s2))
          and pav_checked([s9, -s9 * Fr(1, 2), -s9 * Fr(1, 2)]) == [Fr(19, 78), Fr(-19, 156), Fr(-19, 156)],
          "point 9: s = 19/78, and PAV pools the last two gains of every refinement to (19, -19/2, -19/2)/78 = g-hat")


# ---------------------------------------------------------------------------
# 12-13. Tensor powers over F_3: Veronese non-Fano minor, bulk violations
# ---------------------------------------------------------------------------
def add3(u, v):
    a1, b1 = u
    a2, b2 = v
    z1 = ~(a1 | b1)
    z2 = ~(a2 | b2)
    return ((a1 & z2) | (z1 & a2) | (b1 & b2), (b1 & z2) | (z1 & b2) | (a1 & a2))


def sub3(u, v):
    return add3(u, (v[1], v[0]))


def rref3(rows):
    piv = {}
    for a, b in rows:
        while a | b:
            nz = a | b
            p = (nz & -nz).bit_length() - 1
            if (b >> p) & 1:
                a, b = b, a
            if p in piv:
                a, b = sub3((a, b), piv[p])
            else:
                piv[p] = (a, b)
                break
    return piv


def backsub3(piv):
    ps = sorted(piv, reverse=True)
    res = dict(piv)
    for p in ps:
        ra, rb = res[p]
        for q in ps:
            if q < p:
                qa, qb = res[q]
                if (qa >> p) & 1:
                    res[q] = sub3((qa, qb), (ra, rb))
                elif (qb >> p) & 1:
                    res[q] = add3((qa, qb), (ra, rb))
    return res


def perp3(piv, ncols):
    R = backsub3(piv)
    frees = [c for c in range(ncols) if c not in R]
    out = []
    for fc in frees:
        a, b = 1 << fc, 0
        for p, (ra, rb) in R.items():
            if (ra >> fc) & 1:
                b |= 1 << p
            elif (rb >> fc) & 1:
                a |= 1 << p
        out.append((a, b))
    return rref3(out)


def span3(p1, p2):
    return rref3(list(p1.values()) + list(p2.values()))


def inter3(p1, p2, ncols):
    if not p1 or not p2:
        return {}
    return perp3(span3(perp3(p1, ncols), perp3(p2, ncols)), ncols)


def vec3(vec):
    a = b = 0
    for i, x in enumerate(vec):
        xm = x % 3
        if xm == 1:
            a |= 1 << i
        elif xm == 2:
            b |= 1 << i
    return (a, b)


def tens_sub(sub_basis, m, min_hits):
    d = len(sub_basis)
    bas = [list(v) for v in sub_basis]
    for cand in ([1, 0, 0], [0, 1, 0], [0, 0, 1]):
        if len(bas) < 3 and len(rref3([vec3(x) for x in bas + [cand]])) > len(bas):
            bas.append(cand)
    rows = []
    for idxs in product(range(3), repeat=m):
        if sum(1 for ix in idxs if ix < d) >= min_hits:
            vec = [1]
            for ix in idxs:
                vec = [(x * y) % 3 for x in vec for y in bas[ix]]
            rows.append(vec3(vec))
    return rref3(rows)


def tensor_section():
    section("12. Veronese non-Fano minor in Sym^2(F_3^3)")
    V13 = [vec3(((x * x) % 3, (y * y) % 3, (z * z) % 3, (x * y) % 3, (x * z) % 3, (y * z) % 3)) for x, y, z in PTS3]
    check(len(rref3(V13)) == 6, "the 13 Veronese vectors v (x) v span Sym^2(F_3^3) (rank 6)")
    lines = {tuple(i for i in range(13) if dot3(PTS3[i], PTS3[j]) == 0) for j in range(13)}
    dep4 = {S for S in combinations(range(13), 4) if len(rref3([V13[i] for i in S])) < 4}
    check(dep4 == lines, "the dependent 4-subsets of the Veronese vectors are exactly the 13 lines of PG(2,3)")
    I3c = (0, 1, 4)
    S7 = (2, 5, 7, 8, 9, 11, 12)
    check([PTS3[i] for i in I3c] == [(0, 0, 1), (0, 1, 0), (1, 0, 0)], "contracted set = the three coordinate points")

    def rk_c(sub):
        return len(rref3([V13[i] for i in I3c] + [V13[i] for i in sub])) - 3

    coll = [T for T in combinations(S7, 3) if rk_c(T) == 2]
    simple = all(rk_c([x]) == 1 for x in S7) and all(rk_c([x, y]) == 2 for x, y in combinations(S7, 2))
    check(simple and rk_c(S7) == 3 and sorted(coll) == [(2, 8, 12), (2, 9, 11), (5, 8, 11), (5, 9, 12), (7, 8, 9), (7, 11, 12)]
          and rk_c((2, 5, 7)) == 3,
          "M/{coordinate points} restricted to 7 points is the non-Fano matroid F_7^- (6 lines, diagonal triple independent)")
    proj = {i: ((PTS3[i][0] * PTS3[i][1]) % 3, (PTS3[i][0] * PTS3[i][2]) % 3, (PTS3[i][1] * PTS3[i][2]) % 3) for i in S7}
    print("  minor represented by (xy, xz, yz):", [proj[i] for i in S7])
    # char-2 Fano argument: frame e1, e2, e3, e1+e2+e3 forces det of diagonal points = 2
    det = 0 * 0 + (-(1) * (0 * 0 - 1 * 1)) + (1 * (1 * 1 - 0 * 1))
    check(det == 2, "det[(0,1,1),(1,0,1),(1,1,0)] = 2: diagonal points dependent exactly in characteristic 2")

    section("13. Bulk violations of S_3 in S_1 + S_2 in (F_3^3)^(x m) and quotient washout")
    quad = [[(1, 0, 0)], [(0, 1, 0)], [(0, 0, 1)], [(1, 1, 1)]]
    Tb = [(1, 1, 0), (1, 0, 1)]
    expected = {
        (1, 1): (1, 2, 1, 2, 3, 1, [1]),
        (2, 1): (5, 8, 7, 9, 9, 0, None),
        (3, 2): (7, 14, 2, 4, 6, 2, [1, -1, 0]),
        (4, 2): (33, 60, 39, 66, 81, 15, [-1, -7, -17, -29]),
        (5, 2): (131, 212, 181, 242, 243, 1, None),
        (5, 3): (51, 102, 3, 6, 9, 3, None),
        (6, 3): (233, 446, 168, 296, 384, 88, [-1, -9, -23, -61, -110, -154]),
    }
    for (m, k), (eA, eAB, eS1, eS12, eS123, eV, eG) in expected.items():
        dim = 3 ** m
        A, B, C, D = [tens_sub(v, m, k) for v in quad]
        S1 = inter3(span3(A, B), span3(C, D), dim)
        S2 = inter3(span3(A, C), span3(B, D), dim)
        S3 = inter3(span3(B, C), span3(A, D), dim)
        S12 = span3(S1, S2)
        S123 = span3(S12, S3)
        got = (len(A), len(span3(A, B)), len(S1), len(S12), len(S123), len(S123) - len(S12))
        gaps = [] if eG is not None else None
        for s in (range(1, m + 1) if eG is not None else ()):
            Ts = tens_sub(Tb, m, s)
            f1 = len(S1) - len(inter3(S1, Ts, dim))
            f2 = len(S2) - len(inter3(S2, Ts, dim))
            f3 = len(S3) - len(inter3(S3, Ts, dim))
            gaps.append(f3 - f1 - f2)
        check(got == (eA, eAB, eS1, eS12, eS123, eV) and gaps == eG,
              "(m,k)=(%d,%d): dim A=%d, dim(S1+S2+S3)-dim(S1+S2) = %d = %s of 3^m; quotient gaps %s"
              % (m, k, eA, eV, str(Fr(eV, dim)), gaps))
    check(Fr(15, 81) == Fr(5, 27) and Fr(18515, 10 ** 5) <= Fr(15, 81) < Fr(18525, 10 ** 5)
          and Fr(12065, 10 ** 5) <= Fr(88, 729) < Fr(12075, 10 ** 5),
          "bulk violation fractions 15/81 = 18.518..% (rounds to 18.52%) and 88/729 = 12.071..% (rounds to 12.07%)")
    # char-3 tensor powers of graph subspaces attain M_3 = 3 M_1: E[(sum delta_i)^2] = m * 2j/6
    tp_ok = True
    for m in range(1, 5):
        vals = []
        for j in range(4):
            types = [(1, 1)] * (3 - j) + [(1, 0)] * j + [(0, 1)] * j + [(0, 0)] * (3 - j)
            tot = 0
            for combo in product(range(6), repeat=m):
                x = sum(types[c][0] for c in combo)
                y = sum(types[c][1] for c in combo)
                tot += (x - y) ** 2
            vals.append(tot)
        tp_ok = tp_ok and vals == [0, 2 * m * 6 ** (m - 1), 4 * m * 6 ** (m - 1), 6 * m * 6 ** (m - 1)]
    check(tp_ok, "m-fold tensor powers of graph subspaces in F_3^6: d^2 = 2 j m 6^(m-1) for rank j, so M_3 = 3 M_1 (m <= 4)")


# ---------------------------------------------------------------------------
# 14. Barriers: oblique sums, Brownian-bridge kernel
# ---------------------------------------------------------------------------
def barriers():
    section("14. Barrier computations: oblique sums and the Brownian-bridge kernel")
    ok = True
    for eps in (Fr(1, 10), Fr(1, 100), Fr(1, 10 ** 6), Fr(3, 7)):
        M1 = [[eps, 1], [0, 0]]
        M2 = [[0, 0], [1, eps]]
        S = [[M1[i][j] + M2[i][j] for j in range(2)] for i in range(2)]
        for Mx, roots in ((M1, (0, eps)), (M2, (0, eps)), (S, (eps - 1, eps + 1))):
            tr = Mx[0][0] + Mx[1][1]
            de = Mx[0][0] * Mx[1][1] - Mx[0][1] * Mx[1][0]
            ok = ok and tr == roots[0] + roots[1] and de == roots[0] * roots[1]
    check(ok, "[[e,1],[0,0]] and [[0,0],[1,e]] have spectrum {0,e}; their sum has spectrum {e-1, e+1}")

    def K(u, v):
        return min(u, v) - u * v

    ok = True
    profiles = [(2, -1, -1), (4, 1, -2, -3), (5, 2, 1, -1, -2, -5), (3, 3, 0, -2, -4), (7, 1, 1, 1, -4, -6)]
    for qv in profiles:
        for rv in profiles:
            if len(rv) != len(qv):
                continue
            n = len(qv)
            q_ = [Fr(x) for x in qv]
            r_ = [Fr(x) for x in rv]
            if sum(q_) != 0 or sum(r_) != 0:
                ok = False
                continue
            dq = [q_[j] - q_[j + 1] for j in range(n - 1)]
            dr = [r_[j] - r_[j + 1] for j in range(n - 1)]
            aligned = Fr(1, n) * sum(x * y for x, y in zip(q_, r_))
            opposed = Fr(1, n) * sum(q_[i] * r_[n - 1 - i] for i in range(n))
            bb_al = sum(K(Fr(a, n), Fr(b, n)) * dq[a - 1] * dr[b - 1] for a in range(1, n) for b in range(1, n))
            bb_op = -sum(K(Fr(a, n), 1 - Fr(b, n)) * dq[a - 1] * dr[b - 1] for a in range(1, n) for b in range(1, n))
            ok = ok and aligned == bb_al and opposed == bb_op
    check(ok, "(1/n) sum q_i r_i = sum K(a/n,b/n) dq_a dr_b and (1/n) sum q_i r_(n+1-i) = -sum K(a/n,1-b/n) dq_a dr_b")


def main():
    ast_self_check()
    spectrum_checks()
    certificates()
    frames_and_cubes()
    G, GF, F0 = stabiliser_and_inverse()
    wmin_search(F0)
    levels_configuration()
    quantitative()
    characters()
    pts13, lines13, inc, actual, info = unital_section()
    chart_section(pts13, lines13, inc, actual, info)
    pav_section(pts13, lines13, inc, actual, info)
    tensor_section()
    barriers()
    ms = (time.perf_counter_ns() - START_NS) // 1000000
    print("\nALL %d CHECKS PASSED in %d ms" % (NCHECK[0], ms))


if __name__ == "__main__":
    main()
