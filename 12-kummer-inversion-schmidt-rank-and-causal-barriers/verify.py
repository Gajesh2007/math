#!/usr/bin/env python3
"""Exact verification of the finite claims in the paper

  "Kummer Cubic-Tower Field Inversion, Exponential Operator-Schmidt Rank,
   Level-2 Super-Logarithmic Bounds, and Four Barriers to White-Box Causal
   Compilation".

Only exact integer, rational (fractions.Fraction), Boolean and finite-field
arithmetic is used.  Before anything else the script parses its own source
and asserts that it contains no floating-point literals, no float()/complex()
calls, no true-division operator and no imports beyond the standard modules
listed in ALLOWED_IMPORTS.

Usage:  python3 -B -W error verify.py
"""
import ast
import sys
import time
from fractions import Fraction
from itertools import combinations

ALLOWED_IMPORTS = {"ast", "sys", "time", "fractions", "itertools"}
FORBIDDEN_CALLS = {"float", "complex", "sqrt", "log", "log2", "exp", "perf_counter", "time"}
CHECKS = [0]


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)
    CHECKS[0] += 1


# ---------------------------------------------------------------------------
# [S0] self-audit: zero floats
# ---------------------------------------------------------------------------
def suite_self_audit():
    with open(__file__, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    n_float = n_call = n_div = 0
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            n_float += 1
        elif isinstance(node, ast.Call):
            f = node.func
            name = f.id if isinstance(f, ast.Name) else (f.attr if isinstance(f, ast.Attribute) else "")
            if name in FORBIDDEN_CALLS:
                n_call += 1
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            n_div += 1
        elif isinstance(node, ast.Import):
            bad += [a.name for a in node.names if a.name.split(".")[0] not in ALLOWED_IMPORTS]
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                bad.append(node.module)
    check(n_float == 0, "float literal found")
    check(n_call == 0, "floating-point call found")
    check(n_div == 0, "true division found")
    check(not bad, "unexpected import")
    return "0 float literals, 0 float()/complex() calls, 0 true divisions, stdlib imports only"


# ---------------------------------------------------------------------------
# utilities
# ---------------------------------------------------------------------------
def rank_gf2(vectors):
    pivots = {}
    r = 0
    for v in vectors:
        while v:
            h = v.bit_length() - 1
            p = pivots.get(h)
            if p is None:
                pivots[h] = v
                r += 1
                break
            v ^= p
    return r


class LCG:
    """Deterministic 64-bit linear congruential generator (reproducible samples)."""

    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def next(self):
        self.s = (6364136223846793005 * self.s + 1442695040888963407) & ((1 << 64) - 1)
        return self.s >> 33

    def below(self, k):
        return self.next() % k


def popcount(x):
    return x.bit_count()


def factorial(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


class Tower:
    """K_j = F_2[U]/(U^{2m} + U^m + 1), m = 3^j, n = 2m; elements are n-bit integers."""

    def __init__(self, j):
        self.j = j
        self.m = 3 ** j
        self.n = 2 * self.m
        self.mask = (1 << self.n) - 1

    def red(self, p):
        while p >> self.n:
            hi = p >> self.n
            p = (p & self.mask) ^ (hi << self.m) ^ hi
        return p

    def mul(self, a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            b >>= 1
        return self.red(r)

    def sq(self, a):
        return self.mul(a, a)

    def pow(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            e >>= 1
        return r

    def inv(self, a):
        return self.pow(a, (1 << self.n) - 2)  # maps 0 to 0


TOWERS = [Tower(j) for j in range(4)]


def split3(x, n):
    a = b = c = 0
    for i in range(n // 3):
        a |= ((x >> (3 * i)) & 1) << i
        b |= ((x >> (3 * i + 1)) & 1) << i
        c |= ((x >> (3 * i + 2)) & 1) << i
    return a, b, c


def join3(a, b, c, n):
    x = 0
    for i in range(n // 3):
        x |= ((a >> i) & 1) << (3 * i)
        x |= ((b >> i) & 1) << (3 * i + 1)
        x |= ((c >> i) & 1) << (3 * i + 2)
    return x


def mul_v(F, t):
    """Multiply t in K_{j-1} = F by V: one XOR gate (top coefficient folded into 0 and m')."""
    t <<= 1
    if t >> F.n:
        t = (t & F.mask) ^ (1 << F.m) ^ 1
    return t


def adjugate(x, j):
    F = TOWERS[j - 1]
    a, b, c = split3(x, TOWERS[j].n)
    y0 = F.sq(a) ^ mul_v(F, F.mul(b, c))
    y1 = mul_v(F, F.sq(c)) ^ F.mul(a, b)
    y2 = F.sq(b) ^ F.mul(a, c)
    w = F.mul(a, y0) ^ mul_v(F, F.mul(b, y2) ^ F.mul(c, y1))
    return a, b, c, y0, y1, y2, w


def kummer_inv(x, j):
    if j == 0:
        a, b = x & 1, (x >> 1) & 1
        return (a ^ b) | (b << 1)
    F = TOWERS[j - 1]
    _, _, _, y0, y1, y2, w = adjugate(x, j)
    iw = kummer_inv(w, j - 1)
    return join3(F.mul(iw, y0), F.mul(iw, y1), F.mul(iw, y2), TOWERS[j].n)


def kummer_b(x, z, j):
    if j == 0:
        y = kummer_inv(x, 0)
        return ((z & 1) & (y & 1)) ^ (((z >> 1) & 1) & ((y >> 1) & 1))
    F = TOWERS[j - 1]
    _, _, _, y0, y1, y2, w = adjugate(x, j)
    z0, z1, z2 = split3(z, TOWERS[j].n)
    zp = F.mul(z0, y0) ^ mul_v(F, F.mul(z1, y2) ^ F.mul(z2, y1))
    return kummer_b(w, zp, j - 1)


# ---------------------------------------------------------------------------
# [S1] cyclotomic tower, output functional, Frobenius costs (Section 2)
# ---------------------------------------------------------------------------
def suite_tower():
    for j in range(1, 26):
        check(pow(2, 2 * 3 ** (j - 1), 3 ** (j + 1)) == 1 + 3 ** j, "LTE congruence")
    for j in range(0, 12):
        mod = 3 ** (j + 1)
        check(pow(2, 2 * 3 ** j, mod) == 1, "2^(2*3^j) = 1")
        check(pow(2, 3 ** j, mod) != 1, "order not 3^j")
        if j >= 1:
            check(pow(2, 2 * 3 ** (j - 1), mod) != 1, "order not 2*3^(j-1)")
    for j in range(4):
        F = TOWERS[j]
        check(F.pow(2, 3 ** (j + 1)) == 1 and F.pow(2, 3 ** j) != 1, "U has order 3^(j+1)")
    # K_1 is a field: every nonzero element is invertible
    F1 = TOWERS[1]
    check(all(F1.mul(x, F1.inv(x)) == 1 for x in range(1, 64)), "K_1 field")
    # Rabin irreducibility test for Phi_j, j = 1, 2, 3
    for j in (1, 2, 3):
        F = TOWERS[j]
        xq = 2
        for _ in range(F.n):
            xq = F.sq(xq)
        check(xq == 2, "U^(2^n) = U")
        for p in (2, 3):
            e = F.n // p
            t = 2
            for _ in range(e):
                t = F.sq(t)
            check(poly_gcd(t ^ 2, (1 << F.n) | (1 << F.m) | 1) == 1, "Rabin gcd")
    # output functional and the map L (Lemma: output functional)
    rng = LCG(11)
    for j in range(4):
        F = TOWERS[j]
        m, n = F.m, F.n
        for t in range(6 * m):
            check((F.pow(2, t) & 1) == (1 if t % (3 * m) in (0, 2 * m) else 0), "ell(U^t)")
        for _ in range(40):
            y = rng.next() & F.mask
            v = [(F.mul(F.pow(2, e), y)) & 1 for e in range(n)]
            yb = [(y >> i) & 1 for i in range(n)]
            check(v[0] == yb[0], "L_0")
            for e in range(1, m + 1):
                check(v[e] == yb[2 * m - e], "L_e small")
            for e in range(m + 1, 2 * m):
                check(v[e] == yb[3 * m - e] ^ yb[2 * m - e], "L_e large")
            back = [0] * n
            xors = 0
            back[0] = v[0]
            for i in range(m, 2 * m):
                back[i] = v[2 * m - i]
            for i in range(1, m):
                back[i] = v[2 * m - i] ^ v[m - i]
                xors += 1
            check(back == yb and xors == m - 1, "L inverse with m-1 XOR gates")
    # Frobenius maps: <= n/2 XOR gates, depth 1, maximum exactly n/2 (j = 1..5)
    maxima = {}
    for j in range(1, 6):
        m = 3 ** j
        n = 2 * m
        best = 0
        for k in range(n):
            f = pow(2, k, 3 * m)
            rows = [0] * n
            for e in range(n):
                t = (e * f) % (3 * m)
                if t < 2 * m:
                    rows[t] ^= 1 << e
                else:
                    rows[t - m] ^= 1 << e
                    rows[t - 2 * m] ^= 1 << e
            weights = [popcount(r) for r in rows]
            check(all(1 <= wgt <= 2 for wgt in weights), "Frobenius depth 1")
            xor = sum(weights) - n
            check(xor <= m, "Frobenius cost <= n/2")
            if j <= 2:
                F = TOWERS[j]
                for e in range(n):
                    img = F.pow(1 << e, 1 << k)
                    col = 0
                    for s in range(n):
                        if (rows[s] >> e) & 1:
                            col |= 1 << s
                    check(img == col, "Frobenius matrix")
            best = max(best, xor)
        check(best == m, "Frobenius maximum n/2")
        maxima[n] = best
    return "LTE j<=25, Rabin j<=3, ell/L/L^-1 j<=3, Frobenius maxima " + str(maxima)


def poly_gcd(a, b):
    while b:
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


# ---------------------------------------------------------------------------
# [S2] Kummer norm/adjugate and exact self-reduction (Section 3)
# ---------------------------------------------------------------------------
def suite_kummer():
    rng = LCG(23)
    # base case K_0 = F_4
    F0 = TOWERS[0]
    for x in range(4):
        check(kummer_inv(x, 0) == F0.inv(x), "base case")
    for j in (1, 2, 3):
        F, E = TOWERS[j - 1], TOWERS[j]
        q = 1 << (E.n // 3)
        omega = E.pow(2, E.m)
        check(E.mul(omega, omega) ^ omega ^ 1 == 0, "omega^2+omega+1=0")
        check(split3(omega, E.n)[1] == 0 and split3(omega, E.n)[2] == 0, "omega in K_{j-1}")
        samples = range(1 << E.n) if j == 1 else [rng.next() & E.mask for _ in range(25 if j == 2 else 6)]
        samples = list(samples) + [0]
        for x in samples:
            a, b, c, y0, y1, y2, w = adjugate(x, j)
            ybar = join3(y0, y1, y2, E.n)
            sx = E.pow(x, q)
            s2x = E.pow(sx, q)
            # sigma(x) = a + omega b U + omega^2 c U^2
            ae, be, ce = join3(a, 0, 0, E.n), join3(b, 0, 0, E.n), join3(c, 0, 0, E.n)
            u = 2
            check(sx == ae ^ E.mul(E.mul(omega, be), u) ^ E.mul(E.mul(E.mul(omega, omega), ce), E.mul(u, u)),
                  "Galois action")
            check(E.mul(sx, s2x) == ybar, "adjugate = sigma(x) sigma^2(x)")
            check(E.mul(x, ybar) == join3(w, 0, 0, E.n), "x * ybar = w in K_{j-1}")
            v = 2  # V in K_{j-1}
            norm = (F.mul(F.sq(a), a) ^ F.mul(v, F.mul(F.sq(b), b))
                    ^ F.mul(F.mul(v, v), F.mul(F.sq(c), c)) ^ F.mul(v, F.mul(F.mul(a, b), c)))
            check(w == norm, "norm formula")
            check((w == 0) == (x == 0), "w = 0 iff x = 0")
            check(kummer_inv(x, j) == E.inv(x), "J(x) = J(w) * ybar")
        zs = [rng.next() & E.mask for _ in range(len(samples))]
        if j == 1:
            pairs = [(x, z) for x in range(64) for z in range(64)]
        else:
            pairs = list(zip(samples, zs))
        for x, z in pairs:
            check(kummer_b(x, z, j) == (E.mul(z, E.inv(x)) & 1), "B self-reduction")
    # cost recurrences (Theorem: cost of Kummer inversion), exact rationals
    models = {
        "n(log3 n + 1)": lambda i: (2 * 3 ** i) * (i + 1),
        "n^2": lambda i: (2 * 3 ** i) ** 2,
        "irregular": lambda i: (2 * 3 ** i) * (5 if i % 2 else 1),
        "n^(3/2)-ish": lambda i: (2 * 3 ** i) * (2 ** i),
    }
    for name, model in models.items():
        inv_cost = Fraction(1)
        b_cost = Fraction(4)
        for j in range(0, 31):
            nj = 2 * 3 ** j
            if j >= 1:
                mprev = model(j - 1)
                inv_cost += 9 * mprev + Fraction(13, 6) * nj + 3
                b_cost += 9 * mprev + Fraction(17, 6) * nj + 4
            mbar = nj * max(Fraction(model(i), 2 * 3 ** i) for i in range(j + 1))
            check(inv_cost <= Fraction(9, 2) * mbar + Fraction(13, 4) * nj + 3 * j + 1, "I bound " + name)
            check(Fraction(13, 4) * nj + 3 * j + 1 <= 4 * nj, "I bound tail")
            check(b_cost <= Fraction(9, 2) * mbar + Fraction(17, 4) * nj + 4 * j + 4, "B bound " + name)
            check(Fraction(17, 4) * nj + 4 * j + 4 <= 6 * nj or j == 0, "B bound tail")
    return "adjugate/norm/self-reduction on all of K_1 (64 x, 4096 pairs), samples in K_2, K_3; cost recurrences j<=30"


# ---------------------------------------------------------------------------
# [S3] Hua identity, exceptional set, transposition (Section 4)
# ---------------------------------------------------------------------------
def suite_hua():
    E = TOWERS[1]
    n = E.n
    J = [E.inv(x) for x in range(64)]
    sqrt = [E.pow(x, 1 << (n - 1)) for x in range(64)]
    check(all(E.sq(sqrt[x]) == x for x in range(64)), "square root")
    exceptional = wrong = agree_rest = 0
    for x in range(64):
        a = sqrt[x]
        for y in range(64):
            h = J[J[a ^ J[y]] ^ J[a]] ^ a
            exc = x == 0 or y == 0 or a == J[y]
            if exc:
                exceptional += 1
                if x == 0:
                    check(h == J[y], "H(0,y)=J(y)")
                elif y == 0:
                    check(h == a, "H(x,0)=a")
                else:
                    check(h == 0, "H=0 when a=1/y")
            if h != E.mul(x, y):
                wrong += 1
                check(exc, "wrong only on exceptional set")
            elif not exc:
                agree_rest += 1
            # corrected circuit of the theorem (flags and multiplexer)
            b = J[y]
            zx, zy, ze = int(x == 0), int(y == 0), int(a ^ b == 0)
            out = (b if ze else h) if (not zx and not zy) else 0
            check(out == E.mul(x, y), "Hua circuit computes xy")
    check(exceptional == 3 * 64 - 2 == 190 and wrong == 3 * 63 == 189 and agree_rest == 3906, "Hua counts")
    for j in range(0, 12):
        nj = 2 * 3 ** j
        check(Fraction(nj, 2) + 3 * nj + 3 * nj + 4 * nj + 1 <= 11 * nj, "Hua overhead <= 11n")
    # transposition lemma on random z-linear circuits (n = 4)
    rng = LCG(37)
    nv = 4
    for trial in range(60):
        xn = [("in", i) for i in range(nv)]
        for _ in range(rng.below(6)):
            xn.append(("g", rng.below(16), rng.below(len(xn)), rng.below(len(xn))))
        zn = [("in", i) for i in range(nv)]
        s_xor = s_and = 0
        for _ in range(3 + rng.below(9)):
            if rng.below(2):
                zn.append(("xor", rng.below(len(zn)), rng.below(len(zn))))
                s_xor += 1
            else:
                zn.append(("and", rng.below(len(xn)), rng.below(len(zn))))
                s_and += 1
        s_x = len(xn) - nv
        size = s_x + s_xor + s_and
        for xv in range(1 << nv):
            xval = []
            for node in xn:
                if node[0] == "in":
                    xval.append((xv >> node[1]) & 1)
                else:
                    _, op, p, r = node
                    xval.append((op >> (2 * xval[p] + xval[r])) & 1)
            # beta(x) by evaluation at unit vectors z = e_i
            beta = []
            for i in range(nv):
                zval = []
                for node in zn:
                    if node[0] == "in":
                        zval.append(int(node[1] == i))
                    elif node[0] == "xor":
                        zval.append(zval[node[1]] ^ zval[node[2]])
                    else:
                        zval.append(xval[node[1]] & zval[node[2]])
                beta.append(zval[-1])
            # transposed circuit: adjoints in reverse topological order
            adj = [0] * len(zn)
            adj[-1] = 1
            outdeg = [0] * len(zn)
            gates = 0
            for idx in range(len(zn) - 1, -1, -1):
                node = zn[idx]
                if node[0] == "xor":
                    for p in (node[1], node[2]):
                        adj[p] ^= adj[idx]
                        outdeg[p] += 1
                elif node[0] == "and":
                    adj[node[2]] ^= xval[node[1]] & adj[idx]
                    outdeg[node[2]] += 1
                    gates += 1
            gates += sum(d - 1 for d in outdeg if d >= 1)
            check([adj[i] for i in range(nv)] == beta, "transposed circuit computes beta")
            check(s_x + gates + 2 <= 2 * size + 2, "transposition size bound")
    # I(n_j) >= n_j: every nonzero functional of J is non-affine (on K_1 of degree n - 1 = 5)
    def anf_degree(tt, nvars):
        coef = list(tt)
        for i in range(nvars):
            step = 1 << i
            for v in range(1 << nvars):
                if v & step:
                    coef[v] ^= coef[v ^ step]
        return max([popcount(v) for v in range(1 << nvars) if coef[v]] + [-1])
    for lam in range(1, 64):
        tt = [popcount(J[v] & lam) & 1 for v in range(64)]
        check(anf_degree(tt, 6) == 5, "component of J has degree n - 1")
    coords = [tuple((J[v] >> e) & 1 for v in range(64)) for e in range(6)]
    check(len(set(coords)) == 6, "coordinates of J pairwise distinct")
    rng = LCG(43)
    for jj in (1, 2):
        Ej = TOWERS[jj]
        size = 1 << Ej.n
        if jj == 1:
            ts, as_ = list(range(size)), list(range(1, size))
        else:
            ts = [rng.below(size) for _ in range(12)]
            as_ = [1 + rng.below(size - 1) for _ in range(12)]
        for t in ts:
            q = Ej.mul(t, t) ^ t
            if t in (0, 1) or q ^ 1 == 0:
                continue
            st = Ej.mul(q ^ 1, Ej.inv(q))
            check(st != 0, "s_t nonzero")
            check(1 ^ Ej.inv(t) ^ Ej.inv(t ^ 1) == st, "1 + 1/t + 1/(1+t) = s_t")
            for a in as_:
                lhs = Ej.inv(a) ^ Ej.inv(Ej.mul(t, a)) ^ Ej.inv(Ej.mul(t ^ 1, a))
                check(lhs == Ej.mul(st, Ej.inv(a)), "second-derivative identity")
    # Karatsuba: M_F2(2d) <= 3 M_F2(d) + (8d - 4), and M_F2(d) >= 2d - 1
    def clmul(p, q):
        r = 0
        while q:
            if q & 1:
                r ^= p
            p <<= 1
            q >>= 1
        return r

    def overlap(lo1, hi1, lo2, hi2):
        return max(0, min(hi1, hi2) - max(lo1, lo2) + 1)

    rng = LCG(41)
    for d in range(1, 13):
        mask = (1 << d) - 1
        xors = d + d                                   # A0 + A1 and B0 + B1
        xors += 2 * (2 * d - 1)                        # Q = P2 + P0 + P1
        xors += overlap(0, 2 * d - 2, d, 3 * d - 2)    # P0 + X^d Q
        xors += overlap(d, 3 * d - 2, 2 * d, 4 * d - 2)  # ... + X^{2d} P1
        xors += overlap(0, 2 * d - 2, 2 * d, 4 * d - 2)  # disjoint
        check(xors == 8 * d - 4, "Karatsuba XOR count")
        for _ in range(20):
            a, b = rng.below(1 << (2 * d)), rng.below(1 << (2 * d))
            a0, a1, b0, b1 = a & mask, a >> d, b & mask, b >> d
            p0, p1 = clmul(a0, b0), clmul(a1, b1)
            q = clmul(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1
            check(p0 ^ (q << d) ^ (p1 << (2 * d)) == clmul(a, b), "Karatsuba identity")
        supports = [frozenset((i, k - i) for i in range(d) if 0 <= k - i < d) for k in range(2 * d - 1)]
        check(all(len(s) >= 1 for s in supports), "product coefficients are non-constant quadratics")
        check(sum(len(s) for s in supports) == len(frozenset().union(*supports)) == d * d,
              "product coefficients have disjoint supports")
        check(8 * d <= 8 * (2 * d - 1) and 3 + 8 <= 11, "M_F2(2d) <= 11 M_F2(d)")
    return ("190 exceptional pairs, 189 wrong, 3906 agree; corrected circuit = xy on 4096 pairs; "
            "63/63 components of J of degree 5; 60 random transpositions; Karatsuba count 8d-4 for d <= 12")


# ---------------------------------------------------------------------------
# [S4] Moebius maps, Montgomery batch inversion, multi-point Cauchy (Section 5)
# ---------------------------------------------------------------------------
class F16:
    @staticmethod
    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            b >>= 1
        for t in range(7, 3, -1):
            if (r >> t) & 1:
                r ^= 0b10011 << (t - 4)
        return r

    @staticmethod
    def inv(a):
        r = 1
        for _ in range(14):
            r = F16.mul(r, a)
        return r


def det_f16(mat):
    mat = [row[:] for row in mat]
    k = len(mat)
    det = 1
    for col in range(k):
        piv = next((r for r in range(col, k) if mat[r][col]), None)
        if piv is None:
            return 0
        mat[col], mat[piv] = mat[piv], mat[col]
        det = F16.mul(det, mat[col][col])
        ic = F16.inv(mat[col][col])
        for r in range(col + 1, k):
            if mat[r][col]:
                fct = F16.mul(mat[r][col], ic)
                mat[r] = [mat[r][t] ^ F16.mul(fct, mat[col][t]) for t in range(k)]
    return det


def suite_batch():
    E = TOWERS[1]
    rng = LCG(53)
    mul = E.mul

    def mat_std(A, B):
        return (mul(A[0], B[0]) ^ mul(A[1], B[2]), mul(A[0], B[1]) ^ mul(A[1], B[3]),
                mul(A[2], B[0]) ^ mul(A[3], B[2]), mul(A[2], B[1]) ^ mul(A[3], B[3]))

    def mat_strassen(A, B):
        a11, a12, a21, a22 = A
        b11, b12, b21, b22 = B
        m1 = mul(a11 ^ a22, b11 ^ b22)
        m2 = mul(a21 ^ a22, b11)
        m3 = mul(a11, b12 ^ b22)
        m4 = mul(a22, b21 ^ b11)
        m5 = mul(a11 ^ a12, b22)
        m6 = mul(a21 ^ a11, b11 ^ b12)
        m7 = mul(a12 ^ a22, b21 ^ b22)
        return (m1 ^ m4 ^ m5 ^ m7, m3 ^ m5, m2 ^ m4, m1 ^ m2 ^ m3 ^ m6)

    mats = []
    while len(mats) < 8:
        A = tuple(rng.below(64) for _ in range(4))
        if mul(A[0], A[3]) ^ mul(A[1], A[2]):
            mats.append(A)
    prod = (1, 0, 0, 1)
    for A in mats:
        check(mat_strassen(A, prod) == mat_std(A, prod), "Strassen product")
        prod = mat_strassen(A, prod)
    points = [(x, 1) for x in range(64)] + [(1, 0)]

    def normalize(p, q):
        return (mul(p, E.inv(q)), 0) if q else (1, 1)

    for p0, q0 in points:
        p, q = p0, q0
        for A in mats:
            p, q = mul(A[0], p) ^ mul(A[1], q), mul(A[2], p) ^ mul(A[3], q)
        pp, qq = mul(prod[0], p0) ^ mul(prod[1], q0), mul(prod[2], p0) ^ mul(prod[3], q0)
        check(normalize(p, q) == normalize(pp, qq), "Moebius composition on P^1")
        y_out, f_out = mul(pp, E.inv(qq)), int(qq == 0)
        check((y_out, f_out) == ((normalize(pp, qq)[0], 0) if qq else (0, 1)), "output encoding (y, f)")
    # Montgomery batch inversion: 3k-3 multiplications, zeros handled by masking
    for j, k in ((1, 16), (2, 10)):
        F = TOWERS[j]
        xs = [rng.next() & F.mask for _ in range(k)]
        xs[3] = 0
        count = [0]

        def m(a, b):
            count[0] += 1
            return F.mul(a, b)

        s = [x if x else 1 for x in xs]
        pref = [s[0]]
        for i in range(1, k):
            pref.append(m(pref[-1], s[i]))
        Q = F.inv(pref[-1])
        out = [0] * k
        for i in range(k - 1, 0, -1):
            out[i] = m(pref[i - 1], Q)
            Q = m(Q, s[i])
        out[0] = Q
        out = [o if x else 0 for o, x in zip(out, xs)]
        check(out == [F.inv(x) for x in xs] and count[0] == 3 * k - 3, "Montgomery")
    # multi-point Cauchy sums over F_16 by a subproduct tree (k = 8)
    def padd(P, Q):
        L = max(len(P), len(Q))
        return [(P[i] if i < len(P) else 0) ^ (Q[i] if i < len(Q) else 0) for i in range(L)]

    def pmul(P, Q):
        R = [0] * (len(P) + len(Q) - 1)
        for i, a in enumerate(P):
            for t, b in enumerate(Q):
                R[i + t] ^= F16.mul(a, b)
        return R

    def peval(P, x):
        r = 0
        for c in reversed(P):
            r = F16.mul(r, x) ^ c
        return r

    xs = list(range(8))
    zs = [rng.below(16) for _ in range(8)]
    ys = list(range(8, 16))
    level = [([z], [x, 1]) for x, z in zip(xs, zs)]
    while len(level) > 1:
        level = [(padd(pmul(PL, QR), pmul(PR, QL)), pmul(QL, QR))
                 for (PL, QL), (PR, QR) in zip(level[0::2], level[1::2])]
    P, Q = level[0]
    for y in ys:
        direct = 0
        for x, z in zip(xs, zs):
            direct ^= F16.mul(z, F16.inv(y ^ x))
        check(F16.mul(peval(P, y), F16.inv(peval(Q, y))) == direct, "Cauchy subproduct tree")
    # total nonsingularity of a 6x6 Cauchy matrix over F_16
    C = [[F16.inv((6 + l) ^ i) for i in range(6)] for l in range(6)]
    minors = 0
    for size in range(1, 7):
        for rows in combinations(range(6), size):
            for cols in combinations(range(6), size):
                check(det_f16([[C[r][c] for c in cols] for r in rows]) != 0, "Cauchy minor")
                minors += 1
    check(minors == 923, "923 minors")
    return "Strassen/Moebius on 65 points, Montgomery 45 and 27 multiplications, Cauchy tree k=8, 923/923 minors"


# ---------------------------------------------------------------------------
# [S5] operator-Schmidt census on F_64 and full column rank (Section 6)
# ---------------------------------------------------------------------------
E64 = TOWERS[1]
J64 = [E64.inv(x) for x in range(64)]
BAL = [c for c in combinations(range(6), 3) if 0 in c]
TWO = list(combinations(range(6), 2))


def spread(idx, pos):
    v = 0
    for k, p in enumerate(pos):
        if (idx >> k) & 1:
            v |= 1 << p
    return v


def schmidt(M, A):
    B = [i for i in range(6) if i not in A]
    SA = [spread(i, A) for i in range(1 << len(A))]
    SB = [spread(i, B) for i in range(1 << len(B))]
    rows = []
    for xa in SA:
        for ya in SA:
            r = 0
            col = 0
            for xb in SB:
                row_bits = M[xa | xb]
                for yb in SB:
                    if (row_bits >> (ya | yb)) & 1:
                        r |= 1 << col
                    col += 1
            rows.append(r)
    return rank_gf2(rows)


def mat_from(fn):
    return [sum(fn(x, y) << y for y in range(64)) for x in range(64)]


def mat_mul(M, N):
    out = []
    for x in range(64):
        r = 0
        row = M[x]
        for y in range(64):
            if (row >> y) & 1:
                r ^= N[y]
        out.append(r)
    return out


def transpose(M):
    return [sum(((M[x] >> y) & 1) << x for x in range(64)) for y in range(64)]


def dist4(x, y):
    return sum(1 for c in range(3) if ((x >> (2 * c)) & 3) != ((y >> (2 * c)) & 3))


def suite_census():
    mul = E64.mul
    ell = lambda v: v & 1
    T = mat_from(lambda x, y: ell(J64[x ^ y]))
    K = mat_from(lambda x, y: ell(J64[mul(x, y) ^ 1]))
    PJ = mat_from(lambda x, y: int(y == J64[x]))
    IB2 = mat_from(lambda x, y: int(dist4(x, y) in (0, 2)))
    BTW = mat_from(lambda x, y: int(dist4(x, y) == 2))
    # I + B_2 and the twist as sums over 2-sets F of tensor products
    for x in range(64):
        for y in range(64):
            s_ib = s_tw = 0
            for F in combinations(range(3), 2):
                same_out = all(((x >> (2 * c)) & 3) == ((y >> (2 * c)) & 3) for c in range(3) if c not in F)
                s_ib ^= int(same_out)
                diff_in = all(((x >> (2 * c)) & 3) != ((y >> (2 * c)) & 3) for c in F)
                s_tw ^= int(same_out and diff_in)
            check(s_ib == (IB2[x] >> y) & 1 and s_tw == (BTW[x] >> y) & 1, "twist tensor formulas")
    TK, KT = mat_mul(T, K), mat_mul(K, T)
    check(transpose(T) == T and transpose(K) == K and KT == transpose(TK) and TK != KT, "symmetry, TK != KT")
    check(mat_mul(T, T) == [0] * 64, "T^2 = 0")
    ops = {"I+B2": IB2, "Btw": BTW, "T": T, "PJ": PJ, "K": K, "TK": TK, "KT": KT}
    ranks = {k: rank_gf2(v) for k, v in ops.items()}
    check(ranks == {"I+B2": 8, "Btw": 64, "T": 32, "PJ": 64, "K": 48, "TK": 28, "KT": 28}, "F_2 ranks")
    expect = {  # (standard cut, balanced min, balanced max, 2|4 min, 2|4 max)
        "I+B2": (3, 3, 3, 2, 3), "Btw": (4, 4, 4, 2, 4), "T": (8, 6, 8, 3, 4),
        "PJ": (37, 29, 39, 14, 16), "K": (62, 60, 63, 16, 16), "TK": (63, 60, 64, 16, 16),
        "KT": (63, 60, 64, 16, 16),
    }
    table = {}
    for name, M in ops.items():
        bal = [schmidt(M, A) for A in BAL]
        two = [schmidt(M, A) for A in TWO]
        got = (bal[0], min(bal), max(bal), min(two), max(two))
        check(got == expect[name], "Schmidt census " + name)
        table[name] = got
        if name in ("I+B2", "Btw"):
            check(all(two[TWO.index(A)] == 2 for A in ((0, 1), (2, 3), (4, 5))), "coordinate cuts")
    kmin = min(schmidt(K, A) for A in BAL)
    check(kmin == 60 and kmin >= 20 * max(schmidt(IB2, A) for A in BAL), "20x over I + B_2")
    check(kmin >= 15 * max(schmidt(BTW, A) for A in BAL), "15x over the twist B^tw")
    check(mat_mul(BTW, BTW) == [1 << x for x in range(64)], "twist squares to I")
    # conventions: absolute trace; 0^{-1} := 1
    def tr(v):
        t, y = 0, v
        for _ in range(6):
            t ^= y
            y = E64.sq(y)
        check(t in (0, 1), "trace in F_2")
        return t

    Ttr = mat_from(lambda x, y: tr(J64[x ^ y]))
    Ktr = mat_from(lambda x, y: tr(J64[mul(x, y) ^ 1]))
    check(tr(1) == 0 and rank_gf2(Ttr) == 32 and rank_gf2(Ktr) == 32, "trace ranks")
    check(schmidt(Ttr, BAL[0]) == 6 and schmidt(Ktr, BAL[0]) == 60, "trace Schmidt ranks")
    J1 = [J64[x] if x else 1 for x in range(64)]
    T1 = mat_from(lambda x, y: ell(J1[x ^ y]))
    check(mat_mul(T1, T1) == [1 << x for x in range(64)], "T^2 = I under 0^{-1} := 1")
    check(all(((K[0] >> y) & 1) == 1 and ((K[y] >> 0) & 1) == 1 for y in range(64)), "border of K")
    # full column rank of (u_A, u_B) -> J(u_A + u_B) (Theorem: full column rank)
    rng = LCG(71)

    def col_rank(VA, VB):
        cols = []
        for ub in VB:
            c = 0
            for idx, ua in enumerate(VA):
                c |= J64[ua ^ ub] << (6 * idx)
            cols.append(c)
        return rank_gf2(cols)

    def span(basis):
        out = [0]
        for b in basis:
            out += [v ^ b for v in out]
        return out

    coord = 0
    for b in (1, 2, 3):
        for Bset in combinations(range(6), b):
            if b == 3 and 0 not in Bset:
                continue
            Aset = [i for i in range(6) if i not in Bset]
            r = col_rank(span([1 << i for i in Aset]), span([1 << i for i in Bset]))
            check(r == 1 << b, "coordinate full column rank")
            coord += 1 if b >= 2 else 0
    check(coord == 25, "25 coordinate cuts with b in {2,3}")
    for _ in range(30):
        while True:
            basis = [1 + rng.below(63) for _ in range(6)]
            if rank_gf2(basis) == 6:
                break
        b = 1 + rng.below(3)
        check(col_rank(span(basis[b:]), span(basis[:b])) == 1 << b, "random complement full column rank")
    # subspace polynomials are additive with nonzero linear coefficient
    for _ in range(20):
        dim = 1 + rng.below(3)
        V = span([1 + rng.below(63) for _ in range(dim)])
        if len(set(V)) != len(V):
            continue
        P = [1]
        for u in V:
            nxt = [0] * (len(P) + 1)
            for i, cf in enumerate(P):
                nxt[i + 1] ^= cf
                nxt[i] ^= mul(cf, u)
            P = nxt
        check(P[1] != 0 and all(P[d] == 0 for d in range(len(P)) if d not in (1, 2, 4, 8)), "subspace polynomial")
    return "census " + str(table) + "; 25 coordinate + 30 random full-column-rank cuts"


# ---------------------------------------------------------------------------
# [S6] fast group convolutions and the corrected accounting (Section 7)
# ---------------------------------------------------------------------------
def mat_mul_n(M, N, size):
    out = []
    for x in range(size):
        r = 0
        for y in range(size):
            if (M[x] >> y) & 1:
                r ^= N[y]
        out.append(r)
    return out


def fwht(u):
    u = list(u)
    ops = 0
    h = 1
    while h < len(u):
        for i in range(0, len(u), 2 * h):
            for t in range(i, i + h):
                a, b = u[t], u[t + h]
                u[t], u[t + h] = a + b, a - b
                ops += 2
        h *= 2
    return u, ops


def ilog2_floor(fr):
    """Largest integer k with 2^k <= fr, for a positive Fraction fr >= 1."""
    k = 0
    while Fraction(2 ** (k + 1)) <= fr:
        k += 1
    return k


def suite_convolution():
    mul = E64.mul
    rng = LCG(89)
    # squares of XOR-convolution kernels
    for _ in range(12):
        f = [rng.below(2) for _ in range(16)]
        Tm = [sum(f[x ^ y] << y for y in range(16)) for x in range(16)]
        par = sum(f) % 2
        check(mat_mul_n(Tm, Tm, 16) == [par << x for x in range(16)], "T^2 = |supp f| I")
    f64 = [J64[x] & 1 for x in range(64)]
    check(sum(f64) == 32, "|supp(ell o J)| = 2^(n-1)")
    T = [sum(f64[x ^ y] << y for y in range(64)) for x in range(64)]
    K = [sum((J64[mul(x, y) ^ 1] & 1) << y for y in range(64)) for x in range(64)]
    # multiplicative kernel as a cyclic convolution of length 63, g = U + 1
    g = 3
    check(E64.pow(g, 63) == 1 and E64.pow(g, 21) != 1 and E64.pow(g, 9) != 1, "g = U+1 has order 63")
    powg = [1]
    for _ in range(62):
        powg.append(mul(powg[-1], g))
    check(len(set(powg)) == 63, "discrete logarithm table")
    h = [J64[powg[c] ^ 1] & 1 for c in range(63)]
    ell1 = 1

    def k_conv(v):
        out = [0] * 64
        out[0] = ell1 & (sum(v) % 2)
        vt = [v[powg[(-b) % 63]] for b in range(63)]
        for a in range(63):
            s = ell1 & v[0]
            for b in range(63):
                s ^= h[(a - b) % 63] & vt[b]
            out[powg[a]] = s
        return out

    def apply(M, v):
        return [popcount(M[x] & sum(v[y] << y for y in range(64))) % 2 for x in range(64)]

    vecs = [[int(i == y) for i in range(64)] for y in range(64)] + [[rng.below(2) for _ in range(64)] for _ in range(6)]
    for v in vecs:
        check(k_conv(v) == apply(K, v), "K = cyclic convolution with border")
    # additive kernel via the integer Walsh-Hadamard transform
    Hf, ops = fwht(f64)
    check(ops == 384, "6 * 2^6 = 384 additions/subtractions")
    for v in vecs:
        Hv, _ = fwht(v)
        HH, _ = fwht([Hf[s] * Hv[s] for s in range(64)])
        Tv = apply(T, v)
        for x in range(64):
            check(HH[x] % 64 == 0 and 0 <= HH[x] <= 8 ** 6, "divisibility and range")
            check((HH[x] >> 6) & 1 == Tv[x], "T v = bit n of H(Hf . Hv)")
    # corrected accounting: ell = J / T_st^2 with T_st = log2 J (exact at J = 2^(2^s))
    for s in range(2, 7):
        e = 2 ** s
        Jv = 2 ** e
        tst = e
        ell = Fraction(Jv, e * e)
        lg = e - 2 * s
        check(ell == 2 ** lg, "ell is a power of two")
        lhs = tst * ell * lg
        check(lhs == Jv * (1 - Fraction(2 * s, e)), "T_st ell log ell = J(1 - 2 loglog J / log J)")
        check(tst * ell * ell == Fraction(Jv * Jv, e ** 3), "T_st ell^2 = J^2/(log J)^3")
        check(lhs * Fraction(e, Jv) == e - 2 * s, "ratio to J/log J is log J - 2 loglog J")
    check(all((2 ** (s + 1) - 2 * (s + 1)) > (2 ** s - 2 * s) for s in range(2, 40)), "ratio unbounded")
    # shrunk scales: T_st ell log ell <= sqrt(J) and T_st ell^2 <= sqrt(J)
    for e in range(8, 65, 4):
        half = 2 ** (e // 2)
        for tst in (1, 2, 4, 9, 16):
            bound = Fraction(half, tst * e)
            if bound >= 1:
                ell = 2 ** ilog2_floor(bound)
                check(tst * ell * ilog2_floor(Fraction(ell)) <= half, "shrunk K scale")
            sq = {1: 1, 4: 2, 9: 3, 16: 4}.get(tst)
            if sq:
                bound2 = Fraction(2 ** (e // 4), sq)
                if bound2 >= 1:
                    ell2 = 2 ** ilog2_floor(bound2)
                    check(tst * ell2 * ell2 <= half, "shrunk T scale")
    # the tensor twist I + B_2 by shared marginal sums: 144 + 36 + 128 = 308 <= 2PL = 384
    IB2 = mat_from(lambda x, y: int(dist4(x, y) in (0, 2)))

    def lattice(v):
        gates = 0
        S1 = {}
        for c in range(3):
            for x in range(64):
                if (x >> (2 * c)) & 3:
                    continue
                acc = v[x]
                for t in range(1, 4):
                    acc ^= v[x | (t << (2 * c))]
                    gates += 1
                S1[(c, x)] = acc
        S2 = {}
        for c, d in ((0, 1), (0, 2), (1, 2)):
            for x in range(64):
                if (x >> (2 * c)) & 3 or (x >> (2 * d)) & 3:
                    continue
                acc = S1[(c, x)]
                for t in range(1, 4):
                    acc ^= S1[(c, x | (t << (2 * d)))]
                    gates += 1
                S2[(c, d, x)] = acc
        out = []
        for x in range(64):
            terms = [S2[(c, d, x & ~((3 << (2 * c)) | (3 << (2 * d))))] for c, d in ((0, 1), (0, 2), (1, 2))]
            out.append(terms[0] ^ terms[1] ^ terms[2])
            gates += 2
        return out, gates

    for v in vecs:
        out, gates = lattice(v)
        check(out == apply(IB2, v) and gates == 308 and gates <= 2 * 64 * 3, "308-gate lattice")
    return "K as 63-cyclic convolution and T via integer FWHT on 64 unit + 6 random vectors; accounting identities; 308 <= 384"


# ---------------------------------------------------------------------------
# [S7] Level-2 subspace-flow inequalities (Section 8)
# ---------------------------------------------------------------------------
def partitions(t, maxpart):
    if t == 0:
        yield []
        return
    for p in range(min(t, maxpart), 0, -1):
        for rest in partitions(t - p, p):
            yield [p] + rest


def suite_level2():
    for D in range(2, 201):
        for a in range(1, D):
            check(4 * a * (D - a) >= max(4 - D, 0) ** 2, "(sqrt a + sqrt(D-a))^2 >= max(4, D)")
            check(a * (D - a) >= D - 1, "a(D-a) >= D-1")
            check(max(a, D - a) >= (D + 1) // 2, "max(dim, codim) >= ceil(D/2)")
    for a in range(0, 121):
        for b in range(0, 121):
            check(min(a, b) ** 2 <= a * b, "radial Lipschitz: (sqrt a - sqrt b)^2 <= |a - b|")
    rng = LCG(97)
    for _ in range(300):
        E = [rng.below(64) for _ in range(rng.below(5))]
        Fs = [rng.below(64) for _ in range(rng.below(5))]
        dE, dF, dS = rank_gf2(E), rank_gf2(Fs), rank_gf2(E + Fs)
        delta = dS - (dE + dF - dS)
        check(delta >= abs(dE - dF) and delta == 2 * dS - dE - dF, "subspace distance")
    count = 0
    for t in range(1, 31):
        for part in partitions(t, t):
            p2 = p4 = 1
            for y in part:
                p2 *= max(2, y)
                p4 *= max(4, y)
            check(p2 >= t and p4 >= t, "products dominate sums")
            count += 1
    for _ in range(400):
        xs = [Fraction(rng.below(200), 1 + rng.below(20)) for _ in range(1 + rng.below(6))]
        prod = Fraction(1)
        for x in xs:
            prod *= max(Fraction(2), x)
        check(prod >= sum(xs), "real version of the product lemma")
    R2 = [1] + [0] * 64
    R4 = [1] + [0] * 64
    for t in range(1, 65):
        R2[t] = min(max(2, y) * R2[t - y] for y in range(1, t + 1))
        R4[t] = min(max(4, y) * R4[t - y] for y in range(1, t + 1))
    check(all(R2[t] == t for t in range(2, 65)) and all(R4[t] == t for t in range(4, 65)), "exact DP minima")
    return str(count) + " partitions (t<=30), DP minima up to t=64, 300 random subspace pairs"


# ---------------------------------------------------------------------------
# [S8] XOR-invariant and GL_n-invariant potentials (Section 9)
# ---------------------------------------------------------------------------
def anf_of(tt, n):
    a = list(tt)
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                a[x] ^= a[x ^ bit]
    return a


def walsh(tt):
    w, _ = fwht([1 - 2 * b for b in tt])
    return w


def ip_tt(n):
    return [sum(((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1) for i in range(n // 2)) % 2 for x in range(1 << n)]


def polar_rank_of(tt, n):
    rows = []
    for i in range(n):
        r = 0
        for j in range(n):
            if i != j and tt[0] ^ tt[1 << i] ^ tt[1 << j] ^ tt[(1 << i) | (1 << j)]:
                r |= 1 << j
        rows.append(r)
    return rank_gf2(rows)


def suite_xor():
    rng = LCG(101)
    # Hessian product rule: exhaustive for n = 2, random for n = 3
    def d2(F, a, b, x):
        return ((F >> x) ^ (F >> (x ^ a)) ^ (F >> (x ^ b)) ^ (F >> (x ^ a ^ b))) & 1

    def d1(F, a, x):
        return ((F >> x) ^ (F >> (x ^ a))) & 1

    def rule(Fv, Gv, N):
        prod = Fv & Gv
        for a in range(N):
            for b in range(N):
                for x in range(N):
                    lhs = d2(prod, a, b, x)
                    fx, gx = (Fv >> x) & 1, (Gv >> x) & 1
                    rhs = ((gx ^ d1(Gv, a, x) ^ d1(Gv, b, x)) & d2(Fv, a, b, x)) \
                        ^ ((fx ^ d1(Fv, a, x) ^ d1(Fv, b, x)) & d2(Gv, a, b, x)) \
                        ^ (d2(Fv, a, b, x) & d2(Gv, a, b, x)) \
                        ^ (d1(Fv, a, x) & d1(Gv, b, x)) ^ (d1(Fv, b, x) & d1(Gv, a, x))
                    check(lhs == rhs, "Hessian product rule")

    for Fv in range(16):
        for Gv in range(16):
            rule(Fv, Gv, 4)
    for _ in range(8):
        rule(rng.below(256), rng.below(256), 8)
    # context propagation: F = C0 + (C0 + C1) g
    for c0 in range(2):
        for c1 in range(2):
            for g0 in range(2):
                for g1 in range(2):
                    f0, f1 = (c1 if g0 else c0), (c1 if g1 else c0)
                    check(f0 ^ f1 == (c0 ^ c1) & (g0 ^ g1), "context identity")
    # higher-order influences of AND of block parities
    def influence_counts(tt, n, k):
        res = {}
        N = 1 << n
        for T in combinations(range(n), k):
            masks = [sum(1 << T[i] for i in range(k) if (S >> i) & 1) for S in range(1 << k)]
            cnt = 0
            for x in range(N):
                v = 0
                for mk in masks:
                    v ^= tt[x ^ mk]
                cnt += v
            res[T] = cnt
        return res

    for n in (4, 6, 8, 10):
        h = n // 2
        lo = (1 << h) - 1
        tt = [(popcount(x & lo) & 1) & (popcount(x >> h) & 1) for x in range(1 << n)]
        res = influence_counts(tt, n, 2)
        check(all(c in (0, 1 << n) for c in res.values()), "I_T in {0,1}")
        check(sum(1 for c in res.values() if c) * 4 == n * n, "Psi_2 = n^2/4")
        check(4 * sum(1 for c in res.values() if c) > n * (n - 1), "Psi_2 > binom(n,2)/2")
        par = [popcount(x) & 1 for x in range(1 << n)]
        check(all(c == 0 for c in influence_counts(par, n, 2).values()), "Psi_2(PAR) = 0")
    for n in (6, 9):
        s = n // 3
        lo = (1 << s) - 1
        tt = [(popcount(x & lo) & 1) & (popcount((x >> s) & lo) & 1) & (popcount(x >> (2 * s)) & 1)
              for x in range(1 << n)]
        res = influence_counts(tt, n, 3)
        for T, c in res.items():
            transversal = sorted(v // s for v in T) == [0, 1, 2]
            check(c == ((1 << n) if transversal else 0), "Psi_3 structure")
        check(sum(1 for c in res.values() if c) == s ** 3, "Psi_3 = (n/3)^3")
    # XOR shield: exact expectations, threshold 549/550, e bounds
    def ratio(m):
        return Fraction(1, 2) * (1 - (1 - Fraction(1, m)) ** m) ** 2

    for m in range(1, 5):
        p = Fraction(1, m)
        tot = Fraction(0)
        for alive in range(1 << (2 * m)):
            k = popcount(alive)
            if (alive & ((1 << m) - 1)) and (alive >> m):
                tot += p ** k * (1 - p) ** (2 * m - k)
        check(tot == (1 - (1 - p) ** m) ** 2, "exact survival probability")
        check(tot * Fraction(1, 2) == ratio(m), "ratio formula with pL = 2R")
    e_low = sum(Fraction(1, factorial(k)) for k in range(7))
    check(e_low == Fraction(1957, 720) and e_low > Fraction(27, 10), "e > 1957/720 > 27/10")
    check(Fraction(289, 1458) > Fraction(1, 6), "289/1458 > 1/6")
    for m in range(1, 121):
        check((1 - Fraction(1, m)) ** m < Fraction(10, 27), "(1-1/m)^m < 10/27")
        check(ratio(m) > Fraction(289, 1458), "ratio > 289/1458")
        check(ratio(m + 1) < ratio(m), "ratio decreasing")
    check(ratio(549) > Fraction(1, 5) and ratio(550) <= Fraction(1, 5), "threshold 549/550")
    check(ratio(550) < ratio(549), "ratio decreasing at the threshold")
    # restricted XOR shields: polar rank 2|Z| (m = 2, R = 3, n = 12)
    m, R = 2, 3
    n = 2 * m * R

    def shield(x):
        v = 0
        for r in range(R):
            left = popcount((x >> (2 * m * r)) & ((1 << m) - 1)) & 1
            right = popcount((x >> (2 * m * r + m)) & ((1 << m) - 1)) & 1
            v ^= left & right
        return v

    for _ in range(25):
        alive = [i for i in range(n) if rng.below(2)]
        fixed = sum(rng.below(2) << i for i in range(n) if i not in alive)
        k = len(alive)
        tt = []
        for idx in range(1 << k):
            x = fixed
            for t, i in enumerate(alive):
                if (idx >> t) & 1:
                    x |= 1 << i
            tt.append(shield(x))
        A = anf_of(tt, k)
        check(all(popcount(mon) <= 2 for mon in range(1 << k) if A[mon]), "degree <= 2")
        Z = sum(1 for r in range(R)
                if any(2 * m * r <= i < 2 * m * r + m for i in alive)
                and any(2 * m * r + m <= i < 2 * m * (r + 1) for i in alive))
        check(polar_rank_of(tt, k) == 2 * Z, "polar rank 2|Z|")
    # U^2: bent inner product, minimum U^2 norm, polar rank n
    for n in (6, 8):
        tt = ip_tt(n)
        w = walsh(tt)
        check(all(abs(v) == 1 << (n // 2) for v in w), "IP bent")
        check(sum(Fraction(v, 1 << n) ** 4 for v in w) == Fraction(1, 1 << n), "U^2 norm^4 = 2^-n")
        check(polar_rank_of(tt, n) == n, "polar rank n")
    # Dickson witness for n = 6
    rows = [0b111101, 0b111110, 0b110100, 0b111000, 0b010000, 0b100000]
    check(rank_gf2(rows) == 6, "A invertible")
    ip6 = ip_tt(6)
    tt = []
    for x in range(64):
        y = sum((popcount(rows[r] & x) & 1) << r for r in range(6))
        tt.append(ip6[y])
    A = anf_of(tt, 6)
    support = [mon for mon in range(64) if A[mon]]
    check(sorted(support) == sorted([(1 << i) | (1 << j) for i, j in combinations(range(6), 2)] + [4, 8]),
          "IP_6(Ax) = e_2 + x_2 + x_3")
    # q_B(x, y) = sum B_ij x_i x_j + <x, y> all have polar rank 2k (k = 3, 4)
    for k in (3, 4):
        pairs = list(combinations(range(k), 2))
        seen = set()
        for bits in range(1 << len(pairs)):
            tt = []
            for z in range(1 << (2 * k)):
                xv, yv = z & ((1 << k) - 1), z >> k
                v = popcount(xv & yv) & 1
                for t, (i, j) in enumerate(pairs):
                    if (bits >> t) & 1:
                        v ^= ((xv >> i) & (xv >> j)) & 1
                tt.append(v)
            check(polar_rank_of(tt, 2 * k) == 2 * k, "q_B nondegenerate")
            seen.add(tuple(tt))
        check(len(seen) == 1 << len(pairs), "q_B pairwise distinct")
    for ell in range(1, 41):
        catalan = factorial(2 * (ell - 1)) // (factorial(ell - 1) * factorial(ell))
        check(catalan < 4 ** ell, "Catalan bound")
    for n in range(2, 101, 2):
        check(n * (n - 2) == 8 * ((n // 2) * (n // 2 - 1) // 2), "binom(n/2, 2) = n(n-2)/8")
    # e_2 recursion and its n log n formula
    e2 = [(popcount(x) * (popcount(x) - 1) // 2) % 2 for x in range(256)]
    for x in range(256):
        lo, hi = x & 15, x >> 4
        check(e2[x] == e2[lo] ^ e2[hi] ^ ((popcount(lo) & 1) & (popcount(hi) & 1)), "e_2 recursion")
    leaves = {2: 2}
    for r in range(2, 12):
        leaves[2 ** r] = 2 * leaves[2 ** (r - 1)] + 2 ** r
        check(leaves[2 ** r] == r * 2 ** r, "n log n leaves")
    # U^3 of GIP: determinant identity, 168 invertible matrices, 121/1024, max correlation 9/16
    invertible = 0
    for h1 in range(8):
        for h2 in range(8):
            for h3 in range(8):
                det = 0
                for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)):
                    hs = (h1, h2, h3)
                    det ^= ((hs[perm[0]] >> 0) & (hs[perm[1]] >> 1) & (hs[perm[2]] >> 2)) & 1
                invertible += det
                for x in range(8):
                    val = 0
                    for S in range(8):
                        y = x
                        for t, hv in enumerate((h1, h2, h3)):
                            if (S >> t) & 1:
                                y ^= hv
                        val ^= int(y == 7)
                    check(val == det, "third derivative = determinant")
    check(invertible == 168 and 1 - Fraction(2 * invertible, 512) == Fraction(11, 32), "11/32")
    gip = [int((x & 7) == 7) ^ int((x >> 3) == 7) for x in range(64)]
    u3 = Fraction(0)
    for a in range(64):
        da = [gip[x] ^ gip[x ^ a] for x in range(64)]
        u3 += sum(Fraction(v, 64) ** 4 for v in walsh(da))
    check(u3 * Fraction(1, 64) == Fraction(121, 1024) == Fraction(11, 32) ** 2, "U^3 norm^8 of GIP_6")
    gip_bits = sum(b << x for x, b in enumerate(gip))
    pair_tt = []
    for i, j in combinations(range(6), 2):
        pair_tt.append(sum(1 << x for x in range(64) if (x >> i) & 1 and (x >> j) & 1))
    lin_tt = [sum((popcount(s & x) & 1) << x for x in range(64)) for s in range(64)]
    best = 0
    cur = gip_bits
    prev = 0
    for step in range(1 << 15):
        gray = step ^ (step >> 1)
        if step:
            cur ^= pair_tt[(gray ^ prev).bit_length() - 1]
        prev = gray
        for L in lin_tt:
            best = max(best, abs(64 - 2 * popcount(cur ^ L)))
    check(Fraction(best, 64) == Fraction(9, 16), "max quadratic correlation 9/16")
    # Hessian and derivative spans of M_{2s,2}
    for s in (2, 4):
        n = 2 * s
        g = ip_tt(s)
        tt = [g[x & ((1 << s) - 1)] & g[x >> s] for x in range(1 << n)]
        hess = []
        for z in range(1 << n):
            v = 0
            pos = 0
            for i in range(n):
                for j in range(i + 1, n):
                    if tt[z] ^ tt[z ^ (1 << i)] ^ tt[z ^ (1 << j)] ^ tt[z ^ (1 << i) ^ (1 << j)]:
                        v |= 1 << pos
                    pos += 1
            hess.append(v)
        ders = [sum((tt[x] ^ tt[x ^ a]) << x for x in range(1 << n)) for a in range(1 << n)]
        check(rank_gf2(hess) == s * s + 2 and rank_gf2(ders) == (s + 1) * (s + 3), "spans of M_{2s,2}")
    # M_{12,3}: all 64 monomials with one variable per block lie in span{D_a f}
    g4 = ip_tt(4)
    f12 = [g4[x & 15] & g4[(x >> 4) & 15] & g4[x >> 8] for x in range(4096)]
    vecs = []
    for c0 in range(4):
        for c1 in range(4):
            for c2 in range(4):
                us = (1 << c0, 1 << (4 + c1), 1 << (8 + c2))
                shifts = []
                for Rm in range(8):
                    sh = 0
                    for r in range(3):
                        if (Rm >> r) & 1:
                            sh ^= us[r]
                    shifts.append(sh)
                comb = [f12[x] ^ f12[x ^ shifts[1]] ^ f12[x ^ shifts[2]] ^ f12[x ^ shifts[3]]
                        ^ f12[x ^ shifts[4]] ^ f12[x ^ shifts[5]] ^ f12[x ^ shifts[6]] ^ f12[x ^ shifts[7]]
                        for x in range(4096)]
                mates = (c0 ^ 1, 4 + (c1 ^ 1), 8 + (c2 ^ 1))
                mono = [((x >> mates[0]) & (x >> mates[1]) & (x >> mates[2])) & 1 for x in range(4096)]
                check(comb == mono, "sum of derivatives = monomial")
                vecs.append(sum(b << x for x, b in enumerate(mono)))
    check(rank_gf2(vecs) == 64, "64 independent monomials")
    # read-once separators and the read-twice formula T_1 + T_2
    for _ in range(25):
        nv = 9
        order = list(range(nv))
        for i in range(nv - 1, 0, -1):
            j = rng.below(i + 1)
            order[i], order[j] = order[j], order[i]
        nodes = [("leaf", v) for v in order]
        while len(nodes) > 1:
            i = rng.below(len(nodes) - 1)
            nodes[i:i + 2] = [("gate", rng.below(16), nodes[i], nodes[i + 1])]
        root = nodes[0]

        def leaves_of(nd):
            return [nd[1]] if nd[0] == "leaf" else leaves_of(nd[2]) + leaves_of(nd[3])

        def ev(nd, x):
            if nd[0] == "leaf":
                return (x >> nd[1]) & 1
            return (nd[1] >> (2 * ev(nd[2], x) + ev(nd[3], x))) & 1

        nd = root
        while len(leaves_of(nd)) * 3 > 2 * nv:
            left, right = nd[2], nd[3]
            nd = left if len(leaves_of(left)) >= len(leaves_of(right)) else right
        Aset = leaves_of(nd)
        check(nv <= 3 * len(Aset) <= 2 * nv, "separator size")
        Bset = [v for v in range(nv) if v not in Aset]
        rows_seen = set()
        for ia in range(1 << len(Aset)):
            xa = spread(ia, Aset)
            rows_seen.add(tuple(ev(root, xa | spread(ib, Bset)) for ib in range(1 << len(Bset))))
        check(len(rows_seen) <= 2, "read-once cut has <= 2 distinct rows")
    M1 = [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11)]
    M2 = [(0, 3, 6), (1, 4, 9), (2, 7, 10), (5, 8, 11)]
    check(all(sorted(sum(M, ())) == list(range(12)) for M in (M1, M2)), "two partitions into triples")
    mons = [sum(1 << v for v in e) for e in M1 + M2]

    def cut_stats(Aset, monos):
        Amask = sum(1 << i for i in Aset)
        groups = {}
        for mo in monos:
            groups[mo & Amask] = groups.get(mo & Amask, 0) ^ (1 << (mo & ~Amask))
        alist = [a for a in groups if groups[a]]
        rk = rank_gf2([groups[a] for a in alist])
        seen = set()
        for ia in range(1 << len(Aset)):
            xa = spread(ia, Aset)
            v = 0
            for a in alist:
                if a & xa == a:
                    v ^= groups[a]
            seen.add(v)
        return rk, len(seen)

    def brute(Aset, monos):
        Bset = [i for i in range(12) if i not in Aset]
        rws = []
        for ia in range(1 << len(Aset)):
            xa = spread(ia, Aset)
            r = 0
            for ib in range(1 << len(Bset)):
                x = xa | spread(ib, Bset)
                if sum(1 for mo in monos if x & mo == mo) % 2:
                    r |= 1 << ib
            rws.append(r)
        return rank_gf2(rws), len(set(rws))

    for Aset in [(0, 1, 2, 3, 4, 5), (0, 2, 4, 6, 8, 10), (0, 3, 5, 7, 9, 11), (1, 2, 3, 7), (0, 1, 2, 3, 4, 5, 6, 7)]:
        check(cut_stats(Aset, mons) == brute(Aset, mons), "coefficient method = brute force")
    minima = {}
    for size in range(4, 9):
        rks, nus = [], []
        for Aset in combinations(range(12), size):
            rk, nu = cut_stats(Aset, mons)
            rks.append(rk)
            nus.append(nu)
        minima[size] = (min(nus), min(rks))
    check(minima == {4: (10, 4), 5: (17, 6), 6: (23, 6), 7: (29, 6), 8: (16, 4)}, "read-twice cut minima")
    bal = [A for A in combinations(range(12), 6) if 0 in A]
    check(len(bal) == 462 and min(cut_stats(A, mons)[1] for A in bal) >= 23, "462 balanced cuts")
    t1 = [sum(1 << v for v in e) for e in M1]
    t2 = [sum(1 << v for v in e) for e in M2]
    check(cut_stats((0, 1, 2, 3, 4, 5), t1) == (2, 2) and cut_stats((0, 3, 6, 1, 4, 9), t2)[0] == 2, "T_i rank 2")
    return "Psi, shrinkage (549/550), bent/Dickson/q_B, U^3 = 121/1024, corr 9/16, spans 18/35/64, read-twice minima " + str(minima)


# ---------------------------------------------------------------------------
# [S9] the four walls (Section 10)
# ---------------------------------------------------------------------------
def cross_mask(Aset, n):
    Amask = sum(1 << i for i in Aset)
    Bmask = ((1 << n) - 1) ^ Amask
    return sum(1 << mon for mon in range(1 << n) if (mon & Amask) and (mon & Bmask))


def cut_rank(anfs, cm):
    return rank_gf2([a & cm for a in anfs])


def anf_int(tt, n):
    return sum(b << mon for mon, b in enumerate(anf_of(tt, n)))


def suite_walls():
    rng = LCG(131)
    # Wall 1(a): one gate raises all ten balanced cuts of F_2^6
    n = 6
    bit = [[(x >> i) & 1 for x in range(64)] for i in range(n)]
    W = [bit[i] for i in range(n)]
    p = bit[0]
    for i in range(1, n):
        p = [a ^ b for a, b in zip(p, bit[i])]
        W.append(p)
    u = p
    a1 = [a & b for a, b in zip(bit[0], bit[1])]
    a2 = [a & b for a, b in zip(bit[2], bit[3])]
    a3 = [a & b for a, b in zip(bit[4], bit[5])]
    s1 = [a ^ b for a, b in zip(a1, a2)]
    v = [a ^ b for a, b in zip(s1, a3)]
    W += [a1, a2, a3, s1, v]
    check(len(W) == n + 10, "ten gates before g")
    g = [a & b for a, b in zip(u, v)]
    anfs = [anf_int(t, n) for t in W]
    ag = anf_int(g, n)
    for Aset in [c for c in combinations(range(6), 3) if 0 in c]:
        cm = cross_mask(Aset, n)
        check(cut_rank(anfs + [ag], cm) == cut_rank(anfs, cm) + 1, "simultaneous increment (F_2^6)")
    # Wall 1(b): e_1 * e_2 = e_3 raises every cut, n = 3..9
    for n in range(3, 10):
        N = 1 << n
        bit = [[(x >> i) & 1 for x in range(N)] for i in range(n)]
        W = [bit[i] for i in range(n)]
        p = bit[0]
        q = None
        for k in range(1, n):
            ak = [a & b for a, b in zip(bit[k], p)]
            W.append(ak)
            q = ak if q is None else [a ^ b for a, b in zip(q, ak)]
            if k >= 2:
                W.append(q)
            p = [a ^ b for a, b in zip(p, bit[k])]
            W.append(p)
        check(q == [(popcount(x) * (popcount(x) - 1) // 2) % 2 for x in range(N)], "q_n = e_2")
        g = [a & b for a, b in zip(p, q)]
        e3 = [(popcount(x) * (popcount(x) - 1) * (popcount(x) - 2) // 6) % 2 for x in range(N)]
        check(g == e3, "e_1 e_2 = e_3")
        anfs = [anf_int(t, n) for t in W]
        check(all(popcount(mon) <= 2 for a in anfs for mon in range(N) if (a >> mon) & 1), "prefix degree <= 2")
        ag = anf_int(g, n)
        cuts = 0
        for r in range(1, n):
            for Aset in combinations(range(n), r):
                if 0 not in Aset:
                    continue
                cm = cross_mask(Aset, n)
                check(cut_rank(anfs + [ag], cm) == cut_rank(anfs, cm) + 1, "increment on every cut")
                cuts += 1
        check(cuts == 2 ** (n - 1) - 1, "number of cuts")
    # Lemma (sparse expanders): exact certificate, e < 3, and an explicit instance for n = 12
    check(2 ** 16 * 48 ** 3 * 5 ** 45 < 9 ** 45, "union-bound certificate")
    e_up = sum(Fraction(1, factorial(k)) for k in range(13)) + Fraction(2, factorial(13))
    check(e_up < 3, "e < 3")
    for n in range(7, 200):
        check(3 * n <= n * (n - 1) // 2 and 2 * n * n * 2 > 4 * n * (n - 1), "edge budget and crossing fraction")
    n = 12
    while True:
        edges = set()
        while len(edges) < 3 * n:
            a, b = rng.below(n), rng.below(n)
            if a != b:
                edges.add((min(a, b), max(a, b)))
        edges = sorted(edges)
        worst = min(sum(1 for a, b in edges if ((Am >> a) ^ (Am >> b)) & 1)
                    for Am in range(1 << n) if 4 <= popcount(Am) <= 8)
        if 16 * worst >= 3 * n:
            break
    # Wall 2: separator padding (gate count, cancellation) and depth-one saturation
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    odd = [i for i in range(n) if deg[i] % 2]
    xor_all = 0
    for a, b in edges:
        xor_all ^= (1 << a) | (1 << b)
    check(xor_all == sum(1 << i for i in odd), "XOR of edge gates = odd-degree parity, so d = 0")
    padding = 3 * n + (3 * n - 1) + max(len(odd) - 1, 0) + 2
    check(padding <= 7 * n, "padding <= 7n gates")
    n2 = 6
    N2 = 1 << (2 * n2)
    gates = []
    for i in range(n2):
        gates.append([((x >> i) & 1) & (1 - ((x >> (n2 + i)) & 1)) for x in range(N2)])
    cm = cross_mask(list(range(n2)), 2 * n2)
    check(cut_rank([anf_int(t, 2 * n2) for t in gates], cm) == n2, "depth-one saturation rank n")
    image = {sum(gates[i][x] << i for i in range(n2)) for x in range(1 << n2)}
    check(len(image) == 64, "onto F_2^6 (z = 0)")
    # Wall 3: AND-layer cut rank = crossing edges on every balanced cut
    for Am in range(1 << n):
        if not 4 <= popcount(Am) <= 8:
            continue
        crossing = [(a, b) for a, b in edges if ((Am >> a) ^ (Am >> b)) & 1]
        vecs = []
        for a, b in edges:
            mon = (1 << a) | (1 << b)
            if (mon & Am) and (mon & ~Am):
                vecs.append(1 << mon)
        check(rank_gf2(vecs) == len(crossing) and 16 * len(crossing) >= 3 * n, "AND-layer cut rank")
    check(2 * 3 * n + 2 * (3 * n - 1) + 2 == 12 * n, "12n spoofing gates")
    # Wall 3: control-projection spoofing (q = 4, k = 2)
    banks = ["11011101", "101111101101", "1110110111101011", "11110111011110111011"]
    X = [[int(ch) for ch in bk] for bk in banks]

    def target(y0, y1):
        tot = 0
        for a0 in range(4):
            for a1 in range(4):
                if (y0 >> a0) & 1 and (y1 >> a1) & 1:
                    pr = 1
                    for i in range(1, 5):
                        pr &= X[i - 1][a0 + i * a1]
                    tot ^= pr
        return tot

    def alpha(y):
        r = 0
        for c in range(4):
            if (y >> c) & 1:
                r ^= c + 1
        return r

    def spoof(y0, y1):
        d0, d1 = alpha(y0), alpha(y1)
        if not (1 <= d0 <= 4 and 1 <= d1 <= 4):
            return 0
        a0, a1 = d0 - 1, d1 - 1
        P = X[0][a0 + a1] & X[1][a0 + 2 * a1]
        Q = X[2][a0 + 3 * a1] & X[3][a0 + 4 * a1]
        return P & Q

    check(all(alpha(1 << c) == c + 1 for c in range(4)), "alpha(e_c) distinct and nonzero")
    agree = sum(1 for a0 in range(4) for a1 in range(4) if target(1 << a0, 1 << a1) == spoof(1 << a0, 1 << a1))
    disagree = sum(1 for y0 in range(16) for y1 in range(16) if target(y0, y1) != spoof(y0, y1))
    check(agree == 16 and disagree == 108, "16/16 agreement, 108/256 disagreements")
    for a0 in range(4):
        for a1 in range(4):
            def kappa(fn):
                return fn(0, 0) ^ fn(1 << a0, 0) ^ fn(0, 1 << a1) ^ fn(1 << a0, 1 << a1)
            check(kappa(target) == kappa(spoof), "equal control projections")
    # Wall 3: exterior-price ceiling (Cauchy-Schwarz) and the F_16 hub example
    for _ in range(200):
        ds = [Fraction(rng.below(50), 1 + rng.below(9)) for _ in range(2 + 2 * rng.below(6))]
        check(sum(ds) ** 2 <= len(ds) * sum(d * d for d in ds), "Cauchy-Schwarz")
    sq_dists = []
    for x in range(16):
        sq_dists.append(sum((Fraction((x >> i) & 1) - Fraction(1, 2)) ** 2 for i in range(4)))
    check(all(d == 1 for d in sq_dists), "every vertex at distance 1 from the hub")
    Nh = 16
    v = Fraction(sum(sq_dists) * 2, 2 * Nh)
    hub_cost = 2 * Nh  # 16 inputs and 16 outputs, each at distance 1
    check(v == 1 and hub_cost == 32 and hub_cost == 2 * Nh * 1 and hub_cost <= 2 * Nh * 2, "hub 32 <= 64")
    # Wall 4: the identity has full rank and no gates; charge ratio sqrt(k delta) >= 8 when k delta >= 64
    for P in (1, 8, 64):
        check(rank_gf2([1 << i for i in range(P)]) == P, "identity has full rank")
    for k in (16, 64, 256):
        for d in (4, 16, 64):
            check(k * d >= 64, "charge ratio at least 8")
    return "10/10 and all-cut increments (n<=9), certificate 2^16*48^3*5^45 < 9^45, explicit n=12 expander, padding, spoofing 16/16 & 108/256, hub 32<=64"


# ---------------------------------------------------------------------------
def main():
    t0 = time.perf_counter_ns()
    suites = [
        ("S0", "self-audit (zero floats)", suite_self_audit),
        ("S1", "cubic tower, output functional, Frobenius", suite_tower),
        ("S2", "Kummer norm, adjugate, self-reduction, costs", suite_kummer),
        ("S3", "Hua identity and transposition", suite_hua),
        ("S4", "Moebius, Montgomery, Cauchy", suite_batch),
        ("S5", "operator-Schmidt census and full column rank", suite_census),
        ("S6", "fast convolutions and corrected accounting", suite_convolution),
        ("S7", "Level-2 inequalities", suite_level2),
        ("S8", "XOR-invariant and GL_n-invariant potentials", suite_xor),
        ("S9", "four walls", suite_walls),
    ]
    for tag, title, fn in suites:
        info = fn()
        print("[" + tag + "] PASS  " + title + ": " + info)
    ms = (time.perf_counter_ns() - t0) // 1000000
    print("ALL " + str(len(suites)) + " SUITES PASSED; " + str(CHECKS[0]) + " exact checks; " + str(ms) + " ms")
    return 0


if __name__ == "__main__":
    sys.exit(main())
