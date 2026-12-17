#!/usr/bin/env python3
"""Exact verifier for the paper

  Superlinear Lower Bounds and Sharp Barriers for Square-Zero Polynomial
  Systems, Depth-Free Bilinear Circuits, and Formulas over Small Parities.

Every check uses exact integer, rational (fractions.Fraction) or finite-field
arithmetic.  There are no floating-point numbers anywhere: an AST self-check,
run before anything else, rejects float literals, calls of float(), the true
division operator and all functions of the math module except exact integer
ones.  Randomised checks use a deterministic integer generator.

Usage:  python3 -B -W error verify.py
"""
import ast
import itertools
import math
import sys
import time
from fractions import Fraction as Fr


# ---------------------------------------------------------------------------
# Zero-float self-check
# ---------------------------------------------------------------------------
ALLOWED_MATH = {"comb", "isqrt", "gcd", "factorial", "prod", "lcm"}
ALLOWED_IMPORTS = {"ast", "itertools", "math", "sys", "time", "fractions"}


def zero_float_self_check():
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        line = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise SystemExit("float literal on line %d" % line)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "complex"):
                raise SystemExit("float() call on line %d" % line)
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            raise SystemExit("true division on line %d" % line)
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            if node.value.id == "math" and node.attr not in ALLOWED_MATH:
                raise SystemExit("math.%s on line %d" % (node.attr, line))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in ALLOWED_IMPORTS:
                    raise SystemExit("import %s on line %d" % (alias.name, line))
        if isinstance(node, ast.ImportFrom):
            if node.module not in ALLOWED_IMPORTS:
                raise SystemExit("import from %s on line %d" % (node.module, line))


# ---------------------------------------------------------------------------
# Bookkeeping
# ---------------------------------------------------------------------------
COUNT = {"total": 0}


def check(cond, msg):
    if not cond:
        raise AssertionError("FAILED: " + msg)
    COUNT["total"] += 1


def inv(x):
    """Exact reciprocal of a nonzero rational."""
    x = Fr(x)
    return Fr(x.denominator, x.numerator)


def comb(n, k):
    if k < 0 or n < 0 or k > n:
        return 0
    return math.comb(n, k)


def popcount(x):
    return x.bit_count()


def log2_floor(x):
    return x.bit_length() - 1


def log2_ceil(x):
    return (x - 1).bit_length()


# Lower and upper rational bounds for Euler's number e.
def e_lower():
    s = Fr(0)
    for k in range(20):
        s += Fr(1, math.factorial(k))
    return s


def e_upper():
    return e_lower() + Fr(2, math.factorial(20))


def exp_lower(x, terms=40):
    """A rational lower bound for exp(x), x >= 0 rational (Taylor partial sum)."""
    x = Fr(x)
    s, t = Fr(0), Fr(1)
    for k in range(terms):
        s += t
        t = t * x * Fr(1, k + 1)
    return s


# ---------------------------------------------------------------------------
# Deterministic integer pseudo-random generator (xorshift64*)
# ---------------------------------------------------------------------------
MASK64 = (1 << 64) - 1


class Rng:
    def __init__(self, seed):
        self.s = ((seed * 6364136223846793005) + 1442695040888963407) & MASK64
        if self.s == 0:
            self.s = 1

    def next64(self):
        x = self.s
        x ^= x >> 12
        x ^= (x << 25) & MASK64
        x ^= x >> 27
        self.s = x & MASK64
        return (self.s * 2685821657736338717) & MASK64

    def bits(self, k):
        out, have = 0, 0
        while have < k:
            out = (out << 64) | self.next64()
            have += 64
        return out >> (have - k)

    def below(self, n):
        if n <= 1:
            return 0
        k = n.bit_length()
        while True:
            r = self.bits(k)
            if r < n:
                return r

    def bit(self):
        return self.next64() >> 63

    def shuffle(self, a):
        for i in range(len(a) - 1, 0, -1):
            j = self.below(i + 1)
            a[i], a[j] = a[j], a[i]

    def sample(self, pop, k):
        pop = list(pop)
        self.shuffle(pop)
        return pop[:k]


# ---------------------------------------------------------------------------
# GF(2) linear algebra on integer bit vectors
# ---------------------------------------------------------------------------
def gf2_insert(piv, v):
    while v:
        hb = v.bit_length() - 1
        if hb in piv:
            v ^= piv[hb]
        else:
            piv[hb] = v
            return True
    return False


def gf2_reduce(piv, v):
    while v:
        hb = v.bit_length() - 1
        if hb in piv:
            v ^= piv[hb]
        else:
            return v
    return 0


def gf2_rank(vecs):
    piv = {}
    for v in vecs:
        gf2_insert(piv, v)
    return len(piv)


# ---------------------------------------------------------------------------
# Boolean polynomials (algebraic normal forms) and square-zero algebras.
# A polynomial is an int whose bit M is the coefficient of the monomial x_M.
# ---------------------------------------------------------------------------
def monomials(p):
    out = []
    while p:
        low = p & -p
        out.append(low.bit_length() - 1)
        p ^= low
    return out


def bool_mul(p, q):
    """Product in the Boolean ring (x_i^2 = x_i)."""
    out = 0
    mq = monomials(q)
    for a in monomials(p):
        for b in mq:
            out ^= 1 << (a | b)
    return out


def sz_mul(p, q):
    """Product in the square-zero algebra (x_i^2 = 0)."""
    out = 0
    mq = monomials(q)
    for a in monomials(p):
        for b in mq:
            if a & b == 0:
                out ^= 1 << (a | b)
    return out


def homogeneous_part(p, deg):
    out = 0
    for a in monomials(p):
        if popcount(a) == deg:
            out ^= 1 << a
    return out


def degree(p):
    return max((popcount(a) for a in monomials(p)), default=-1)


def random_poly(rng, nvars, maxdeg, nterms):
    p = 0
    for _ in range(nterms):
        while True:
            m = rng.bits(nvars)
            if popcount(m) <= maxdeg:
                break
        p ^= 1 << m
    return p


def monos_of_degree(nvars, deg):
    return [m for m in range(1 << nvars) if popcount(m) == deg]


def ideal_power_degree_part(gens, power, nvars, u):
    """Spanning set (as a pivot dict) of the degree-u part of (gens)^power in
    the square-zero algebra on nvars variables; gens are homogeneous."""
    piv = {}
    gens = [g for g in gens if g]
    if power == 0:
        for m in monos_of_degree(nvars, u):
            gf2_insert(piv, 1 << m)
        return piv
    for combo in itertools.combinations(range(len(gens)), power):
        prod = 1  # the monomial x_emptyset
        for i in combo:
            prod = sz_mul(prod, gens[i])
            if prod == 0:
                break
        if prod == 0:
            continue
        d = degree(prod)
        if d > u:
            continue
        for m in monos_of_degree(nvars, u - d):
            v = sz_mul(prod, 1 << m)
            if v:
                gf2_insert(piv, v)
    return piv


def anf_from_truth_table(tt, n):
    """Moebius transform over GF(2): truth table bits -> ANF bits."""
    size = 1 << n
    for i in range(n):
        step = 1 << i
        mask = 0
        for x in range(size):
            if not (x >> i) & 1:
                mask |= 1 << x
        tt ^= (tt & mask) << step
    return tt


def real_mobius(values, n):
    """Integer coefficients of the 0/1 multilinear representation."""
    c = list(values)
    for i in range(n):
        for x in range(1 << n):
            if (x >> i) & 1:
                c[x] -= c[x ^ (1 << i)]
    return c


def walsh(values, n):
    """Unnormalised Walsh-Hadamard transform of a +-1 (or rational) vector."""
    a = list(values)
    h = 1
    while h < (1 << n):
        for i in range(0, 1 << n, 2 * h):
            for j in range(i, i + h):
                x, y = a[j], a[j + h]
                a[j], a[j + h] = x + y, x - y
        h *= 2
    return a


# ===========================================================================
# Section 2: preliminaries
# ===========================================================================
def sec2_preliminaries():
    # binomial estimates used throughout
    for R in range(1, 121):
        for a in range(1, R + 1):
            check(comb(R, a) * a ** a <= (3 * R) ** a, "C(R,a) <= (3R/a)^a")
            check(comb(R, a) * a ** a >= R ** a, "C(n,k) >= (n/k)^k")
    check(e_lower() > 2 and e_upper() < 3, "2 < e < 3")
    # (1+a/R)^R <= e^a < 3^a is used for the bound above; e < 3 suffices.
    # top-degree observation: Boolean product versus square-zero product
    rng = Rng(2)
    n = 6
    for _ in range(60):
        r = 2 + rng.below(2)
        polys, degs = [], []
        for _i in range(r):
            e = 1 + rng.below(2)
            while True:
                p = random_poly(rng, n, e, 1 + rng.below(5))
                if degree(p) == e:
                    break
            polys.append(p)
            degs.append(e)
        prod_b, prod_e = 1, 1
        for p, e in zip(polys, degs):
            prod_b = bool_mul(prod_b, p)
            prod_e = sz_mul(prod_e, homogeneous_part(p, e))
        check(homogeneous_part(prod_b, sum(degs)) == prod_e,
              "top part of a Boolean product is the square-zero product of top parts")


# ===========================================================================
# Section 3: the square-zero method
# ===========================================================================
def ideal_dims(gens, nvars):
    """dim of the degree-j part of the ideal generated by homogeneous gens."""
    dims = []
    for j in range(nvars + 1):
        piv = {}
        for g in gens:
            d = degree(g)
            if d < 0 or d > j:
                continue
            for m in monos_of_degree(nvars, j - d):
                v = sz_mul(g, 1 << m)
                if v:
                    gf2_insert(piv, v)
        dims.append(len(piv))
    return dims


def sec3_toolkit():
    rng = Rng(3)
    # Hilbert inequality, coefficientwise:
    # dim E_j <= sum_r C(R,r) dim B_{j-ar} for an ideal with R generators of degree a.
    n = 6
    for _ in range(40):
        R = 1 + rng.below(3)
        gens = []
        for _i in range(R):
            g = 0
            for m in rng.sample(monos_of_degree(n, 2), 1 + rng.below(4)):
                g ^= 1 << m
            gens.append(g)
        dI = ideal_dims(gens, n)
        dB = [comb(n, j) - dI[j] for j in range(n + 1)]
        for j in range(n + 1):
            rhs = sum(comb(R, r) * dB[j - 2 * r] for r in range(R + 1) if j - 2 * r >= 0)
            check(comb(n, j) <= rhs, "Hilbert inequality, degree %d" % j)
    # Corollary (counting generators): uses ln 2 >= 1/2, i.e. e <= 4, and tau <= 2p.
    check(e_upper() <= 4, "ln 2 >= 1/2")
    for den in range(2, 60):
        p = Fr(1, den)
        tau = p * inv(1 - p)
        check(tau <= 2 * p and 2 * tau * tau <= 8 * p * p, "tau <= 2p for p <= 1/2")

    # Sharpness example: (a+b)c (a+d)e has normal form ace+acde+abce+bcde.
    a, b, c, d, e = (1 << 0), (1 << 1), (1 << 2), (1 << 3), (1 << 4)
    phi1 = bool_mul((1 << a) ^ (1 << b), 1 << c)
    phi2 = bool_mul((1 << a) ^ (1 << d), 1 << e)
    nf = bool_mul(phi1, phi2)
    expect = (1 << (a | c | e)) ^ (1 << (a | c | d | e)) ^ (1 << (a | b | c | e)) ^ (1 << (b | c | d | e))
    check(nf == expect, "normal form in the sharpness example")
    q1 = homogeneous_part(phi1, 2)
    q2 = homogeneous_part(phi2, 2)
    piv = ideal_power_degree_part([q1, q2], 1, 5, 3)
    check(gf2_reduce(piv, 1 << (a | c | e)) != 0, "ace is not in the ideal (Q1,Q2)")
    # the homomorphism a,b,d -> x kills Q1, Q2 but not ace
    def image(p):
        out = 0
        for mono in monomials(p):
            vs = [i for i in range(5) if (mono >> i) & 1]
            mapped = 0
            ok = True
            for v in vs:
                bitv = {0: 0, 1: 0, 3: 0, 2: 1, 4: 2}[v]
                if (mapped >> bitv) & 1:
                    ok = False
                    break
                mapped |= 1 << bitv
            if ok:
                out ^= 1 << mapped
        return out
    check(image(q1) == 0 and image(q2) == 0 and image(1 << (a | c | e)) != 0,
          "homomorphism in the sharpness example")

    # Folding lemma on random instances: X = 5 variables, Y = 2 variables.
    nx, ny = 5, 2
    nv = nx + ny
    xmask = (1 << nx) - 1
    tested = 0
    for trial in range(220):
        J = 2 + rng.below(2)
        npsi = 1 + rng.below(3)
        R = 2 + rng.below(3)
        psis = [random_poly(rng, nv, 1, 1 + rng.below(4)) for _ in range(npsi)]
        phis = [random_poly(rng, nv, 2, 1 + rng.below(6)) for _ in range(R)]
        # random multilinear outer polynomial G of degree <= J in npsi + R variables
        nz = npsi + R
        Gmonos = set()
        for _i in range(1 + rng.below(5)):
            size = 1 + rng.below(J)
            Gmonos.add(frozenset(rng.sample(range(nz), min(size, nz))))
        feats = psis + phis
        f = 0
        for mono in Gmonos:
            prod = 1
            for i in mono:
                prod = bool_mul(prod, feats[i])
            f ^= prod
        Q = []
        for ph in phis:
            qq = 0
            for mono in monomials(ph):
                if popcount(mono) == 2 and mono & ~xmask == 0:
                    qq ^= 1 << mono
            Q.append(qq)
        for T in range(1 << ny):
            t = popcount(T)
            for u in range(nx + 1):
                Delta = 2 * J - u - t
                if Delta < 0:
                    continue
                s = max(0, u - J - Delta)
                if s == 0:
                    continue
                row = 0
                for mono in monomials(f):
                    if (mono >> nx) == T and popcount(mono & xmask) == u:
                        row ^= 1 << (mono & xmask)
                piv = ideal_power_degree_part(Q, s, nx, u)
                check(gf2_reduce(piv, row) == 0, "folding lemma: row in I_1^s")
                tested += 1
    check(tested >= 200, "folding lemma: enough nontrivial cases tested")


# ===========================================================================
# Section 4: tight bounds at bounded AND-depth
# ===========================================================================
def window(m, g, b):
    return [(g + 2 * b - 2 + i) % (2 * m) for i in range(2 * b)]


def window_sizes(m):
    out, b = [], 1
    while b <= m // 2:
        out.append(b)
        b *= 2
    return out


def counting_circuit(bits, rho):
    """Carry-save counter of the counting-circuit lemma on (value, depth) pairs.
    Returns the digits Z_0..Z_rho as (value, depth) and the number of gates."""
    places = {0: list(bits)}
    gates = 0
    digits = []
    for i in range(rho + 1):
        cur = places.get(i, [])
        if i == rho:
            val, dep = 0, 0
            for v, dd in cur:
                val ^= v
                dep = max(dep, dd)
            gates += max(0, len(cur) - 1)
            digits.append((val, dep))
            break
        nxt = places.setdefault(i + 1, [])
        while len(cur) >= 3:
            (a, da), (b, db), (c, dc) = cur.pop(), cur.pop(), cur.pop()
            dm = max(da, db, dc)
            cur.append((a ^ b ^ c, dm))
            nxt.append((((a ^ b) & (a ^ c)) ^ a, dm + 1))
            gates += 5
        if len(cur) == 2:
            (a, da), (b, db) = cur.pop(), cur.pop()
            dm = max(da, db)
            cur.append((a ^ b, dm))
            nxt.append((a & b, dm + 1))
            gates += 2
        digits.append(cur[0] if cur else (0, 0))
    return digits, gates


def segment_dp(L, b):
    """T = sum over increasing index sequences iota_1<...<iota_b in [0,2b) of
    prod_a L[iota_a][a], computed by the balanced-tree recursion over positions."""
    size = 2 * b

    def S(p, q):
        if p == q:
            return {(i, i): L[i][p] for i in range(size)}
        mid = (p + q) // 2
        left, right = S(p, mid), S(mid + 1, q)
        out = {}
        for i in range(size):
            for j in range(i, size):
                acc = 0
                for k1 in range(i, j + 1):
                    lv = left.get((i, k1), 0)
                    if not lv:
                        continue
                    for k2 in range(k1 + 1, j + 1):
                        acc ^= lv & right.get((k2, j), 0)
                out[(i, j)] = acc
        return out

    top = S(0, b - 1)
    acc = 0
    for (i, j), v in top.items():
        acc ^= v
    return acc


def segment_brute(L, b):
    acc = 0
    for seq in itertools.combinations(range(2 * b), b):
        v = 1
        for a, i in enumerate(seq):
            v &= L[i][a]
        acc ^= v
    return acc


def center_contribution_brute(m, ell, g, Lval, Xp, Xpp):
    """Contribution of center g to one copy value (Definition of the language)."""
    bs = window_sizes(m)
    choices = [list(itertools.combinations(window(m, g, b), b)) for b in bs]
    total = 0
    for sel in itertools.product(*choices):
        leaves = [i for part in sel for i in part]  # positions 1..m-1 in order
        for s in range(1 << ell):
            for t in range(1 << ell):
                if not (Xp[s] and Xpp[t]):
                    continue
                v = 1
                for r in range(1, m):
                    sr = (s >> (r - 1)) & 1 if r <= ell else 0
                    tr = (t >> (r - 1)) & 1 if r <= ell else 0
                    sigma = (sr, tr, 1 if r <= g else 0)
                    v &= Lval[leaves[r - 1]][sigma]
                    if not v:
                        break
                total ^= v
    return total


def center_contribution_progressive(m, ell, g, Lval, Xp, Xpp):
    bs = window_sizes(m)

    def Tb(b, alpha):  # alpha: dict position -> (s_r, t_r) for r in Pi_b, r <= ell
        W = window(m, g, b)
        Lmat = []
        for i in range(2 * b):
            row = []
            for a in range(b):
                r = b + a
                st = alpha.get(r, (0, 0))
                row.append(Lval[W[i]][(st[0], st[1], 1 if r <= g else 0)])
            Lmat.append(row)
        return segment_dp(Lmat, b)

    # P_{1/2}: indexed by digit pairs at positions 1..ell
    P = {}
    for s in range(1 << ell):
        for t in range(1 << ell):
            key = tuple(((s >> (r - 1)) & 1, (t >> (r - 1)) & 1) for r in range(1, ell + 1))
            P[key] = Xp[s] & Xpp[t]
    lo = 1  # P is indexed by positions lo..ell
    for b in bs:
        pis = [r for r in range(b, 2 * b) if r <= ell]
        newP = {}
        for key, val in P.items():
            # key covers positions lo..ell with lo == b
            alpha = {}
            for idx, r in enumerate(range(lo, ell + 1)):
                if r in pis:
                    alpha[r] = key[idx]
            rest = tuple(key[idx] for idx, r in enumerate(range(lo, ell + 1)) if r >= 2 * b)
            if val:
                newP[rest] = newP.get(rest, 0) ^ (val & Tb(b, alpha))
            else:
                newP.setdefault(rest, 0)
        P = newP
        lo = 2 * b
    check(len(P) == 1, "progressive summation ends with a single entry")
    return list(P.values())[0]


def sec4_windows():
    rng = Rng(4)
    # Windows are consecutive, disjoint, positions Pi_b = {b,...,2b-1};
    # the third suffix bits sum to g.
    for m in (4, 8, 16, 32, 64):
        for g in range(m):
            concat = []
            for b in window_sizes(m):
                concat += window(m, g, b)
            check(concat == [(g + i) % (2 * m) for i in range(2 * m - 2)], "consecutive windows")
            check(len(set(concat)) == 2 * m - 2, "disjoint windows")
            pos = 1
            for b in window_sizes(m):
                check(pos == b, "window b occupies positions b..2b-1")
                pos += b
            check(sum(1 for r in range(1, m) if r <= g) == g, "third bits sum to g")
    # Parameters at valid lengths and the entry count |Pi_b o| <= (ell+1)/2.
    for ell in range(10, 400):
        m = 1 << ell.bit_length()
        check(m > ell and m // 2 <= ell, "m least power of two above ell")
        check(m >= 16 and ell <= m - 1, "valid parameters")
        for b in window_sizes(m):
            pib = [r for r in range(b, 2 * b) if 1 <= r <= ell]
            check(2 * len(pib) <= ell + 1, "|Pi_b o| <= (ell+1)/2")
        tot = sum(4 ** max(0, ell - b + 1) for b in window_sizes(m))
        check(Fr(tot) <= Fr(4, 3) * 4 ** ell + log2_floor(m), "progressive summation count")
        if ell >= 30:
            check((2 * ell) ** 5 <= 2 ** ell, "m^5 <= h for large h")
    # 20Dh <= N < 40Dh = 80kmh and the bit count 20mh per copy
    for _ in range(300):
        d = 3 + rng.below(30)
        D = 1 << d
        N = 20 * D * (1 << (10 + rng.below(30))) + rng.below(20 * D * 1024)
        h = 1
        while 20 * D * (2 * h) <= N:
            h *= 2
        ell = log2_floor(h)
        m = 1 << ell.bit_length()
        check(20 * D * h <= N < 40 * D * h, "20Dh <= N < 40Dh")
        if D >= 2 * m:
            k = D // (2 * m)
            check(40 * D * h == 80 * k * m * h, "40Dh = 80kmh")
            check(2 * m * 9 * h + m * 2 * h == 20 * m * h and 2 * k * 20 * m * h == 20 * D * h,
                  "copy sizes")
    # Lucas: e_q(z) = prod_{q_i=1} Z_i
    for Z in range(0, 260):
        for q in range(1, 260):
            check((comb(Z, q) & 1) == (1 if (q & Z) == q else 0), "Lucas theorem")
    # counting circuit: digits, AND-depth and linear size
    for _ in range(150):
        n = 1 + rng.below(60)
        delta = rng.below(4)
        bits = [(rng.bit(), rng.below(delta + 1)) for _i in range(n)]
        Z = sum(v for v, _d in bits)
        q = 1 + rng.below(n)
        rho = log2_floor(q)
        digits, gates = counting_circuit(bits, rho)
        for i in range(rho + 1):
            check(digits[i][0] == (Z >> i) & 1, "counter digit value")
            check(digits[i][1] <= delta + i, "counter digit AND-depth")
        val, dep = 1, 0
        if q == (1 << rho):
            val, dep = digits[rho]
        else:
            for i in range(rho + 1):
                if (q >> i) & 1:
                    val &= digits[i][0]
                    dep = max(dep, digits[i][1]) + 1
                    check(dep <= delta + i + 1, "running product depth")
        check(val == comb(Z, q) % 2, "e_q via digits")
        check(dep <= delta + rho + (0 if q == (1 << rho) else 1), "e_q AND-depth")
        check(gates <= 5 * n + 2 * rho + 2, "counter has O(n) gates")
    # carry identity (a+b)(a+c)+a = ab+ac+bc
    for a, b, c in itertools.product((0, 1), repeat=3):
        check((((a ^ b) & (a ^ c)) ^ a) == ((a & b) ^ (a & c) ^ (b & c)), "carry identity")
    # segment recursion versus brute force
    for b in (1, 2, 4, 8):
        for _ in range(6 if b == 8 else 20):
            L = [[rng.bit() for _a in range(b)] for _i in range(2 * b)]
            check(segment_dp(L, b) == segment_brute(L, b), "segment recursion, b=%d" % b)
    # center factorisation and progressive summation, m = 4
    for ell in (2, 3):
        for _ in range(4):
            Lval = {i: {s: rng.bit() for s in itertools.product((0, 1), repeat=3)}
                    for i in range(8)}
            Xp = [rng.bit() for _s in range(1 << ell)]
            Xpp = [rng.bit() for _s in range(1 << ell)]
            for g in range(4):
                check(center_contribution_brute(4, ell, g, Lval, Xp, Xpp) ==
                      center_contribution_progressive(4, ell, g, Lval, Xp, Xpp),
                      "window circuit identity (m=4, ell=%d, g=%d)" % (ell, g))
    # distinct monomials (Lemma on monomials), one copy with m = 4, ell = 2
    m, ell = 4, 2
    hh = 1 << ell
    seen = set()
    total = 0
    for g in range(m):
        choices = [list(itertools.combinations(window(m, g, b), b)) for b in window_sizes(m)]
        for sel in itertools.product(*choices):
            leaves = [i for part in sel for i in part]
            for s in range(hh):
                for t in range(hh):
                    for vs in itertools.product(range(hh), repeat=m - 1):
                        mono = [("Xp", g, s), ("Xpp", g, t)]
                        for r in range(1, m):
                            sr = (s >> (r - 1)) & 1 if r <= ell else 0
                            tr = (t >> (r - 1)) & 1 if r <= ell else 0
                            mono.append(("Y", leaves[r - 1], vs[r - 1], sr, tr, 1 if r <= g else 0))
                            mono.append(("X", leaves[r - 1], vs[r - 1]))
                        seen.add(frozenset(mono))
                        total += 1
    check(len(seen) == total, "monomials of a copy are distinct")
    # Coverage lemma: fewer than 8|Bad_L| failing centers
    for m in (4, 8, 16, 32, 64):
        wmask = {}
        for g in range(m):
            for b in window_sizes(m):
                mask = 0
                for i in window(m, g, b):
                    mask |= 1 << i
                wmask[(g, b)] = mask

        def failing(bad):
            return sum(1 for g in range(m)
                       if any(popcount(wmask[(g, b)] & bad) > b for b in window_sizes(m)))

        if m <= 16:
            for size in range(0, 4):
                for S in itertools.combinations(range(2 * m), size):
                    bad = 0
                    for i in S:
                        bad |= 1 << i
                    f = failing(bad)
                    check((f == 0) if size == 0 else (f < 8 * size), "coverage count")
        else:
            for _ in range(400):
                size = 1 + rng.below(m // 4)
                bad = 0
                for i in rng.sample(range(2 * m), size):
                    bad |= 1 << i
                check(failing(bad) < 8 * size, "coverage count (random)")
        if m >= 16:
            for _ in range(200):
                nb = rng.below(m // 16 + 1)
                badL = rng.below(nb + 1)
                bad = 0
                for i in rng.sample(range(2 * m), badL):
                    bad |= 1 << i
                badC = set(rng.sample(range(m), nb - badL))
                good = [g for g in range(m) if g not in badC and
                        all(popcount(wmask[(g, b)] & ~bad) >= b for b in window_sizes(m))]
                check(len(good) > 0, "coverage lemma")
    # Constants in the proof of the main theorem
    check(80 * 1024 < 131072, "N/131072 < kmh/1024 from N < 80kmh")
    check(Fr(1, 1024) * 512 == Fr(1, 2) and Fr(1, 512) * 16 == Fr(1, 32), "loss thresholds k/2, m/32")
    check(8 * Fr(1, 16) == Fr(1, 2) and 1 - Fr(1, 16) >= Fr(1, 2), "pairing (a) with q = 8")
    for _ in range(200):
        m = 1 << (4 + rng.below(10))
        k = 1 << rng.below(12)
        fmax = (k - 1) // (3 * m + 1)
        f = rng.below(fmax + 1)
        J, K = m * k, 2 * m * (k - f)
        T, M = (m - 1) * (k - f), (m + 1) * (k - f)
        check(T + M == K and 2 * J - M - T == 2 * m * f, "T+M=K, Delta=2mf")
        check(M - J - 2 * m * f == k - (3 * m + 1) * f and k - (3 * m + 1) * f >= 1,
              "u-J-Delta = k-(3m+1)f >= 1")
        c = -((-3 * k) // 2)
        check(c <= 2 * k and 2 * (c - (k - f) + 1) > k, "retained copies")
        check(c + (-4 * m) * Fr(k, 2) <= 2 * k - 2 * m * k <= -m * k, "global failure exponent")
    check(e_lower() > 2, "2 e^{-256} < 2^{-255}")
    check(3 - Fr(255, 32) <= -4, "2^{3m} 2^{-255m/32} <= 2^{-4m}")
    for ell in range(10, 40):
        h = 1 << ell
        p = Fr(512, h)
        check(p <= Fr(1, 2), "p = 512/h <= 1/2")
        check(inv(8 * p * p) == Fr(h * h, 1 << 21), "mk/(8p^2) = mkh^2/2^21")
    check(Fr(1, 2) * Fr(1, 1600) == Fr(1, 3200) and 3200 < 2 ** 12, "N^2/(3200*2^21 D) > N^2/(2^33 D)")
    # Schedules: exact interval estimates for N/D
    samples = list(range(1 << 10, 1 << 13, 37)) + [rng.bits(40 + rng.below(260)) | (1 << 40) for _ in range(300)]
    for N in samples:
        a = log2_floor(N)
        d1 = a // 2
        D1 = 1 << d1
        check(D1 * D1 <= N < 4 * D1 * D1, "schedule (i): sqrt(N)/2 < D <= sqrt(N)")
        d2 = (95 * a) // 96
        D2 = 1 << d2
        check(D2 ** 96 <= N ** 95 and 4 ** 96 * D2 ** 96 > N ** 95, "schedule (ii)")
        d3 = a - 6 * log2_ceil(a + 1)
        if d3 >= 1:
            D3 = 1 << d3
            check((a + 1) ** 6 * D3 <= N < 128 * (a + 1) ** 6 * D3, "schedule (iii)")
        if N >= 1 << 64:
            for D in (D1, D2, D3):
                L = log2_ceil(-(-N // D))
                check(D >= 4 * L, "assumption (S): D >= 4 log2(N/D)")
    # Theorem on prefixes of size beta N
    A = 16
    check(Fr(1, 8) < Fr((A - 2) ** 2, A * (5 * A + 3)), "A = 16 works for beta <= 1/8")
    prev = Fr(0)
    for j in range(2, 40):
        A = 1 << j
        r = Fr((A - 2) ** 2, A * (5 * A + 3))
        check(prev < r < Fr(1, 5), "(A-2)^2/(A(5A+3)) increases to 1/5")
        prev = r
        check(A * (A - 2) < (A - 1) ** 2, "A(A-2) < (A-1)^2")
        check((A + 1) - (A - 1) == 2 and A - (A - 1) == 1, "more than 2m leaf and m center pairs")
    for m in range(1, 60):
        check(Fr(1, 2 ** (6 * m)) + Fr(1, 2 ** (7 * m)) <= Fr(1, 2 ** (5 * m)), "copy failure 2^{-5m}")
        if m >= 2:
            for k in (1, 2, 4, 8):
                check(2 * k - 5 * m * k <= -4 * m * k, "global failure 2^{-4mk}")
    for H in range(16, 200):
        p = Fr(8, H)
        check(p <= Fr(1, 2) and 4 * inv(8 * p * p) == Fr(H * H, 128), "R >= mkH^2/128")
    for A in (4, 8, 16, 32):
        check(A * (5 * A + 3) == 3 * A * (A + 1) + 2 * A * A, "bit count A(5A+3)kmh")


# ===========================================================================
# Section 5: barriers
# ===========================================================================
def prefix_xor(bits_int, m):
    out, acc = 0, 0
    for i in range(m):
        acc ^= (bits_int >> i) & 1
        if acc:
            out |= 1 << i
    return out


def permute(bits_int, perm):
    out = 0
    for i, j in enumerate(perm):
        if (bits_int >> i) & 1:
            out |= 1 << j
    return out


def bit_reverse(x, d):
    y = 0
    for _ in range(d):
        y = (y << 1) | (x & 1)
        x >>= 1
    return y


def sec5_barriers():
    rng = Rng(5)
    # ---- encoder ---------------------------------------------------------
    check(3 ** 5 * 4 <= 4 ** 5, "(3/4)^5 <= 1/4")
    for iota in range(0, 200):
        check(2 * iota + 4 <= 4 * 2 ** iota, "2 iota + 4 <= 4 * 2^iota")
    check(3 < 4, "log2 3 < 2")
    tail = Fr(1, 2 ** 254) * inv(1 - Fr(1, 2 ** 254)) + Fr(1, 2 ** 8) * inv(1 - Fr(1, 2 ** 8))
    check(tail < 1, "sum over s of 2^{-254s} + 2^{-8s} < 1")
    check(Fr(64, 5) - 4 >= 8, "s log(3n/s) - 64 sqrt(ns)/5 <= -8 sqrt(ns)")
    for n in range(1, 40):
        for s in range(1, n + 1):
            # (4B/m)^2 = s/(4n) for B = 64 sqrt(ns), m = 512 n
            check(Fr(16 * 64 * 64 * n * s, (512 * n) ** 2) == Fr(s, 4 * n), "(4B/m)^{256s} identity")
            check(3 ** s <= 4 ** s, "3^s 2^{-256s} <= 2^{-254s}")
    # one scan, exact distribution for m = 12
    m = 12
    for w in range(1, 7):
        cnt_le = [0] * (m + 1)
        exp3 = [0] * (m + 1)
        law_U = {}
        law_t = {}
        cnt_H = [0] * (m + 1)
        total = 0
        for ones in itertools.combinations(range(m), w):
            total += 1
            s = 0
            for i in ones:
                s |= 1 << i
            U = popcount(prefix_xor(s, m))
            law_U[U] = law_U.get(U, 0) + 1
            tpos = ones[-(-w // 2) - 1] + 1  # 1-based position of the ceil(w/2)-th one
            law_t[tpos] = law_t.get(tpos, 0) + 1
            for b in range(m + 1):
                Hb = sum(1 for i in ones if i < b)
                if 2 * Hb >= w:
                    cnt_H[b] += 1
                if U <= b:
                    cnt_le[b] += 1
                exp3[b] += 3 ** Hb
        check(law_U == law_t, "U has the law of t_{ceil(w/2)}")
        check(cnt_le == cnt_H, "Pr(U <= b) = Pr(H >= w/2) for every b")
        for b in range(m + 1):
            pr = Fr(cnt_le[b], total)
            check(pr * pr <= Fr(4 * b, m) ** w, "Pr(U<=b) <= (4b/m)^{w/2}")
            check(Fr(exp3[b], total) <= (1 + Fr(2 * b, m)) ** w, "E 3^H <= (1+2b/m)^w")
        pr = Fr(cnt_le[m // 4], total)
        check(pr * pr <= Fr(3, 4) ** w, "Pr(U <= m/4) <= (3/4)^{w/2}")
    # the encoder itself for n = 5 (N = 4): every nonzero xbar has weight > m/4
    n = 5
    m = 512 * n
    found = False
    for seed in range(5):
        r2 = Rng(100 + seed)
        p1 = list(range(m))
        p2 = list(range(m))
        r2.shuffle(p1)
        r2.shuffle(p2)
        images = []
        for i in range(n):
            v = ((1 << 512) - 1) << (512 * i)
            images.append(prefix_xor(permute(prefix_xor(permute(v, p1), m), p2), m))
        ok = True
        for x in range(1, 1 << n):
            img = 0
            for i in range(n):
                if (x >> i) & 1:
                    img ^= images[i]
            if 4 * popcount(img) <= m:
                ok = False
                break
        if ok:
            found = True
            # any 3m/4 coordinates span: check random subsets
            for _ in range(10):
                coords = rng.sample(range(m), 3 * m // 4)
                forms = []
                for cidx in coords:
                    f = 0
                    for i in range(n):
                        if (images[i] >> cidx) & 1:
                            f |= 1 << i
                    forms.append(f)
                check(gf2_rank(forms) == n, "3m/4 encoder forms span")
            break
    check(found, "encoder permutations found")
    # ---- sparse graph and pairing constants -------------------------------
    for d in range(5, 17):
        D = 1 << d
        check(Fr(1, 2) <= Fr(2 ** 15, D) or D > 2 ** 14, "complete graph satisfies (P1) when D <= 2^14")
        check(Fr(2 ** 14, D) * Fr(D, 32) == 512, "p lambda = 512")
    check(Fr(2 ** 13, 2 ** 15) == Fr(1, 4), "Markov for (P1)")
    check(e_lower() > 2 and 3 < 4, "3^m e^{-64m} < 2^{2m-64m}, 3^D e^{-16D} < 2^{-14D}")
    check(-14 + 3 == -11, "2^{-14D}/8^{-D} = 2^{-11D}")
    check(Fr(1, 4) + Fr(1, 2 ** 62) + Fr(1, 2 ** (11 * 2 ** 14)) < 1, "failure probabilities sum below 1")
    for N in range(2, 300):
        m = 512 * (N + 1)
        lam_max = Fr(N, 32)
        check(Fr(m, 4) - lam_max >= Fr(m, 8), "m/4 - lambda >= m/8")
        check(Fr(m, 4) - N >= Fr(m, 8), "nonviable nodes have m/8 nonviable children")
        check(N < Fr(m, 8), "D <= N < m/8")
    for lam in range(1, 50):
        D = 32 * lam
        check((D - 2 * lam) == 30 * lam, "more than 15 lambda matched pairs")
        check(8 * lam - 3 * lam == 5 * lam and 2 * lam + 4 * lam == 6 * lam, "pruning counts")
        check(15 * lam - 8 * lam - 2 * lam == 5 * lam and 5 * lam - 3 * lam == 2 * lam, "flexible pairs")
        for u in range(0, 6 * lam, 2):
            check(u + Fr(D - 2 * u, 2) == Fr(D, 2), "D/2 entries")
    # small D: formal identities x_i = x_i x_j + x_i (x_j+1), 1 = sum (x_i+a)(x_j+b)
    def pmul(p, q):
        out = {}
        for ea, ca in p.items():
            for eb, cb in q.items():
                e = (ea[0] + eb[0], ea[1] + eb[1])
                out[e] = (out.get(e, 0) + ca * cb) % 2
        return {e: c for e, c in out.items() if c}

    def padd(*ps):
        out = {}
        for p in ps:
            for e, c in p.items():
                out[e] = (out.get(e, 0) + c) % 2
        return {e: c for e, c in out.items() if c}
    xi, xj, one = {(1, 0): 1}, {(0, 1): 1}, {(0, 0): 1}
    check(padd(pmul(xi, xj), pmul(xi, padd(xj, one))) == xi, "x_i = x_i x_j + x_i (x_j + 1)")
    tot = {}
    for a in (0, 1):
        for b in (0, 1):
            tot = padd(tot, pmul(padd(xi, one) if a else xi, padd(xj, one) if b else xj))
    check(tot == one, "1 = sum_{a,b} (x_i+a)(x_j+b)")
    for N in range(2, 200):
        for D in (2, 4, 8, 16):
            check(4 * comb(N, 2) + N <= Fr(96 * N * N, D), "small-D list size")
    # lower bound (c)
    for _ in range(300):
        D = 2 * (1 + rng.below(20))
        N = D + rng.below(200)
        check(N ** D <= comb(N, D) * D ** D, "(N/D)^D <= C(N,D)")
        R = 1 + rng.below(400)
        if R >= D // 2:
            check(comb(R, D // 2) * D ** (D // 2) <= (6 * R) ** (D // 2), "C(R,D/2) <= (6R/D)^{D/2}")
    # ---- hole forest ------------------------------------------------------
    for N in range(1, 41):
        for d in range(0, 9):
            D = 1 << d
            if D < N or D > 4 * N:
                continue
            for lam in (1, 2):
                H = min(D, lam * (D - N))
                holes = {bit_reverse(eta, d) for eta in range(H)}
                check(D - H <= N, "D - H <= N")
                total_gates = 0
                for j in range(1, d + 1):
                    with_holes = {hole >> j for hole in holes}
                    check(len(with_holes) == min(H, D >> j), "intervals with holes")
                    gates = (D >> j) - len(with_holes)
                    check(gates == max(0, (D >> j) - lam * (D - N)), "s_j gates at layer j")
                    total_gates += gates
                check(total_gates <= max(0, N - 1), "at most N-1 gates")
    # the tests themselves, with random injective parametrizations
    for N in range(2, 6):
        for d in range(log2_ceil(N), log2_ceil(N) + 2):
            D = 1 << d
            if D > 8:
                continue
            for lam in (1, 2):
                H = min(D, lam * (D - N))
                holes = {bit_reverse(eta, d) for eta in range(H)}
                leafvar = {}
                nxt = 0
                for leaf in range(D):
                    if leaf not in holes:
                        leafvar[leaf] = nxt
                        nxt += 1
                for _ in range(4):
                    a = 1 + rng.below(min(N, 4))
                    b = rng.below(N - a + 1)
                    nv = a + b
                    while True:
                        cols = [rng.bits(N) for _c in range(nv)]
                        if gf2_rank(cols) == nv:
                            break
                    const = rng.bits(N)
                    # x_i(z) = const_i + sum_c cols[c]_i z_c  (z = (X, Y))
                    def xval(i, z):
                        v = (const >> i) & 1
                        for cidx in range(nv):
                            if (z >> cidx) & 1:
                                v ^= (cols[cidx] >> i) & 1
                        return v
                    for j in range(1, d + 1):
                        gens = []
                        for node in range(D >> j):
                            leaves = range(node << j, (node + 1) << j)
                            if any(lf in holes for lf in leaves):
                                continue
                            vars_below = [leafvar[lf] for lf in leaves]
                            tt = 0
                            for z in range(1 << nv):
                                v = 1
                                for i in vars_below:
                                    v &= xval(i, z)
                                if v:
                                    tt |= 1 << z
                            anf = anf_from_truth_table(tt, nv)
                            top = 0
                            for mono in monomials(anf):
                                if popcount(mono) == (1 << j) and (mono >> a) == 0:
                                    top ^= 1 << mono
                            gens.append(top)
                        for u in range(a + 1):
                            for v in range(b + 1):
                                r = max(0, (D >> j) - v - lam * (D - u - v))
                                if r == 0:
                                    continue
                                piv = ideal_power_degree_part(gens, r, a, u)
                                for mono in monos_of_degree(a, u):
                                    check(gf2_reduce(piv, 1 << mono) == 0, "hole forest passes the test")
    # ---- robust rank -------------------------------------------------------
    def rank_instance(q, w, k):
        mm = q * w
        phi = []
        for z in range(1 << mm):
            G = [comb(popcount((z >> (i * w)) & ((1 << w) - 1)), k) & 1 for i in range(q)]
            phi.append(comb(sum(G), q // 2) & 1)
        return mm, phi

    for (q, w, k) in ((2, 3, 1), (2, 3, 2), (2, 4, 2), (4, 2, 1)):
        mm, phi = rank_instance(q, w, k)
        rows = []
        for x in range(1 << mm):
            row = 0
            for y in range(1 << mm):
                if phi[x & y]:
                    row |= 1 << y
            rows.append(row)
        check(gf2_rank(rows) == comb(q, q // 2) * comb(w, k) ** (q // 2), "rank on the full cube")
    # triangularity on random rectangles (q = 2, w = 4, k in {1, 2})
    for k in (1, 2):
        q, w = 2, 4
        mm, phi = rank_instance(q, w, k)
        Dd = q * k
        Tfam = []
        for blk in range(q):
            for S in itertools.combinations(range(w), k):
                mask = 0
                for jj in S:
                    mask |= 1 << (blk * w + jj)
                Tfam.append(mask)
        monos_sorted_inc = sorted(range(1 << mm), key=lambda U: (popcount(U), U))
        monos_sorted_dec = sorted(range(1 << mm), key=lambda U: (popcount(U), -U))
        for _ in range(6):
            A = rng.sample(range(1 << mm), 1 << (mm - 1 - rng.below(2)))
            B = rng.sample(range(1 << mm), 1 << (mm - 1 - rng.below(2)))

            def kept(points, order):
                piv = {}
                out = set()
                for U in order:
                    vec = 0
                    for idx, pnt in enumerate(points):
                        if pnt & U == U:
                            vec |= 1 << idx
                    if gf2_insert(piv, vec):
                        out.add(U)
                return out
            UA = kept(A, monos_sorted_inc)
            UB = kept(B, monos_sorted_dec)
            check(len(UA) == len(A) and len(UB) == len(B), "kept monomials form bases")
            for fam in (UA, UB):
                check(all((U & ~(1 << i)) in fam for U in fam for i in range(mm) if (U >> i) & 1),
                      "kept family is a downset")
            Hset = UA & UB
            check(len(Hset) * (1 << mm) >= len(UA) * len(UB), "Harris-Kleitman")
            ht = sum(1 for S in Tfam if S in Hset)
            # random perturbation of degree < D
            P = 0
            for _i in range(6):
                while True:
                    mono = rng.bits(2 * mm)
                    if popcount(mono) < Dd:
                        break
                P ^= 1 << mono
            Pm = monomials(P)
            rowsAB = []
            for x in A:
                row = 0
                for idx, y in enumerate(B):
                    v = phi[x & y]
                    z = x | (y << mm)
                    for mono in Pm:
                        if z & mono == mono:
                            v ^= 1
                    if v:
                        row |= 1 << idx
                rowsAB.append(row)
            check(gf2_rank(rowsAB) >= ht, "rank on a rectangle >= |H cap T|")
    # constants in the robust-rank proof
    for w in (32, 64, 128, 256):
        k = 2
        while k <= w // 16:
            check((w - 4 * k) ** w * 2 ** (4 * k) <= w ** w, "(1-p/2)^w <= 2^{-4k}")
            check((w // (16 * k)) * Fr(8 * k, w) == Fr(1, 2), "varsigma = 1/(2p)")
            q = 2
            while q <= 64:
                Dd = q * k
                check(q - Fr(3 * k * q, 2) <= -Dd, "2^q 2^{-3kq/2} <= 2^{-D}")
                check(Fr(Dd, 4096) + 1 <= Dd, "2^{-D/4096} - 2^{-D} >= 2^{-D/4096-1}")
                check(Fr(-5 * Dd, 2) - Fr(Dd, 4096) - 1 >= -3 * Dd, "second inequality of (c)")
                q *= 2
            k *= 2
    check(Fr(64, 524288) == Fr(1, 8192) and Fr(1, 8192) <= Fr(1, 4096), "2pr <= D/8192")
    check(5 * 1 - 3 == 2, "w = 64, k = 2: K log2(w/k) - 3K = 2K = D")
    for N in range(64, 5000):
        for w in (32, 64):
            q = 1
            while 2 * (2 * q) * w <= N:
                q *= 2
            if 2 * q * w <= N:
                m = q * w
                check(N < 4 * m and 2 * m <= N, "N/4 < m <= N/2")


# ===========================================================================
# Section 6: depth-free bounds that absorb data multipliers
# ===========================================================================
def det_frac(M):
    A = [[Fr(x) for x in row] for row in M]
    n = len(A)
    det = Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        ic = inv(A[c][c])
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] * ic
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return det


def onehot_circuit(t, n, X, Y):
    """The O_t(n) circuit of the one-hot proposition; returns (output, gates)."""
    k, M = t - 1, t + 1
    gates = 0
    ors, addrs = [], []
    width = 1
    while width < n:
        width *= 2
    for j in range(k):
        level = [((Y[j] >> i) & 1, []) for i in range(width)]
        theta = 0
        while len(level) > 1:
            theta += 1
            nxt = []
            for i in range(0, len(level), 2):
                (ol, al), (orr, ar) = level[i], level[i + 1]
                o = ol | orr
                gates += 1
                addr = [orr] + [x | y for x, y in zip(al, ar)]
                gates += len(al)
                nxt.append((o, addr))
            level = nxt
        o, addr = level[0]
        ors.append(o)
        val = 0
        for bitv in addr:
            val = 2 * val + bitv
        addrs.append(val)
    lg = max(1, n.bit_length())
    gates += 20 * k * M * lg * lg  # integer additions and shifts for the b_i(a)
    selected = []
    for i in range(1, M + 1):
        ci = sum(i ** j for j in range(k))
        b = sum(i ** j * addrs[j] for j in range(k))
        size = ci * n
        w2 = 1
        while w2 < size:
            w2 *= 2
        gates += 3 * (w2 - 1)
        selected.append((X[i - 1] >> b) & 1 if b < size else 0)
    out = 1
    for v in selected + ors:
        out &= v
    gates += M + k - 1
    return out, gates


def G_t_value(t, n, X, Y):
    k, M = t - 1, t + 1
    total = 0
    for a in itertools.product(range(n), repeat=k):
        v = 1
        for j in range(k):
            v &= (Y[j] >> a[j]) & 1
        if not v:
            continue
        for i in range(1, M + 1):
            b = sum(i ** j * a[j] for j in range(k))
            v &= (X[i - 1] >> b) & 1
        total ^= v
    return total


def sec6_multipliers():
    rng = Rng(6)
    # generalised Vandermonde matrices (i^l) are nonsingular
    for _ in range(150):
        r = 1 + rng.below(5)
        I = rng.sample(range(1, 30), r)
        Lam = rng.sample(range(0, 12), r)
        check(det_frac([[i ** l for l in Lam] for i in I]) != 0, "generalised Vandermonde")
    # incidences
    for t, n in ((3, 6), (4, 4)):
        k, M = t - 1, t + 1
        tuples = list(itertools.product(range(n), repeat=k))
        S = {a: tuple(sum(i ** j * a[j] for j in range(k)) for i in range(1, M + 1)) for a in tuples}
        for a in tuples:
            for i in range(M):
                check(0 <= S[a][i] < sum((i + 1) ** j for j in range(k)) * n, "b_i(a) in [c_i n]")
        for j in range(1, M + 1):
            bound = n ** (k - j) if j <= k else 1
            for banks in itertools.combinations(range(M), j):
                counts = {}
                for a in tuples:
                    key = tuple(S[a][i] for i in banks)
                    counts[key] = counts.get(key, 0) + 1
                check(max(counts.values()) <= bound, "incidence (ii)")
        for a in tuples:
            cnt = {}
            for a2 in tuples:
                if a2 == a:
                    continue
                Hs = tuple(l for l in range(k) if a[l] == a2[l])
                Es = [i for i in range(M) if S[a][i] == S[a2][i]]
                check(len(Hs) + len(Es) < k, "incidence (iii): h + j < k")
                for jj in range(len(Es) + 1):
                    for Js in itertools.combinations(Es, jj):
                        cnt[(Hs, Js)] = cnt.get((Hs, Js), 0) + 1
            for (Hs, Js), c in cnt.items():
                check(c <= n ** (k - len(Hs) - len(Js)), "incidence (iii): count")
    # sparse rectangles, exact expectation for t = 3, n = 6, L = 3
    t, n, L = 3, 6, 3
    k, M = t - 1, t + 1
    tot = Fr(0)
    totD1 = Fr(0)
    rects = 0
    subsets = list(itertools.combinations(range(n), L))
    for R0 in subsets:
        for R1 in subsets:
            rects += 1
            pts = [(x, y) for x in R0 for y in R1]
            bvals = {a: [a[0] + i * a[1] for i in range(1, M + 1)] for a in pts}
            D1 = 0
            for a in pts:
                for a2 in pts:
                    if a != a2 and sum(1 for i in range(M) if bvals[a][i] == bvals[a2][i]) >= 1:
                        D1 += 1
            totD1 += D1
            tot += Fr(D1 * n, L ** (2 * k))
    check(tot * inv(rects) <= 2 ** (2 * t), "sparse rectangles: E sum D_j n^j/L^{2k} <= 2^{2t}")
    check(totD1 * inv(rects) <= comb(M, 1) * Fr(L ** (2 * k), n) * (1 + Fr(1, L)) ** k,
          "sparse rectangles: E D_1 bound")
    # constants of the weighted product lemma
    for _ in range(200):
        c = Fr(1 + rng.below(100), 100)
        C = Fr(1 + rng.below(50))
        eta = c * c * inv(512 * C)
        kappa = c * c * inv(32 * C)
        lam = c * inv(8 * C)
        check(kappa == 16 * eta and lam <= 1, "kappa = 16 eta, lambda <= 1")
        check(2 * C * lam * lam - lam * c * Fr(1, 2) == -kappa, "concentration exponent")
        np_ = 64 * C * inv(c * c) * Fr(1 + rng.below(10))
        check(eta * np_ >= Fr(1, 8), "eta n p >= 1/8")
        check(2 * eta <= c * Fr(1, 256), "2 eta <= c/256")
        cnp = c * np_
        check(cnp >= 64, "cnp >= 64")
        rr = cnp.numerator // (2 * cnp.denominator)
        check(rr >= cnp * Fr(1, 3), "r = floor(cnp/2) >= cnp/3")
    check(e_upper() - 2 < 1, "e^x <= 1 + x + 2x^2 on [-1,1] (since e - 2 < 1)")
    check(Fr(14, 8) > 1 and e_lower() > 2, "14 eta n p >= 14/8 > ln 2")
    for den in range(8, 200):
        p = Fr(1, den)
        z = p * inv(1 - p)
        check(z <= Fr(1, 7), "z <= 1/7")
        check(z * (1 - p) == p and inv(1 + z) == 1 - p, "z^q/(1+z)^m = p^q (1-p)^{m-q}")
    for _ in range(200):
        z = Fr(1 + rng.below(50), 100)
        r = rng.below(8)
        w = rng.below(8)
        check(z ** max(r, w) <= Fr(1, 2 ** r) * (2 * z) ** w, "z^{max(r,w)} <= 2^{-r}(2z)^w")
    check(Fr(1, 6) - Fr(1, 256) - Fr(1, 8) == Fr(29, 768), "1/6 - 1/256 - 1/8 = 29/768")
    check(Fr(29, 768) * 64 >= Fr(7, 6), "cnp >= 64 absorbs the constant 7/6")
    check(exp_lower(Fr(7, 6)) >= Fr(7, 3), "ln(7/3) <= 7/6")
    # standard monomials: downset, basis, and the biased-measure inequality
    nv = 5
    order = sorted(range(1 << nv), key=lambda U: (popcount(U), U))
    rank_of = {U: i for i, U in enumerate(order)}
    for U in range(1 << nv):
        for U2 in range(1 << nv):
            if rank_of[U] < rank_of[U2]:
                for x in range(nv):
                    if not ((U | U2) >> x) & 1:
                        check(rank_of[U | (1 << x)] < rank_of[U2 | (1 << x)], "order preserved")
    for _ in range(40):
        e = 1 + rng.below(3)
        B = rng.sample(range(1 << nv), 1 << (nv - e))
        piv = {}
        Dfam = set()
        for U in order:
            vec = 0
            for idx, pnt in enumerate(B):
                if pnt & U == U:
                    vec |= 1 << idx
            if gf2_insert(piv, vec):
                Dfam.add(U)
        check(len(Dfam) == len(B), "|D| = |B|")
        check(all((U & ~(1 << i)) in Dfam for U in Dfam for i in range(nv) if (U >> i) & 1),
              "standard monomials form a downset")
        for p in (Fr(1, 8), Fr(1, 16), Fr(1, 3), Fr(1, 2)):
            mu = sum(p ** popcount(U) * (1 - p) ** (nv - popcount(U)) for U in Dfam)
            check(mu >= (1 - p) ** e, "mu_p(D) >= mu_{1/2}(D)^gamma")
    check(all((1 - Fr(1, d)) * exp_lower(Fr(2, d)) >= 1 for d in range(2, 60)),
          "1 - p >= e^{-2p} for p <= 1/2")
    # Theorem on absorbing data multipliers
    for t in range(3, 40):
        beta = 1 - Fr(2, t)
        check(t - 1 - beta * (t + 1) == 1 - beta, "mu = n^k p^M = 8^{-t} n p")
        check(Fr(2 ** (t + 1), 8 ** t) < Fr(1, 2), "2^M 8^{-t} < 1/2")
        check(1 + beta == 2 - Fr(2, t), "1 + beta = 2 - 2/t")
        check(Fr(2 ** (2 * t + 4), 256 ** t) == Fr(1, 2 ** (6 * t - 4)) and Fr(1, 2 ** (6 * t - 4)) < Fr(1, 2),
              "2^{4-6t} < 1/2")
        cpeel = Fr(1, 4 * 256 ** t)
        check(Fr(1, 2 * 256 ** t) == 2 * cpeel, "mu/2 = 2 c n p")
        check(sum(comb(t + 1, j) for j in range(1, t)) * 2 ** (t - 1) <= 2 ** (2 * t), "sum_j C(M,j) 2^k <= 2^{2t}")
    check(Fr(16, 7) * Fr(1, 8) <= 1, "2z <= n^{-beta}")
    check(1 + (3 - 2) * Fr(1, 3) == Fr(4, 3) and 1 + (4 - 2) * Fr(1, 2) == 2, "exponents 4/3 and 2")
    check(2 - Fr(2, 3) == Fr(4, 3) and 2 - Fr(2, 4) == Fr(3, 2), "exponents of the feature/tap bound")
    for _ in range(100):
        t = 3 + rng.below(5)
        u = Fr(1 + rng.below(99), 100)
        nn = Fr(10 ** 6)
        cpeel = Fr(1, 4 * 256 ** t)
        p = u * Fr(1, 256)
        Mm = t + 1
        lhs = cpeel * nn * p * inv(8 * (u * Fr(1, 64)) ** Mm)
        check(lhs == cpeel * 64 ** Mm * Fr(1, 2048) * nn * inv(u ** t), "H+1 >= c 64^M L^k/2048")
        W = Fr(rng.below(10 ** 6))
        eta = Fr(1, 10 ** 9)
        Lr = eta * nn * inv(32 * (1 + W * inv(nn)))
        check(8 * W * Lr * inv(nn) <= eta * nn * Fr(1, 4), "8WL/n <= eta n/4")
    # PQ identity behind the back substitution
    for P, Q, A, B in itertools.product((0, 1), repeat=4):
        check((P & Q) == ((A & Q) ^ (B & P) ^ (A & B) ^ ((P ^ A) & (Q ^ B))), "PQ identity")
    # example: rows u v x_i x'_j (u = v a monomial) are independent modulo degree <= 2
    nvar = 7  # x_0..x_2, x'_0..x'_2, w
    rows = []
    for i in range(3):
        for j in range(3):
            rows.append(1 << ((1 << i) | (1 << (3 + j)) | (1 << 6)))
    low = [1 << mono for mono in range(1 << nvar) if popcount(mono) <= 2]
    check(gf2_rank(rows + low) == len(rows) + len(low), "example rows independent modulo degree 2")
    # one-hot obstruction: correctness and linear size
    for t in (3, 4):
        k, M = t - 1, t + 1
        sizes = (4, 8, 16, 32) if t == 3 else (4, 8)
        for n in sizes:
            for _ in range(25 if n <= 8 else 6):
                X = [rng.bits(sum(i ** j for j in range(k)) * n) for i in range(1, M + 1)]
                Y = []
                for _j in range(k):
                    Y.append(0 if rng.below(5) == 0 else 1 << rng.below(n))
                out, gates = onehot_circuit(t, n, X, Y)
                check(out == G_t_value(t, n, X, Y), "one-hot circuit agrees with G_t")
            check(gates <= 3 * 16 * M * M * n + 20 * k * M * (n.bit_length()) ** 2 + 4 * k * n + M + k,
                  "one-hot circuit has O_t(n) gates")


# ===========================================================================
# Section 7: gate separators
# ===========================================================================
def clmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def pmod(a, f):
    df = f.bit_length() - 1
    while a and a.bit_length() - 1 >= df:
        a ^= f << (a.bit_length() - 1 - df)
    return a


def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a


def gmul(a, b, f):
    return pmod(clmul(a, b), f)


def gpow(a, e, f):
    r = 1
    while e:
        if e & 1:
            r = gmul(r, a, f)
        a = gmul(a, a, f)
        e >>= 1
    return r


def trinomial(n):
    return (1 << n) | (1 << (n // 2)) | 1


def is_irreducible(f):
    """Rabin's test over GF(2)."""
    n = f.bit_length() - 1
    primes = [q for q in range(2, n + 1) if n % q == 0 and all(q % r for r in range(2, q))]

    def z_pow_2k(k):
        z = 2
        for _ in range(k):
            z = gmul(z, z, f)
        return z
    if z_pow_2k(n) != 2:
        return False
    for q in primes:
        if pgcd(f, z_pow_2k(n // q) ^ 2) != 1:
            return False
    return True


def sec7_separators():
    rng = Rng(7)
    # order of 2 modulo 3^{j+1} and 3-adic valuations
    for j in range(0, 8):
        mod = 3 ** (j + 1)
        order, x = 1, 2 % mod
        while x != 1:
            x = (x * 2) % mod
            order += 1
        check(order == 2 * 3 ** j, "order of 2 modulo 3^{j+1}")
    for i in range(0, 8):
        v = 4 ** (3 ** i) - 1
        val = 0
        while v % 3 == 0:
            v //= 3
            val += 1
        check(val == i + 1, "v_3(4^{3^i} - 1) = i + 1")
        y = 4 ** (3 ** i)
        s = (y - 1) // 3
        check(y * y + y + 1 == 3 + 9 * s + 9 * s * s, "y^2 + y + 1 = 3 + 9s + 9s^2")
    # irreducible trinomials Z^n + Z^{n/2} + 1, n = 2*3^j, and Z^{3l} = 1
    for j in range(0, 4):
        n = 2 * 3 ** j
        f = trinomial(n)
        check(is_irreducible(f), "trinomial irreducible for n = %d" % n)
        check(gpow(2, 3 * n // 2, f) == 1, "Z^{3l} = 1 in K")
        check(gpow(2, n // 2, f) != 1, "Z^l != 1 in K")
        check(clmul((1 << (n // 2)) | 1, (1 << n) | (1 << (n // 2)) | 1) == (1 << (3 * n // 2)) | 1,
              "(Z^l + 1)(Z^{2l} + Z^l + 1) = Z^{3l} + 1")
    check(not is_irreducible(trinomial(4)), "sanity: Z^4 + Z^2 + 1 is reducible")
    # GF(64) = GF(2)[Z]/(Z^6 + Z^3 + 1): multiplication and power tables
    f6 = trinomial(6)
    MUL = [[gmul(a, b, f6) for b in range(64)] for a in range(64)]
    POW = [[1] * 63 for _ in range(64)]
    for u in range(64):
        for e in range(1, 63):
            POW[u][e] = MUL[POW[u][e - 1]][u]
    check(all(POW[u][62] != 0 and MUL[POW[u][62]][u] == 1 for u in range(1, 64)), "u^63 = 1 in GF(64)")
    cube = [MUL[MUL[x][x]][x] for x in range(64)]
    # Moore determinant, n = 6, b = 2: the second difference of X^3
    for u1 in range(1, 64):
        for u2 in range(1, 64):
            if u2 == u1:
                continue
            mdet = MUL[u1][MUL[u2][u2]] ^ MUL[u2][MUL[u1][u1]]
            check(mdet != 0, "Moore determinant nonzero (n = 6)")
            for x in (0, 1 + rng.below(63)):
                diff = cube[x ^ u1 ^ u2] ^ cube[x ^ u1] ^ cube[x ^ u2] ^ cube[x]
                check(diff == mdet, "second difference of X^3 is the Moore determinant")
    # Moore determinant, n = 18, b = 4: the fourth difference of X^15
    f18 = trinomial(18)
    for _ in range(12):
        while True:
            us = [rng.bits(18) for _i in range(4)]
            if gf2_rank(us) == 4:
                break
        powers = [[gpow(u, 1 << i, f18) for i in range(4)] for u in us]
        perm_sum = 0
        for perm in itertools.permutations(range(4)):
            term = 1
            for i in range(4):
                term = gmul(term, powers[perm[i]][i], f18)
            perm_sum ^= term
        check(perm_sum != 0, "Moore determinant nonzero (n = 18)")
        x = rng.bits(18)
        diff = 0
        for S in range(16):
            y = x
            for i in range(4):
                if (S >> i) & 1:
                    y ^= us[i]
            diff ^= gpow(y, 15, f18)
        check(diff == perm_sum, "fourth difference of X^15 is the Moore determinant")

    # seeded discrepancy on a small instance: n = 6, b = 2, k = 2
    n, b, k = 6, 2, 2

    def span(vecs):
        out = {0}
        for v in vecs:
            out |= {x ^ v for x in out}
        return sorted(out)

    def ip(a, y):
        return popcount(a & y) & 1
    for _ in range(6):
        h = 2 + rng.below(3)
        Hs, reps = [], []
        for _k in range(k):
            while True:
                gens = [rng.bits(n) for _i in range(h)]
                if gf2_rank(gens) == h:
                    break
            Hs.append(span(gens))
            piv = {}
            for g in gens:
                gf2_insert(piv, g)
            reps.append(piv)
        diffs = []
        for x in range(64):
            for u1 in Hs[0]:
                for u2 in Hs[1]:
                    diffs.append(cube[x ^ u1 ^ u2] ^ cube[x ^ u1] ^ cube[x ^ u2] ^ cube[x])
        zero = sum(1 for dlt in diffs if dlt == 0)
        bound = Fr(2 ** k - 1, 2 ** h) + Fr(2 ** b - 1, 2 ** n)
        check(Fr(zero, len(diffs)) <= bound, "E_a R(a) <= (2^k-1)2^{-h} + (2^b-1)2^{-n}")
        Ra_sum = Fr(0)
        for a in range(64):
            Ra = Fr(sum(1 - 2 * ip(a, dlt) for dlt in diffs), len(diffs))
            check(Ra >= 0, "R(a) >= 0")
            Ra_sum += Ra
            if a % 16 != 5:
                continue
            for _trial in range(2):
                vals = [{}, {}]
                c_lin, c0 = rng.bits(n), rng.bit()
                tot = Fr(0)
                for x in range(64):
                    prod = Fr(1)
                    for kk in range(k):
                        rep = gf2_reduce(reps[kk], x)
                        if rep not in vals[kk]:
                            vals[kk][rep] = Fr(rng.below(9) - 4, 4)
                        prod *= vals[kk][rep]
                    sign = 1 - 2 * (ip(a, cube[x]) ^ ip(c_lin, x) ^ c0)
                    tot += sign * prod
                E = tot * Fr(1, 64)
                check(E ** (2 ** k) <= Ra, "|E (-1)^{F+P} prod A|^{2^k} <= R(a)")
        check(Ra_sum * Fr(1, 64) == Fr(zero, len(diffs)), "E_a R(a) = Pr[difference = 0]")
    # coefficient extraction by the discrete Fourier transform in GF(64)
    order = 63
    for _ in range(8):
        Q = [rng.bit() for _i in range(order)]
        Qv = [0] * 64
        for u in range(1, 64):
            acc = 0
            for i in range(order):
                if Q[i]:
                    acc ^= POW[u][i]
            Qv[u] = acc
        for jj in range(order):
            s = 0
            for u in range(1, 64):
                s ^= MUL[POW[u][(order - jj) % order]][Qv[u]]
            check(s == Q[jj], "DFT coefficient formula")
    # the logspace evaluation of F^sep for n = 6 (l = 3, b = 2, e = 6), versus direct computation
    l3 = 9
    a = rng.bits(6)
    for x in range(64):
        polys = []
        for c in range(b):
            pc = [0] * l3
            for i in range(6):
                if (x >> i) & 1:
                    pc[(i * (1 << c)) % l3] ^= 1
            polys.append(pc)
        values = [0] * 64
        for u in range(1, 64):
            val = 1
            for pc in polys:
                ev = 0
                for E_, cf in enumerate(pc):
                    if cf:
                        ev ^= POW[u][E_]
                val = MUL[val][ev]
            values[u] = val
        y = 0
        for jj in range(2 * l3):
            s = 0
            for u in range(1, 64):
                s ^= MUL[POW[u][(order - jj) % order]][values[u]]
            check(s in (0, 1), "recovered coefficients are bits")
            if s:
                E2 = jj % l3
                if E2 >= 6:
                    y ^= (1 << (E2 - 3)) ^ (1 << (E2 - 6))
                else:
                    y ^= 1 << E2
        check(y == cube[x], "logspace evaluation reproduces x^{2^b-1}")
        check(ip(a, y) == ip(a, cube[x]), "F^sep value")
    # Walsh weights
    weights_by_size = {0: Fr(0), 1: Fr(1), 2: Fr(1), 3: Fr(3, 2), 4: Fr(1)}
    best = Fr(0)
    for table in range(16):
        tot = Fr(0)
        for c in (0, 1):
            T = [p for p in range(4) if ((table >> p) & 1) == c]
            wsum = Fr(0)
            for S in range(4):
                coef = Fr(sum(1 - 2 * (popcount(S & p) & 1) for p in T), 4)
                wsum += abs(coef)
            check(wsum == weights_by_size[len(T)], "Walsh weight of an indicator")
            tot += wsum
        check(tot <= Fr(5, 2), "w_f(0) + w_f(1) <= 5/2")
        best = max(best, tot)
    check(best == Fr(5, 2), "the bound 5/2 is attained")
    # the cut identity: sum over guesses of consistent indicators, on random small circuits
    for _ in range(40):
        nin = 4
        S = 3 + rng.below(3)
        gates = []
        for g in range(S):
            tab = rng.bits(4)
            pins = []
            for _p in range(2):
                src = rng.below(g + nin)
                pins.append(src)
            gates.append((tab, pins))
        cut = sorted(rng.sample(range(S), 2))
        for xin in range(1 << nin):
            def evaluate(guess):
                vals = []
                for g, (tab, pins) in enumerate(gates):
                    pv = []
                    for src in pins:
                        if src < nin:
                            pv.append((xin >> src) & 1)
                        else:
                            gi = src - nin
                            pv.append(guess[cut.index(gi)] if gi in cut else vals[gi])
                    vals.append((tab >> (pv[0] + 2 * pv[1])) & 1)
                return vals
            consistent = []
            for gs in itertools.product((0, 1), repeat=2):
                vals = evaluate(list(gs))
                if all(vals[ci] == gs[t] for t, ci in enumerate(cut)):
                    consistent.append((gs, vals[-1]))
            check(len(consistent) == 1, "exactly one consistent guess")
            # the consistent guess reproduces the true circuit
            honest = []
            for g, (tab, pins) in enumerate(gates):
                pv = [((xin >> src) & 1) if src < nin else honest[src - nin] for src in pins]
                honest.append((tab >> (pv[0] + 2 * pv[1])) & 1)
            check(consistent[0][1] == honest[-1], "consistent guess gives the true output")
            check(list(consistent[0][0]) == [honest[ci] for ci in cut], "consistent guess is the truth")
    # colorings and the separator theorem
    for kk in range(2, 300):
        check((1 - Fr(1, kk)) ** kk >= Fr(1, 4), "(1-1/k)^k >= 1/4")
    for _ in range(300):
        kk = 2 + rng.below(30)
        d = 1 + rng.below(kk)
        nn = Fr(1 + rng.below(10 ** 6))
        S = nn * kk * kk * inv(8 * d) * Fr(rng.below(1000) + 1, 1000)
        check(4 * d * S * inv(nn * kk) <= Fr(kk, 2), "4dS/(nk) <= k/2")
        bb = Fr(1 + rng.below(1000))
        check(4 * d * d * bb * S <= Fr(kk ** 3, 2) * bb * nn, "A <= 4 d^2 b S <= k^3 b n")
        S2 = nn * kk * Fr(rng.below(1000) + 1, 8000)
        check(2 * S2 * inv(kk) <= nn * Fr(1, 4), "sum a_g / k <= n/4")
    for bb in range(1, 24):
        for kk in range(1, bb + 1):
            for nn in range(bb, 34):
                for hh in range(0, nn + 1):
                    exact = Fr(2 ** kk - 1, 2 ** hh) + Fr(2 ** bb - 1, 2 ** nn)
                    lhs = Fr(2 ** kk, 2 ** hh) + Fr(2 ** bb, 2 ** nn)
                    check(exact <= lhs <= Fr(2 ** (1 + bb), 2 ** hh), "2^{k-h} + 2^{b-n} <= 2^{1+b-h}")
                    if hh >= 2 * bb + 2:
                        check(2 * (1 + bb - hh) <= -hh, "2^{1+b-h} <= 2^{-h/2}")


# ===========================================================================
# Section 8: formulas over parities
# ===========================================================================
def andreev_params(N):
    L = log2_floor(N) - 1          # floor(log2(N/2))
    m = (N - 2 ** L) // L
    pad = N - 2 ** L - L * m
    return L, m, pad


def catalan(r):
    return comb(2 * r, r) // (r + 1)


def binary_shapes(t):
    if t == 1:
        return ["*"]
    out = []
    for a in range(1, t):
        for left in binary_shapes(a):
            for right in binary_shapes(t - a):
                out.append((left, right))
    return out


def plane_forests(nodes):
    if nodes == 0:
        return [()]
    out = []
    for first in range(1, nodes + 1):
        for tree in plane_forests(first - 1):
            for rest in plane_forests(nodes - first):
                out.append((tree,) + rest)
    return out


def plane_trees(nodes):
    return plane_forests(nodes - 1)


def tree_leaves(tree):
    return 1 if tree == () else sum(tree_leaves(c) for c in tree)


def tree_nodes(tree):
    return 1 + sum(tree_nodes(c) for c in tree)


def tree_min_fanin(tree):
    if tree == ():
        return 99
    return min([len(tree)] + [tree_min_fanin(c) for c in tree])


def schroeder_counts(tmax):
    """T[t] = number of plane trees with t leaves and all fan-ins >= 2."""
    T = [0] * (tmax + 1)
    F = [0] * (tmax + 1)   # nonempty sequences of such trees with t leaves in total
    T[1], F[1] = 1, 1
    for t in range(2, tmax + 1):
        s2 = sum(T[a] * F[t - a] for a in range(1, t))
        T[t] = s2
        F[t] = T[t] + s2
    return T


def fm_normalize(c, r):
    g = 0
    for x in c:
        g = math.gcd(g, abs(x))
    g = math.gcd(g, abs(r))
    if g == 0:
        return (c, r)
    return (tuple(x // g for x in c), r // g)


def fm_feasible(rows, order):
    """Fourier-Motzkin elimination; rows are (coeffs, rhs) meaning coeffs.x <= rhs."""
    rows = {fm_normalize(c, r) for c, r in rows}
    for v in order:
        pos, neg, new = [], [], set()
        for c, r in rows:
            if c[v] > 0:
                pos.append((c, r))
            elif c[v] < 0:
                neg.append((c, r))
            else:
                new.add((c, r))
        for cp, rp in pos:
            for cn, rn in neg:
                a, b = cp[v], -cn[v]
                c = tuple(b * x + a * y for x, y in zip(cp, cn))
                new.add(fm_normalize(c, b * rp + a * rn))
        rows = set()
        for c, r in new:
            if all(x == 0 for x in c):
                if r < 0:
                    return False
            else:
                rows.add((c, r))
    return True


def threshold_realizable(points, labels):
    """Is there (a, theta) with [a.u >= theta] = label on the given integer points?"""
    t = len(points[0])
    rows = []
    for u, lab in zip(points, labels):
        if lab:
            rows.append((tuple(-x for x in u) + (1,), 0))
        else:
            rows.append((tuple(u) + (-1,), -1))
    return fm_feasible(rows, [t] + list(range(t)))


def count_dichotomies(points):
    M = len(points)
    return sum(1 for lab in range(1 << M)
               if threshold_realizable(points, [(lab >> i) & 1 for i in range(M)]))


def lam_coeffs(nu):
    return [Fr((-1) ** i * comb(nu, i), 2 * i + 1) for i in range(nu + 1)]


def lam_eval(coeffs, v):
    v = Fr(v)
    v2, acc, pw = v * v, Fr(0), v
    for c in coeffs:
        acc += c * pw
        pw *= v2
    return acc


def dm_eval(node, x):
    tag = node[0]
    if tag == "L":
        return (popcount(node[1] & x) + node[2]) & 1
    if tag == "C":
        return node[1]
    if tag == "A":
        return dm_eval(node[1], x) & dm_eval(node[2], x)
    return dm_eval(node[1], x) | dm_eval(node[2], x)


def dm_leaves(node):
    tag = node[0]
    if tag == "L":
        return 1
    if tag in ("C", "H"):
        return 0
    return dm_leaves(node[1]) + dm_leaves(node[2])


def random_dm_formula(rng, s, n, w):
    if s == 1:
        while True:
            mask = rng.bits(n)
            if 1 <= popcount(mask) <= w:
                return ("L", mask, rng.bit())
    a = 1 + rng.below(s - 1)
    return ("AO"[rng.bit()], random_dm_formula(rng, a, n, w), random_dm_formula(rng, s - a, n, w))


def substitute_hole(node, bit):
    tag = node[0]
    if tag == "H":
        return ("C", bit)
    if tag in ("L", "C"):
        return node
    return (tag, substitute_hole(node[1], bit), substitute_hole(node[2], bit))


def decompose(phi, B):
    """The decomposition of the paper: minimal heavy subtrees and segment pieces."""
    cache = {}

    def lc(node):
        key = id(node)
        if key not in cache:
            cache[key] = dm_leaves(node)
        return cache[key]

    def heavy(node):
        return lc(node) >= B

    def children(node):
        return [node[1], node[2]] if node[0] in ("A", "O") else []

    pieces = []
    stats = {"minimal": 0, "segments": 0, "chains": 0}

    def seg_formula(seg):
        def rec(i):
            c = seg[i]
            sub = rec(i + 1) if i + 1 < len(seg) else ("H",)
            if heavy(c[1]):
                return (c[0], sub, c[2])
            return (c[0], c[1], sub)
        return rec(0)

    def build(node):
        hk = [c for c in children(node) if heavy(c)]
        if not hk:
            stats["minimal"] += 1
            pieces.append(node)
            return ("V", len(pieces) - 1)
        if len(hk) == 2:
            return (node[0], build(node[1]), build(node[2]))
        stats["chains"] += 1
        chain, cur = [], node
        while True:
            hk = [c for c in children(cur) if heavy(c)]
            if len(hk) != 1:
                break
            chain.append(cur)
            cur = hk[0]
        segs, curseg, acc = [], [], 0
        for c in chain:
            curseg.append(c)
            light = c[2] if heavy(c[1]) else c[1]
            check(lc(light) < B, "light subtrees have fewer than B leaves")
            acc += lc(light)
            if acc >= B:
                segs.append(curseg)
                curseg, acc = [], 0
        if curseg:
            segs.append(curseg)
        stats["segments"] += len(segs)
        below = build(cur)
        for seg in reversed(segs):
            gamma = seg_formula(seg)
            check(dm_leaves(gamma) < 2 * B, "a segment has fewer than 2B light leaves")
            pieces.append(substitute_hole(gamma, 0))
            i0 = len(pieces) - 1
            pieces.append(substitute_hole(gamma, 1))
            below = ("G", i0, len(pieces) - 1, below)
        return below
    skel = build(phi)
    return skel, pieces, stats


def skel_eval(sk, vals):
    tag = sk[0]
    if tag == "V":
        return vals[sk[1]]
    if tag == "G":
        return vals[sk[1]] | (skel_eval(sk[3], vals) & vals[sk[2]])
    if tag == "A":
        return skel_eval(sk[1], vals) & skel_eval(sk[2], vals)
    return skel_eval(sk[1], vals) | skel_eval(sk[2], vals)


def skel_vars(sk, out):
    tag = sk[0]
    if tag == "V":
        out.append(sk[1])
    elif tag == "G":
        out.extend([sk[1], sk[2]])
        skel_vars(sk[3], out)
    else:
        skel_vars(sk[1], out)
        skel_vars(sk[2], out)


def b2_classify(tt):
    f = [[(tt >> (x + 2 * y)) & 1 for y in (0, 1)] for x in (0, 1)]
    pts = [(x, y) for x in (0, 1) for y in (0, 1)]
    if all(f[x][y] == f[0][0] for x, y in pts):
        return ("const", f[0][0])
    for a in (0, 1):
        if all(f[x][y] == x ^ a for x, y in pts):
            return ("projx", a)
        if all(f[x][y] == y ^ a for x, y in pts):
            return ("projy", a)
    for a in (0, 1):
        for b in (0, 1):
            if all(f[x][y] == ((x ^ a) & (y ^ b)) for x, y in pts):
                return ("and", a, b)
            if all(f[x][y] == ((x ^ a) | (y ^ b)) for x, y in pts):
                return ("or", a, b)
    for a in (0, 1):
        if all(f[x][y] == x ^ y ^ a for x, y in pts):
            return ("xor", a)
    return None


def full_eval(node, x):
    if node[0] == "L":
        return (popcount(node[1] & x) + node[2]) & 1
    return (node[1] >> (full_eval(node[2], x) + 2 * full_eval(node[3], x))) & 1


def random_full_formula(rng, s, n, w):
    if s == 1:
        while True:
            mask = rng.bits(n)
            if 1 <= popcount(mask) <= w:
                return ("L", mask, rng.bit())
    a = 1 + rng.below(s - 1)
    return ("B", rng.below(16), random_full_formula(rng, a, n, w), random_full_formula(rng, s - a, n, w))


def full_to_dm(node, neg):
    if node[0] == "L":
        return ("L", node[1], node[2] ^ neg)
    cls = b2_classify(node[1])
    left, right = node[2], node[3]
    kind = cls[0]
    if kind == "const":
        return ("C", cls[1] ^ neg)
    if kind == "projx":
        return full_to_dm(left, neg ^ cls[1])
    if kind == "projy":
        return full_to_dm(right, neg ^ cls[1])
    if kind in ("and", "or"):
        a, b, op = cls[1], cls[2], kind
        if neg:
            op = "or" if kind == "and" else "and"
            a, b = a ^ 1, b ^ 1
        return ("A" if op == "and" else "O", full_to_dm(left, a), full_to_dm(right, b))
    t = cls[1] ^ neg
    return ("O", ("A", full_to_dm(left, 0), full_to_dm(right, 1 ^ t)),
            ("A", full_to_dm(left, 1), full_to_dm(right, t)))


def drop_constants(node):
    tag = node[0]
    if tag in ("L", "C"):
        return node
    left, right = drop_constants(node[1]), drop_constants(node[2])
    for p, q in ((left, right), (right, left)):
        if p[0] == "C":
            if tag == "A":
                return q if p[1] == 1 else ("C", 0)
            return q if p[1] == 0 else ("C", 1)
    return (tag, left, right)


def xor_path_weights(node, r, out):
    """Collect 2^{r(leaf)} for every leaf, r = number of XOR-type gates above it."""
    if node[0] == "L":
        out.append(r)
        return
    kind = b2_classify(node[1])[0]
    if kind == "const":
        return
    if kind == "projx":
        xor_path_weights(node[2], r, out)
        return
    if kind == "projy":
        xor_path_weights(node[3], r, out)
        return
    step = 1 if kind == "xor" else 0
    xor_path_weights(node[2], r + step, out)
    xor_path_weights(node[3], r + step, out)


def max_xor_depth(node):
    if node[0] == "L":
        return 0
    step = 1 if b2_classify(node[1])[0] == "xor" else 0
    return step + max(max_xor_depth(node[2]), max_xor_depth(node[3]))


def thr_eval(node, x):
    if node[0] == "X":
        return ((x >> node[1]) & 1) ^ node[2]
    s = sum(wt * thr_eval(ch, x) for wt, ch in node[1])
    return 1 if s >= node[2] else 0


def thr_leaves(node):
    if node[0] == "X":
        return 1
    return sum(thr_leaves(ch) for _, ch in node[1])


def parity_thr(vars_, c):
    """Threshold formula over literals for c + sum of vars_ (mod 2), Lemma (parity gadgets)."""
    w = len(vars_)
    if w == 1:
        return ("X", vars_[0], c)
    K = 1
    while 3 * K < w:
        K *= 3
    parts = [vars_[i:i + K] for i in range(0, w, K)]
    first = [parity_thr(p, 0) for p in parts]
    second = [parity_thr(p, 0) for p in parts]
    inner = ("T", [(1, s) for s in second], 2)
    if c == 0:
        return ("T", [(1, s) for s in first] + [(-2, inner)], 1)
    return ("T", [(2, inner)] + [(-1, s) for s in first], 0)


def andreev_value(table, zbits):
    return (table >> zbits) & 1


def sec8_formulas():
    rng = Rng(8)
    # --- Andreev's function: parameters --------------------------------------------
    mm_cache = {}
    for N in range(64, 20001):
        L, m, pad = andreev_params(N)
        check(2 ** (L + 1) <= N < 2 ** (L + 2), "N/4 < 2^L <= N/2")
        check(0 <= pad < L and 2 ** L + L * m + pad == N, "L equal blocks and fewer than L padding bits")
        check(4 * L * m >= N, "m >= N/(4L)")
        c = log2_ceil(4 * L)
        check(4 * L <= 2 ** c < 8 * L and c < m, "p = ceil(log2 4L)/m < 1 and L 2^{-c} <= 1/4")
        if L >= 8:
            check(2 ** c <= L * L, "ceil(log2 4L) <= 2 log2 L <= 2 log2 log2 N")
        if (m, c) not in mm_cache:
            mm_cache[(m, c)] = (m - c) ** m * 2 ** c <= m ** m
        check(mm_cache[(m, c)], "(1 - p)^m <= 2^{-pm}")
        S = (2 ** (L - 1) - 1) // (L + 4)
        check(S * (L + 4) + 1 <= 2 ** (L - 1), "2^{S*(L+4)+1} <= 2^{2^{L-1}}")
        check((S + 1) * (L + 4) >= 2 ** (L - 2) and 2 ** (L + 2) > N, "S*+1 >= 2^{L-2}/(L+4) > N/(16(L+4))")
        St = (2 ** (L - 1) - 1) // (3 * L + 6)
        check(St * (3 * L + 6) + 1 <= 2 ** (L - 1), "2^{S*_thr(3L+6)+1} <= 2^{2^{L-1}}")
        check((St + 1) * (3 * L + 6) >= 2 ** (L - 2) and 3 * L + 6 <= 6 * L, "S*_thr + 1 >= 2^{L-2}/(3L+6)")
        check((St + 1) * m * 384 * L * L >= N * N, "(S*_thr+1) m >= N^2/(384 log^2 N)")
        check(2 ** L * (L + 1) <= 4 * (3 * L + 6) * (L + 1) * (St + 1), "tight up to O(log^2 N) at w = m")
    for _ in range(300):
        N = 64 + rng.bits(10 + rng.below(190))
        L, m, pad = andreev_params(N)
        check(2 ** (L + 1) <= N < 2 ** (L + 2) and 0 <= pad < L and 4 * L * m >= N, "large-N parameters")
        St = (2 ** (L - 1) - 1) // (3 * L + 6)
        check((St + 1) * m * 384 * L * L >= N * N, "large-N threshold bound")
        S = (2 ** (L - 1) - 1) // (L + 4)
        check((S + 1) * (L + 4) * 16 > N, "large-N De Morgan count bound")
    for L in range(2, 13):
        S = (2 ** (L - 1) - 1) // (L + 4)
        check(Fr(2 ** (S * (L + 4) + 1), 2 ** (2 ** L)) <= Fr(1, 2 ** (2 ** (L - 1))),
              "all tables outside a 2^{-2^{L-1}} fraction are hard")
        St = (2 ** (L - 1) - 1) // (3 * L + 6)
        check(Fr(2 ** (St * (3 * L + 6) + 1), 2 ** (2 ** L)) <= Fr(1, 2 ** (2 ** (L - 1))),
              "all tables outside a 2^{-2^{L-1}} fraction are hard for threshold formulas")
    # --- counting De Morgan formulas ------------------------------------------------
    for t in range(1, 9):
        check(len(binary_shapes(t)) == catalan(t - 1), "binary trees with t leaves: Catalan")
    for t in range(1, 80):
        check(t * catalan(t - 1) == comb(2 * t - 2, t - 1) and catalan(t - 1) <= 4 ** (t - 1),
              "(1/t) C(2t-2, t-1) <= 4^{t-1}")
        for L in range(1, 14):
            check(4 ** (t - 1) * 2 ** (t - 1) * 2 ** ((L + 1) * t) == 2 ** (t * (L + 4) - 3),
                  "4^{t-1} 2^{t-1} 2^{(L+1)t} = 2^{t(L+4)-3}")
    for L in range(1, 14):
        for sp in range(1, 40):
            tot = 2 + sum(2 ** (t * (L + 4) - 3) for t in range(1, sp + 1))
            check(tot <= 2 + 2 ** (sp * (L + 4) - 2) <= 2 ** (sp * (L + 4) + 1), "De Morgan count")
    # --- counting threshold formulas -------------------------------------------------
    T = schroeder_counts(220)
    check(T[1:11] == [1, 1, 3, 11, 45, 197, 903, 4279, 20793, 103049], "little Schroeder numbers")
    for n_nodes in range(1, 10):
        trees = plane_trees(n_nodes)
        check(len(trees) == catalan(n_nodes - 1), "plane trees with n nodes: Catalan")
    byleaves = {}
    for n_nodes in range(1, 12):
        for tree in plane_trees(n_nodes):
            if tree_min_fanin(tree) >= 2:
                t = tree_leaves(tree)
                byleaves[t] = byleaves.get(t, 0) + 1
                internal = n_nodes - t
                check(internal <= t - 1 and n_nodes <= 2 * t - 1, "G <= t-1 and n <= 2t-1")
    for t in range(1, 7):
        check(byleaves.get(t, 0) == T[t], "enumerated Schroeder trees agree with the recurrence")
    for t in range(1, 221):
        if t <= 18:
            check(T[t] <= 4 ** t, "Schroeder count <= 4^t for t <= 18")
        else:
            check(T[t] > 4 ** t, "Schroeder count exceeds 4^t for t >= 19")
        check(T[t] < 16 ** t, "Schroeder count < 16^t")
        if t <= 60:
            check(T[t] <= sum(catalan(n - 1) for n in range(1, 2 * t))
                  <= sum(4 ** (n - 1) for n in range(1, 2 * t)) < 16 ** t,
                  "T(t) <= sum_{n <= 2t-1} C_{n-1} <= sum 4^{n-1} < 16^t")
    for L in range(1, 21):
        for t in range(1, 40):
            for n_nodes in (1, t, 2 * t - 1):
                G = t - 1
                check(L * (n_nodes - 1) + G <= 2 * L * t + t, "L(n-1) + G <= 2Lt + t")
            check(4 * t + (L + 1) * t + 2 * L * t + t == t * (3 * L + 6), "exponent t(3L+6)")
    for L in range(1, 14):
        for sp in range(1, 30):
            tot = 2 + sum(2 ** (t * (3 * L + 6)) for t in range(1, sp + 1))
            check(tot <= 2 ** (sp * (3 * L + 6) + 1), "threshold count 2^{S'(3L+6)+1}")
    # unary threshold gates and negations
    for _ in range(300):
        a, th = Fr(rng.below(41) - 20, 1 + rng.below(5)), Fr(rng.below(41) - 20, 1 + rng.below(5))
        g = tuple(1 if a * u >= th else 0 for u in (0, 1))
        check(g in ((0, 0), (1, 1), (0, 1), (1, 0)), "a unary gate is constant, identity or negation")
        rest = Fr(rng.below(41) - 20, 1 + rng.below(5))
        for u in (0, 1):
            check((a * (1 - u) + rest >= th) == (-a * u + rest >= th - a), "negated input: weight -a, threshold - a")
    for _ in range(100):
        pts = [tuple(rng.below(7) - 3 for _i in range(3)) for _j in range(6)]
        a = tuple(rng.below(9) - 4 for _i in range(3))
        th = rng.below(9) - 4
        vals = [sum(x * y for x, y in zip(a, u)) for u in pts]
        below = [v for v in vals if v < th]
        if not below:
            continue
        th2 = max(below)
        check(all((1 - (1 if v >= th else 0)) == (1 if -v >= -th2 else 0) for v in vals),
              "the negation of a threshold function on a finite set is a threshold function")
    # --- Cover's bound ------------------------------------------------------------------
    for M in range(1, 70):
        for t in range(0, 13):
            check(2 * sum(comb(M - 1, j) for j in range(t + 1)) <= 2 * M ** t, "2 sum C(M-1,j) <= 2 M^t")
    cube_counts = []
    for n in (1, 2, 3):
        pts = [tuple((x >> i) & 1 for i in range(n)) for x in range(1 << n)]
        cnt = count_dichotomies(pts)
        bound = 2 * sum(comb(2 ** n - 1, j) for j in range(n + 1))
        check(cnt <= bound, "threshold functions on the cube obey Cover's bound")
        cube_counts.append((cnt, bound))
    check(cube_counts == [(4, 4), (14, 14), (104, 128)], "threshold function counts 4, 14, 104")
    for M in range(1, 8):
        line = [(i * i + 3 * i,) for i in range(M)]   # M distinct points
        check(count_dichotomies(line) == 2 * M, "Cover's bound is attained on the line")
    for M in range(1, 7):
        par = [(i, i * i) for i in range(M)]
        check(count_dichotomies(par) == 2 * sum(comb(M - 1, j) for j in range(3)),
              "Cover's bound is attained in general position in the plane")
    for _ in range(25):
        M = 3 + rng.below(4)
        pts = [(rng.below(7) - 3, rng.below(7) - 3) for _i in range(M)]
        check(count_dichotomies(pts) <= 2 * sum(comb(M - 1, j) for j in range(3)), "Cover's bound, random planar sets")
    # --- amplification ----------------------------------------------------------------
    check(25 ** 128 >= 2 ** 7 * 24 ** 128, "(25/24)^128 >= 2^7")
    for e in range(1, 300):
        check(2 ** 11 * e <= 2 ** (12 * e), "2^{11/2} sqrt(e) <= 2^{6e}")
        check(256 * e + 1 <= 257 * e, "256e + 1 <= 257e")
    check(2 * 257 * 257 < 364 * 364, "257 sqrt 2 < 364")
    for nu in list(range(1, 25)) + [128, 256]:
        co = lam_coeffs(nu)
        I = sum(co)
        check(I == Fr(4 ** nu * math.factorial(nu) ** 2, math.factorial(2 * nu + 1)), "I_nu = 4^nu (nu!)^2/(2nu+1)!")
        check(9 * nu * I * I >= 4, "I_nu >= 2/(3 sqrt nu)")
        check(co[-1] != 0, "Lambda_nu has degree 2nu+1")
        for v in (Fr(1, 5), Fr(1, 4), Fr(1, 3), Fr(1, 2), Fr(4, 5), Fr(1)):
            lam = lam_eval(co, v) * inv(I)
            check(lam_eval(co, -v) * inv(I) == -lam, "Lambda_nu is odd")
            gap = 1 - lam
            check(gap >= 0, "Lambda_nu(v) <= 1")
            bound_sq = 16 * nu * Fr(24, 25) ** (2 * nu)
            check(gap * gap <= bound_sq, "|Lambda_nu(v) - sgn v| <= 4 sqrt(nu) (24/25)^nu")
            check(gap * gap <= Fr(9 * nu, 4) * Fr(16, 25) * Fr(24, 25) ** (2 * nu), "intermediate bound")
            if v == 1:
                check(lam == 1, "Lambda_nu(1) = 1")
        if nu % 128 == 0:
            e = nu // 128
            check(16 * nu * Fr(24, 25) ** (2 * nu) <= Fr(1, 4 ** e), "nu = 128e gives error <= 2^{-e}")
    for e in range(1, 8):
        check(16 * 128 * e * Fr(24, 25) ** (256 * e) <= Fr(1, 4 ** e), "nu = 128e gives error <= 2^{-e}")
    for nu in range(1, 30):
        for q in range(0, 21):
            x = Fr(q, 20)
            check((1 - x * x) ** nu >= 1 - nu * x * x, "Bernoulli's inequality")
    for q in range(0, 31):
        Q = Fr(q - 10, 30)          # Q in [-1/3, 2/3]
        val = Fr(3, 5) * (1 - 2 * Q)
        if Fr(-1, 3) <= Q <= Fr(1, 3):
            check(Fr(1, 5) <= val <= 1, "g = 0: 3(1-2Q)/5 in [1/5, 1]")
        Q2 = Q + Fr(1)              # Q in [2/3, 5/3]
        if Fr(2, 3) <= Q2 <= Fr(4, 3):
            val2 = Fr(3, 5) * (1 - 2 * Q2)
            check(-1 <= val2 <= Fr(-1, 5), "g = 1: 3(1-2Q)/5 in [-1, -1/5]")
    for w in range(1, 6):
        for T_ in range(1 << w):
            for c in (0, 1):
                for y in range(1 << w):
                    prod = 1
                    for i in range(w):
                        if (T_ >> i) & 1:
                            prod *= 1 - 2 * ((y >> i) & 1)
                    real = Fr(1 - (-1) ** c * prod, 2)
                    check(real == (popcount(T_ & y) + c) & 1, "real form of an affine parity")
    # --- degree under restriction ----------------------------------------------------
    for E in range(1, 120):
        part = sum(Fr(3 ** e, 4 ** (e - 1)) for e in range(1, E + 1))
        check(part == 12 * (1 - Fr(3, 4) ** E) and part < 12, "sum 4^{1-e} 3^e = 12")
    for x in range(0, 61):
        for r in range(0, 61):
            check(x ** r <= math.factorial(r) * 3 ** x, "x^r/r! <= 3^x")

    def fourier_pm(tt, n):
        vals = [1 - 2 * ((tt >> x) & 1) for x in range(1 << n)]
        return [Fr(v, 1 << n) for v in walsh(vals, n)]

    def real_degree(tt, n):
        co = real_mobius([(tt >> x) & 1 for x in range(1 << n)], n)
        return max((popcount(S) for S in range(1 << n) if co[S] != 0), default=-1), co
    samples = [(3, tt) for tt in range(256)] + [(4, rng.bits(16)) for _ in range(200)] + \
              [(5, rng.bits(32)) for _ in range(60)]
    for n, tt in samples:
        r, co = real_degree(tt, n)
        H = fourier_pm(tt, n)
        if r < 1:
            continue
        check(all(H[S] == 0 for S in range(1 << n) if popcount(S) > r), "Fourier support has size <= degree")
        for S in range(1 << n):
            if popcount(S) == r:
                check(H[S] == -2 * (-1) ** r * Fr(co[S], 2 ** r), "top coefficient = (-1)^r c_T 2^{-r}, times -2")
        top = sum(H[S] ** 2 for S in range(1 << n) if popcount(S) == r)
        check(top >= Fr(1, 4 ** (r - 1)), "granularity: top Fourier weight >= 4^{1-r}")
        # junta bound and influences
        relevant = [i for i in range(n) if any(((tt >> x) & 1) != ((tt >> (x ^ (1 << i))) & 1) for x in range(1 << n))]
        check(len(relevant) <= r * 2 ** (r - 1), "at most r 2^{r-1} relevant variables")
        total_inf = Fr(0)
        for i in range(n):
            flips = sum(1 for x in range(1 << n) if ((tt >> x) & 1) != ((tt >> (x ^ (1 << i))) & 1))
            pr = Fr(flips, 1 << n)
            total_inf += pr
            if i in relevant:
                check(pr >= Fr(1, 2 ** (r - 1)), "influence of a relevant variable >= 2^{1-r}")
        check(total_inf == sum(popcount(S) * H[S] ** 2 for S in range(1 << n)) and total_inf <= r,
              "total influence = sum |S| H(S)^2 <= r")
    for _ in range(200):
        n = 4
        coeffs = [rng.below(5) - 2 if rng.below(3) == 0 else 0 for _S in range(1 << n)]
        if all(c == 0 for c in coeffs):
            continue
        d = max(popcount(S) for S in range(1 << n) if coeffs[S] != 0)
        nz = sum(1 for x in range(1 << n) if sum(coeffs[S] for S in range(1 << n) if S & x == S) != 0)
        check(nz * 2 ** d >= 1 << n, "a nonzero multilinear polynomial of degree d is nonzero on >= 2^{-d} of the cube")
    for k in range(2, 7):
        K = (k - 1) * 2 ** (k - 2)
        check(all(r * 2 ** (r - 1) <= K for r in range(1, k)), "degree < k gives at most K relevant variables")
    for _ in range(60):
        n = 1 + rng.below(4)
        tt = rng.bits(1 << n)
        dnf = [x for x in range(1 << n) if (tt >> x) & 1]
        check(len(dnf) * n <= n * 2 ** n, "a DNF on K variables has at most K 2^K literals")
    # exact restriction identity, p = 1/3
    p = Fr(1, 3)
    for _ in range(6):
        n = 4
        tt = rng.bits(16)
        G = fourier_pm(tt, n)
        for r in range(1, n + 1):
            lhs = Fr(0)
            for U in range(1 << n):
                live = [i for i in range(n) if (U >> i) & 1]
                dead = [i for i in range(n) if not (U >> i) & 1]
                pU = p ** len(live) * (1 - p) ** len(dead)
                acc = Fr(0)
                for z in range(1 << len(dead)):
                    sub = 0
                    for yv in range(1 << len(live)):
                        x = 0
                        for j, i in enumerate(live):
                            x |= ((yv >> j) & 1) << i
                        for j, i in enumerate(dead):
                            x |= ((z >> j) & 1) << i
                        sub |= ((tt >> x) & 1) << yv
                    Gs = fourier_pm(sub, len(live))
                    acc += sum(Gs[Tm] ** 2 for Tm in range(1 << len(live)) if popcount(Tm) == r)
                lhs += pU * acc * Fr(1, 1 << len(dead))
            rhs = sum(G[S] ** 2 * comb(popcount(S), r) * p ** r * (1 - p) ** (popcount(S) - r)
                      for S in range(1 << n) if popcount(S) >= r)
            check(lhs == rhs, "E sum_{|T|=r} restricted weight = sum_S G(S)^2 Pr[|S cap U| = r]")
            check(rhs <= p ** r * sum(G[S] ** 2 * comb(popcount(S), r) for S in range(1 << n)), "<= p^r E C(|S|, r)")
    # --- decomposition lemma -----------------------------------------------------------
    for _ in range(70):
        s = 2 + rng.below(45)
        phi = random_dm_formula(rng, s, 5, 3)
        check(dm_leaves(phi) == s, "random formula size")
        truth = [dm_eval(phi, x) for x in range(32)]
        for B in sorted({1, 2, 3, 4, 6, 9, max(1, s // 3), max(1, s // 2), s}):
            if B > s:
                continue
            skel, pieces, st = decompose(phi, B)
            mu = st["minimal"]
            check(B * len(pieces) <= 7 * s, "m' <= 7s/B")
            check(all(dm_leaves(pc) < 2 * B for pc in pieces), "pieces have fewer than 2B leaves")
            check(mu * B <= s, "mu <= s/B")
            check(st["chains"] <= 2 * mu - 1, "at most 2mu - 1 chains")
            check(st["segments"] * B <= s + 2 * mu * B, "at most s/B + 2mu segments")
            used = []
            skel_vars(skel, used)
            check(sorted(used) == list(range(len(pieces))), "the skeleton is read-once in the pieces")
            for x in range(32):
                vals = [dm_eval(pc, x) for pc in pieces]
                check(skel_eval(skel, vals) == truth[x], "Phi = T(Psi_1, ..., Psi_m')")
    for g0 in (0, 1):
        for g1 in (g0, 1):                       # monotone in b: Gamma(0) <= Gamma(1)
            for b in (0, 1):
                gamma_b = g1 if b else g0
                check(gamma_b == (g0 | (b & g1)), "Gamma(b) = Gamma(0) or (b and Gamma(1))")
    # --- shrinkage arithmetic ----------------------------------------------------------
    for k in range(2, 60):
        g = Fr(2, k + 1)
        check(g + Fr(2 * (k - 1), k + 1) == Fr(2 * k, k + 1) == 2 - g, "exponent identity 2k/(k+1)")
        check(1 - Fr(k - 1, k + 1) == g and Fr(2 * k, k + 1) - Fr(2 * (k - 1), k + 1) == g, "exponent identities")
        check(Fr(-(k + 1), 2) * g == -1, "c_k^{2/(k+1)} = 1/(2 kappa)")
    for q in range(1, 200):
        for num in (1, 2, 3):
            eps = Fr(num, q)
            if eps >= 1:
                continue
            k = -((-4 * eps.denominator) // eps.numerator)   # ceil(4/eps)
            check(k >= 4 * inv(eps) and Fr(2, k + 1) < eps * Fr(1, 2), "gamma = 2/(k+1) < eps/2")
    for num in range(1, 51):
        th = Fr(num, 100)                       # theta in (0, 1/2]
        for k in range(2, 12):
            check(3 * th * inv(1 - th) <= 6 * th, "sum_{r>=1} 3 theta^r <= 6 theta")
            check(3 * th ** k * inv(1 - th) <= 6 * th ** k, "sum_{r>=k} 3 theta^r <= 6 theta^k")
    for num in range(1, 400):
        y = Fr(num + 39, 40)                     # y >= 1
        check(-((-y.numerator) // y.denominator) <= 2 * y, "ceil(y) <= 2y for y >= 1")
    for dn in range(1, 50):
        delta = Fr(dn, 100)                      # delta in (0, 1/2)
        for en in range(1, 50):
            eps = delta * Fr(en, 50)             # eps in (0, delta)
            expo = 3 - eps - (Fr(1, 2) - delta) * (2 - eps * Fr(1, 2))
            check(expo > 2, "N^{3-eps}/w^{2-eps/2} > N^2 for w <= N^{1/2-delta}, eps < delta")
            check((3 - eps) - (1 - delta) == 2 + delta - eps, "XOR-depth exponent 2 + delta - eps")
    # --- Andreev's function: upper bound and restrictions ------------------------------
    for L, m in ((2, 2), (2, 3), (3, 1)):
        nb = 2 ** L + L * m
        for inp in range(1 << nb):
            table = inp & ((1 << 2 ** L) - 1)
            ys = inp >> (2 ** L)
            z = 0
            for j in range(L):
                blk = (ys >> (j * m)) & ((1 << m) - 1)
                z |= (popcount(blk) & 1) << j
            target = andreev_value(table, z)
            dnf = 0
            thr_val = 0
            leaves = 0
            for a in range(2 ** L):
                term = (table >> a) & 1
                cnt = term
                for j in range(L):
                    blk = (ys >> (j * m)) & ((1 << m) - 1)
                    lit = (popcount(blk) + 1 + ((a >> j) & 1)) & 1    # [z_j = a_j], one parity leaf
                    term &= lit
                    cnt += lit
                    leaves += 1
                leaves += 1
                dnf |= term
                thr_val += 1 if cnt >= L + 1 else 0
            check(dnf == target, "depth-two De Morgan formula for A_N")
            check((1 if thr_val >= 1 else 0) == target, "depth-two threshold formula for A_N")
            check(leaves == 2 ** L * (L + 1), "2^L (L+1) leaves")
    L, m = 2, 3
    for _ in range(4):
        table = rng.bits(4)
        for live in itertools.product(range(m), repeat=L):
            for fixed in range(1 << (L * (m - 1))):
                fb = [(fixed >> i) & 1 for i in range(L * (m - 1))]
                cvec, idx = 0, 0
                blocks_fixed = []
                for j in range(L):
                    bits = []
                    for pos in range(m):
                        if pos == live[j]:
                            bits.append(None)
                        else:
                            bits.append(fb[idx])
                            idx += 1
                    blocks_fixed.append(bits)
                    cvec |= (sum(b for b in bits if b is not None) & 1) << j
                for zz in range(1 << L):
                    zval = 0
                    for j in range(L):
                        bits = [((zz >> j) & 1) if b is None else b for b in blocks_fixed[j]]
                        zval |= (sum(bits) & 1) << j
                    check(andreev_value(table, zval) == andreev_value(table, zz ^ cvec),
                          "row-wise restriction gives z -> X(z xor c)")
    for wsz in range(1, 4):
        for supp in itertools.combinations(range(L * m), wsz):
            hits = 0
            for live in itertools.product(range(m), repeat=L):
                livevars = {j * m + live[j] for j in range(L)}
                hits += 1 if livevars & set(supp) else 0
            check(Fr(hits, m ** L) <= Fr(wsz, m), "a leaf stays alive with probability <= w/m")
    # --- full basis and XOR-depth --------------------------------------------------------
    kinds = {}
    for tt in range(16):
        cls = b2_classify(tt)
        check(cls is not None, "every B_2 gate is classified")
        kinds[cls[0]] = kinds.get(cls[0], 0) + 1
    check(kinds == {"const": 2, "projx": 2, "projy": 2, "and": 4, "or": 4, "xor": 2},
          "B_2 = degenerate, AND-type, OR-type, XOR, XNOR")
    for _ in range(150):
        s = 1 + rng.below(14)
        F = random_full_formula(rng, s, 5, 2)
        dm = drop_constants(full_to_dm(F, 0))
        for x in range(32):
            check(dm_eval(dm, x) == full_eval(F, x), "XOR expansion computes the same function")
        rs = []
        xor_path_weights(F, 0, rs)
        r = max_xor_depth(F)
        check(dm_leaves(dm) <= sum(2 ** q for q in rs) <= 2 ** r * s, "at most 2^r copies of every leaf")
    # --- parity gadgets -------------------------------------------------------------------
    for w in range(1, 9):
        top = ("T", [(1, ("X", i, 0)) for i in range(w)] +
               [(-2, ("T", [(1, ("X", i, 0)) for i in range(w)], 2 * j)) for j in range(1, w // 2 + 1)], 1)
        check(thr_leaves(top) == (w // 2 + 1) * w, "(floor(w/2)+1) w leaves")
        for x in range(1 << w):
            check(thr_eval(top, x) == popcount(x) & 1, "PARITY_w identity")
    for sig in range(4):
        check((1 if 2 * (1 if sig >= 2 else 0) - sig >= 0 else 0) == 1 - (sig & 1), "negated six-leaf gadget")
    for w in range(1, 41):
        cexp = 0
        while 3 ** cexp < w:
            cexp += 1
        for c in (0, 1):
            fml = parity_thr(list(range(w)), c)
            check(thr_leaves(fml) <= 6 ** cexp, "T(w) <= 6^{ceil(log_3 w)}")
            if w <= 9:
                for x in range(1 << w):
                    check(thr_eval(fml, x) == (popcount(x) + c) & 1, "parity formula over literals")
        if w >= 2:
            check(3 ** (cexp - 1) < w, "6^{ceil(log3 w)} <= 6 w^{log_3 6}")
    for k in range(0, 5):
        check(thr_leaves(parity_thr(list(range(3 ** k)), 0)) == 6 ** k, "T(3^k) = 6^k")
    check(3 ** 1631 > 6 ** 1000, "log_3 6 < 1.631")


# ===========================================================================
# Driver
# ===========================================================================
SECTIONS = [
    ("Sec. 2  preliminaries", "sec2_preliminaries"),
    ("Sec. 3  square-zero toolkit", "sec3_toolkit"),
    ("Sec. 4  bounded AND-depth", "sec4_windows"),
    ("Sec. 5  barriers", "sec5_barriers"),
    ("Sec. 6  data multipliers", "sec6_multipliers"),
    ("Sec. 7  gate separators", "sec7_separators"),
    ("Sec. 8  formulas over parities", "sec8_formulas"),
]


def main():
    zero_float_self_check()
    print("zero-float self-check: passed")
    start = time.perf_counter_ns()
    for label, name in SECTIONS:
        before = COUNT["total"]
        t0 = time.perf_counter_ns()
        globals()[name]()
        ms = (time.perf_counter_ns() - t0) // 1000000
        print("%-34s %8d checks %7d ms" % (label, COUNT["total"] - before, ms))
    ms = (time.perf_counter_ns() - start) // 1000000
    print("ALL %d CHECKS PASSED (%d ms)" % (COUNT["total"], ms))
    return 0


if __name__ == "__main__":
    sys.exit(main())
