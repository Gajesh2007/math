#!/usr/bin/env python3
"""Exact verification script for the paper

  "Superlinear Wire and Exponential Correlation Lower Bounds for
   Depth-3 and Depth-4 Mixed-Basis Circuits"  (Gajesh Naik, December 2026).

Every check below uses Python integers, fractions.Fraction and Boolean
arithmetic only.  Section 0 inspects the source of this file and asserts that
it contains no floating-point literal, no use of the names float or complex,
no true-division operator, no negative literal exponent, and no
floating-point function of the math or random modules.

Run:   python3 -B -W error verify.py
"""

import ast
import itertools
import math
import random
import sys
import time
from fractions import Fraction

CHECKS = [0]


def check(cond, msg):
    """Count one exact check; abort with a message if it fails."""
    if not cond:
        raise AssertionError(msg)
    CHECKS[0] += 1


def popcount(x):
    return bin(x).count("1")


def ceil_log2(x):
    """Least k >= 0 with 2**k >= x (x >= 1)."""
    k = 0
    while (1 << k) < x:
        k += 1
    return k


# ---------------------------------------------------------------------------
# Section 0. Zero-float self-inspection.
# ---------------------------------------------------------------------------

ALLOWED_MATH = {"comb", "factorial", "gcd", "isqrt"}
FLOAT_ATTRS = {
    "random", "uniform", "gauss", "normalvariate", "lognormvariate",
    "expovariate", "vonmisesvariate", "gammavariate", "betavariate",
    "paretovariate", "weibullvariate", "triangular", "binomialvariate",
    "perf_counter", "monotonic", "process_time", "fsum", "sqrt", "log",
    "log2", "log10", "exp", "hypot", "pi", "inf", "nan",
}


def section_zero_float_guard():
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                bad.append(("floating literal", node.lineno))
        elif isinstance(node, ast.Name):
            if node.id in ("float", "complex"):
                bad.append(("floating name", node.lineno))
        elif isinstance(node, (ast.BinOp, ast.AugAssign)):
            if isinstance(node.op, ast.Div):
                bad.append(("true division", node.lineno))
            if isinstance(node.op, ast.Pow) and isinstance(node, ast.BinOp):
                e = node.right
                if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
                    bad.append(("negative exponent", node.lineno))
        elif isinstance(node, ast.Attribute):
            if (isinstance(node.value, ast.Name) and node.value.id == "math"
                    and node.attr not in ALLOWED_MATH):
                bad.append(("math." + node.attr, node.lineno))
            if node.attr in FLOAT_ATTRS:
                bad.append(("floating attribute " + node.attr, node.lineno))
    check(not bad, "zero-float guard violations: %r" % (bad,))
    return "no floating literal, name, division, negative exponent or float API"


# ---------------------------------------------------------------------------
# Polynomials over F_2 encoded as integers (bit i = coefficient of U^i).
# ---------------------------------------------------------------------------

def pmul(a, b):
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


def modulus(m):
    return (1 << m) | (1 << (m // 2)) | 1


def prime_factors(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def rabin_irreducible(f):
    """Rabin's test: f of degree n is irreducible over F_2 iff
    U^(2^n) = U mod f and gcd(U^(2^(n/p)) - U, f) = 1 for primes p | n."""
    n = f.bit_length() - 1
    need = {n} | {n // p for p in prime_factors(n)}
    x, saved = 2, {}
    for k in range(1, n + 1):
        x = pmod(pmul(x, x), f)
        if k in need:
            saved[k] = x
    if saved[n] != pmod(2, f):
        return False
    return all(pgcd(f, saved[n // p] ^ 2) == 1 for p in prime_factors(n))


def field_tables(m):
    f, n = modulus(m), 1 << m
    mul = [[pmod(pmul(a, b), f) for b in range(n)] for a in range(n)]
    inv = [0] * n
    for a in range(1, n):
        row = mul[a]
        for b in range(1, n):
            if row[b] == 1:
                inv[a] = b
                break
    return mul, inv


# ---------------------------------------------------------------------------
# Section 1. The field (Lemma 3.1).
# ---------------------------------------------------------------------------

def v3(n):
    k = 0
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def mult_order(a, n):
    k, x = 1, a % n
    while x != 1:
        x = (x * a) % n
        k += 1
    return k


def section_field():
    for j in range(1, 2001):
        check(v3(4 ** j - 1) == 1 + v3(j), "v_3(4^j-1) at j=%d" % j)
    for q in range(0, 7):
        m = 2 * 3 ** q
        check(mult_order(2, 3 ** (q + 1)) == m, "order of 2 mod 3^(q+1)")
    for q in range(0, 6):
        m = 2 * 3 ** q
        check(rabin_irreducible(modulus(m)), "U^m+U^(m/2)+1 irreducible, m=%d" % m)
    for m in (4, 8, 10, 12, 14, 16, 20, 24):
        check(not rabin_irreducible(modulus(m)), "reducible control m=%d" % m)
    for q in range(1, 4):
        m = 2 * 3 ** q
        f, pw = modulus(m), 3 * m // 2
        x = 1
        for e in range(3 * pw):
            check((x & 1) == (1 if e % pw in (0, m) else 0), "ell(U^e) rule")
            if e % pw >= m:
                ep = e % pw
                check(x == (1 << (ep - m // 2)) ^ (1 << (ep - m)), "U^e two-term form")
            x = pmod(x << 1, f)
        upw = pmod(1 << pw, f)
        check(upw == 1, "U has order dividing 3m/2")
        check(pmod(1 << (pw // 3), f) != 1, "U has order exactly 3m/2")
    for m in (2, 6):
        mul, inv = field_tables(m)
        check(all(mul[a][inv[a]] == 1 for a in range(1, 1 << m)), "K is a field, m=%d" % m)
    return "orders, irreducibility (m<=486), reducible controls, ell(U^e) rule"


# ---------------------------------------------------------------------------
# Section 2. The logarithmic-space algorithm (Proposition 3.2).
# ---------------------------------------------------------------------------

def first_irreducible(n0):
    for cand in range(1 << n0, 1 << (n0 + 1)):
        if all(pmod(cand, d) != 0 for d in range(2, 1 << (n0 // 2 + 1))):
            return cand
    return None


class LogspaceEvaluator:
    """Evaluates the coefficients pi_e of Pi(T) by interpolation in F'."""

    def __init__(self, m):
        self.m = m
        self.pw = 3 * m // 2
        self.E0 = 3 * m * m // 2
        n0 = 1
        while (1 << n0) - 1 < self.E0:
            n0 += 1
        self.n0 = n0
        self.g = first_irreducible(n0)
        self.order = (1 << n0) - 1
        size = 1 << n0
        self.mulF = [[pmod(pmul(a, b), self.g) for b in range(size)] for a in range(size)]
        self.powF = []
        for w in range(size):
            row, x = [], 1
            for _ in range(self.order + 1):
                row.append(x)
                x = self.mulF[x][w]
            self.powF.append(row)
        # exponents i * 2^j mod pw by repeated doubling, as in the algorithm
        self.expo = []
        for j in range(m):
            row = []
            for i in range(m):
                e = i
                for _ in range(j):
                    e = (2 * e) % self.pw
                row.append(e)
            self.expo.append(row)

    def values(self, x, z):
        m, mulF, powF = self.m, self.mulF, self.powF
        vals = []
        for w in range(1, self.order + 1):
            acc = 0
            for i in range(m):
                if (z >> i) & 1:
                    acc ^= powF[w][i]
            for j in range(1, m):
                fac = 0
                for i in range(m):
                    if (x >> i) & 1:
                        fac ^= powF[w][self.expo[j][i]]
                acc = mulF[acc][fac]
            vals.append(acc)
        return vals

    def coeff(self, vals, e):
        r = 0
        for w in range(1, self.order + 1):
            r ^= self.mulF[vals[w - 1]][self.powF[w][(self.order - e % self.order) % self.order]]
        return r

    def direct_poly(self, x, z):
        m = self.m
        poly = z
        for j in range(1, m):
            fac = 0
            for i in range(m):
                if (x >> i) & 1:
                    fac ^= 1 << self.expo[j][i]
            poly = pmul(poly, fac)
        return poly


def coeff_of_power(m, ep, i):
    """Coefficient i of U^ep in K, for 0 <= ep < 3m/2."""
    if ep < m:
        return 1 if ep == i else 0
    return 1 if i in (ep - m // 2, ep - m) else 0


def section_logspace(rng):
    for m in (2, 6):
        mul, inv = field_tables(m)
        ev = LogspaceEvaluator(m)
        check((1 << ev.n0) - 1 >= ev.E0, "auxiliary field large enough")
        check((m - 1) * ev.pw < ev.E0, "deg Pi < E0")
        q = 1 << m
        if m == 2:
            inputs = [(u, z, y) for u in range(q) for z in range(q) for y in range(q)]
        else:
            inputs = [(rng.randrange(q), rng.randrange(q), rng.randrange(q)) for _ in range(120)]
            inputs += [(u, rng.randrange(q), u) for u in range(0, q, 9)]
        eset = [e for e in range(ev.E0) if e % ev.pw in (0, m)]
        for idx, (u, z, y) in enumerate(inputs):
            x = u ^ y
            vals = ev.values(x, z)
            direct = ev.direct_poly(x, z)
            check(direct.bit_length() <= ev.E0, "Pi has degree < E0")
            check(pmod(direct, modulus(m)) == mul[z][inv[x]], "z J(x) = Pi(U)")
            bit = 0
            full = idx < 40 or m == 2
            for e in (range(ev.E0) if full else eset):
                pe = ev.coeff(vals, e)
                check(pe == ((direct >> e) & 1), "interpolated coefficient pi_e")
                if e % ev.pw in (0, m):
                    bit ^= pe
            check(bit == (mul[z][inv[x]] & 1), "logspace value equals F_N")
            if full:
                target = mul[z][inv[x]]
                for i in range(m):
                    c = 0
                    for e in range(ev.E0):
                        if (direct >> e) & 1:
                            c ^= coeff_of_power(m, e % ev.pw, i)
                    check(c == ((target >> i) & 1), "coefficient extraction for the variant")
    # header of the variant: hbar bits, kappa rule, probability 2^(-hbar-1) >= 1/(8 log m)
    for q in range(1, 25):
        m = 2 * 3 ** q
        lm = ceil_log2(m)
        hbar = ceil_log2(1 + lm)
        check(lm < (1 << hbar), "every v0 <= ceil(log m) is a header value")
        # 2^(hbar+1) <= 8 log2 m  <=>  2^(2^(hbar+1)) <= m^8
        check(2 ** (2 ** (hbar + 1)) <= m ** 8, "2^-(hbar+1) >= 1/(8 log m)")
        kap = [(1 << v) if (1 << v) <= m else 1 for v in range(1 << hbar)]
        check(all(1 <= k <= m for k in kap), "kappa in [1,m]")
    # the sparse test E = 1[pi_kappa(z'J(u'+y')) = 0] of the variant at m = 6:
    # for every y' it has exactly (2^m - 1) 2^(m - kappa) + 2^m zeros in (u', z')
    mul, inv = field_tables(6)
    q = 64
    for kap in (1, 2, 4):
        maskk = (1 << kap) - 1
        for y2 in range(0, q, 3):
            cnt = sum(1 for u2 in range(q) for z2 in range(q)
                      if (mul[z2][inv[u2 ^ y2]] & maskk) == 0)
            check(cnt == (q - 1) * (q >> kap) + q, "zero count of the sparse test")
    # the variant on random inputs: header decoding and the definition of F^+
    for _ in range(300):
        u, z, y, u2, z2, y2 = (rng.randrange(q) for _ in range(6))
        e, v = rng.randrange(2), rng.randrange(4)
        kap = (1 << v) if (1 << v) <= 6 else 1
        f = mul[z][inv[u ^ y]] & 1
        test = 1 if (mul[z2][inv[u2 ^ y2]] & ((1 << kap) - 1)) == 0 else 0
        fplus = f ^ e ^ test
        check(fplus ^ f in (0, 1) and (fplus ^ f) == (e ^ test), "F^+ = F xor (e xor test)")
        check(kap in (1, 2, 4), "kappa = 2^v if 2^v <= m, else 1")
    return "interpolation pipeline: m=2 exhaustive, m=6 sampled; variant header"


# ---------------------------------------------------------------------------
# Section 3. Bias, moments and exact orthogonality (Lemmas 3.3, 3.4, Rem. 3.8).
# ---------------------------------------------------------------------------

def section_bias(rng):
    m = 6
    q = 1 << m
    mul, inv = field_tables(m)

    def zeros(D):
        cnt = 0
        for u in range(q):
            acc = 0
            for y in D:
                acc ^= inv[u ^ y]
            cnt += acc == 0
        return cnt

    for y in range(q):
        check(zeros([y]) <= 1, "bias |D|=1")
    for y1 in range(q):
        for y2 in range(y1 + 1, q):
            check(zeros([y1, y2]) <= 3, "bias |D|=2")
    for _ in range(400):
        k = rng.randint(3, 12)
        D = rng.sample(list(range(q)), k)
        check(zeros(D) <= 2 * k - 1, "bias random D")
    # exact bias identity E_s prod A = Pr_u[sum J(u+y) = 0] for several functionals
    for t in range(24):
        k = 1 + t % 5
        D = rng.sample(list(range(q)), k)
        mask = 1 if t % 3 == 0 else rng.randrange(1, q)
        total = 0
        for u in range(q):
            for z in range(q):
                par = 0
                for y in D:
                    par ^= popcount(mul[z][inv[u ^ y]] & mask) & 1
                total += 1 - 2 * par
        val = Fraction(total, q * q)
        check(val == Fraction(zeros(D), q), "bias equals zero density")
        check(abs(val) <= Fraction(2 * k - 1, q), "bias bound (2|D|-1)2^-m")
    # exact orthogonality of the columns of A over the full seed space
    cols = []
    for y in range(q):
        c = 0
        for u in range(q):
            row = mul
            iy = inv[u ^ y]
            for z in range(q):
                if row[z][iy] & 1:
                    c |= 1 << (u * q + z)
        cols.append(c)
    for y1 in range(q):
        for y2 in range(q):
            ip = q * q - 2 * popcount(cols[y1] ^ cols[y2])
            check(ip == (q * q if y1 == y2 else 0), "A^T A = 2^(2m) I")
    # Case 1 of the correlation theorem: on a face with f > m/2 live coordinates,
    # sum_s (sum_y A)^2 = 2^(2m) 2^f and (sum_s |sum_y A|)^2 <= 2^(4m) 2^f
    for _ in range(6):
        f = rng.choice([4, 5, 6])
        live = rng.sample(list(range(m)), f)
        fixed = rng.randrange(q)
        face = []
        for a in range(1 << f):
            yv = fixed
            for t, i in enumerate(live):
                yv = (yv & ~(1 << i)) | (((a >> t) & 1) << i)
            face.append(yv)
        check(len(set(face)) == 1 << f, "face selectors are distinct")
        sq, ab = 0, 0
        for sidx in range(q * q):
            tot = sum(1 - 2 * ((cols[yv] >> sidx) & 1) for yv in face)
            sq += tot * tot
            ab += abs(tot)
        check(sq == q * q * (1 << f), "second moment on a face")
        check(ab * ab <= q ** 4 * (1 << f), "seed-only functions: correlation <= 2^(-f/2)")
        check(2 * f > m and (1 << f) > 2 ** (m // 2), "f > m/2 gives 2^(-f/2) < 2^(-m/4)")
    # moment inequality with integer weights, k = 1, 2
    for t in range(12):
        Y = rng.sample(list(range(q)), rng.randint(2, 6))
        w = [rng.randint(-3, 3) for _ in Y]
        for k in (1, 2):
            lhs = 0
            for u in range(q):
                for z in range(q):
                    sgn = sum(wi * (1 - 2 * (mul[z][inv[u ^ y]] & 1)) for wi, y in zip(w, Y))
                    lhs += sgn ** (2 * k)
            lhs = Fraction(lhs, q * q)
            s2 = sum(x * x for x in w)
            s1 = sum(abs(x) for x in w)
            rhs = (2 * k) ** k * s2 ** k + Fraction(4 * k * s1 ** (2 * k), q)
            check(lhs <= rhs, "moment lemma")
    for k in range(1, 60):
        dfact = 1
        for i in range(1, 2 * k, 2):
            dfact *= i
        check(dfact <= (2 * k) ** k, "(2k-1)!! <= (2k)^k")
    return "bias for all |D|<=2 and 400 random D, A^T A = 4096 I, moments"


# ---------------------------------------------------------------------------
# Section 4. Arithmetic of the list, operator-norm and nullity lemmas (3.5-3.7).
# ---------------------------------------------------------------------------

def section_numeric():
    # list lemma: m >= 16, 32 log(4m) <= b <= m  (i.e. (4m)^32 <= 2^b)
    for m in list(range(16, 400)) + list(range(400, 4000, 37)):
        b0 = 1
        while 2 ** b0 < (4 * m) ** 32:
            b0 += 1
        for b in range(b0, m + 1, max(1, (m - b0) // 25 + 1)):
            k = -(-m // b)
            check(k <= m and m <= k * b <= m + b, "k = ceil(m/b)")
            check((4 * m) ** 32 <= 2 ** b, "4m <= 2^(b/32)")
            check((2 * k) ** 16 <= 2 ** b, "2k 2^-b <= 2^(-15b/16)")
            check(4 * k <= 4 * m, "4k <= 4m")
            e1 = Fraction(-7 * b * k, 8)
            e2 = Fraction((k + 1) * b, 16) - m
            check(e1 <= Fraction(-13 * m, 16) and e2 <= Fraction(-13 * m, 16), "Markov exponents")
            check((k + 1) * b <= 3 * m, "(k+1)b <= 3m")
        check(1 - Fraction(9 * m, 16) <= Fraction(-m, 2), "union bound 2^(1-9m/16) <= 2^(-m/2)")
    # operator norm: 64 <= b <= m <= b^2
    for b in range(64, 3001):
        check((4 * b + 4) ** 40 <= 2 ** (7 * b), "4b+4 <= 2^(7b/40)")
    for b in range(64, 400, 7):
        for m in range(b, b * b + 1, max(1, (b * b - b) // 40)):
            k = -(-m // b)
            check(Fraction(b, 2) <= Fraction(m, k) <= b, "b/2 <= m/k <= b")
            check(k <= 2 * b and 2 * k + 4 <= 4 * b + 4, "2k+4 <= 4b+4")
            check(Fraction(m, 8 * k) - Fraction(b, 2) <= Fraction(-3 * b, 8), "exponent -3b/8")
    check(Fraction(7, 40) - Fraction(3, 8) == Fraction(-1, 5), "7/40-3/8 = -1/5")
    # nullity: 2^-t + 2k 2^-m <= 2^-(m/3) + 2^(1-3m/4) < 2^(-m/8-1), m >= 12
    for m in range(12, 3000):
        t = -(-m // 3)
        check(Fraction(-t) <= Fraction(-m, 3), "2^-t <= 2^-(m/3)")
        # 2^(1-5m/24) <= 1/2 and 2^(2-5m/8) < 1/2 after multiplying by 2^(m/8+1)
        check(Fraction(5 * m, 24) >= 2 and Fraction(5 * m, 8) > 3, "nullity margin")
    return "list (m<4000), operator norm (b<=3000), nullity (m<3000) exponent arithmetic"


# ---------------------------------------------------------------------------
# Section 5. Forster's bound at rank one on Hadamard matrices (Lemma 2.9).
# ---------------------------------------------------------------------------

def sylvester(k):
    H = [[1]]
    for _ in range(k):
        H = [row + row for row in H] + [row + [-x for x in row] for row in H]
    return H


def section_forster():
    for k in (2, 3, 4):
        H = sylvester(k)
        n = len(H)
        for i in range(n):
            for j in range(n):
                check(sum(H[r][i] * H[r][j] for r in range(n)) == (n if i == j else 0), "H^T H = nI")
        best = 0
        for amask in range(1 << n):
            a = [1 - 2 * ((amask >> i) & 1) for i in range(n)]
            agree = sum(abs(sum(a[i] * H[i][j] for i in range(n))) for j in range(n))
            best = max(best, agree)
        # agreement - disagreement = best;  1 - 2 eps = best / n^2
        one_minus = Fraction(best, n * n)
        # Lemma with R = 1:  1 <= 2 eps + 1/sqrt(n)  <=>  (1 - 2eps)^2 n <= 1
        check(one_minus * one_minus * n <= 1, "Forster R=1 on Hadamard n=%d" % n)
    return "rank-one sign patterns vs Sylvester-Hadamard n=4,8,16"


# ---------------------------------------------------------------------------
# Gates of the basis.
# ---------------------------------------------------------------------------

def random_gate(rng, fan):
    kinds = ["THR", "SYM", "EQ", "NEQ"] + (["BIN"] if fan == 2 else [])
    kind = rng.choice(kinds)
    if kind == "THR":
        w = [Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(fan)]
        return ("THR", w, Fraction(rng.randint(-6, 6), rng.randint(1, 3)))
    if kind == "SYM":
        return ("SYM", [rng.randint(0, 1) for _ in range(fan + 1)])
    if kind in ("EQ", "NEQ"):
        mods = (rng.choice([2, 3, 4, 5]), rng.choice([1, 2, 3]))
        w = [tuple(rng.randrange(md) for md in mods) for _ in range(fan)]
        tgt = tuple(rng.randrange(md) for md in mods)
        return (kind, mods, w, tgt)
    return ("BIN", [rng.randint(0, 1) for _ in range(4)])


def gate_eval(g, vals):
    kind = g[0]
    if kind == "THR":
        return 1 if sum(wi * v for wi, v in zip(g[1], vals)) >= g[2] else 0
    if kind == "SYM":
        return g[1][sum(vals)]
    if kind in ("EQ", "NEQ"):
        mods, w, tgt = g[1], g[2], g[3]
        tot = tuple(sum(wi[c] * v for wi, v in zip(w, vals)) % mods[c] for c in range(len(mods)))
        eq = 1 if tot == tgt else 0
        return eq if kind == "EQ" else 1 - eq
    return g[1][2 * vals[0] + vals[1]]


# ---------------------------------------------------------------------------
# Section 6. Residual functions (Lemma 2.2).
# ---------------------------------------------------------------------------

def section_residual(rng):
    for _ in range(700):
        fan = rng.randint(2, 7)
        g = random_gate(rng, fan)
        r = rng.randint(1, fan)
        A = rng.sample(list(range(fan)), r)
        rest = [i for i in range(fan) if i not in A]
        funcs = set()
        for fix in range(1 << len(rest)):
            table = []
            for a in range(1 << r):
                vals = [0] * fan
                for t, i in enumerate(rest):
                    vals[i] = (fix >> t) & 1
                for t, i in enumerate(A):
                    vals[i] = (a >> t) & 1
                table.append(gate_eval(g, tuple(vals)))
            funcs.add(tuple(table))
        bound = {"THR": 2 ** r + 1, "EQ": 2 ** r + 1, "NEQ": 2 ** r + 1,
                 "SYM": 2 ** (r + 1), "BIN": 4}[g[0]]
        check(len(funcs) <= bound and len(funcs) <= 2 ** (2 * r), "residual count")
        # merged sources: the pins of A read r2 distinct sources with negations
        r2 = rng.randint(1, r)
        src = [rng.randrange(r2) for _ in A]
        neg = [rng.randint(0, 1) for _ in A]
        funcs2 = set()
        for fix in range(1 << len(rest)):
            table = []
            for a in range(1 << r2):
                vals = [0] * fan
                for t, i in enumerate(rest):
                    vals[i] = (fix >> t) & 1
                for t, i in enumerate(A):
                    vals[i] = ((a >> src[t]) & 1) ^ neg[t]
                table.append(gate_eval(g, tuple(vals)))
            funcs2.add(tuple(table))
        if g[0] in ("THR", "EQ", "NEQ"):
            check(len(funcs2) <= 2 ** r2 + 1, "merged residual count")
        elif g[0] == "SYM":
            check(len(funcs2) <= fan + 1, "merged symmetric residual count")
        else:
            check(len(funcs2) <= 4, "merged binary residual count")
    return "700 random gates, pin and source versions"


# ---------------------------------------------------------------------------
# Section 7. Constants and thresholds (Lemmas 4.1, 6.3; Theorems 1-5).
# ---------------------------------------------------------------------------

def section_constants():
    check(1248 * 4 == 4992 and 1248 * 5 == 6240, "c = 1/(1248 phi)")
    check(Fraction(26, 1248) == Fraction(1, 48), "26c = 1/(48 phi)")
    for phi in (4, 5):
        c = Fraction(1, 1248 * phi)
        check(26 * c == Fraction(1, 48 * phi), "mu bound constant")
        check(12 * phi * Fraction(1, 48 * phi) == Fraction(1, 4), "eligibility exponent t/4")
    for t in range(4, 200):
        check(2 ** (3 * t) >= 8 ** 4 and 2 ** (3 * t) > 5 ** 4, "2^(3t/4) >= 8 > phi")
    # the case (a,tau) = (0,1/2):  rho = 1/32, constant rho^2/4992
    rho = Fraction(1, 32)
    check(rho * rho * Fraction(1, 4992) == Fraction(1, 5111808), "1/5,111,808")
    check(4 * 9 * 4992 == 179712, "c'_{3,rho} = rho^2/179,712 from m > N/9, L >= (log N)/2")
    check(3 * 179712 == 539136 and 539136 >= 4 * 21 * 4992,
          "Theorem 4: c = rho^2/539,136 suffices for m+ > N/21, L >= (log N)/2")
    check(46 * 46 >= 2048 > 45 * 45 and 46 ** 4 >= 8192, "L >= 46 thresholds")
    # 2^(L/32) >= 2^13 L^2 first holds at the integer L = 1060
    ok = [L for L in range(1, 1200) if 2 ** L >= (8192 * L * L) ** 32]
    check(ok and ok[0] == 1060 and 1059 not in ok, "L_0(1/32) = 1060")
    # real L >= 1060: for L in [n, n+1] it suffices that 2^n >= (8192 (n+1)^2)^32
    for n in range(1060, 6000):
        check(2 ** n >= (8192 * (n + 1) ** 2) ** 32, "threshold for real L, n=%d" % n)
    check(1062 ** 64 < 2 * 1061 ** 64, "induction step: 2^(n+1) vs (8192 (n+2)^2)^32, n >= 1060")
    for L in range(1060, 1500):
        check(L >= 128 and 2 ** (15 * L) >= (L ** 3) ** 16, "rho L >= 4 and m^(1-2rho) >= 4 rho L^3")
    # exponential correlation constants
    check(4 * 9 * 144 * 6240 == 32348160, "c_delta = delta^2/32,348,160")
    check(Fraction(576, 32348160) < Fraction(1, 18), "Case 1: W < N/18")
    check(Fraction(1, 32348160) <= Fraction(1, 10368) and 576 * 18 == 10368, "c_delta <= delta^2/10368")
    check(Fraction(1, 18) == Fraction(1, 2) * Fraction(1, 9), "N/18 = (N/9)/2")
    for N in range(6, 30000):
        m = 2
        while 3 * (3 * m) <= N:
            m *= 3
        check(3 * m <= N < 9 * m, "N/9 < m <= N/3")
        mp = 2
        while 7 * (3 * mp) <= N:
            mp *= 3
        if N >= 14:
            check(7 * mp <= N < 21 * mp, "N/21 < m+ <= N/7")
    # K_0 = ceil(max(g,1) 2^E) >= 1, (g+1)/K_0 <= 2 * 2^-E, and K_0 <= 2 max(g,1) 2^E,
    # also for g = 0: it suffices that g+1 <= 2 max(g,1) and ceil(x) <= 2x for x >= 1
    for g in range(0, 5000):
        check(g + 1 <= 2 * max(g, 1) and max(g, 1) >= 1, "g+1 <= 2 max(g,1)")
    for num in range(1, 3000):
        for den in (1, 2, 3, 7, 64):
            x = Fraction(num, den)
            if x >= 1:
                cx = -((-x.numerator) // x.denominator)
                check(x <= cx <= 2 * x, "x <= ceil(x) <= 2x for x >= 1")
    check(Fraction(32348160, 1) >= 10600000, "c_delta <= delta^2 / 10,600,000")
    for av in range(0, 40):
        for sv in range(0, 40):
            for Dl in (1, 2, 3, 5, 8):
                if av <= Dl or sv <= Dl:
                    check(av * sv <= Dl * (av + sv), "a_v sigma_v <= Delta(a_v + sigma_v)")
    # Theorem 1, for real L = log m in [n, n+1] with n >= 64 (inductive beyond the loop)
    for n in range(64, 4000):
        check(256 * 2 ** n >= (n + 1) ** 6, "m^(1/2) >= 4t^3 for t <= (log m)/4")
        check(2 ** n >= 1024 * (n + 3) ** 2, "m^(1/2) >= 32 log(4m)")
    check(66 ** 6 <= 2 * 65 ** 6 and 68 ** 2 <= 2 * 67 ** 2, "induction steps for n >= 64")
    # J_0 <= m (t^2 2^-t + t^-4)/1248 <= m/1000 for real t in [n, n+1], n >= 16
    for n in range(16, 400):
        check(Fraction((n + 1) ** 2, 2 ** n) + Fraction(1, n ** 4) <= Fraction(1248, 1000), "J_0 <= m/1000")
    check(2 * 128 <= 16 * 16, "|H| <= 2b/t^2 <= b/128 for t >= 16")
    # list-step budget at m >= 2^64:  2h + 3J_0 + 3 + log(3W+2) <= m/4
    check(Fraction(2, 128 * 2 ** 16) + Fraction(3, 1000) + Fraction(5 + 2 * 64, 2 ** 64) <= Fraction(1, 4),
          "list-step budget, depth three")
    check(Fraction(2, 64) + Fraction(3, 128) + Fraction(5 + 2 * 64, 2 ** 64) <= Fraction(1, 4),
          "list-step budget, larger depth")
    check(Fraction(1, 9) * Fraction(1, 16) * Fraction(9, 16) == Fraction(1, 256), "(1-beta)^2/(256*4992)")
    check(Fraction(80000, 16 * 4992) >= 1, "A^2 = 80000 K_1 suffices")
    check(9 * 256 == 2304 and 9 * 4096 == 36864, "c_{d,beta} and c'_{d,rho} denominators")
    # face selection (a):  J_0 <= m/2048 + m/2048
    for L in range(46, 300):
        check(4 * 2048 <= L ** 4, "4m/L^4 <= m/2048")
    check(Fraction(4, 2 ** 13) == Fraction(1, 2048), "4 L^2 m 2^-rho L <= m/2048")
    # growth lemma (d): log 3 < 8/5 and 2^(k-1) >= (8/5)(k-1)
    check(3 ** 5 < 2 ** 8, "log2 3 < 8/5")
    for k in range(1, 200):
        check(5 * 2 ** (k - 1) >= 8 * (k - 1), "2^(k-1) >= 8(k-1)/5")
    return "band, face, Case-1, K_0, depth-3 and 1060-threshold constants"


# ---------------------------------------------------------------------------
# Section 8. Quantile cells and refinements (Lemmas 2.5, 2.6, 2.7).
# ---------------------------------------------------------------------------

def quantile_cells(fibers, K0):
    """fibers: list of (value, count) in increasing value order."""
    total = sum(c for _, c in fibers)
    cells, cur, size = [], [], 0
    for val, cnt in fibers:
        if cnt * K0 > total:
            if cur:
                cells.append(cur)
                cur, size = [], 0
            cells.append([val])
        elif (size + cnt) * K0 > total:
            cells.append(cur)
            cur, size = [val], cnt
        else:
            cur.append(val)
            size += cnt
    if cur:
        cells.append(cur)
    return cells


def section_quantile(rng):
    for _ in range(300):
        nv = rng.randint(1, 40)
        fibers = [(v, rng.choice([1, 1, 1, 2, 3, 9, 30]) * rng.randint(1, 4)) for v in range(nv)]
        K0 = rng.randint(1, 12)
        total = sum(c for _, c in fibers)
        cnt = dict(fibers)
        cells = quantile_cells(fibers, K0)
        check(len(cells) <= 4 * K0, "at most 4 K_0 cells")
        check(sorted(v for c in cells for v in c) == list(range(nv)), "cells partition the fibers")
        tests = []
        for th in range(nv + 1):
            tests.append(lambda v, th=th: 1 if v >= th else 0)
            tests.append(lambda v, th=th: 1 if v < th else 0)
        for p in range(nv):
            tests.append(lambda v, p=p: 1 if v == p else 0)
            tests.append(lambda v, p=p: 0 if v == p else 1)
        for tau in tests:
            varying = [c for c in cells if len({tau(v) for v in c}) > 1]
            check(len(varying) <= 1, "at most one non-constant cell")
            for c in varying:
                check(sum(cnt[v] for v in c) * K0 <= total, "non-constant cell is light")
    # refinement: loss per seed at most g1 |U| / K0
    for _ in range(120):
        nU = rng.randint(5, 60)
        g = rng.randint(1, 4)
        K0 = rng.randint(1, 8)
        betas, kinds, parts = [], [], []
        for j in range(g):
            kind = rng.choice(["ordered", "point", "count"])
            beta = [rng.randint(0, 6) for _ in range(nU)]
            vals = sorted(set(beta))
            if kind == "count":
                part = {v: v for v in vals}
            else:
                cells = quantile_cells([(v, beta.count(v)) for v in vals], K0)
                part = {v: ci for ci, c in enumerate(cells) for v in c}
            betas.append(beta)
            kinds.append(kind)
            parts.append(part)
        cellid = [tuple(parts[j][betas[j][y]] for j in range(g)) for y in range(nU)]
        g1 = sum(1 for k in kinds if k != "count")
        for _s in range(10):
            taus = []
            for j in range(g):
                if kinds[j] == "ordered":
                    th = rng.randint(0, 7)
                    up = rng.randint(0, 1)
                    taus.append(lambda v, th=th, up=up: (1 if v >= th else 0) ^ up)
                elif kinds[j] == "point":
                    p0 = rng.randint(0, 6)
                    cp = rng.randint(0, 1)
                    taus.append(lambda v, p0=p0, cp=cp: (1 if v == p0 else 0) ^ cp)
                else:
                    tab = [rng.randint(0, 1) for _ in range(7)]
                    taus.append(lambda v, tab=tab: tab[v])
            lost = 0
            for cid in set(cellid):
                members = [y for y in range(nU) if cellid[y] == cid]
                if any(len({taus[j](betas[j][y]) for y in members}) > 1 for j in range(g)):
                    lost += len(members)
            check(lost * K0 <= g1 * nU, "refinement loss <= g_1 |U| / K_0")
    return "300 packings with all monotone/point tests, 1200 refinement seeds"


# ---------------------------------------------------------------------------
# Section 9. Iterated logarithms and the graph-lemma sums (Lemmas 4.2, 4.3).
# ---------------------------------------------------------------------------

def eta1(x):
    k = 0
    while 3 ** k < x:
        k += 1
    return k


def eta2(x):
    # least k with 2^k >= 1 + log_3 x, i.e. 3^(2^k - 1) >= x
    if x <= 1:
        return 0
    k = 0
    while 3 ** (2 ** k - 1) < x:
        k += 1
    return k


def lam1(x):
    return ceil_log2(x) if x >= 1 else 0


def star(f, x):
    k = 0
    while x > 1:
        x = f(x)
        k += 1
    return k


def section_graph_sums():
    # one layer: scales 3^i
    for a in range(1, 20000):
        s, sig = 0, 1
        while sig <= a:
            s += sig
            sig *= 3
        check(2 * s <= 3 * a, "sum_{sigma<=a} sigma <= 3a/2 (powers of 3)")
    tail = sum(Fraction(1, 3 ** i) for i in range(0, 60))
    check(tail <= Fraction(3, 2), "sum 1/sigma <= 3/2")
    # two layers: scales 3^(2^i)
    scales = [3 ** (2 ** i) for i in range(0, 6)]
    for a in range(1, 20000):
        s = sum(sig for sig in scales if sig <= a)
        check(2 * s <= 3 * a, "sum_{sigma<=a} sigma <= 3a/2 (doubly exponential)")
        inside = sum(1 for sig in scales if sig <= a ** 4 and a < sig)  # sigma^(1/4) <= a < sigma
        check(inside <= 2, "a value lies in [sigma^(1/4), sigma) for at most two scales")
    # sum sigma^(-1/2) < 104/100, using 3^(-1/2) < 5774/10000
    check(3 * 5774 ** 2 > 10 ** 8, "1/sqrt(3) < 5774/10000")
    bound = Fraction(5774, 10000) + sum(Fraction(1, 3 ** (2 ** (i - 1))) for i in range(1, 6)) \
        + Fraction(2, 3 ** 16)
    check(bound < Fraction(104, 100), "sum sigma^(-1/2) < 104/100")
    # sum sigma^(-3/4) < 7/10, using 3^(-3/4) < 44/100 and 3^(-3/2) < 193/1000
    check(3 ** 3 * 44 ** 4 > 100 ** 4 and 3 ** 3 * 193 ** 2 > 1000 ** 2, "3^(-3/4), 3^(-3/2) bounds")
    b2 = Fraction(44, 100) + Fraction(193, 1000) + sum(Fraction(1, 3 ** (3 * 2 ** (i - 2))) for i in range(2, 6))
    check(b2 < Fraction(7, 10), "sum sigma^(-3/4) < 7/10")
    check(sum(Fraction(1, s) for s in scales) < Fraction(1, 2), "sum 1/sigma < 1/2")
    # per unit of budget: cuts 3/2 + charged bands 2, arcs 104/100, first-layer mass 7/10, raw 1/2
    check(max(Fraction(3, 2) + 2, Fraction(104, 100), Fraction(7, 10), Fraction(1, 2)) < 5,
          "two-layer total below 5B/m")
    for L in range(1, 5000):
        count = sum(1 for i in range(0, 14) if 2 ** i <= L)
        k = 0
        while 2 ** k < 1 + L:
            k += 1
        check(count == k, "eta_2(3^L) equals the number of scales 3^(2^i) <= 3^L")
    for a in range(1, 3000):
        s0 = 1
        while s0 <= a:
            s0 *= 3
        check(Fraction(3, 2) * Fraction(a, s0) <= Fraction(3, 2), "sum_{sigma > a} a/sigma <= 3/2")
    check(sum(Fraction(1, 3 ** i) for i in range(0, 80)) < Fraction(3, 2), "geometric factor 3/2")
    check(1 + 63 <= 128, "h < 64: B/m <= C_D B/(m(1+h)) since C_D >= 128")
    # removal step
    for h in range(16, 3000):
        check(2 ** h >= h ** 4, "2^(h/2) >= h^2")
    for h in range(64, 3000):
        check(h // 2 - 2 >= Fraction(h, 4), "at least h/4 bands")
    C = {1: 128, 2: 128}
    for D in range(3, 40):
        C[D] = 128 + 8 * C[D - 2]
        check(8 * C[D - 2] + 30 <= C[D], "C_D recursion absorbs the cuts")
    for h in range(1, 500):
        check(Fraction(4 * C[1] + 15, h) <= Fraction(8 * C[1] + 30, 1 + h), "1/h <= 2/(1+h)")
    # comparisons eta_1 >= lambda_1^(2) and eta_2 >= lambda_1^(3)
    for x in range(2, 200000):
        l1 = lam1(x)
        l2 = lam1(l1)
        l3 = lam1(l2)
        check(eta1(x) >= l2, "eta_1 >= lambda_1^(2)")
        check(eta2(x) >= l3, "eta_2 >= lambda_1^(3)")
        check(1 <= eta1(x) <= l1 <= x - 1, "1 <= eta_1 <= ceil log <= x-1")
        check(1 <= eta2(x) <= l1, "1 <= eta_2 <= ceil log")
    for x in range(2, 5000):
        check(star(lam1, x) <= lam1(x), "lambda_1^* <= lambda_1")
        e3 = star(eta1, x)
        e4 = star(eta2, x)
        l2 = star(lam1, x)
        check(2 * e3 >= l2 - 1 and 3 * e4 >= l2 - 1, "eta_3, eta_4 versus log*")
    return "scale sums, C_D recursion, iterated-log comparisons up to 2*10^5"


# ---------------------------------------------------------------------------
# Section 10. Fiber rectangles on random layered circuits (Lemma 2.4).
# ---------------------------------------------------------------------------

def rect_trial(rng):
    ns, ny, nf = rng.randint(1, 3), rng.randint(1, 3), rng.randint(0, 1)
    verts = []
    for i in range(ns):
        verts.append((0, "seed", i))
    for i in range(ny):
        verts.append((0, "live", i))
    for i in range(nf):
        verts.append((0, "fixed", rng.randint(0, 1)))
    levels = [list(range(len(verts)))]
    ell1 = rng.randint(2, 3)
    gates = {}
    for lev in range(1, ell1 + 1):
        cur = []
        for _ in range(rng.randint(1, 3)):
            fan = rng.randint(1, 4)
            pins = [(rng.choice(levels[lev - 1]), rng.randint(0, 1)) for _ in range(fan)]
            vid = len(verts)
            verts.append((lev, "gate", None))
            gates[vid] = (random_gate(rng, fan), pins)
            cur.append(vid)
        levels.append(cur)
    level = [v[0] for v in verts]
    cand = [v for v in range(len(verts)) if (verts[v][1] == "live") or
            (verts[v][1] == "gate" and level[v] < ell1)]
    H = [v for v in cand if rng.randrange(3) == 0][:3]
    Hset = set(H)
    R = set(v for v in range(len(verts)) if verts[v][1] == "live" and v not in Hset)
    for lev in range(1, ell1 + 1):
        for v in levels[lev]:
            if v not in Hset and any(src in R for src, _ in gates[v][1]):
                R.add(v)
    top = [v for v in levels[ell1] if v in R and rng.randint(0, 1)]
    topset = set(top)
    G = [v for v in sorted(gates) if v in Hset or (v in R and level[v] < ell1) or v in topset]
    Gidx = {v: k for k, v in enumerate(G)}
    mixed = set(v for v in levels[ell1] if v in R and v not in topset)
    act = {v: [k for k, (src, _) in enumerate(gates[v][1]) if src in R] for v in G}

    def evaluate(s, y, ov):
        val = []
        for vid in range(len(verts)):
            lev, kind, data = verts[vid]
            if vid in ov:
                val.append(ov[vid])
            elif kind == "seed":
                val.append((s >> data) & 1)
            elif kind == "live":
                val.append((y >> data) & 1)
            elif kind == "fixed":
                val.append(data)
            else:
                spec, pins = gates[vid]
                val.append(gate_eval(spec, tuple(val[src] ^ ng for src, ng in pins)))
        return val

    def make_D(s, gamma):
        ov = {h: gamma[k] for k, h in enumerate(H)}
        v0 = evaluate(s, 0, ov)
        v1 = evaluate(s, (1 << ny) - 1, ov)
        for vid in range(len(verts)):
            if vid not in R:
                check(v0[vid] == v1[vid], "outside R no dependence on y in C_{s,gamma}")
        rho = []
        for v in G:
            spec, pins = gates[v]
            a_list = act[v]
            table = []
            for a in range(1 << len(a_list)):
                vals = [v0[src] ^ ng for src, ng in pins]
                for t, k in enumerate(a_list):
                    vals[k] = (a >> t) & 1
                table.append(gate_eval(spec, tuple(vals)))
            rho.append(tuple(table))
        return (tuple(gamma), tuple(rho)), v0

    order = sorted(R | Hset, key=lambda v: level[v])

    def d_eval(D, y):
        gamma, rho = D
        dv = {}
        for vid in order:
            if verts[vid][1] == "live":
                dv[vid] = (y >> verts[vid][2]) & 1
            elif vid in mixed:
                continue
            else:
                pins = gates[vid][1]
                idx = 0
                for t, k in enumerate(act[vid]):
                    src, ng = pins[k]
                    idx |= (dv[src] ^ ng) << t
                dv[vid] = rho[Gidx[vid]][idx]
        return dv

    seeds, ys = range(1 << ns), range(1 << ny)
    gammas = list(itertools.product((0, 1), repeat=len(H)))
    allD = set()
    rho_seen = [set() for _ in G]
    for s in seeds:
        Ds = {}
        for gamma in gammas:
            D, v0 = make_D(s, gamma)
            Ds[gamma] = (D, v0)
            allD.add(D)
            for k in range(len(G)):
                rho_seen[k].add(D[1][k])
        check(len(set(d for d, _ in Ds.values())) <= 2 ** len(H), "each seed in <= 2^|H| sets")
        for y in ys:
            true = evaluate(s, y, {})
            hits = []
            for gamma in gammas:
                D, v0 = Ds[gamma]
                dv = d_eval(D, y)
                if all(dv[h] == gamma[k] for k, h in enumerate(H)):
                    hits.append((gamma, dv, v0))
            check(len(hits) == 1, "rectangles partition the pairs")
            gamma, dv, v0 = hits[0]
            check(list(gamma) == [true[h] for h in H], "the unique gamma is the true cut vector")
            for vid in range(len(verts)):
                if level[vid] > ell1:
                    continue
                if vid in Hset:
                    check(true[vid] == gamma[H.index(vid)], "cut vertices constant")
                elif vid in R and vid not in mixed:
                    check(true[vid] == dv[vid], "reached vertices given by D-evaluation")
                elif vid not in R:
                    check(true[vid] == v0[vid], "unreached vertices depend on s alone")
    rsum = sum(len(act[v]) for v in G)
    check(len(allD) <= 2 ** (2 * len(H) + 2 * rsum), "log|D| <= 2|H| + 2 sum r_v")
    for k, v in enumerate(G):
        if act[v]:
            check(len(rho_seen[k]) <= 2 ** (len(act[v]) + 1), "residual count per recorded gate")


def section_rect(rng):
    for _ in range(110):
        rect_trial(rng)
    return "110 random layered circuits, exhaustive over seeds, cuts, selectors"


# ---------------------------------------------------------------------------
# Section 11. Identity minors and integer subset sums (Theorem 4).
# ---------------------------------------------------------------------------

def section_identity(rng):
    for trial in range(12):
        n = 512
        rows = []
        for _ in range(n):
            r = 0
            for c in range(n):
                if rng.randrange(64) == 0:
                    r |= 1 << c
            rows.append(r)
        p_num, p_den, k = 1, 64, 4          # p = 1/64, k = 1/(16p)
        colmask_all = (1 << n) - 1
        col_deg = [0] * n
        for r in rows:
            x = r
            while x:
                low = x & -x
                col_deg[low.bit_length() - 1] += 1
                x ^= low
        alive = [i for i in range(n) if popcount(rows[i]) * p_den <= 2 * p_num * n]
        cmask = 0
        for c in range(n):
            if col_deg[c] * p_den <= 2 * p_num * n:
                cmask |= 1 << c
        picked = []
        for _step in range(k):
            check(2 * len(alive) >= n and 2 * popcount(cmask) >= n, "half of each side remains")
            found = None
            for i in alive:
                inter = rows[i] & cmask
                if inter:
                    found = (i, (inter & -inter).bit_length() - 1)
                    break
            check(found is not None, "an edge exists")
            i, c = found
            before_r, before_c = len(alive), popcount(cmask)
            alive = [r for r in alive if not (rows[r] >> c) & 1]
            cmask &= colmask_all & ~rows[i]
            check((before_r - len(alive)) * p_den <= 2 * p_num * n, "at most 2p|S| rows deleted")
            check((before_c - popcount(cmask)) * p_den <= 2 * p_num * n, "at most 2p|Y| columns deleted")
            picked.append(found)
        for a, (ia, _) in enumerate(picked):
            for b, (_, cb) in enumerate(picked):
                check(((rows[ia] >> cb) & 1) == (1 if a == b else 0), "greedy minor is the identity")
    # identity pattern of homomorphisms forces distinct integer subset sums
    found = 0
    for _ in range(20000):
        R = rng.randint(1, 3)
        k = rng.randint(2, 4)
        mods = rng.choice([(2,), (3,), (2, 2), (6,), (4, 3), (0,)])   # (0,) means the integers
        betas = [tuple(rng.randint(0, 1) for _ in range(R)) for _ in range(k)]
        def rnd():
            return tuple(rng.randint(-2, 2) if md == 0 else rng.randrange(md) for md in mods)
        homs = [[rnd() for _ in range(R)] for _ in range(k)]
        def phi(i, vec):
            out = []
            for c, md in enumerate(mods):
                t = sum(vec[w] * homs[i][w][c] for w in range(R))
                out.append(t if md == 0 else t % md)
            return tuple(out)
        zero = tuple(0 for _ in mods)
        if all((phi(i, betas[j]) == zero) == (i != j) for i in range(k) for j in range(k)):
            found += 1
            sums = set()
            for mask in range(1 << k):
                sums.add(tuple(sum(betas[j][w] for j in range(k) if (mask >> j) & 1) for w in range(R)))
            check(len(sums) == 2 ** k, "identity pattern gives distinct subset sums")
            check(2 ** k <= (k + 1) ** R, "2^k <= (k+1)^R")
    check(found >= 50, "enough identity patterns found")
    return "12 greedy identity minors (512x512), %d identity patterns" % found


# ---------------------------------------------------------------------------
# Section 12. Polynomial representations (Corollaries 6.4, 7.1; Proposition 7.2).
# ---------------------------------------------------------------------------

def rank_mod_p(rows, p):
    rows = [list(r) for r in rows]
    rank, ncols = 0, len(rows[0]) if rows else 0
    for col in range(ncols):
        piv = None
        for i in range(rank, len(rows)):
            if rows[i][col] % p:
                piv = i
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        invp = pow(rows[rank][col], p - 2, p)
        rows[rank] = [(x * invp) % p for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col] % p:
                fct = rows[i][col]
                rows[i] = [(x - fct * y) % p for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def section_polynomials(rng):
    # prime powers: prod (1 + ((1+z)^w - 1) x) = (1+z)^(sum w x mod q) in F_p[z]/(z^q)
    for q, p0 in ((2, 2), (3, 3), (4, 2), (5, 5), (7, 7), (8, 2), (9, 3)):
        def mulq(a, b):
            r = [0] * q
            for i, ai in enumerate(a):
                if ai:
                    for j in range(q - i):
                        r[i + j] = (r[i + j] + ai * b[j]) % p0
            return r

        def powq(e):
            r = [1] + [0] * (q - 1)
            base = [1, 1] + [0] * (q - 2) if q >= 2 else [1]
            for _ in range(e):
                r = mulq(r, base)
            return r
        check(powq(q) == [1] + [0] * (q - 1), "(1+z)^q = 1 mod (p, z^q)")
        tri = [[math.comb(v, i) % p0 for i in range(q)] for v in range(q)]
        check(all(tri[v][v] == 1 and all(tri[v][i] == 0 for i in range(v + 1, q)) for v in range(q)),
              "binomial matrix unitriangular")
        for _ in range(6):
            n = rng.randint(1, 5)
            w = [rng.randrange(q) for _ in range(n)]
            coeff_fun = []
            for x in range(1 << n):
                prod = [1] + [0] * (q - 1)
                for j in range(n):
                    if (x >> j) & 1:
                        prod = mulq(prod, powq(w[j]))
                v = sum(w[j] for j in range(n) if (x >> j) & 1) % q
                check(prod == powq(v), "product identity")
                check(all(prod[i] == math.comb(v, i) % p0 for i in range(q)), "coefficients are binomials")
                coeff_fun.append(prod)
            for i in range(q):
                for S in range(1 << n):
                    if popcount(S) <= i:
                        continue
                    c = 0
                    T = S
                    while True:
                        sign = -1 if (popcount(S) - popcount(T)) % 2 else 1
                        c += sign * coeff_fun[T][i]
                        if T == 0:
                            break
                        T = (T - 1) & S
                    check(c % p0 == 0, "coefficient of z^i has degree <= i")
    # periodic symmetric tables over F_2
    for j in range(0, 5):
        P = 2 ** j
        for i in range(P):
            for c in range(0, 300):
                check(math.comb(c + P, i) % 2 == math.comb(c, i) % 2, "binom(c,i) mod 2 is 2^j-periodic")
    for n in range(1, 10):
        for x in range(1 << n):
            for i in range(n + 1):
                e_i = sum(1 for S in itertools.combinations(range(n), i)
                          if all((x >> t) & 1 for t in S))
                check(e_i == math.comb(popcount(x), i), "e_i(x) = binom(|x|, i)")
    # root placement for symmetric tables with few changes
    for _ in range(300):
        n = rng.randint(1, 14)
        H = [rng.randint(0, 1) for _ in range(n + 1)]
        changes = [c for c in range(n) if H[c] != H[c + 1]]
        def P(c, sgn):
            val = Fraction(sgn)
            for cj in changes:
                val *= Fraction(2 * c - 2 * cj - 1, 2)
            return val
        sgn = 1 if (H[0] == 1) == (len(changes) % 2 == 0) else -1
        check(all((P(c, sgn) >= 0) == (H[c] == 1) for c in range(n + 1)), "root placement PTF")
    # weighted equality as a degree-2 PTF
    for _ in range(200):
        n = rng.randint(1, 6)
        w = [Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n)]
        th = Fraction(rng.randint(-4, 4), rng.randint(1, 3))
        for x in range(1 << n):
            s = sum(w[i] for i in range(n) if (x >> i) & 1) - th
            check((-(s * s) >= 0) == (s == 0), "equality as -(sum - theta)^2 >= 0")
    # Theta_r: alternation count and the unitriangular evaluation maps
    for r in range(2, 30):
        theta = [0 if c <= r else (1 if c >= 3 * r else c % 2) for c in range(4 * r + 1)]
        ch = sum(1 for c in range(r + 1, 3 * r - 1) if theta[c] != theta[c + 1])
        check(ch == 2 * r - 2, "Theta_r alternates 2r-2 times")
    for r, primes in ((2, (2, 3)), (3, (2,))):
        n = 4 * r
        monos = [S for d in range(r + 1) for S in itertools.combinations(range(n), d)]
        low = [x for x in range(1 << n) if popcount(x) <= r]
        high = [x for x in range(1 << n) if popcount(x) >= 3 * r]
        for p in primes:
            for pts in (low, high):
                rows = [[1 if all((x >> t) & 1 for t in S) else 0 for S in monos] for x in pts]
                check(rank_mod_p(rows, p) == len(monos), "degree-<=r polynomials vanish identically")
    # symmetrization: the average of x_S over |S| = j is binom(|x|, j)/binom(n, j)
    n = 8
    for x in range(1 << n):
        for j in range(n + 1):
            tot = sum(1 for S in itertools.combinations(range(n), j) if all((x >> t) & 1 for t in S))
            check(Fraction(tot, math.comb(n, j)) == Fraction(math.comb(popcount(x), j), math.comb(n, j)),
                  "symmetrized monomial")
    return "prime-power expansion, periodic tables, root placement, Theta_r ranks"


# ---------------------------------------------------------------------------
# Section 13. Factorization norm identities (Lemma 2.8) and the
# epsilon-decomposition used for Theorem 5.
# ---------------------------------------------------------------------------

def section_gamma2(rng):
    for _ in range(200):
        a, c = rng.randint(1, 6), rng.randint(1, 6)
        psi = [[rng.choice([-1, 0, 1]) for _ in range(c)] for _ in range(a)]
        nS, nY = rng.randint(1, 8), rng.randint(1, 8)
        p = [rng.randrange(a) for _ in range(nS)]
        q = [rng.randrange(c) for _ in range(nY)]
        for s in range(nS):
            for y in range(nY):
                x_s, w_y = psi[p[s]], [1 if t == q[y] else 0 for t in range(c)]
                check(sum(u * v for u, v in zip(x_s, w_y)) == psi[p[s]][q[y]], "(d) row factorization")
                x2 = [1 if t == p[s] else 0 for t in range(a)]
                w2 = [psi[t][q[y]] for t in range(a)]
                check(sum(u * v for u, v in zip(x2, w2)) == psi[p[s]][q[y]], "(d) column factorization")
        check(max(sum(v * v for v in psi[p[s]]) for s in range(nS)) <= c, "(d) row norms")
        check(max(sum(psi[t][q[y]] ** 2 for t in range(a)) for y in range(nY)) <= a, "(d) column norms")
        # (e) equality matrices
        vals = rng.randint(1, 5)
        pe = [rng.randrange(vals) for _ in range(nS)]
        qe = [rng.randrange(vals) for _ in range(nY)]
        for s in range(nS):
            for y in range(nY):
                x_s = [1 if t == pe[s] else 0 for t in range(vals)]
                w_y = [1 if t == qe[y] else 0 for t in range(vals)]
                check(sum(u * v for u, v in zip(x_s, w_y)) == (1 if pe[s] == qe[y] else 0), "(e)")
        # (c) tensor products reproduce entrywise products
        X1 = [[rng.randint(-2, 2) for _ in range(3)] for _ in range(nS)]
        W1 = [[rng.randint(-2, 2) for _ in range(3)] for _ in range(nY)]
        X2 = [[rng.randint(-2, 2) for _ in range(2)] for _ in range(nS)]
        W2 = [[rng.randint(-2, 2) for _ in range(2)] for _ in range(nY)]
        for s in range(nS):
            for y in range(nY):
                m1 = sum(u * v for u, v in zip(X1[s], W1[y]))
                m2 = sum(u * v for u, v in zip(X2[s], W2[y]))
                xt = [u * v for u in X1[s] for v in X2[s]]
                wt = [u * v for u in W1[y] for v in W2[y]]
                check(sum(u * v for u, v in zip(xt, wt)) == m1 * m2, "(c) tensor factorization")
                check(sum(v * v for v in xt) == sum(v * v for v in X1[s]) * sum(v * v for v in X2[s]),
                      "(c) norms multiply")
    # (a) duality, with the Gershgorin bound lambda >= ||A||^2 on A^T A
    for _ in range(150):
        nS, nY, K = rng.randint(1, 6), rng.randint(1, 6), rng.randint(1, 4)
        A = [[rng.choice([-1, 1]) for _ in range(nY)] for _ in range(nS)]
        X = [[rng.randint(-2, 2) for _ in range(K)] for _ in range(nS)]
        Wv = [[rng.randint(-2, 2) for _ in range(K)] for _ in range(nY)]
        M = [[sum(X[s][k] * Wv[y][k] for k in range(K)) for y in range(nY)] for s in range(nS)]
        AtA = [[sum(A[s][i] * A[s][j] for s in range(nS)) for j in range(nY)] for i in range(nY)]
        lam = max(sum(abs(v) for v in row) for row in AtA)
        lhs = sum(A[s][y] * M[s][y] for s in range(nS) for y in range(nY))
        xm = max(sum(v * v for v in row) for row in X)
        wm = max(sum(v * v for v in row) for row in Wv)
        check(lhs * lhs <= lam * nS * nY * xm * wm, "(a) duality inequality")
    # epsilon-decomposition of the output on a rectangle
    for trial in range(160):
        nS, nY = 16, 16
        n_s, n_y, Mx = rng.randint(0, 3), rng.randint(0, 3), rng.randint(0, 3)
        a_bits = [[rng.randint(0, 1) for _ in range(nS)] for _ in range(n_s)]
        b_bits = [[rng.randint(0, 1) for _ in range(nY)] for _ in range(n_y)]
        mixed = []
        for _ in range(Mx):
            ts, ty = rng.randint(0, 2), rng.randint(0, 2)
            ps = [[rng.randint(0, 1) for _ in range(nS)] for _ in range(ts)]
            qy = [[rng.randint(0, 1) for _ in range(nY)] for _ in range(ty)]
            tab = [rng.randint(0, 1) for _ in range(1 << (ts + ty))]
            mixed.append((ts, ty, ps, qy, tab))
        kind = ["SYM", "THR", "EQ", "ACC"][trial % 4]
        npins = n_s + n_y + Mx
        if kind == "SYM":
            table = [rng.randint(0, 1) for _ in range(npins + 1)]
        elif kind == "THR":
            ws = [Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(n_s)]
            wy = [rng.randint(-4, 4) for _ in range(n_y)]
            wm = [Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(Mx)]
            th = Fraction(rng.randint(-5, 5), rng.randint(1, 2))
        else:
            mod = rng.choice([2, 3, 5, 6])
            gs = [rng.randrange(mod) for _ in range(n_s)]
            gy = [rng.randrange(mod) for _ in range(n_y)]
            gm = [rng.randrange(mod) for _ in range(Mx)]
            g0 = rng.randrange(mod)
            acc = set(rng.sample(list(range(mod)), rng.randint(1, mod)))

        def ev_e(j, s, y):
            ts, ty, ps, qy, tab = mixed[j]
            idx = 0
            for t in range(ts):
                idx |= ps[t][s] << t
            for t in range(ty):
                idx |= qy[t][y] << (ts + t)
            return tab[idx]

        def out(s, y, eps):
            av = [a_bits[i][s] for i in range(n_s)]
            bv = [b_bits[i][y] for i in range(n_y)]
            if kind == "SYM":
                return table[sum(av) + sum(bv) + sum(eps)], sum(bv)
            if kind == "THR":
                bsum = sum(w * v for w, v in zip(wy, bv))
                tot = sum(w * v for w, v in zip(ws, av)) + bsum + sum(w * v for w, v in zip(wm, eps))
                return (1 if tot >= th else 0), bsum
            bsum = sum(g * v for g, v in zip(gy, bv)) % mod
            tot = (sum(g * v for g, v in zip(gs, av)) + bsum + sum(g * v for g, v in zip(gm, eps))) % mod
            if kind == "EQ":
                return (1 if tot == g0 else 0), bsum
            return (1 if tot in acc else 0), bsum

        eps_all = list(itertools.product((0, 1), repeat=Mx))
        bvals = set()
        for s in range(nS):
            for y in range(nY):
                real = [ev_e(j, s, y) for j in range(Mx)]
                truth = 1 - 2 * out(s, y, real)[0]
                total = 0
                for eps in eps_all:
                    ind = 1 if all(real[j] == eps[j] for j in range(Mx)) else 0
                    total += ind * (1 - 2 * out(s, y, list(eps))[0])
                check(total == truth, "epsilon-decomposition identity")
                bvals.add(out(s, y, [0] * Mx)[1])
        # C_eps depends on (s, y) only through the seed side and b(y)
        for eps in eps_all:
            seen = {}
            for s in range(nS):
                for y in range(nY):
                    key = (s, out(s, y, list(eps))[1])
                    v = out(s, y, list(eps))[0]
                    check(seen.setdefault(key, v) == v, "C_eps is a function of (s, b(y))")
        if kind == "SYM":
            check(len(bvals) <= n_y + 1, "b(y) takes at most W+1 values")
        elif kind == "THR":
            check(len(bvals) <= 2 * sum(abs(w) for w in wy) + 1, "b(y) takes at most 2W_sm+1 values")
    return "factorization identities (a)-(e), 160 epsilon-decompositions"


# ---------------------------------------------------------------------------
# Section 14. One non-abelian equality gate computes F_N (Theorem 6).
# ---------------------------------------------------------------------------

class Heis:
    def __init__(self, m):
        self.m = m
        self.mul, self.inv = field_tables(m)
        self.Q = 1 << m
        self.npts = self.Q + 1
        self.INF = self.Q
        self.ident = tuple(range(self.npts))

    def act(self, pi, a):
        r = 0
        while a:
            low = a & -a
            r |= 1 << pi[low.bit_length() - 1]
            a ^= low
        return r

    def gmul(self, g, h):
        a, b, c, pi = g
        a2, b2, c2, pi2 = h
        pb2 = self.act(pi, b2)
        return (a ^ self.act(pi, a2), b ^ pb2, c ^ c2 ^ (popcount(a & pb2) & 1),
                tuple(pi[x] for x in pi2))

    def letters(self):
        m, Q, INF = self.m, self.Q, self.INF
        e = (0, 0, 0, self.ident)
        T = [(0, 0, 0, tuple((x ^ (1 << i)) if x < Q else x for x in range(self.npts))) for i in range(m)]
        iota = tuple(INF if x == 0 else (0 if x == INF else self.inv[x]) for x in range(self.npts))
        I = (0, 0, 0, iota)
        alpha = (1, 0, 0, self.ident)
        beta = [(0, sum(1 << x for x in range(Q) if self.mul[1 << i][x] & 1), 0, self.ident)
                for i in range(m)]
        return e, T, I, alpha, beta

    def word(self):
        e, T, I, alpha, beta = self.letters()
        m = self.m
        W0 = [(I, None)] + [(T[i], ("u", i)) for i in range(m)] + [(T[i], ("y", i)) for i in range(m)]
        WA = W0 + [(alpha, None)] + W0[::-1]
        WB = [(beta[i], ("z", i)) for i in range(m)]
        return W0, WA, WB, WA + WB + WA[::-1] + WB[::-1]

    def evaluate(self, wd, u, z, y):
        g = (0, 0, 0, self.ident)
        inp = {"u": u, "z": z, "y": y}
        for letter, src in wd:
            if src is None or (inp[src[0]] >> src[1]) & 1:
                g = self.gmul(g, letter)
        return g

    def F(self, u, z, y):
        return self.mul[z][self.inv[u ^ y]] & 1


def random_element(G, rng):
    perm = list(range(G.npts))
    rng.shuffle(perm)
    return (rng.getrandbits(G.npts), rng.getrandbits(G.npts), rng.randint(0, 1), tuple(perm))


def section_heisenberg(rng):
    for m in (2, 6):
        G = Heis(m)
        e, T, I, alpha, beta = G.letters()
        for x in T + [I, alpha] + beta:
            check(G.gmul(x, x) == e, "letters are involutions")
        for _ in range(150):
            g1, g2, g3 = random_element(G, rng), random_element(G, rng), random_element(G, rng)
            check(G.gmul(G.gmul(g1, g2), g3) == G.gmul(g1, G.gmul(g2, g3)), "associativity")
            a, b, c, pi = g1
            pinv = [0] * G.npts
            for i, x in enumerate(pi):
                pinv[x] = i
            pinv = tuple(pinv)
            ginv = (G.act(pinv, a), G.act(pinv, b), c ^ (popcount(a & b) & 1), pinv)
            check(G.gmul(g1, ginv) == e and G.gmul(ginv, g1) == e, "explicit inverse")
            check(G.gmul(e, g1) == g1 == G.gmul(g1, e), "identity")
            check(G.act(pi, G.act(g2[3], a)) == G.act(G.gmul(g1, g2)[3], a), "action is a homomorphism")
            check(popcount(G.act(pi, a) & G.act(pi, b)) == popcount(a & b), "form is invariant")
        W0, WA, WB, word = G.word()
        check(len(word) == 10 * m + 6, "10m+6 positions")
        check(sum(1 for _, src in word if src is not None) == 10 * m, "10m input positions")
        check(sum(1 for _, src in word if src is None) == 6, "six constants")
        check(WA[::-1] == WA, "the word W_A is a palindrome")
        order = 2 ** (2 * G.npts + 1) * math.factorial(G.npts)
        check(order == 2 ** (2 ** (m + 1) + 3) * math.factorial(2 ** m + 1), "group order formula")
        Q = G.Q
        if m == 2:
            for u in range(Q):
                for z in range(Q):
                    for y in range(Q):
                        check(G.evaluate(word, u, z, y) == (0, 0, G.F(u, z, y), G.ident),
                              "letter-by-letter product equals (0,0,F_N,id)")
            continue
        # m = 6: letter-by-letter on a sample
        samples = [(rng.randrange(Q), rng.randrange(Q), rng.randrange(Q)) for _ in range(40)]
        samples += [(u, rng.randrange(Q), u) for u in range(0, Q, 13)]
        for u, z, y in samples:
            check(G.evaluate(word, u, z, y) == (0, 0, G.F(u, z, y), G.ident), "sampled product")
        # m = 6: all 2^18 inputs through block products of the same letters
        Tw = [(T[i], ("u", i)) for i in range(m)]
        Pfwd = [G.evaluate(Tw, v, 0, 0) for v in range(Q)]
        Prev = [G.evaluate(Tw[::-1], v, 0, 0) for v in range(Q)]
        IP = [G.gmul(I, Pfwd[u]) for u in range(Q)]
        PI = [G.gmul(Prev[u], I) for u in range(Q)]
        Bf = [G.evaluate(WB, 0, z, 0) for z in range(Q)]
        Br = [G.evaluate(WB[::-1], 0, z, 0) for z in range(Q)]
        for z in range(Q):
            check(Bf[z][3] == G.ident and Br[z][3] == G.ident, "B has trivial permutation")
        for z in range(Q):
            check(Bf[z][0] == 0 and Bf[z][2] == 0 and Br[z][0] == 0 and Br[z][2] == 0,
                  "B = (0,b_z,0,id)")
            check(Bf[z][1] == Br[z][1] == sum(1 << x for x in range(Q) if G.mul[z][x] & 1),
                  "b_z(x) = ell(zx), b_z(infinity) = 0")

        def mul_id(g, h):
            # (a,b,c,id)(a',b',c',id) = (a+a', b+b', c+c'+<a,b'>, id)
            return (g[0] ^ h[0], g[1] ^ h[1], g[2] ^ h[2] ^ (popcount(g[0] & h[1]) & 1), G.ident)

        Avals = {}
        for u in range(Q):
            for y in range(Q):
                w0 = G.gmul(IP[u], Pfwd[y])
                w0r = G.gmul(Prev[y], PI[u])
                A = G.gmul(G.gmul(w0, alpha), w0r)
                tgt = G.INF if u == y else G.inv[u ^ y]
                check(A == (1 << tgt, 0, 0, G.ident), "A = (e_{J~(u+y)},0,0,id)")
                Avals[(u, y)] = A
        for (u, y), A in list(Avals.items())[:300]:
            check(G.evaluate(WA, u, 0, y) == A, "block product of W_A")
        for _ in range(200):
            g1 = (rng.getrandbits(G.npts), rng.getrandbits(G.npts), rng.randint(0, 1), G.ident)
            g2 = (rng.getrandbits(G.npts), rng.getrandbits(G.npts), rng.randint(0, 1), G.ident)
            check(mul_id(g1, g2) == G.gmul(g1, g2), "product rule for trivial permutations")
        mul, inv = G.mul, G.inv
        noncomm = 0
        target0 = (0, 0, 0, G.ident)
        target1 = (0, 0, 1, G.ident)
        for u in range(Q):
            for y in range(Q):
                A = Avals[(u, y)]
                iv = inv[u ^ y]
                for z in range(Q):
                    # word value: W_A W_B rev(W_A) rev(W_B), and rev(W_A) = W_A as words
                    P = mul_id(mul_id(mul_id(A, Bf[z]), A), Br[z])
                    check(P == (target1 if mul[z][iv] & 1 else target0), "full product (0,0,F_N,id)")
                    noncomm += P[2]
        check(noncomm > 0, "the group is not abelian")
    return "m=2 exhaustive letter by letter; m=6 all 262,144 inputs"


# ---------------------------------------------------------------------------
# Section 15. Exponent schedules of Theorems 3, 4 and 5.
# ---------------------------------------------------------------------------

def section_schedules():
    pairs = sorted({(Fraction(an, den), Fraction(tn, den))
                    for den in range(2, 25) for tn in range(1, den) for an in range(0, tn)})
    for a, tau in pairs:
        rho = (tau - a) * Fraction(1, 16)
        check(0 < rho <= Fraction(1, 16), "0 < rho <= 1/16")
        check(a + 4 * rho < tau, "Theorem 3: 1/(8R) > 2^(-N^tau)")
        check(a + 6 * rho < 1, "Theorem 3: log R = o(b) with b >= m^(1-2rho)/2")
        check(1 - 4 * rho < 1 - 2 * rho, "Theorems 3, 4: lambda = o(b)")
        check(a + 5 * rho < tau, "Theorem 4: 2 eps_1 <= p^6 = 2^(-6 kappa)")
        check(a + 7 * rho < 1, "Theorem 4: 2 kappa <= b/4 and 2 kappa <= m/16")
        check(a + 4 * rho < a + 5 * rho, "Theorem 4: 2^(kappa-4) > R (kappa - 3)")
    deltas = sorted({Fraction(num, den) for den in range(1, 60) for num in range(1, den)})
    for d in deltas:
        bexp = 1 - d * Fraction(1, 6)          # b >= m^(1 - delta/6) / 2
        check(1 - d * Fraction(1, 4) < bexp, "Theorem 5: lambda = O(N^(1-delta/4) log^2 N) << b")
        check(1 - d * Fraction(1, 2) < bexp, "Theorem 5: gamma_2 exponent N^(1-delta/2) << b")
        check(1 - d + d * Fraction(1, 3) < bexp, "Theorem 5: M' T <= N^(1-delta) N^(delta/3) << b")
        check(d * Fraction(1, 12) < bexp, "Theorem 5: 2^(-b/20) << 2^(-N^(delta/12))")
        check(d * Fraction(1, 72) < bexp, "Theorem 5: nu^2 t <= L^3 Delta^(1/3) << m^(1-delta/6)")
        check(1 - d < bexp, "Theorem 5: |E| <= N^(1-delta) << b")
        check(Fraction(1, 2) * d * Fraction(1, 12) < 1, "Theorem 5 Case 1: 2^(-m/4) << 2^(-N^(delta/12))")
    return "%d pairs (a,tau) and %d values of delta" % (len(pairs), len(deltas))


# ---------------------------------------------------------------------------

def main():
    rng = random.Random(20261217)
    sections = [
        ("0  zero-float self-inspection", section_zero_float_guard),
        ("1  field K", section_field),
        ("2  logarithmic-space algorithm", lambda: section_logspace(rng)),
        ("3  bias, orthogonality, moments", lambda: section_bias(rng)),
        ("4  list / operator norm / nullity arithmetic", section_numeric),
        ("5  Forster at rank one", section_forster),
        ("6  residual functions", lambda: section_residual(rng)),
        ("7  constants and thresholds", section_constants),
        ("8  quantile cells and refinement", lambda: section_quantile(rng)),
        ("9  graph-lemma sums and iterated logs", section_graph_sums),
        ("10 fiber rectangles", lambda: section_rect(rng)),
        ("11 identity minors and subset sums", lambda: section_identity(rng)),
        ("12 polynomial representations", lambda: section_polynomials(rng)),
        ("13 factorization norm", lambda: section_gamma2(rng)),
        ("14 non-abelian equality gate", lambda: section_heisenberg(rng)),
        ("15 exponent schedules", section_schedules),
    ]
    t_start = time.perf_counter_ns()
    for name, fn in sections:
        before = CHECKS[0]
        t0 = time.perf_counter_ns()
        info = fn()
        ms = (time.perf_counter_ns() - t0) // 1000000
        print("[ok] %-46s %9d checks %6d ms  %s" % (name, CHECKS[0] - before, ms, info))
    total_ms = (time.perf_counter_ns() - t_start) // 1000000
    print("ALL CHECKS PASSED: %d exact checks in %d ms" % (CHECKS[0], total_ms))
    return 0


if __name__ == "__main__":
    sys.exit(main())
