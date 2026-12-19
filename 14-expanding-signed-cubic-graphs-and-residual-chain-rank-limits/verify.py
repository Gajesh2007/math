#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify.py -- exact, floating-point-free verification script for the paper

  "Expanding Signed Cubic Bipartite Graphs with Logarithmic Sign Girth,
   Linear 2-Torsion Excess, and Residual-Chain Rank Non-Uniqueness over
   Free Group Rings"  (G. Naik, December 2026).

Run:   python3 -B -W error verify.py

Only the Python 3 standard library and exact arithmetic are used: Python
integers, fractions.Fraction, finite fields GF(2^m) built from integer bit
vectors, bit-vector linear algebra over GF(2), and 2-adic elimination over
Z/2^K.  Before any check runs, the script parses its own source (AST and
token stream) and aborts if it finds a floating-point or complex literal,
the true-division operator, a negative exponent, a call of float, complex,
round or pow, a reference to the math, cmath, decimal, random, statistics
or time modules, or a floating-point format specification.  Negative
controls confirm that the audit fires on each of these patterns.

The exit status is 0 exactly when every check passes.
"""

import ast
import heapq
import io
import itertools
import sys
import tokenize
from fractions import Fraction

# ===========================================================================
# 0.  Zero-float self-audit
# ===========================================================================

_BANNED_NAMES = frozenset([
    "float", "complex", "round", "pow", "math", "cmath", "decimal",
    "statistics", "numpy", "random", "time", "fsum", "sqrt", "truediv",
    "__truediv__", "log", "log2", "log10", "exp", "pi",
])
_ALLOWED_IMPORTS = frozenset(["ast", "heapq", "io", "itertools", "sys",
                              "tokenize", "fractions"])


def zero_float_audit(source, label):
    """Return the list of violations of the zero-float policy in source."""
    problems = []
    tree = ast.parse(source, filename=label)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                problems.append("non-integer numeric constant, line %d"
                                % node.lineno)
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            problems.append("true division, line %d" % node.lineno)
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            problems.append("augmented true division, line %d" % node.lineno)
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and \
                    isinstance(node.right.op, ast.USub):
                problems.append("negative exponent, line %d" % node.lineno)
        elif isinstance(node, ast.Name):
            if node.id in _BANNED_NAMES:
                problems.append("banned name %r, line %d"
                                % (node.id, node.lineno))
        elif isinstance(node, ast.Attribute):
            if node.attr in _BANNED_NAMES:
                problems.append("banned attribute %r, line %d"
                                % (node.attr, node.lineno))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in _ALLOWED_IMPORTS:
                    problems.append("import %r, line %d"
                                    % (alias.name, node.lineno))
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in _ALLOWED_IMPORTS:
                problems.append("import from %r, line %d"
                                % (node.module, node.lineno))
        elif isinstance(node, ast.FormattedValue) and \
                node.format_spec is not None:
            for part in ast.walk(node.format_spec):
                if isinstance(part, ast.Constant) and \
                        isinstance(part.value, str) and part.value and \
                        part.value[-1] in "eEfFgG%":
                    problems.append("float format spec, line %d"
                                    % node.lineno)
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod) \
                and isinstance(node.left, ast.Constant) \
                and isinstance(node.left.value, str):
            text = node.left.value
            pos = 0
            while True:
                pos = text.find("%", pos)
                if pos < 0:
                    break
                j = pos + 1
                while j < len(text) and text[j] in "-+ #0123456789.*":
                    j += 1
                if j < len(text) and text[j] in "eEfFgG":
                    problems.append("float %%-conversion, line %d"
                                    % node.lineno)
                pos = j + 1
    readline = io.BytesIO(source.encode("utf-8")).readline
    for tok in tokenize.tokenize(readline):
        if tok.type == tokenize.NUMBER:
            try:
                int(tok.string.replace("_", ""), 0)
            except ValueError:
                problems.append("non-integer literal %r, line %d"
                                % (tok.string, tok.start[0]))
    return problems


def run_self_audit():
    with open(__file__, "rb") as handle:
        source = handle.read().decode("utf-8")
    problems = zero_float_audit(source, __file__)
    if problems:
        sys.stdout.write("SELF-AUDIT FAILED:\n")
        for p in problems:
            sys.stdout.write("  %s\n" % p)
        sys.exit(1)
    traps = ["x = 1.5\n", "x = 2j\n", "x = a / b\n", "x /= 2\n",
             "x = float(3)\n", "x = round(3)\n", "import math\n",
             "x = m.sqrt(2)\n", "x = 2 ** -3\n", "x = pow(2, 3)\n",
             "s = f'{n:.3f}'\n", "s = '%f' % n\n", "import random\n",
             "x = 1e3\n", "from math import log\n", "x = m.exp(1)\n"]
    for snippet in traps:
        if not zero_float_audit(snippet, "<trap>"):
            sys.stdout.write("SELF-AUDIT IS VACUOUS on %r\n" % snippet)
            sys.exit(1)
    safe = ["x = 41\n", "x = a // b\n", "x = 1 << 41\n",
            "x = Fraction(1, 1 << 41)\n", "x = 2 ** 41\n",
            "s = f'{n:d}'\n", "s = '%d' % n\n", "s = '100% exact'\n"]
    for snippet in safe:
        if zero_float_audit(snippet, "<safe>"):
            sys.stdout.write("SELF-AUDIT FALSE POSITIVE on %r\n" % snippet)
            sys.exit(1)
    return len(traps), len(safe)


# ===========================================================================
# Harness
# ===========================================================================

_N_PASSED = [0]
_FAILED = []


def check(name, condition):
    if condition:
        _N_PASSED[0] += 1
    else:
        _FAILED.append(name)
        sys.stdout.write("    FAIL: %s\n" % name)


def section(title):
    sys.stdout.write("[%s]\n" % title)


def info(text):
    sys.stdout.write("    . %s\n" % text)


class Rng(object):
    """Deterministic 64-bit xorshift generator (integers only)."""

    def __init__(self, seed):
        self.s = (seed * 0x9E3779B97F4A7C15 + 0x632BE59BD9B4E019) & \
            0xFFFFFFFFFFFFFFFF
        if self.s == 0:
            self.s = 1

    def next(self):
        x = self.s
        x ^= (x << 13) & 0xFFFFFFFFFFFFFFFF
        x ^= x >> 7
        x ^= (x << 17) & 0xFFFFFFFFFFFFFFFF
        self.s = x
        return x

    def below(self, n):
        return self.next() % n

    def sample(self, population, k):
        pool = list(population)
        out = []
        for _ in range(k):
            out.append(pool.pop(self.below(len(pool))))
        return out


def fdiv(x, y):
    """Exact rational quotient without the '/' operator."""
    x = Fraction(x)
    y = Fraction(y)
    return x * Fraction(y.denominator, y.numerator)


def prime_divisors(n):
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


# ---- GF(2)[t] as Python integers (bit i = coefficient of t^i) -------------

def bp_deg(a):
    return a.bit_length() - 1


def bp_mul(a, b):
    """Carry-less product; loops over the set bits of b only."""
    r = 0
    while b:
        low = b & (-b)
        r ^= a << (low.bit_length() - 1)
        b ^= low
    return r


def bp_mod(a, m):
    dm = bp_deg(m)
    while a and bp_deg(a) >= dm:
        a ^= m << (bp_deg(a) - dm)
    return a


def bp_gcd(a, b):
    while b:
        a, b = b, bp_mod(a, b)
    return a


def bp_mulmod(a, b, m):
    return bp_mod(bp_mul(a, b), m)


def bp_pow(a, e):
    r = 1
    while e:
        if e & 1:
            r = bp_mul(r, a)
        a = bp_mul(a, a)
        e >>= 1
    return r


def bp_frob(a, i):
    """a(t)^(2^i) for a binary polynomial: spread the bits."""
    r = 0
    while a:
        low = a & (-a)
        r |= 1 << ((low.bit_length() - 1) << i)
        a ^= low
    return r


def bp_is_irreducible(f):
    """Rabin's irreducibility test over GF(2)."""
    n = bp_deg(f)
    if n < 1:
        return False
    powers = [2]
    xpow = 2
    for _ in range(n):
        xpow = bp_mulmod(xpow, xpow, f)
        powers.append(xpow)
    if powers[n] != bp_mod(2, f):
        return False
    for p in prime_divisors(n):
        if bp_gcd(f, powers[n // p] ^ 2) != 1:
            return False
    return True


# ---- GF(2^m) with discrete-logarithm tables --------------------------------

class GF(object):
    def __init__(self, m, modulus):
        self.m = m
        self.modulus = modulus
        self.size = 1 << m
        self.order = self.size - 1
        if not bp_is_irreducible(modulus) or bp_deg(modulus) != m:
            raise ValueError("modulus is not irreducible of degree m")
        primes = prime_divisors(self.order)
        g = 2
        while True:
            if all(self._slow_pw(g, self.order // p) != 1 for p in primes):
                break
            g += 1
        self.gen = g
        ex = [0] * (2 * self.order + 2)
        lg = [0] * self.size
        x = 1
        for i in range(self.order):
            ex[i] = x
            lg[x] = i
            x = bp_mulmod(x, g, modulus) if g != 2 else \
                ((x << 1) ^ modulus if (x >> (m - 1)) & 1 else x << 1)
        for i in range(self.order, 2 * self.order + 2):
            ex[i] = ex[i - self.order]
        self.ex = ex
        self.lg = lg

    def _slow_pw(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = bp_mulmod(r, a, self.modulus)
            a = bp_mulmod(a, a, self.modulus)
            e >>= 1
        return r

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.ex[self.lg[a] + self.lg[b]]

    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError("inverse of zero")
        return self.ex[self.order - self.lg[a]]

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def pw(self, a, e):
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.ex[(self.lg[a] * e) % self.order]

    def frob(self, a, i):
        return self.pw(a, 1 << (i % self.m))

    def root2(self, a):
        return self.pw(a, self.size >> 1)

    def degree(self, a):
        """Degree of a over GF(2): least k >= 1 with a^(2^k) = a."""
        k = 1
        while self.frob(a, k) != a:
            k += 1
        return k

    def subfield(self, k):
        """The elements of the subfield with 2^k elements."""
        step = self.order // ((1 << k) - 1)
        return [0] + [self.ex[step * i] for i in range((1 << k) - 1)]

    def ev_binary(self, poly, x):
        """Evaluate a binary polynomial (bit vector) at x."""
        r = 0
        for i in range(bp_deg(poly), -1, -1):
            r = self.mul(r, x) ^ ((poly >> i) & 1)
        return r


def gf_rref(F, mat, ncols):
    a = [row[:] for row in mat]
    rank = 0
    pivots = []
    nrows = len(a)
    for c in range(ncols):
        piv = None
        for r in range(rank, nrows):
            if a[r][c]:
                piv = r
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        pinv = F.inv(a[rank][c])
        a[rank] = [F.mul(pinv, x) for x in a[rank]]
        rowp = a[rank]
        for r in range(nrows):
            if r != rank and a[r][c]:
                f = a[r][c]
                a[r] = [x ^ F.mul(f, y) for x, y in zip(a[r], rowp)]
        pivots.append(c)
        rank += 1
        if rank == nrows:
            break
    return rank, a, pivots


def gf_rank(F, mat):
    if not mat:
        return 0
    return gf_rref(F, mat, len(mat[0]))[0]


def gf_det(F, mat):
    n = len(mat)
    if n == 0:
        return 1
    a = [row[:] for row in mat]
    det = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if a[r][c]:
                piv = r
                break
        if piv is None:
            return 0
        a[c], a[piv] = a[piv], a[c]
        p = a[c][c]
        det = F.mul(det, p)
        pinv = F.inv(p)
        rowc = a[c]
        for r in range(c + 1, n):
            if a[r][c]:
                f = F.mul(a[r][c], pinv)
                rowr = a[r]
                for k in range(c, n):
                    if rowc[k]:
                        rowr[k] ^= F.mul(f, rowc[k])
    return det


def gf_nullspace(F, mat, ncols):
    if not mat:
        return [[1 if i == j else 0 for i in range(ncols)]
                for j in range(ncols)]
    rank, red, pivots = gf_rref(F, mat, ncols)
    pivset = set(pivots)
    basis = []
    for fcol in range(ncols):
        if fcol in pivset:
            continue
        v = [0] * ncols
        v[fcol] = 1
        for i, pc in enumerate(pivots):
            v[pc] = red[i][fcol]
        basis.append(v)
    return basis


def gf_solve(F, mat, rhs):
    n = len(mat)
    aug = [mat[i][:] + [rhs[i]] for i in range(n)]
    rank, red, pivots = gf_rref(F, aug, n)
    if rank != n or pivots != list(range(n)):
        return None
    return [red[i][n] for i in range(n)]


def gf_inverse(F, mat):
    n = len(mat)
    aug = [mat[i][:] + [1 if j == i else 0 for j in range(n)]
           for i in range(n)]
    rank, red, pivots = gf_rref(F, aug, n)
    if rank != n or pivots != list(range(n)):
        return None
    return [red[i][n:] for i in range(n)]


def gf_matmul(F, A, B):
    out = [[0] * len(B[0]) for _ in range(len(A))]
    for i, Ai in enumerate(A):
        oi = out[i]
        for t, a in enumerate(Ai):
            if a:
                for j, b in enumerate(B[t]):
                    if b:
                        oi[j] ^= F.mul(a, b)
    return out


def gf_submatrix(mat, rows, cols):
    return [[mat[r][c] for c in cols] for r in rows]


# ---- polynomials over GF (coefficient lists, index = degree) ---------------

def gp_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def gp_add(p, q):
    out = [0] * max(len(p), len(q))
    for i, c in enumerate(p):
        out[i] ^= c
    for i, c in enumerate(q):
        out[i] ^= c
    return gp_trim(out)


def gp_mul(F, p, q):
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] ^= F.mul(a, b)
    return gp_trim(out)


def gp_eval(F, p, x):
    r = 0
    for c in reversed(p):
        r = F.mul(r, x) ^ c
    return r


def gp_from_binary(b):
    return [(b >> i) & 1 for i in range(b.bit_length())]


def gp_scale(F, p, c):
    return gp_trim([F.mul(c, a) for a in p])


def gp_interpolate_check(F, xs, ys, maxdeg):
    """True iff the points (xs, ys) lie on one polynomial of degree <= maxdeg
    (the xs must be distinct)."""
    n = maxdeg + 1
    if len(xs) <= n:
        return True
    mat = [[F.pw(x, e) for e in range(n)] for x in xs[:n]]
    coeffs = gf_solve(F, mat, ys[:n])
    if coeffs is None:
        return False
    return all(gp_eval(F, coeffs, x) == y for x, y in zip(xs[n:], ys[n:]))


# ---- GF(2) linear algebra on bit-vector rows ------------------------------

def f2_rank(rows):
    basis = {}
    rank = 0
    for v in rows:
        while v:
            lb = v.bit_length() - 1
            if lb in basis:
                v ^= basis[lb]
            else:
                basis[lb] = v
                rank += 1
                break
    return rank


def f2_rref(rows, ncols):
    a = [r for r in rows]
    pivots = []
    rank = 0
    for c in range(ncols):
        bit = 1 << c
        piv = None
        for r in range(rank, len(a)):
            if a[r] & bit:
                piv = r
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        pr = a[rank]
        for r in range(len(a)):
            if r != rank and a[r] & bit:
                a[r] ^= pr
        pivots.append(c)
        rank += 1
    return a[:rank], pivots


def f2_kernel(rows, ncols):
    """Basis (bit vectors) of {x : row . x = 0 for all rows}."""
    red, pivots = f2_rref(rows, ncols)
    pivset = set(pivots)
    basis = []
    for f in range(ncols):
        if f in pivset:
            continue
        v = 1 << f
        for i, pc in enumerate(pivots):
            if (red[i] >> f) & 1:
                v |= 1 << pc
        basis.append(v)
    return basis


def f2_transpose(rows, ncols):
    out = [0] * ncols
    for i, r in enumerate(rows):
        while r:
            low = r & (-r)
            out[low.bit_length() - 1] |= 1 << i
            r ^= low
    return out


def f2_dot(a, b):
    return bin(a & b).count("1") & 1


def f2_apply(rows, v):
    """The bit vector (row . v)_i."""
    out = 0
    for i, r in enumerate(rows):
        if f2_dot(r, v):
            out |= 1 << i
    return out


def f2_rows(mat):
    return [sum(1 << j for j, x in enumerate(row) if x % 2) for row in mat]


def pair_delta(A0, A1):
    """Delta_F2 of a binary signed pair given as integer 0/1 matrices."""
    m = len(A0)
    n = len(A0[0])
    A = [[(A0[i][j] + A1[i][j]) % 2 for j in range(n)] for i in range(m)]
    LB = [A0[i] + A1[i] for i in range(m)] + [A1[i] + A0[i] for i in range(m)]
    return f2_rank(f2_rows(LB)) - 2 * f2_rank(f2_rows(A)), A


def pairing_rank(A0, A1):
    m = len(A0)
    n = len(A0[0])
    A = [[(A0[i][j] + A1[i][j]) % 2 for j in range(n)] for i in range(m)]
    rowsA = f2_rows(A)
    V = f2_kernel(rowsA, n)
    W = f2_kernel(f2_transpose(rowsA, n), m)
    rows1 = f2_rows(A1)
    M = []
    for w in W:
        u = 0
        for i in range(m):
            if (w >> i) & 1:
                u ^= rows1[i]
        M.append(sum(1 << b for b, v in enumerate(V) if f2_dot(u, v)))
    return f2_rank(M), len(V), len(W)


# ---- exact integer and rational linear algebra -----------------------------

def q_rank(mat):
    a = [[Fraction(x) for x in row] for row in mat]
    rank = 0
    ncols = len(a[0]) if a else 0
    for c in range(ncols):
        piv = None
        for r in range(rank, len(a)):
            if a[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        pr = a[rank]
        for r in range(len(a)):
            if r != rank and a[r][c] != 0:
                f = fdiv(a[r][c], pr[c])
                a[r] = [x - f * y for x, y in zip(a[r], pr)]
        rank += 1
    return rank


def int_det(mat):
    """Bareiss fraction-free determinant."""
    a = [row[:] for row in mat]
    n = len(a)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            sw = None
            for r in range(k + 1, n):
                if a[r][k] != 0:
                    sw = r
                    break
            if sw is None:
                return 0
            a[k], a[sw] = a[sw], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return sign * a[n - 1][n - 1]


def q_inverse(mat):
    n = len(mat)
    a = [[Fraction(x) for x in row] + [Fraction(1 if i == j else 0)
                                       for j in range(n)]
         for i, row in enumerate(mat)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if a[r][c] != 0:
                piv = r
                break
        if piv is None:
            return None
        a[c], a[piv] = a[piv], a[c]
        pv = a[c][c]
        a[c] = [fdiv(x, pv) for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


def inv_mod_2k(a, k):
    """Inverse of an odd integer modulo 2^k (Newton iteration)."""
    mod = 1 << k
    x = a % mod
    for _ in range(7):
        x = (x * (2 - a * x)) % mod
    return x


def smith2(entries, n, K=5):
    """2-adic Smith list of a square integer matrix of order n given as a
    dict {(i, j): value}.  Sparse elimination over Z/2^K with unit pivots
    and a minimal-row-length heuristic.  Returns (sorted exponents found,
    number of rows left unresolved, i.e. exponent >= K or singular)."""
    rows = [dict() for _ in range(n)]
    cols = [set() for _ in range(n)]
    mod = 1 << K
    for (i, j), v in entries.items():
        v %= mod
        if v:
            rows[i][j] = v
            cols[j].add(i)
    alive = set(range(n))
    exps = []
    level = 0
    while alive and level < K:
        modl = 1 << (K - level)
        heap = [(len(rows[i]), i) for i in alive]
        heapq.heapify(heap)
        deferred = set()
        while heap:
            length, r = heapq.heappop(heap)
            if r not in alive or r in deferred:
                continue
            row = rows[r]
            if length != len(row):
                heapq.heappush(heap, (len(row), r))
                continue
            best = None
            for c, v in row.items():
                if v & 1:
                    lc = len(cols[c])
                    if best is None or lc < best[0]:
                        best = (lc, c)
            if best is None:
                deferred.add(r)
                continue
            c = best[1]
            pinv = inv_mod_2k(row[c], K - level)
            for r2 in list(cols[c]):
                if r2 == r:
                    continue
                row2 = rows[r2]
                f = (row2[c] * pinv) % modl
                for c2, v in row.items():
                    nv = (row2.get(c2, 0) - f * v) % modl
                    if nv:
                        if c2 not in row2:
                            cols[c2].add(r2)
                        row2[c2] = nv
                    elif c2 in row2:
                        del row2[c2]
                        cols[c2].discard(r2)
                heapq.heappush(heap, (len(row2), r2))
            for c2 in row:
                cols[c2].discard(r)
            rows[r] = {}
            alive.discard(r)
            exps.append(level)
        newmod = 1 << (K - level - 1)
        for r in alive:
            row = rows[r]
            for c in list(row):
                v = row[c]
                if v & 1:
                    raise AssertionError("odd entry left at end of level")
                nv = (v >> 1) % newmod
                if nv:
                    row[c] = nv
                else:
                    del row[c]
                    cols[c].discard(r)
        level += 1
    return sorted(exps), len(alive)


def signed_girth(nv, edges, sources=None, cap=None):
    """Odd-sign girth of a signed multigraph on vertices 0..nv-1 with edge
    list [(u, v, sign)]: the least length of a closed walk of odd sign
    (= least length of an odd cycle).  Computed as the minimum over
    vertices x incident with odd edges (or over `sources`) of the distance
    from (x,0) to (x,1) in the signed double cover.  Returns None if the
    graph is balanced (or no odd walk of length < cap exists)."""
    adj = [[] for _ in range(nv)]
    odd_ends = set()
    for (u, v, s) in edges:
        adj[u].append((v, s & 1))
        adj[v].append((u, s & 1))
        if s & 1:
            odd_ends.add(u)
            odd_ends.add(v)
    if sources is None:
        sources = sorted(odd_ends)
    best = cap
    for x in sources:
        dist = {(x, 0): 0}
        frontier = [(x, 0)]
        d = 0
        found = None
        while frontier and found is None:
            d += 1
            if best is not None and d >= best:
                break
            nxt = []
            for (y, p) in frontier:
                for (z, s) in adj[y]:
                    key = (z, p ^ s)
                    if key not in dist:
                        dist[key] = d
                        if key == (x, 1):
                            found = d
                            break
                        nxt.append(key)
                if found is not None:
                    break
            frontier = nxt
        if found is not None and (best is None or found < best):
            best = found
    return best


# ===========================================================================
# 1.  Label data and parameter arithmetic
# ===========================================================================

def sec_parameters():
    section("1. Label data, Theorem B constants and stage inequalities")
    h = 16
    q = 1 << 32
    J0 = q // 4 - 2 * ((1 << h) - 1)
    check("q/4 - 2(2^16 - 1) = 1,073,610,754", J0 == 1073610754)
    d32 = 32 * ((1 << h) - 1)
    d36 = 36 * ((1 << h) - 1)
    check("4d+2 = 8,388,482 for l = 32", 4 * d32 + 2 == 8388482)
    check("4d+2 = 9,437,042 for l = 36", 4 * d36 + 2 == 9437042)
    check("common weights exist: 4d+2 < |J_0| for l = 32, 36",
          4 * d32 + 2 < J0 and 4 * d36 + 2 < J0)
    u = d36 + 1
    check("d = 2,359,260 and u = 2,359,261 for l = 36",
          d36 == 2359260 and u == 2359261)
    check("|J| >= 2d+2 = 2u = 4,718,522", 2 * d36 + 2 == 2 * u == 4718522)
    check("free rank |J| - 1 >= 4,718,521", 2 * u - 1 == 4718521)
    check("gap 32 * 2^-41 = 2^-36",
          Fraction(32, 1 << 41) == Fraction(1, 1 << 36))
    jmin = 0
    while not (u * (1 << 41) < (1 << jmin)):
        jmin += 1
    check("least j with u/2^j < 2^-41 is j = 63", jmin == 63)
    check("2^21 < u < 2^22", (1 << 21) < u < (1 << 22))
    ok = all(Fraction(32 * u, 1 << j) < Fraction(32, 1 << 41)
             for j in range(63, 200))
    check("32u/2^j < 32*2^-41 for all 63 <= j < 200", ok)
    check("the bound fails at j = 62",
          not Fraction(32 * u, 1 << 62) < Fraction(32, 1 << 41))
    info("u = %d, crossover index j = %d, gap 2^-36" % (u, jmin))
    ok = True
    for r in range(30, 260):
        Q = 1 << r
        lhs = Fraction(Q ** 4, 1 << 40) - Q ** 3
        rhs = Fraction(Q ** 4, 1 << 41)
        ok = ok and ((lhs >= rhs) == (r >= 41))
    check("Q^4/2^40 - Q^3 >= Q^4/2^41 exactly when Q >= 2^41", ok)
    ok = True
    for r in range(1, 300):
        Q = 1 << r
        gl2 = (Q * Q - 1) * (Q * Q - Q)
        ok = ok and gl2 + (Q * Q - 1) * (Q - 1) == (Q * Q - 1) ** 2
        ok = ok and (Q * Q - 1) * (Q - 1) < Q ** 3 and gl2 < Q ** 4
        ok = ok and Fraction(Q ** 4, Q - 1) >= Q ** 3 >= Q ** 3 - Q
    check("GL_2 and SL_2 counting identities and bounds", ok)
    ok = True
    for D in [0, 1, 2, 7, 100, 12345, (1 << 64) + 3, 3 ** 50]:
        r = 1
        while (1 << r) < (1 << 41) * (1 + D):
            r += 1
        Q = 1 << r
        ok = ok and Fraction(Q ** 4, 1 << 40) - (1 + D) * Q ** 3 >= \
            Fraction(Q ** 4, 1 << 41)
    check("stage bound: Q >= 2^41(1+D) gives Q^4/2^40-(1+D)Q^3 >= "
          "Q^4/2^41", ok)
    # the first three stage degrees of the first chain (minimal choices)
    rs = []
    Bord = 1
    b = 0
    for s in range(3):
        Ds = 4 * Bord * ((1 << b) - 1)
        r = max(rs[-1] if rs else 0, b + 2 * h, 41) + 1
        while (1 << r) < (1 << 41) * (1 + Ds):
            r += 1
        rs.append(r)
        Q = 1 << r
        Bord *= (Q * Q - 1) * (Q * Q - Q)
        b += r
    check("minimal stage degrees r_1, r_2 are 42, 253", rs[:2] == [42, 253])
    info("minimal stage degrees r_1, r_2, r_3 = %d, %d, %d" % tuple(rs))
    # characteristic-zero obstruction constants
    check("2^32 > 7", (1 << 32) > 7)
    check("floor((g-1)/2)^2 >= g for 8 <= g <= 20000",
          all(((g - 1) // 2) ** 2 >= g for g in range(8, 20001)))
    ok = True
    for ell in range(0, 30):
        for k in range(0, 21):
            x = Fraction(k, 20)
            ok = ok and (1 - x) ** ell * (1 + ell * x) <= 1
    check("Bernoulli: (1-x)^l <= 1/(1+lx) on a rational grid", ok)
    ok = True
    for D in range(1, 6):
        kap = (D + 1) ** 2
        for t in range(1, 4):
            ell = kap ** (2 * t)
            lhs = fdiv(1, 1 + ell * Fraction(1, kap ** t))
            ok = ok and lhs < Fraction(kap ** t, ell) <= \
                Fraction(1, kap ** t) < Fraction(1, t)
    check("1/(1+l k^-t) < k^t/l <= k^-t < 1/t when k^(2t) <= l", ok)


# ===========================================================================
# 2.  Dimension lemma: parameter inequalities for 30 <= r <= 4000
# ===========================================================================

def sec_dimension_params():
    section("2. Dimension lemma parameters, 30 <= r <= 4000")
    ok = {k: True for k in ["B0", "3w", "delta0", "dstar", "B0Q", "dim",
                            "E", "Eanalytic", "deg", "subfield", "idx"]}
    for r in range(30, 4001):
        Q = 1 << r
        n0 = r // 3 - 5
        M0 = 1 << n0
        w = n0 + 5
        B0 = 1 << w
        ok["B0"] = ok["B0"] and B0 == 32 * M0 and n0 >= 5
        ok["3w"] = ok["3w"] and r - 2 <= 3 * w <= r
        delta0 = 15 * (M0 - 1)
        ok["delta0"] = ok["delta0"] and delta0 < B0 and \
            3 * (5 * 0) + 5 * (3 * (M0 - 1)) == delta0
        dstar = delta0 * (1 + B0 + B0 * B0)
        ok["dstar"] = ok["dstar"] and 2 * dstar < B0 ** 3 and \
            15 * (1 + B0) < B0 * B0
        ok["B0Q"] = ok["B0Q"] and B0 ** 3 <= Q
        ok["dim"] = ok["dim"] and (1 << (r - 3)) * M0 ** 3 * (1 << 20) >= Q * Q
        ok["deg"] = ok["deg"] and 1 <= dstar and \
            dstar + (1 << (r - 2)) - 1 <= Q - 1
        ok["idx"] = ok["idx"] and 5 * M0 <= (1 << (n0 + 3)) and \
            4 * M0 <= (1 << (n0 + 2)) and n0 + 3 <= w - 1
        for dH in range(0, 9):
            E = 15 * M0 * (dH + w) * B0 + (1 << (r // 2 + 1)) + 2 * dH * r
            ok["E"] = ok["E"] and 2 * E < Q
        # analytic route: 15 M0 (8+w) B0 <= r 2^(2r/3) <= 2^(r-3)
        a = 15 * M0 * (8 + w) * B0
        ok["Eanalytic"] = ok["Eanalytic"] and a ** 3 <= r ** 3 * (1 << (2 * r)) \
            and r ** 3 <= (1 << (r - 9)) and (1 << (r // 2 + 1)) <= \
            (1 << (r - 3)) and 16 * r <= (1 << (r - 3))
        if r <= 600:
            sub = sum(1 << e for e in range(1, r) if r % e == 0)
            ok["subfield"] = ok["subfield"] and sub < (1 << (r // 2 + 1))
    check("B_0 = 32 M_0 and n_0 >= 5", ok["B0"])
    check("r - 2 <= 3w <= r", ok["3w"])
    check("delta_0 = 15(M_0 - 1) < B_0", ok["delta0"])
    check("delta_* < B_0^3/2 (via 15(1+B_0) < B_0^2)", ok["dstar"])
    check("B_0^3 <= Q", ok["B0Q"])
    check("2^(r-3) M_0^3 >= Q^2/2^20", ok["dim"])
    check("degrees of the direct sum lie in [1, Q-1]", ok["deg"])
    check("inserted indices are at most n_0 + 3 <= w - 1", ok["idx"])
    check("exceptional set E(r) < Q/2 for all d_H <= 8", ok["E"])
    check("analytic chain r <= 2^(r/3-3), 2^(r/2+1) <= 2^(r-3), "
          "16r <= 2^(r-3)", ok["Eanalytic"])
    check("elements of proper subfields: fewer than 2^(floor(r/2)+1) "
          "(r <= 600)", ok["subfield"])


# ===========================================================================
# 3.  Five determinants: bit-pair partition and binary forms F, G
# ===========================================================================

FORM_F = 0b110        # x^2 y + x y^2   (bit k = coefficient of x^(3-k) y^k)
FORM_G = 0b10010      # x^4 y + x y^4   (bit k = coefficient of x^(5-k) y^k)


def five_sets(t, M0):
    e = 5 * t
    f = 3 * (M0 - 1 - t)
    sets = [[] for _ in range(5)]
    i = 0
    while (e >> i):
        if (e >> i) & 1:
            sets[i % 2].append((i, i + 1))
        i += 1
    i = 0
    while (f >> i):
        if (f >> i) & 1:
            sets[2 + i % 3].append((i, i + 2))
        i += 1
    return e, f, sets


def sec_fiveblock():
    section("3. Five-determinant blocks: bit pairs, F = xy^2+x^2y, "
            "G = xy^4+x^4y")
    ok_frob = True
    sq_F = FORM_F
    sq_G = FORM_G
    for i in range(0, 12):
        target_F = (1 << (1 << i)) | (1 << (1 << (i + 1)))
        target_G = (1 << (1 << i)) | (1 << (1 << (i + 2)))
        ok_frob = ok_frob and sq_F == target_F and sq_G == target_G
        sq_F = bp_mul(sq_F, sq_F)
        sq_G = bp_mul(sq_G, sq_G)
    check("x^(2^i) y^(2^(i+1)) + x^(2^(i+1)) y^(2^i) = F^(2^i) and the "
          "G analogue (i < 12)", ok_frob)
    ok_part = ok_deg = ok_tri = ok_idx = True
    for n0 in range(0, 10):
        M0 = 1 << n0
        w = n0 + 5
        delta0 = 15 * (M0 - 1)
        for t in range(M0):
            e, f, sets = five_sets(t, M0)
            prod = 1
            degree = 0
            for st in sets:
                flat = [x for pair in st for x in pair]
                if len(set(flat)) != len(flat):
                    ok_part = False
                srt = sorted(flat)
                for (a, b) in st:
                    pos = srt.index(a)
                    if pos % 2 != 0 or srt[pos + 1] != b:
                        ok_part = False
                if flat and max(flat) > min(n0 + 3, w - 1):
                    ok_idx = False
                for (a, b) in st:
                    prod = bp_mul(prod, (1 << (1 << a)) | (1 << (1 << b)))
                    degree += (1 << a) + (1 << b)
            ok_deg = ok_deg and degree == 3 * e + 5 * f == delta0
            low = (prod & (-prod)).bit_length() - 1
            ok_tri = ok_tri and low == 3 * (M0 - 1) + 2 * t and \
                bp_deg(prod) <= delta0
    check("pairs in each set are disjoint and occupy consecutive positions "
          "(n_0 <= 9)", ok_part)
    check("all inserted indices are at most n_0 + 3 <= w - 1", ok_idx)
    check("total degree 3e_t + 5f_t = 15(M_0 - 1)", ok_deg)
    check("initial forms F^e G^f have least y-exponent 3(M_0-1)+2t with "
          "coefficient 1 (unitriangular)", ok_tri)
    small_ok = True
    for e in range(0, 40):
        for f in range(0, 25):
            direct = bp_mul(bp_pow(FORM_F, e), bp_pow(FORM_G, f))
            small_ok = small_ok and \
                (direct & (-direct)).bit_length() - 1 == e + f
    check("F^e G^f computed directly has least y-exponent e + f", small_ok)
    clash = False
    for f in range(0, 64):
        bits = [i for i in range(7) if (f >> i) & 1]
        for i in bits:
            if (i + 2) in bits:
                clash = True
    check("residues modulo 2 would collide (bits i, i+2 both occur), so "
          "modulus 3 is needed", clash)


# ===========================================================================
# 4.  Initial coefficients and the Frobenius shift identity over GF(16)
# ===========================================================================

def poly3_mul(F, p, q):
    out = {}
    for (a1, b1, c1), u in p.items():
        for (a2, b2, c2), v in q.items():
            key = (a1 + a2, b1 + b2, c1 + c2)
            val = out.get(key, 0) ^ F.mul(u, v)
            if val:
                out[key] = val
            elif key in out:
                del out[key]
    return out


def poly3_add_into(F, acc, p):
    for key, v in p.items():
        val = acc.get(key, 0) ^ v
        if val:
            acc[key] = val
        elif key in acc:
            del acc[key]


def dt_matrix(F, A, Hc, T):
    """Polynomial matrix of D_T[A,H](z;x,y) (without the factor A).
    Hc[c] is the 2x2 coefficient matrix of z^c in H."""
    s = len(T) // 2
    mat = []
    for p in range(s):
        for sig in range(2):
            row = []
            for i in T:
                e = {}
                for c, Hm in enumerate(Hc):
                    zexp = (p + c) << i
                    if Hm[sig][0]:
                        key = (zexp, 1 << i, 0)
                        e[key] = e.get(key, 0) ^ Hm[sig][0]
                    if Hm[sig][1]:
                        key = (zexp, 0, 1 << i)
                        e[key] = e.get(key, 0) ^ Hm[sig][1]
                row.append({k: v for k, v in e.items() if v})
            mat.append(row)
    return mat


def poly3_det(F, mat):
    n = len(mat)
    total = {}
    for perm in itertools.permutations(range(n)):
        term = {(0, 0, 0): 1}
        for r in range(n):
            term = poly3_mul(F, term, mat[r][perm[r]])
            if not term:
                break
        poly3_add_into(F, total, term)
    return total


def dt_poly(F, A, Hc, T):
    if not T:
        return {(0, 0, 0): A}
    det = poly3_det(F, dt_matrix(F, A, Hc, T))
    return {k: F.mul(A, v) for k, v in det.items() if F.mul(A, v)}


def sec_initial_shift():
    section("4. Initial coefficients and Frobenius shifts in GF(16)[z,x,y]")
    F = GF(4, 0b10011)
    rng = Rng(4)
    ok_init = ok_lead = ok_shift = True
    count = 0
    for dH in (1, 2):
        for trial in range(2):
            while True:
                Hc = [[[rng.below(16) for _ in range(2)] for _ in range(2)]
                      for _ in range(dH + 1)]
                H0 = Hc[0]
                detH0 = F.mul(H0[0][0], H0[1][1]) ^ F.mul(H0[0][1], H0[1][0])
                if detH0:
                    break
            A = 1 + rng.below(15)
            Ts = [list(c) for c in itertools.combinations(range(5), 2)]
            Ts += [[0, 1, 2, 3], [0, 1, 3, 4], [0, 2, 3, 4]]
            for T in Ts:
                s = len(T) // 2
                D = dt_poly(F, A, Hc, T)
                zmin = min(k[0] for k in D)
                init = {(k[1], k[2]): v for k, v in D.items() if k[0] == zmin}
                expect_z = sum((s - nu) * ((1 << T[2 * nu - 2]) +
                                           (1 << T[2 * nu - 1]))
                               for nu in range(1, s + 1))
                form = {(0, 0): F.mul(A, F.pw(detH0, s))}
                for nu in range(s):
                    i1 = T[2 * nu]
                    i2 = T[2 * nu + 1]
                    fac = {(1 << i1, 1 << i2): 1, (1 << i2, 1 << i1): 1}
                    new = {}
                    for (a1, b1), u in form.items():
                        for (a2, b2), v in fac.items():
                            key = (a1 + a2, b1 + b2)
                            new[key] = new.get(key, 0) ^ F.mul(u, v)
                    form = {k: v for k, v in new.items() if v}
                ok_lead = ok_lead and zmin == expect_z
                ok_init = ok_init and init == form
                count += 1
            for a in (1, 2):
                for T in ([0, 2], [1, 3], [0, 1, 2, 3]):
                    left = dt_poly(F, A, Hc, [i + a for i in T])
                    Aa = A
                    Ha = [[row[:] for row in Hm] for Hm in Hc]
                    for _ in range(a):
                        Aa = F.root2(Aa)
                        Ha = [[[F.root2(x) for x in row] for row in Hm]
                              for Hm in Ha]
                    base = dt_poly(F, Aa, Ha, T)
                    right = {}
                    for (ez, ex_, ey), v in base.items():
                        right[(ez << a, ex_ << a, ey << a)] = \
                            F.pw(v, 1 << a)
                    ok_shift = ok_shift and left == right
    check("least z-power of D_T is sum (s-nu)(2^i_(2nu-1) + 2^i_(2nu))",
          ok_lead)
    check("initial coefficient = A det H(0)^s prod (x^a y^b + x^b y^a) "
          "(%d determinants)" % count, ok_init)
    check("D_(T+a)[A,H] = (D_T[A^(1/2^a), H^(1/2^a)])^(2^a)", ok_shift)


# ===========================================================================
# 5.  Evaluation injectivity and nonvanishing of specialized determinants
# ===========================================================================

def sec_evaluation():
    section("5. Evaluation on F_Q^2 minus 0 and nonvanishing of D_T(zeta)")
    for (m, mod) in ((3, 0b1011), (4, 0b10011)):
        F = GF(m, mod)
        Q = 1 << m
        monos = [(i, d - i) for d in range(1, Q) for i in range(d + 1)]
        pts = [(x, y) for x in range(Q) for y in range(Q) if x or y]
        mat = [[F.mul(F.pw(x, i), F.pw(y, j)) for (i, j) in monos]
               for (x, y) in pts]
        check("monomials of degrees 1..Q-1 are independent on F_%d^2 minus 0"
              % Q, gf_rank(F, mat) == len(monos))
        check("x^Q + x vanishes on F_%d^2 (sharpness)" % Q,
              all(F.pw(x, Q) ^ x == 0 for x in range(Q)))
    F = GF(5, 0b100101)
    rng = Rng(5)
    zeta = next(x for x in range(2, 32) if F.degree(x) == 5)
    ok = True
    tried = 0
    while tried < 6:
        Hc = [[[rng.below(32) for _ in range(2)] for _ in range(2)]
              for _ in range(2)]

        def Hat(v):
            return [[Hc[0][a][b] ^ F.mul(Hc[1][a][b], v) for b in range(2)]
                    for a in range(2)]
        good = True
        for i in range(5):
            Hm = Hat(F.frob(zeta, i))
            if F.mul(Hm[0][0], Hm[1][1]) ^ F.mul(Hm[0][1], Hm[1][0]) == 0:
                good = False
        if not good:
            continue
        tried += 1
        for size in (2, 4):
            for T in itertools.combinations(range(5), size):
                s = size // 2
                nonzero = False
                for S in range(1 << size):
                    mat = []
                    for p in range(s):
                        for sig in range(2):
                            row = []
                            for idx, i in enumerate(T):
                                zi = F.frob(zeta, i)
                                Hm = Hat(zi)
                                col = 1 if (S >> idx) & 1 else 0
                                row.append(F.mul(F.pw(zi, p), Hm[sig][col]))
                            mat.append(row)
                    if gf_det(F, mat):
                        nonzero = True
                        break
                ok = ok and nonzero
    check("D_T(zeta;x,y) != 0 for all even T in {0..4} over GF(32)", ok)


# ===========================================================================
# 6.  Polynomial matchings, half interpolants and the label scalar (h = 4)
# ===========================================================================

def interp_det(F, points):
    """Interpolation determinant of marked points [(nu, (w0, w1))] with the
    rows r_1, r_2, ... = (1,0), (0,1), (t,0), (0,t), ..."""
    n = len(points)
    mat = []
    for j in range(n):
        p = j // 2
        sig = j % 2
        mat.append([F.mul(F.pw(nu, p), om[sig]) for (nu, om) in points])
    return gf_det(F, mat)


def bm_mul(X, Y):
    """Product of 2x2 matrices of binary polynomials."""
    return [[bp_mul(X[i][0], Y[0][j]) ^ bp_mul(X[i][1], Y[1][j])
             for j in range(2)] for i in range(2)]


def m_eval(F, M, x):
    return [[F.ev_binary(M[i][j], x) for j in range(2)] for i in range(2)]


def m2_mul(F, X, Y):
    return [[F.mul(X[i][0], Y[0][j]) ^ F.mul(X[i][1], Y[1][j])
             for j in range(2)] for i in range(2)]


def m2_det(F, X):
    return F.mul(X[0][0], X[1][1]) ^ F.mul(X[0][1], X[1][0])


def m2_inv(F, X):
    d = F.inv(m2_det(F, X))
    return [[F.mul(d, X[1][1]), F.mul(d, X[0][1])],
            [F.mul(d, X[1][0]), F.mul(d, X[0][0])]]


def m2_vec(F, X, v):
    return (F.mul(X[0][0], v[0]) ^ F.mul(X[0][1], v[1]),
            F.mul(X[1][0], v[0]) ^ F.mul(X[1][1], v[1]))


class MatchingInstance(object):
    """The construction of Section 5 with h = 4, q = 2^8, inside GF(2^16)."""

    def __init__(self):
        F = GF(16, 0x1002D)
        self.F = F
        h = 4
        self.h = h
        self.P = 0b100011011
        self.sub = F.subfield(2 * h)
        self.alpha = next(x for x in self.sub
                          if x and F.ev_binary(self.P, x) == 0)
        self.alphas = [F.frob(self.alpha, i) for i in range(2 * h)]
        fa = [F.ev_binary(f, self.alpha) for f in range(1 << h)]
        self.good = {}
        self.Mat = {}
        ah = F.pw(self.alpha, h)
        for a in self.sub:
            table = {}
            for f in range(1 << h):
                for g in range(1 << h):
                    table[fa[f] ^ F.mul(fa[g], a)] = (f, g)
            if len(table) != (1 << (2 * h)):
                continue
            f1, g1 = table[ah]
            f2, g2 = table[F.mul(ah, a)]
            self.good[a] = True
            self.Mat[a] = [[(1 << h) ^ f1, g1], [f2, (1 << h) ^ g2]]
        self.b = {}
        for a, M in self.Mat.items():
            Ma = m_eval(F, M, self.alpha)
            col = (Ma[0][0], Ma[1][0]) if (Ma[0][0] or Ma[1][0]) else \
                (Ma[0][1], Ma[1][1])
            self.b[a] = F.div(col[1], col[0]) if col[0] else None

    def lower_points(self, a):
        F = self.F
        return [(self.alphas[i], (1, F.frob(a, i))) for i in range(self.h)]

    def upper_points(self, a):
        F = self.F
        return [(self.alphas[i], (1, F.frob(a, i)))
                for i in range(self.h, 2 * self.h)]

    def half_matrix(self, points, a_vecs):
        """Solve for H(t) = t^(h/2) I + rows in R_h with H(nu)w = 0."""
        F = self.F
        h = self.h
        mat = []
        for (nu, om) in points:
            mat.append([F.mul(F.pw(nu, j // 2), om[j % 2]) for j in range(h)])
        rows = []
        for sig in range(2):
            rhs = [F.mul(F.pw(nu, h // 2), om[sig]) for (nu, om) in points]
            c = gf_solve(F, mat, rhs)
            if c is None:
                return None
            e0 = [0] * (h // 2 + 1)
            e1 = [0] * (h // 2 + 1)
            for j in range(h):
                (e0 if j % 2 == 0 else e1)[j // 2] ^= c[j]
            if sig == 0:
                e0[h // 2] ^= 1
            else:
                e1[h // 2] ^= 1
            rows.append([gp_trim(e0), gp_trim(e1)])
        return rows

    def eval_poly_matrix(self, Hm, x):
        F = self.F
        return [[gp_eval(F, Hm[i][j], x) for j in range(2)] for i in range(2)]


def pm_mul(F, X, Y):
    return [[gp_add(gp_mul(F, X[i][0], Y[0][j]), gp_mul(F, X[i][1], Y[1][j]))
             for j in range(2)] for i in range(2)]


def sec_matchings(inst):
    section("6. Polynomial matchings, half interpolants, det identities "
            "(h = 4, q = 2^8)")
    F = inst.F
    h = inst.h
    check("P = t^8+t^4+t^3+t+1 is irreducible", bp_is_irreducible(inst.P))
    q = 1 << (2 * h)
    ngood = len(inst.good)
    check("at least q/4 = 64 good labels (found %d)" % ngood, ngood >= q // 4)
    vals = set(F.ev_binary(g, inst.alpha) for g in range(1 << h)
               for f in range(1 << h))
    check("infinity is not good", len(vals) < (1 << (2 * h)))
    ok_form = ok_det = ok_kill = ok_rank = ok_inv = True
    for a, M in inst.Mat.items():
        ok_form = ok_form and all(bp_deg(M[i][j]) < h for i in range(2)
                                  for j in range(2) if i != j) and \
            bp_deg(M[0][0]) == h and bp_deg(M[1][1]) == h and \
            bp_deg(M[0][0] ^ (1 << h)) < h and bp_deg(M[1][1] ^ (1 << h)) < h
        ok_det = ok_det and (bp_mul(M[0][0], M[1][1]) ^
                             bp_mul(M[0][1], M[1][0])) == inst.P
        Ma = m_eval(F, M, inst.alpha)
        ok_kill = ok_kill and m2_vec(F, Ma, (1, a)) == (0, 0)
        ok_rank = ok_rank and any(Ma[i][j] for i in range(2)
                                  for j in range(2)) and m2_det(F, Ma) == 0
        b = inst.b[a]
        adj = [[M[1][1], M[0][1]], [M[1][0], M[0][0]]]
        ok_inv = ok_inv and b is not None and b in inst.Mat and \
            inst.Mat[b] == adj and inst.b[b] == a
    check("M_a = t^h I + lower terms", ok_form)
    check("det M_a = P", ok_det)
    check("M_a(alpha) v(a) = 0", ok_kill)
    check("M_a(alpha) has rank one", ok_rank)
    check("b(a) is good, M_b(a) = adj M_a, and b is an involution", ok_inv)
    Aval = {}
    Apval = {}
    for a in inst.sub:
        Aval[a] = interp_det(F, inst.lower_points(a))
        Apval[a] = interp_det(F, inst.upper_points(a))
    check("A_a is a nonzero polynomial in a of degree <= 2^h - 1",
          any(Aval.values()) and gp_interpolate_check(
              F, list(inst.sub), [Aval[a] for a in inst.sub], (1 << h) - 1))
    check("A'_a is a nonzero polynomial in a^(2^h) of degree <= 2^h - 1",
          any(Apval.values()) and gp_interpolate_check(
              F, [F.pw(a, 1 << h) for a in inst.sub],
              [Apval[a] for a in inst.sub], (1 << h) - 1))
    J0 = sorted(a for a in inst.Mat if Aval[a] and Apval[inst.b[a]])
    inst.J0 = J0
    inst.Aval = Aval
    inst.Apval = Apval
    check("|J_0| >= q/4 - 2(2^h - 1) = 34 (found %d)" % len(J0),
          len(J0) >= q // 4 - 2 * ((1 << h) - 1))
    PL = [1]
    PU = [1]
    for i in range(h):
        PL = gp_mul(F, PL, [inst.alphas[i], 1])
        PU = gp_mul(F, PU, [inst.alphas[h + i], 1])
    inst.PL = PL
    inst.PU = PU
    inst.Hl = {}
    inst.Hu = {}
    ok_HL = ok_HU = ok_key = True
    for a in J0:
        b = inst.b[a]
        Ha = inst.half_matrix(inst.lower_points(a), None)
        Hb = inst.half_matrix(inst.upper_points(b), None)
        inst.Hl[a] = Ha
        inst.Hu[b] = Hb
        dHa = gp_add(gp_mul(F, Ha[0][0], Ha[1][1]),
                     gp_mul(F, Ha[0][1], Ha[1][0]))
        dHb = gp_add(gp_mul(F, Hb[0][0], Hb[1][1]),
                     gp_mul(F, Hb[0][1], Hb[1][0]))
        ok_HL = ok_HL and dHa == PL
        ok_HU = ok_HU and dHb == PU
        Mpoly = [[gp_from_binary(x) for x in row] for row in inst.Mat[a]]
        left = pm_mul(F, Hb, Mpoly)
        right = [[gp_mul(F, PU, Ha[i][j]) for j in range(2)]
                 for i in range(2)]
        ok_key = ok_key and left == right
    check("det H_a = P_L for all a in J_0", ok_HL)
    check("det H'_b = P_U for all b = b(a), a in J_0", ok_HU)
    check("H'_b(a) M_a = P_U H_a for all a in J_0", ok_key)
    rng = Rng(6)
    ok_a = ok_b = ok_c = True
    for trial in range(6):
        n = 1 + trial % 3
        nodes = []
        while len(nodes) < n:
            x = rng.below(1 << 16)
            if x and F.frob(x, 8) != x and x not in nodes:
                nodes.append(x)
        Pi = [(nu, (rng.below(1 << 16), rng.below(1 << 16))) for nu in nodes]
        for a in J0[:12]:
            b = inst.b[a]
            D = interp_det(F, inst.lower_points(a) + Pi)
            Hm = inst.Hl[a]
            red = []
            for j in range(n):
                row = []
                for (nu, om) in Pi:
                    v = m2_vec(F, inst.eval_poly_matrix(Hm, nu), om)
                    row.append(F.mul(F.pw(nu, j // 2), v[j % 2]))
                red.append(row)
            ok_a = ok_a and D == F.mul(Aval[a], gf_det(F, red))
            PiM = [(nu, m2_vec(F, m_eval(F, inst.Mat[a], nu), om))
                   for (nu, om) in Pi]
            Dp = interp_det(F, inst.upper_points(b) + PiM)
            lam = F.div(Apval[b], Aval[a])
            prodPU = 1
            for nu in nodes:
                prodPU = F.mul(prodPU, gp_eval(F, PU, nu))
            ok_b = ok_b and Dp == F.mul(F.mul(lam, prodPU), D)
        Dl = [interp_det(F, inst.lower_points(a) + Pi) for a in inst.sub]
        Du = [interp_det(F, inst.upper_points(a) + Pi) for a in inst.sub]
        ok_c = ok_c and gp_interpolate_check(F, list(inst.sub), Dl,
                                             (1 << h) - 1)
        ok_c = ok_c and gp_interpolate_check(
            F, [F.pw(a, 1 << h) for a in inst.sub], Du, (1 << h) - 1)
    check("D_(Pi,a) = A_a det(r_j(nu_l) H_a(nu_l) w_l)", ok_a)
    check("D'_(Pi^M_a, b(a)) = lambda_a prod P_U(nu_l) D_(Pi,a)", ok_b)
    check("D_(Pi,a) has degree <= 2^h - 1 in a, D'_(Pi,b) in b^(2^h)", ok_c)


def sec_weights_codewords(inst):
    section("6b. Common weights, self-orthogonal local codes, and local "
            "codeword conditions")
    F = inst.F
    h = inst.h
    J0 = inst.J0
    d = (1 << h) - 1
    if 4 * d + 2 >= len(J0):
        d = (len(J0) - 3) // 4
    lam = {a: F.div(inst.Apval[inst.b[a]], inst.Aval[a]) for a in J0}
    rows = []
    for i in range(2 * d + 1):
        rows.append([F.pw(a, i) for a in J0])
    for i in range(2 * d + 1):
        rows.append([F.mul(F.pw(F.inv(lam[a]), 2),
                           F.pw(F.pw(inst.b[a], 1 << h), i)) for a in J0])
    ns = gf_nullspace(F, rows, len(J0))
    check("weights exist (4d+2 = %d < |J_0| = %d)" % (4 * d + 2, len(J0)),
          len(ns) > 0)
    theta = ns[0]
    J = [a for a, t in zip(J0, theta) if t]
    th = {a: t for a, t in zip(J0, theta) if t}
    check("|J| = |supp theta| >= 2d + 2", len(J) >= 2 * d + 2)
    info("good labels %d, |J_0| = %d, d = %d, |J| = %d"
         % (len(inst.good), len(J0), d, len(J)))
    CL = [[F.pw(a, i) for a in J] for i in range(d + 1)]
    CR = [[F.mul(F.inv(lam[a]), F.pw(F.pw(inst.b[a], 1 << h), i))
           for a in J] for i in range(d + 1)]
    check("dim C_L = dim C_R = u = d + 1",
          gf_rank(F, CL) == d + 1 and gf_rank(F, CR) == d + 1)
    rng = Rng(66)
    ok = True
    for _ in range(10):
        S = rng.sample(range(len(J)), d + 1)
        ok = ok and gf_rank(F, [[row[s] for s in S] for row in CL]) == d + 1
        ok = ok and gf_rank(F, [[row[s] for s in S] for row in CR]) == d + 1
    check("random u-sets of coordinates are information sets", ok)
    ok = True
    for C in (CL, CR):
        for r1 in C:
            for r2 in C:
                acc = 0
                for k, a in enumerate(J):
                    acc ^= F.mul(th[a], F.mul(r1[k], r2[k]))
                ok = ok and acc == 0
    check("sum_a theta_a c_a c'_a = 0 on C_L and on C_R", ok)
    # local codeword conditions for single determinants (l = 1)
    zeta = None
    for x in range(2, 1 << 16):
        if F.degree(x) == 16:
            zeta = x
            break
    zs = [F.frob(zeta, i) for i in range(16)]
    ok_left = ok_right = ok_star = True
    astar = J0[0]
    for T in ([0, 5], [2, 3], [1, 4, 9, 13], [0, 1, 2, 3]):
        x = (rng.below(1 << 16), rng.below(1 << 16))

        def Pi_of(vec):
            return [(zs[i], (F.frob(vec[0], i), F.frob(vec[1], i)))
                    for i in T]
        vals = [interp_det(F, inst.lower_points(a) + Pi_of(x))
                for a in inst.sub]
        ok_left = ok_left and gp_interpolate_check(F, list(inst.sub), vals,
                                                   (1 << h) - 1)
        y = (rng.below(1 << 16), rng.below(1 << 16))
        xs = []
        ys = []
        for a in J0:
            Minv = m2_inv(F, m_eval(F, inst.Mat[a], zeta))
            xa = m2_vec(F, Minv, y)
            val = interp_det(F, inst.lower_points(a) + Pi_of(xa))
            xs.append(F.pw(inst.b[a], 1 << h))
            ys.append(F.mul(lam[a], val))
        ok_right = ok_right and gp_interpolate_check(F, xs, ys, (1 << h) - 1)
        Hm = inst.Hl[astar]
        s = len(T) // 2
        mat = []
        for p in range(s):
            for sig in range(2):
                row = []
                for i in T:
                    wv = (F.frob(x[0], i), F.frob(x[1], i))
                    v = m2_vec(F, inst.eval_poly_matrix(Hm, zs[i]), wv)
                    row.append(F.mul(F.pw(zs[i], p), v[sig]))
                mat.append(row)
        ok_star = ok_star and interp_det(
            F, inst.lower_points(astar) + Pi_of(x)) == \
            F.mul(inst.Aval[astar], gf_det(F, mat))
    check("left vertices: a -> D_(Pi_T(x),a) has degree <= 2^h - 1", ok_left)
    check("right vertices: a -> lambda_a D_(Pi_T(M_a^-1 y),a) is a "
          "polynomial of degree <= 2^h - 1 in b(a)^(2^h)", ok_right)
    check("at the marked label D_(Pi_T(x),a*) = D_T[A_a*,H_a*](zeta;x)",
          ok_star)


# ===========================================================================
# 7.  Nonbacktracking products and faithfulness of the first chain
# ===========================================================================

def word_to_alternating(word, a0):
    seq = []
    cancellations = 0
    for (a, e) in word:
        pair = [(a0, -1), (a, 1)] if e == 1 else [(a, -1), (a0, 1)]
        for item in pair:
            if seq and seq[-1][0] == item[0] and seq[-1][1] == -item[1]:
                seq.pop()
                cancellations += 1
            else:
                seq.append(item)
    return seq, cancellations


def sec_nonscalar(inst):
    section("7. Nonbacktracking products are not scalar; faithfulness")
    F = inst.F
    h = inst.h
    labels = inst.J0
    rng = Rng(7)
    ok_ns = ok_rank = ok_deg = True
    for trial in range(300):
        n = 1 + trial % 12
        seq = []
        e = 1 if rng.below(2) else -1
        for l in range(n):
            while True:
                c = labels[rng.below(len(labels))]
                if not seq or seq[-1][0] != c:
                    break
            seq.append((c, e))
            e = -e
        B = [[1, 0], [0, 1]]
        for (c, ee) in seq:
            fac = inst.Mat[c] if ee == 1 else inst.Mat[inst.b[c]]
            B = bm_mul(B, fac)
        ok_ns = ok_ns and (B[0][1] or B[1][0] or B[0][0] != B[1][1])
        ok_deg = ok_deg and max(bp_deg(x) for row in B for x in row) <= n * h
        Ba = m_eval(F, B, inst.alpha)
        ok_rank = ok_rank and any(x for row in Ba for x in row) and \
            m2_det(F, Ba) == 0
    check("alternating nonbacktracking products are not scalar polynomial "
          "matrices (300 samples)", ok_ns)
    check("their entries have degree <= nh", ok_deg)
    check("they have rank exactly one at alpha", ok_rank)
    c = labels[0]
    back = bm_mul(inst.Mat[c], inst.Mat[inst.b[c]])
    check("negative control: a backtracking pair gives the scalar P I",
          back == [[inst.P, 0], [0, inst.P]])
    a0 = labels[0]
    gens = labels[1:]
    ok_alt = ok_len = ok_id = ok_ns2 = True
    nu = None
    while nu is None:
        x = rng.below(1 << 16)
        if x and F.degree(x) == 16:
            nu = x
    Mnu = {a: m_eval(F, inst.Mat[a], nu) for a in labels}
    Minv = {a: m2_inv(F, Mnu[a]) for a in labels}
    for trial in range(200):
        n = 1 + trial % 8
        word = []
        while len(word) < n:
            a = gens[rng.below(len(gens))]
            e = 1 if rng.below(2) else -1
            if word and word[-1][0] == a and word[-1][1] == -e:
                continue
            word.append((a, e))
        seq, canc = word_to_alternating(word, a0)
        ok_len = ok_len and 2 <= len(seq) <= 2 * n and canc <= n - 1
        ok_alt = ok_alt and all(seq[i][1] == -seq[i + 1][1] and
                                seq[i][0] != seq[i + 1][0]
                                for i in range(len(seq) - 1))
        G = [[1, 0], [0, 1]]
        for (a, e) in word:
            g = m2_mul(F, Minv[a0], Mnu[a])
            G = m2_mul(F, G, g if e == 1 else m2_inv(F, g))
        S = [[1, 0], [0, 1]]
        for (a, e) in seq:
            S = m2_mul(F, S, Mnu[a] if e == 1 else Minv[a])
        ok_id = ok_id and G == S
        B = [[1, 0], [0, 1]]
        for (a, e) in seq:
            B = bm_mul(B, inst.Mat[a] if e == 1 else inst.Mat[inst.b[a]])
        ok_ns2 = ok_ns2 and (B[0][1] or B[1][0] or B[0][0] != B[1][1])
    check("reduced words give alternating sequences with distinct "
          "consecutive labels", ok_alt)
    check("their length lies in [2, 2n] after at most n-1 cancellations",
          ok_len)
    check("product of g_a^(+-1) equals the reduced alternating product",
          ok_id)
    check("the reduced alternating product is not scalar", ok_ns2)


# ===========================================================================
# 8.  Kernel pairing, switching, unimodular identity, moments, reductions
# ===========================================================================

def rand_pair(rng, m, n, dens, odd=3):
    A0 = [[0] * n for _ in range(m)]
    A1 = [[0] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            if rng.below(100) < dens:
                if rng.below(odd) == 0:
                    A1[i][j] = 1
                else:
                    A0[i][j] = 1
    return A0, A1


def f2_kernel_LB(A0, A1):
    m = len(A0)
    n = len(A0[0])
    LB = [A0[i] + A1[i] for i in range(m)] + [A1[i] + A0[i] for i in range(m)]
    return f2_kernel(f2_rows(LB), 2 * n), n


def radical_info(A0, A1):
    """Bases V, W of ker A, ker A^T, the pairing matrix and its radicals."""
    m = len(A0)
    n = len(A0[0])
    A = [[(A0[i][j] + A1[i][j]) % 2 for j in range(n)] for i in range(m)]
    rowsA = f2_rows(A)
    V = f2_kernel(rowsA, n)
    W = f2_kernel(f2_transpose(rowsA, n), m)
    rows1 = f2_rows(A1)
    Mrows = []
    for w in W:
        u = 0
        for i in range(m):
            if (w >> i) & 1:
                u ^= rows1[i]
        Mrows.append(sum(1 << b for b, v in enumerate(V) if f2_dot(u, v)))
    right_coeffs = f2_kernel(Mrows, len(V))
    left_coeffs = f2_kernel(f2_transpose(Mrows, len(V)), len(W))
    right_rad = []
    for c in right_coeffs:
        v = 0
        for b in range(len(V)):
            if (c >> b) & 1:
                v ^= V[b]
        right_rad.append(v)
    left_rad = []
    for c in left_coeffs:
        w = 0
        for a in range(len(W)):
            if (c >> a) & 1:
                w ^= W[a]
        left_rad.append(w)
    return A, V, W, Mrows, left_rad, right_rad


def extract_rigid(A0, A1):
    m = len(A0)
    n = len(A0[0])
    A, V, W, M, left_rad, right_rad = radical_info(A0, A1)
    _, Ipiv = f2_rref(left_rad, m)
    _, Jpiv = f2_rref(right_rad, n)
    I = set(Ipiv)
    J = set(Jpiv)
    rows = [i for i in range(m) if i not in I]
    cols = [j for j in range(n) if j not in J]
    B0 = [[A0[i][j] for j in cols] for i in rows]
    B1 = [[A1[i][j] for j in cols] for i in rows]
    return B0, B1, len(I), len(J)


def sec_pairs():
    section("8. Kernel pairing, switching, unimodular identity, moments, "
            "extraction, insertion, forcing")
    rng = Rng(8)
    ok_pair = ok_bounds = ok_rigid = ok_rk1 = ok_switch = ok_bal = True
    ok_inv = True
    for trial in range(150):
        m = 3 + rng.below(6)
        n = 3 + rng.below(6)
        A0, A1 = rand_pair(rng, m, n, 30 + rng.below(40))
        delta, A = pair_delta(A0, A1)
        pr, kA, kAT = pairing_rank(A0, A1)
        ok_pair = ok_pair and delta == pr
        ok_bounds = ok_bounds and 0 <= delta <= min(kA, kAT)
        ok_rk1 = ok_rk1 and delta <= f2_rank(f2_rows(A1))
        KL, nn = f2_kernel_LB(A0, A1)
        mask = (1 << nn) - 1
        allsame = all((v & mask) == (v >> nn) for v in KL)
        ok_rigid = ok_rigid and ((delta == kA) == allsame)
        X = [rng.below(2) for _ in range(m + n)]
        S0 = [[0] * n for _ in range(m)]
        S1 = [[0] * n for _ in range(m)]
        nodd = 0
        for i in range(m):
            for j in range(n):
                if A0[i][j] or A1[i][j]:
                    s = (A1[i][j] + X[i] + X[m + j]) % 2
                    (S1 if s else S0)[i][j] = 1
                    nodd += s
        ok_switch = ok_switch and pair_delta(S0, S1)[0] == delta and \
            delta <= nodd
        B0 = [[1 if (A0[i][j] or A1[i][j]) and (X[i] + X[m + j]) % 2 == 0
               else 0 for j in range(n)] for i in range(m)]
        B1 = [[1 if (A0[i][j] or A1[i][j]) and (X[i] + X[m + j]) % 2 == 1
               else 0 for j in range(n)] for i in range(m)]
        ok_bal = ok_bal and pair_delta(B0, B1)[0] == 0
        if trial < 40:
            def rand_inv(k):
                while True:
                    G = [[rng.below(2) for _ in range(k)] for _ in range(k)]
                    if f2_rank(f2_rows(G)) == k:
                        return G

            def mm(Xm, Ym):
                return [[sum(Xm[i][t] * Ym[t][j] for t in range(len(Ym))) % 2
                         for j in range(len(Ym[0]))] for i in range(len(Xm))]
            G = rand_inv(m)
            Hm = rand_inv(n)
            C0 = mm(mm(G, A0), Hm)
            C1 = mm(mm(G, A1), Hm)
            ok_inv = ok_inv and pair_delta(C0, C1)[0] == delta
            T0 = [list(r) for r in zip(*A0)]
            T1 = [list(r) for r in zip(*A1)]
            ok_inv = ok_inv and pair_delta(T0, T1)[0] == delta
    check("Delta_F2 = rank of the kernel pairing W^T A_1 V", ok_pair)
    check("0 <= Delta <= min(dim ker A, dim ker A^T)", ok_bounds)
    check("Delta <= rank A_1", ok_rk1)
    check("rigid iff every (x, y) in ker L_B has x = y", ok_rigid)
    check("switching preserves Delta, and Delta <= number of odd edges",
          ok_switch)
    check("balanced signings have Delta = 0", ok_bal)
    check("Delta invariant under (G A_0 H, G A_1 H) and transposition",
          ok_inv)
    ok = True
    for trial in range(60):
        m = 2 + rng.below(4)
        n = 2 + rng.below(4)
        A0 = [[0] * n for _ in range(m)]
        A1 = [[0] * n for _ in range(m)]
        for i in range(m):
            for j in range(n):
                v = rng.below(5)
                if v:
                    (A1 if rng.below(2) else A0)[i][j] = v
        Ap = [[A0[i][j] + A1[i][j] for j in range(n)] for i in range(m)]
        LB = [A0[i] + A1[i] for i in range(m)] + \
            [A1[i] + A0[i] for i in range(m)]
        dq = q_rank(LB) - 2 * q_rank(Ap)
        d2 = f2_rank(f2_rows(LB)) - 2 * f2_rank(f2_rows(Ap))
        tauA = q_rank(Ap) - f2_rank(f2_rows(Ap))
        tauL = q_rank(LB) - f2_rank(f2_rows(LB))
        ok = ok and d2 == dq + 2 * tauA - tauL
    check("unimodular identity Delta_F2 = Delta_Q + 2 tau_2(A_+) - "
          "tau_2(L_B) on integer pairs", ok)
    ok_eq = ok_neq = True
    for L in (3, 4, 5):
        nv = 2 * L
        m = L + 2
        n = L + 2
        A0 = [[0] * n for _ in range(m)]
        A1 = [[0] * n for _ in range(m)]
        for i in range(L):
            A0[i][i] = 1 + rng.below(2)
            if i == 0:
                A1[i][(i + 1) % L] = 1
            else:
                A0[i][(i + 1) % L] = 1 + rng.below(2)
        A0[L][0] = 1
        A0[L + 1][L] = 1
        A0[L + 1][L + 1] = 2
        edges = []
        for i in range(m):
            for j in range(n):
                if A0[i][j] or A1[i][j]:
                    edges.append((i, m + j, 1 if A1[i][j] else 0))
        g = signed_girth(m + n, edges)
        Ap = [[A0[i][j] + A1[i][j] for j in range(n)] for i in range(m)]
        Am = [[A0[i][j] - A1[i][j] for j in range(n)] for i in range(m)]

        def gram(Xm):
            return [[sum(Xm[t][i] * Xm[t][j] for t in range(m))
                     for j in range(n)] for i in range(n)]

        def tr_pow(Bm, k):
            P = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
            for _ in range(k):
                P = [[sum(P[i][t] * Bm[t][j] for t in range(n))
                      for j in range(n)] for i in range(n)]
            return sum(P[i][i] for i in range(n))
        Bp = gram(Ap)
        Bm_ = gram(Am)
        for k in range(1, g // 2 + 1):
            if 2 * k < g:
                ok_eq = ok_eq and tr_pow(Bp, k) == tr_pow(Bm_, k)
            else:
                ok_neq = ok_neq and tr_pow(Bp, k) > tr_pow(Bm_, k)
        ok_eq = ok_eq and g == nv
    check("moment matching tr((A_+^T A_+)^k) = tr((A_-^T A_-)^k) for "
          "2k < g_sign", ok_eq)
    check("negative control: the traces differ at 2k = g_sign", ok_neq)
    ok_sq = ok_rig = ok_nul = True
    rigid_pool = []
    for trial in range(60):
        m = 4 + rng.below(6)
        n = 4 + rng.below(6)
        A0, A1 = rand_pair(rng, m, n, 25 + rng.below(30))
        delta, A = pair_delta(A0, A1)
        rho = f2_rank(f2_rows(A))
        B0, B1, nI, nJ = extract_rigid(A0, A1)
        sq = len(B0) == rho + delta and \
            (len(B0) == 0 or len(B0[0]) == rho + delta)
        ok_sq = ok_sq and sq
        if len(B0) and len(B0[0]):
            d2, B = pair_delta(B0, B1)
            nul = len(B0[0]) - f2_rank(f2_rows(B))
            ok_rig = ok_rig and d2 == nul
            ok_nul = ok_nul and nul == delta
            if nul >= 1:
                rigid_pool.append((B0, B1, nul))
    # direct sums of extracted rigid pairs, rows and columns permuted
    sums = []
    for trial in range(20):
        parts = [rigid_pool[rng.below(len(rigid_pool))]
                 for _ in range(2 + rng.below(2))]
        size = sum(len(p[0]) for p in parts)
        S0 = [[0] * size for _ in range(size)]
        S1 = [[0] * size for _ in range(size)]
        off = 0
        for (P0, P1, k) in parts:
            for i in range(len(P0)):
                for j in range(len(P0)):
                    S0[off + i][off + j] = P0[i][j]
                    S1[off + i][off + j] = P1[i][j]
            off += len(P0)
        pr = rng.sample(range(size), size)
        pc = rng.sample(range(size), size)
        S0 = [[S0[pr[i]][pc[j]] for j in range(size)] for i in range(size)]
        S1 = [[S1[pr[i]][pc[j]] for j in range(size)] for i in range(size)]
        ktot = sum(p[2] for p in parts)
        dS, Sm = pair_delta(S0, S1)
        ok_rig = ok_rig and dS == ktot == size - f2_rank(f2_rows(Sm))
        sums.append((S0, S1, ktot))
    rigid_pool = sums
    check("extraction gives a square pair of order rho + Delta", ok_sq)
    check("extracted pairs and their direct sums are rigid", ok_rig)
    check("its nullity equals Delta", ok_nul)
    ok_ker = ok_ins = ok_force = True
    for (B0, B1, k) in rigid_pool[:20]:
        mB = len(B0)
        B = [[(B0[i][j] + B1[i][j]) % 2 for j in range(mB)]
             for i in range(mB)]
        rowsB = f2_rows(B)
        V = f2_kernel(rowsB, mB)
        W = f2_kernel(f2_transpose(rowsB, mB), mB)
        a = rng.below(k)
        b = rng.below(k)
        while True:
            R = [rng.below(1 << mB) for _ in range(a)]
            if f2_rank([sum(1 << t for t, v in enumerate(V) if f2_dot(r, v))
                        for r in R]) == a:
                break
        while True:
            Cc = [rng.below(1 << mB) for _ in range(b)]
            if f2_rank([sum(1 << t for t, w in enumerate(W) if f2_dot(c, w))
                        for c in Cc]) == b:
                break
        N = mB + a
        Nc = mB + b
        P0 = [[0] * Nc for _ in range(N)]
        P1 = [[0] * Nc for _ in range(N)]
        for i in range(mB):
            for j in range(mB):
                P0[i][j] = B0[i][j]
                P1[i][j] = B1[i][j]
            for t in range(b):
                P0[i][mB + t] = (Cc[t] >> i) & 1
        for t in range(a):
            for j in range(mB):
                P0[mB + t][j] = (R[t] >> j) & 1
        d2, P = pair_delta(P0, P1)
        KP = f2_kernel(f2_rows(P), Nc)
        tail_zero = all((v >> mB) == 0 for v in KP)
        ok_ker = ok_ker and tail_zero and len(KP) == k - a
        ok_ins = ok_ins and d2 >= k - a - b
        E = [[rng.below(2) for _ in range(mB)] for _ in range(mB)]
        Fm = [[rng.below(2) for _ in range(mB)] for _ in range(mB)]
        T0 = [[0] * (3 * mB) for _ in range(3 * mB)]
        T1 = [[0] * (3 * mB) for _ in range(3 * mB)]
        for i in range(mB):
            for j in range(mB):
                T0[i][j] = B0[i][j]
                T1[i][j] = B1[i][j]
                T0[i][mB + j] = E[i][j]
                T0[2 * mB + i][j] = Fm[i][j]
            T0[mB + i][mB + i] = 1
            T0[2 * mB + i][2 * mB + i] = 1
        d3, Tt = pair_delta(T0, T1)
        nul3 = 3 * mB - f2_rank(f2_rows(Tt))
        ok_force = ok_force and d3 == nul3 == k
    check("insertion: ker A' = (K cap ker R) x 0", ok_ker)
    check("insertion: Delta' >= k - a - b", ok_ins)
    check("forcing block: rigid with the same nullity for arbitrary E, F",
          ok_force)
    info("%d rigid pairs of nullities %d..%d tested"
         % (len(rigid_pool), min(p[2] for p in rigid_pool),
            max(p[2] for p in rigid_pool)))


# ===========================================================================
# 9.  2-adic Smith lists, perturbations by 4, the obstruction map
# ===========================================================================

def smith_dense(mat, K=6):
    n = len(mat)
    entries = {}
    for i in range(n):
        for j in range(n):
            if mat[i][j]:
                entries[(i, j)] = mat[i][j]
    return smith2(entries, n, K)


def minors_valuations(mat):
    """2-adic Smith list from gcds of minors (brute force, small n)."""
    n = len(mat)
    out = []
    prev = 1
    for j in range(1, n + 1):
        g = 0
        for rows in itertools.combinations(range(n), j):
            for cols in itertools.combinations(range(n), j):
                d = int_det([[mat[r][c] for c in cols] for r in rows])
                a, b = abs(g), abs(d)
                while b:
                    a, b = b, a % b
                g = a
        if g == 0:
            break
        e = 0
        x = g // prev
        while x % 2 == 0:
            x //= 2
            e += 1
        out.append(e)
        prev = g
    return out


def obstruction_matrix(X):
    n = len(X)
    rows = f2_rows(X)
    V = f2_kernel(rows, n)
    W = f2_kernel(f2_transpose(rows, n), n)
    Vint = [[(v >> j) & 1 for j in range(n)] for v in V]
    out = []
    for w in W:
        row = 0
        for b, vv in enumerate(Vint):
            Xv = [sum(X[i][j] * vv[j] for j in range(n)) for i in range(n)]
            half = [x // 2 for x in Xv]
            if any(x % 2 for x in Xv):
                return None, V, W
            val = sum(((w >> i) & 1) * half[i] for i in range(n)) % 2
            row |= val << b
        out.append(row)
    return out, V, W


def random_unimodular(rng, n, steps):
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(steps):
        i = rng.below(n)
        j = rng.below(n)
        if i == j:
            continue
        c = rng.below(5) - 2
        U[i] = [x + c * y for x, y in zip(U[i], U[j])]
    return U


def imul(Xm, Ym):
    return [[sum(Xm[i][t] * Ym[t][j] for t in range(len(Ym)))
             for j in range(len(Ym[0]))] for i in range(len(Xm))]


def sec_two_adic():
    section("9. 2-adic Smith lists, perturbations by 4, obstruction map")
    rng = Rng(9)
    ok_brute = True
    for trial in range(25):
        n = 2 + rng.below(3)
        X = [[rng.below(9) - 4 for _ in range(n)] for _ in range(n)]
        if int_det(X) == 0:
            continue
        exps, left = smith_dense(X, K=12)
        mv = minors_valuations(X)
        ok_brute = ok_brute and left == 0 and exps == sorted(mv)
    check("sparse 2-adic elimination agrees with gcds of minors", ok_brute)
    ok_list = ok_pert = ok_phi = ok_neg = True
    for trial in range(30):
        n = 3 + rng.below(5)
        e = [rng.below(2) for _ in range(n)]
        Dm = [[0] * n for _ in range(n)]
        for i in range(n):
            Dm[i][i] = (1 + 2 * rng.below(3)) << e[i]
        U = random_unimodular(rng, n, 12)
        Vm = random_unimodular(rng, n, 12)
        X = imul(imul(U, Dm), Vm)
        exps, left = smith_dense(X)
        ok_list = ok_list and left == 0 and exps == sorted(e)
        Y = [[rng.below(7) - 3 for _ in range(n)] for _ in range(n)]
        X4 = [[X[i][j] + 4 * Y[i][j] for j in range(n)] for i in range(n)]
        ok_pert = ok_pert and smith_dense(X4) == (sorted(e), 0)
        Phi, V, W = obstruction_matrix(X)
        ok_phi = ok_phi and Phi is not None and \
            f2_rank(Phi) == len(V) == sum(e)
        if sum(e) > 0:
            i0 = e.index(1)
            Dm[i0][i0] *= 2
            X2 = imul(imul(U, Dm), Vm)
            Phi2, V2, W2 = obstruction_matrix(X2)
            ok_neg = ok_neg and Phi2 is not None and \
                f2_rank(Phi2) < len(V2) and \
                2 in smith_dense(X2)[0]
    check("Smith lists of U diag(odd * 2^e) V are recovered", ok_list)
    check("X + 4Y has the same list when the list of X lies in {0,1}",
          ok_pert)
    check("the obstruction matrix W^T(X V/2) mod 2 is invertible", ok_phi)
    check("negative control: an exponent 2 makes it singular", ok_neg)


# ===========================================================================
# 10.  Interpolation with auxiliary columns
# ===========================================================================

def sec_interp():
    section("10. Auxiliary interpolation: coefficient matrices, Jacobi "
            "identity, Cauchy rescaling")
    F = GF(8, 0x11B)
    rng = Rng(10)
    ok_inv = ok_zero = ok_formula = ok_jac = ok_cauchy = True
    for kappa in (1, 2, 3):
        for trial in range(3):
            pts = []
            while len(pts) < 2 * kappa:
                x = rng.below(256)
                if x not in pts:
                    pts.append(x)
            beta = pts[:kappa]
            gamma = pts[kappa:]
            e1 = (1, 0)
            e2 = (0, 1)
            N = 1 << kappa
            C = [[0] * N for _ in range(N)]
            for U in range(N):
                wp = [e1 if (U >> l) & 1 else e2 for l in range(kappa)]
                for S in range(N):
                    w = [e2 if (S >> l) & 1 else e1 for l in range(kappa)]
                    C[U][S] = interp_det(F, [(beta[l], w[l])
                                             for l in range(kappa)] +
                                         [(gamma[l], wp[l])
                                          for l in range(kappa)])
            ok_inv = ok_inv and gf_rank(F, C) == N
            Vb = [[F.pw(b, p) for b in beta] for p in range(kappa)]
            Vg = [[F.pw(g, p) for g in gamma] for p in range(kappa)]
            P = gf_matmul(F, gf_inverse(F, Vb), Vg)
            Pinv = gf_inverse(F, P)
            dVb2 = F.pw(gf_det(F, Vb), 2)
            detP = gf_det(F, P)
            for U in range(N):
                Uset = [l for l in range(kappa) if (U >> l) & 1]
                Uc = [l for l in range(kappa) if not (U >> l) & 1]
                for S in range(N):
                    Sset = [l for l in range(kappa) if (S >> l) & 1]
                    Sc = [l for l in range(kappa) if not (S >> l) & 1]
                    if len(Sset) != len(Uset):
                        ok_zero = ok_zero and C[U][S] == 0
                        continue
                    a = gf_det(F, gf_submatrix(P, Sset, Uset))
                    b = gf_det(F, gf_submatrix(P, Sc, Uc))
                    ok_formula = ok_formula and \
                        C[U][S] == F.mul(dVb2, F.mul(a, b))
                    c = gf_det(F, gf_submatrix(Pinv, Uset, Sset))
                    ok_jac = ok_jac and b == F.mul(detP, c)
            ratio = [[F.div(Pinv[l][lp], P[lp][l]) for lp in range(kappa)]
                     for l in range(kappa)]
            for l in range(kappa):
                for lp in range(kappa):
                    ok_cauchy = ok_cauchy and \
                        F.mul(ratio[l][lp], ratio[0][0]) == \
                        F.mul(ratio[l][0], ratio[0][lp])
    check("coefficient matrices of the auxiliary determinants are "
          "invertible (kappa <= 3)", ok_inv)
    check("coefficients vanish unless |S| = |U|", ok_zero)
    check("coefficient = det(V_beta)^2 det P[S,U] det P[S^c,U^c]",
          ok_formula)
    check("Jacobi: det P[S^c,U^c] = det P det(P^-1)[U,S]", ok_jac)
    check("P^-1 = D_1 P^T D_2 with diagonal D_1, D_2", ok_cauchy)


# ===========================================================================
# 11.  Group-ring kernels: Tanner codes, cosets, cyclic decoration, ranks
# ===========================================================================

def perm_group(k):
    elems = list(itertools.permutations(range(k)))
    index = {g: i for i, g in enumerate(elems)}
    mult = [[index[tuple(g[h[x]] for x in range(k))] for h in elems]
            for g in elems]
    inv = [index[tuple(sorted(range(k), key=lambda x: g[x]))] for g in elems]
    ident = index[tuple(range(k))]
    return elems, mult, inv, ident


def gf_sparse_rank(F, rows):
    """Rank of a list of sparse rows {col: value} over F."""
    pivots = {}
    rank = 0
    for row in rows:
        r = dict(row)
        while r:
            c = min(r)
            if c in pivots:
                f = r[c]
                for c2, v in pivots[c].items():
                    nv = r.get(c2, 0) ^ F.mul(f, v)
                    if nv:
                        r[c2] = nv
                    else:
                        r.pop(c2, None)
            else:
                inv = F.inv(r[c])
                pivots[c] = {c2: F.mul(inv, v) for c2, v in r.items()}
                rank += 1
                break
    return rank


def mds_parity(F, points, mults, u):
    """Parity-check matrix of the GRS code {(mult_k f(point_k))}, deg f<u."""
    G = [[F.mul(mu, F.pw(a, i)) for a, mu in zip(points, mults)]
         for i in range(u)]
    return gf_nullspace(F, G, len(points)), G


def column_operator_rows(F, Lp, Rp, nB, mult, inv, gl, tl, cyc):
    """Rows of the column operator A on F[B x C_cyc]^J (sparse dicts).
    Column index of c[(X,k), a] = ((a * nB) + X) * cyc + k."""
    mJ = len(gl)
    rows = []
    for rho in range(len(Lp)):
        for X in range(nB):
            for k in range(cyc):
                rows.append({((a * nB) + X) * cyc + k: Lp[rho][a]
                             for a in range(mJ) if Lp[rho][a]})
    for rho in range(len(Rp)):
        for Y in range(nB):
            for k in range(cyc):
                row = {}
                for a in range(mJ):
                    if Rp[rho][a]:
                        X = mult[inv[gl[a]]][Y]
                        kk = (k - tl[a]) % cyc
                        row[((a * nB) + X) * cyc + kk] = Rp[rho][a]
                rows.append(row)
    return rows


def sec_group_kernels():
    section("11. Kernels over finite quotients: Tanner codes, cosets, "
            "cyclic decoration, rank conventions")
    F = GF(6, 0b1000011)
    rng = Rng(11)
    mJ = 4
    u = 2
    pts = rng.sample(range(1, 64), 2 * mJ)
    Lp, GL_ = mds_parity(F, pts[:mJ], [1] * mJ, u)
    Rp, GR_ = mds_parity(F, pts[mJ:], [1 + rng.below(63) for _ in range(mJ)],
                         u)
    ok_mds = all(gf_rank(F, [[row[c] for c in cols] for row in M]) == mJ - u
                 for M in (Lp, Rp)
                 for cols in itertools.combinations(range(mJ), mJ - u))
    check("every |J|-u columns of the parity checks are independent", ok_mds)
    elems, mult, inv, ident = perm_group(3)
    nB = len(elems)
    zero = [0] * mJ
    T = [1, 2]
    tl = [1 if a in T else 0 for a in range(mJ)]
    a3 = sorted(set([ident, elems.index((1, 2, 0)), elems.index((2, 0, 1))]))

    def nullity(Lm, Rm, gl, tvec, cyc, nb=nB, mu=mult, iv=inv):
        return mJ * nb * cyc - gf_sparse_rank(
            F, column_operator_rows(F, Lm, Rm, nb, mu, iv, gl, tvec, cyc))
    ok_ren = ok_coset = ok_cyc = ok_det = ok_ord = True
    seen = []
    for trial in range(6):
        Rm = Lp if trial % 2 == 0 else Rp
        h = [rng.below(nB) for _ in range(mJ)]
        if trial < 2:
            h = [ident] * mJ
        g0 = [mult[inv[h[0]]][h[a]] for a in range(mJ)]
        n1 = nullity(Lp, Rm, h, zero, 1)
        n2 = nullity(Lp, Rm, g0, zero, 1)
        ok_ren = ok_ren and n1 == n2
        hs = [ident] + [a3[rng.below(3)] for _ in range(mJ - 1)]
        nfull = nullity(Lp, Rm, hs, zero, 1)
        subidx = {g: i for i, g in enumerate(a3)}
        smult = [[subidx[mult[g][hh]] for hh in a3] for g in a3]
        sinv = [subidx[inv[g]] for g in a3]
        hsub = [subidx[x] for x in hs]
        nsub = nullity(Lp, Rm, hsub, zero, 1, 3, smult, sinv)
        ok_coset = ok_coset and nfull == 2 * nsub
        for j in (1, 2, 3):
            cyc = 1 << j
            plain = nullity(Lp, Rm, g0, zero, cyc)
            deco = nullity(Lp, Rm, g0, tl, cyc)
            ok_cyc = ok_cyc and deco <= u * nB
            seen.append((n1, nfull, nsub, plain, deco))
        IR = None
        for cand in itertools.combinations(range(len(Rm)), u):
            if gf_det(F, [[Rm[r][a] for a in T] for r in cand]):
                IR = list(cand)
                break
        nT = [a for a in range(mJ) if a not in T]
        lead = F.mul(gf_det(F, [[Lp[r][a] for a in nT]
                                for r in range(len(Lp))]),
                     gf_det(F, [[Rm[r][a] for a in T] for r in IR]))
        lead = F.pw(lead, nB)
        n = mJ * nB
        xs = list(range(1, n + 3))
        ys = []
        for z in xs:
            mat = []
            for rho in range(len(Lp)):
                for X in range(nB):
                    row = [0] * n
                    for a in range(mJ):
                        row[a * nB + X] ^= Lp[rho][a]
                    mat.append(row)
            for rho in IR:
                for Y in range(nB):
                    row = [0] * n
                    for a in range(mJ):
                        X = mult[inv[g0[a]]][Y]
                        row[a * nB + X] ^= F.mul(Rm[rho][a],
                                                 z if tl[a] else 1)
                    mat.append(row)
            ys.append(gf_det(F, mat))
        Vm = [[F.pw(x, e) for e in range(n + 2)] for x in xs]
        coeffs = gp_trim(gf_solve(F, Vm, ys))
        ok_det = ok_det and len(coeffs) - 1 == u * nB and \
            coeffs[-1] == lead
        poly = coeffs
        order = 0
        while poly and gp_eval(F, poly, 1) == 0:
            quot = [0] * (len(poly) - 1)
            rem = 0
            for idx in range(len(poly) - 1, -1, -1):
                cur = poly[idx] ^ rem
                if idx > 0:
                    quot[idx - 1] = cur
                rem = cur
            poly = gp_trim(quot)
            order += 1
        ok_ord = ok_ord and order <= u * nB
        if trial == 0:
            info("C_R = C_L, g_a = 1: ord_(z+1) det S = %d <= u|B| = %d"
                 % (order, u * nB))
    check("renaming right vertices: edges X -> h_a X and X -> "
          "h_a0^-1 h_a X give equal nullities", ok_ren)
    check("coset formula: nullity over F[S_3] = 2 x nullity over F[A_3] "
          "when all g_a lie in A_3", ok_coset)
    check("cyclic decoration: nullity on F[B x C_(2^j)]^J <= u|B| "
          "(j = 1, 2, 3)", ok_cyc)
    check("det S(z) has degree exactly u|B| with leading coefficient "
          "(det L[.,J\\T] det R[I_R,T])^|B|", ok_det)
    check("ord_(z+1) det S(z) <= u|B|", ok_ord)
    check("tests are non-vacuous: some undecorated nullity exceeds u|B| "
          "while the decorated one does not",
          any(p > u * nB for (_, _, _, p, _) in seen) and
          any(nf > 0 and ns > 0 for (_, nf, ns, _, _) in seen))
    info("(nullity, coset full, coset sub, undecorated, decorated) "
         "samples: %s" % (seen[:3] + seen[-3:]))
    # rank conventions: anti-involution and binary expansion over F_4
    F4 = GF(2, 0b111)
    elems3 = [0, 1, 2]
    ok_conv = True
    for trial in range(6):
        nr = 2
        ncl = 3
        Acol = [[(rng.below(4), rng.below(3)) for _ in range(ncl)]
                for _ in range(nr)]
        # column operator: c in F4[Z3]^ncl -> A c in F4[Z3]^nr
        mat = []
        for i in range(nr):
            for gpos in elems3:
                row = [0] * (ncl * 3)
                for j in range(ncl):
                    cval, gexp = Acol[i][j]
                    src = (gpos - gexp) % 3
                    row[j * 3 + src] ^= cval
                mat.append(row)
        null_cols = ncl * 3 - gf_rank(F4, mat)
        # row operator x -> x A* on F4[Z3]^ncl, with (c g)^* = c g^-1
        img = []
        for i in range(ncl):
            for hpos in elems3:
                vec = [0] * (nr * 3)
                for k in range(nr):
                    cval, gexp = Acol[k][i]
                    vec[k * 3 + (hpos - gexp) % 3] ^= cval
                img.append(vec)
        rank_rows = gf_rank(F4, img)
        ok_conv = ok_conv and rank_rows == ncl * 3 - null_cols
        nu = {}
        for c in range(4):
            nu[c] = [[(F4.mul(bi, c) >> j) & 1 for j in range(2)]
                     for bi in (1, 2)]
        bimg = []
        for i in range(ncl):
            for bi in range(2):
                for hpos in elems3:
                    vec = 0
                    for k in range(nr):
                        cval, gexp = Acol[k][i]
                        for bj in range(2):
                            if nu[cval][bi][bj]:
                                pos = (k * 2 + bj) * 3 + (hpos - gexp) % 3
                                vec ^= 1 << pos
                    bimg.append(vec)
        ok_conv = ok_conv and f2_rank(bimg) == 2 * rank_rows
    check("rank of x -> x A* equals n|B| - nullity of A, and the binary "
          "expansion doubles it over F_4", ok_conv)


# ===========================================================================
# 12.  Zero counting in four variables
# ===========================================================================

def sec_zeros():
    section("12. Zeros of polynomials in four variables over F_4")
    F = GF(2, 0b111)
    rng = Rng(12)
    pts = list(itertools.product(range(4), repeat=4))
    ok = True
    for D in (1, 2, 3):
        monos = [e for e in itertools.product(range(D + 1), repeat=4)
                 if sum(e) <= D]
        for trial in range(8):
            coeffs = {e: rng.below(4) for e in monos}
            if not any(coeffs.values()):
                continue
            zeros = 0
            for p in pts:
                val = 0
                for e, c in coeffs.items():
                    if c:
                        t = c
                        for xi, ei in zip(p, e):
                            t = F.mul(t, F.pw(xi, ei))
                        val ^= t
                zeros += (val == 0)
            ok = ok and zeros <= D * 4 ** 3
    check("a nonzero polynomial of degree <= D has <= D Q^3 zeros in F_Q^4",
          ok)
    sharp = sum(1 for p in pts if p[0] in (0, 1, 2)) == 3 * 4 ** 3
    check("the bound is attained by (y_1)(y_1+1)(y_1+w)", sharp)


# ===========================================================================
# 13.  The cubic gadget T
# ===========================================================================

GADGET = [[1, 1, 0, 0, 0, 0],
          [1, 0, 1, 1, 0, 0],
          [0, 1, 1, 0, 1, 0],
          [0, 1, 0, 1, 0, 1],
          [0, 0, 1, 0, 1, 1],
          [0, 0, 0, 1, 1, 1]]


def sec_gadget():
    section("13. The 6x6 gadget T")
    T = GADGET
    check("row degrees 2,3,3,3,3,3", [sum(r) for r in T] == [2, 3, 3, 3, 3, 3])
    check("column degrees 2,3,3,3,3,3",
          [sum(T[i][j] for i in range(6)) for j in range(6)] ==
          [2, 3, 3, 3, 3, 3])
    check("det T = 5", int_det(T) == 5)
    minor = [row[1:] for row in T[1:]]
    check("cofactor of (1,1) equals 4", int_det(minor) == 4)
    Tinv = q_inverse(T)
    check("(T^-1)_11 = 4/5", Tinv[0][0] == Fraction(4, 5))
    check("T^-1 has odd denominators (entries in Z_(2))",
          all(x.denominator % 2 == 1 for row in Tinv for x in row))
    seen = {("r", 0)}
    stack = [("r", 0)]
    while stack:
        kind, v = stack.pop()
        for w in range(6):
            a = T[v][w] if kind == "r" else T[w][v]
            if a:
                nxt = ("c" if kind == "r" else "r", w)
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
    check("incidence graph of T is connected", len(seen) == 12)
    check("f2 rank of T is 6 (T is invertible modulo 2)",
          f2_rank(f2_rows(T)) == 6)


# ===========================================================================
# 14.  End-to-end exact Smith realization on the smallest rigid pair
# ===========================================================================

def f4_det(F4, M):
    return gf_det(F4, M)


def lift_pair(U0, U1, F4):
    m = len(U0)
    U = [[U0[i][j] + U1[i][j] for j in range(m)] for i in range(m)]
    rowsU = f2_rows(U)
    Vb = f2_kernel(rowsU, m)
    Wb = f2_kernel(f2_transpose(rowsU, m), m)
    k0 = len(Vb)
    V = [[(v >> i) & 1 for v in Vb] for i in range(m)]
    W = [[(w >> i) & 1 for w in Wb] for i in range(m)]
    S = [(i, j) for i in range(m) for j in range(m) if U1[i][j]]
    Jm = [[sum(W[i][a] * U1[i][j] * V[j][b] for i in range(m)
               for j in range(m)) % 2 for b in range(k0)] for a in range(k0)]
    UV = imul(U, V)
    even = all(x % 2 == 0 for row in UV for x in row)
    B0 = [[sum(W[i][a] * (UV[i][b] // 2) for i in range(m)) % 2
           for b in range(k0)] for a in range(k0)]
    choice = None
    for ys in itertools.product(range(4), repeat=len(S)):
        D = [[B0[a][b] for b in range(k0)] for a in range(k0)]
        for (i, j), y in zip(S, ys):
            for a in range(k0):
                for b in range(k0):
                    if W[i][a] and V[j][b]:
                        D[a][b] ^= y
        D2 = [[D[a][b] ^ Jm[a][b] for b in range(k0)] for a in range(k0)]
        if f4_det(F4, D) and f4_det(F4, D2):
            choice = dict(zip(S, ys))
            break

    def mu4(y):
        return [[(F4.mul(y, bk) >> i) & 1 for bk in (1, 2)] for i in range(2)]
    X0 = [[0] * (2 * m) for _ in range(2 * m)]
    X1 = [[0] * (2 * m) for _ in range(2 * m)]
    for i in range(m):
        for j in range(m):
            if U[i][j]:
                y = choice.get((i, j), 0)
                Y = [[(1 if a == b else 0) + 2 * mu4(y)[a][b] + 4
                      for b in range(2)] for a in range(2)]
                tgt = X1 if U1[i][j] else X0
                for a in range(2):
                    for b in range(2):
                        tgt[2 * i + a][2 * j + b] = Y[a][b]
    return X0, X1, k0, even, choice, (V, W, B0, Jm, S, mu4)


def degree_reduce(X0, X1):
    n = len(X0)
    nrows = n
    ncols = n
    E = []
    occurrences = 0
    for i in range(n):
        for j in range(n):
            for s, X in ((0, X0), (1, X1)):
                for _ in range(X[i][j]):
                    w, uu = ncols, ncols + 1
                    be, be2 = nrows, nrows + 1
                    ncols += 2
                    nrows += 2
                    occurrences += 1
                    E += [(i, w, s), (be, w, 0), (be, uu, 0), (be2, uu, 0),
                          (be2, j, 0)]
    byrow = {}
    for (r, c, s) in E:
        byrow.setdefault(r, []).append((c, s))
    for r in list(byrow):
        cur = r
        L = byrow[cur]
        while len(L) >= 4:
            y, z = ncols, ncols + 1
            ncols += 2
            r2, r3 = nrows, nrows + 1
            nrows += 2
            byrow[cur] = [L[0], L[1], (y, 0)]
            byrow[r2] = [(y, 0), (z, 0)]
            byrow[r3] = [(z, 0)] + L[2:]
            cur = r3
            L = byrow[cur]
    bycol = {}
    for r, L in byrow.items():
        for (c, s) in L:
            bycol.setdefault(c, []).append((r, s))
    for c in list(bycol):
        cur = c
        L = bycol[cur]
        while len(L) >= 4:
            vb, vc = ncols, ncols + 1
            ncols += 2
            rab, rbc = nrows, nrows + 1
            nrows += 2
            bycol[cur] = [L[0], L[1], (rab, 0)]
            bycol[vb] = [(rab, 0), (rbc, 0)]
            bycol[vc] = [(rbc, 0)] + L[2:]
            cur = vc
            L = bycol[cur]
    entries = {}
    for c, L in bycol.items():
        for (r, s) in L:
            if (r, c) in entries:
                return None
            entries[(r, c)] = s
    return entries, nrows, ncols, occurrences


def degrees(entries, nr, nc):
    dr = [0] * nr
    dc = [0] * nc
    for (r, c) in entries:
        dr[r] += 1
        dc[c] += 1
    return dr, dc


def smith_of_signed(entries, n, which, K=5):
    """which = '+', '-' or 'L' (doubled matrix)."""
    ent = {}
    if which in "+-":
        for (r, c), s in entries.items():
            ent[(r, c)] = -1 if (which == "-" and s) else 1
        return smith2(ent, n, K)
    for (r, c), s in entries.items():
        if s:
            ent[(r, n + c)] = 1
            ent[(n + r, c)] = 1
        else:
            ent[(r, c)] = 1
            ent[(n + r, n + c)] = 1
    return smith2(ent, 2 * n, K)


def signed_edges(entries, nr):
    return [(r, nr + c, s) for (r, c), s in entries.items()]


def cubic_completion(entries, n2):
    dr, dc = degrees(entries, n2, n2)
    Z = {}
    for (r, c), s in entries.items():
        Z[(r, c)] = s
        Z[(n2 + c, n2 + r)] = s
    nr = 2 * n2
    gadgets = 0

    def add_gadget(attach_row, attach_col):
        base = nr + 6 * gadgets
        for a in range(6):
            for b in range(6):
                if GADGET[a][b]:
                    Z[(base + a, base + b)] = 0
        Z[(attach_row, base)] = 0
        Z[(base, attach_col)] = 0
    for rho in range(n2):
        if dr[rho] == 2:
            add_gadget(rho, n2 + rho)
            gadgets += 1
    for v in range(n2):
        if dc[v] == 2:
            add_gadget(n2 + v, v)
            gadgets += 1
    return Z, 2 * n2 + 6 * gadgets, gadgets


def connected(entries, nr, nc):
    adj = {}
    for (r, c) in entries:
        adj.setdefault(("r", r), []).append(("c", c))
        adj.setdefault(("c", c), []).append(("r", r))
    start = ("r", 0)
    seen = {start}
    stack = [start]
    while stack:
        x = stack.pop()
        for y in adj.get(x, []):
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == nr + nc


def sec_pipeline():
    section("14. End-to-end exact Smith realization on the smallest rigid "
            "pair")
    F4 = GF(2, 0b111)
    U0 = [[0, 1], [1, 1]]
    U1 = [[1, 0], [0, 0]]
    d0, Ub = pair_delta(U0, U1)
    k0 = 2 - f2_rank(f2_rows(Ub))
    check("start: rigid binary pair of order 2 with nullity k_0 = 1",
          d0 == k0 == 1)
    g_start = signed_girth(4, [(i, 2 + j, U1[i][j]) for i in range(2)
                              for j in range(2) if U0[i][j] or U1[i][j]])
    check("start: odd-sign girth 4", g_start == 4)
    ok_mu = all(
        [[sum((F4.mul(F4.mul(y1, y2), bk) >> i) & 1 for _ in [0])
          for bk in (1, 2)] for i in range(2)] ==
        [[sum(((F4.mul(y1, (F4.mul(y2, bk)))) >> i) & 1 for _ in [0])
          for bk in (1, 2)] for i in range(2)]
        for y1 in range(4) for y2 in range(4))
    check("F_4 multiplication is associative on the basis (mu_4 is a ring "
          "homomorphism)", ok_mu)
    X0, X1, k0, even, choice, aux = lift_pair(U0, U1, F4)
    V, W, B0, Jm, S, mu4 = aux
    check("U V is even, so B_0 = W^T(UV/2) is defined", even)
    check("an F_4-choice with both determinants nonzero exists",
          choice is not None)
    info("F_4 choice y = %s (2 = w, 3 = w+1)" % (choice,))
    m2 = len(X0)
    vals = set(x for X in (X0, X1) for row in X for x in row)
    check("lifted entries lie in {0,4,5,6,7}", vals <= {0, 4, 5, 6, 7})
    check("supports of the lift are disjoint",
          all(not (X0[i][j] and X1[i][j]) for i in range(m2)
              for j in range(m2)))
    red0 = [[X0[i][j] % 2 for j in range(m2)] for i in range(m2)]
    red1 = [[X1[i][j] % 2 for j in range(m2)] for i in range(m2)]
    kron0 = [[U0[i // 2][j // 2] if i % 2 == j % 2 else 0
              for j in range(m2)] for i in range(m2)]
    kron1 = [[U1[i // 2][j // 2] if i % 2 == j % 2 else 0
              for j in range(m2)] for i in range(m2)]
    check("X_s = U_s (x) I_2 modulo 2", red0 == kron0 and red1 == kron1)
    dl, Rl = pair_delta(red0, red1)
    check("reduction of the lift is rigid with nullity 2k_0",
          dl == m2 - f2_rank(f2_rows(Rl)) == 2 * k0)
    Xp = [[X0[i][j] + X1[i][j] for j in range(m2)] for i in range(m2)]
    Xm = [[X0[i][j] - X1[i][j] for j in range(m2)] for i in range(m2)]
    expect = [0] * (m2 - 2 * k0) + [1] * (2 * k0)
    check("Smith lists of the lifted X_+ and X_- are 0^(2m-2k0) 1^(2k0)",
          smith_dense(Xp) == (expect, 0) and smith_dense(Xm) == (expect, 0))
    VI = [[V[i // 2][b // 2] if i % 2 == b % 2 else 0
           for b in range(2 * k0)] for i in range(m2)]
    WI = [[W[i // 2][b // 2] if i % 2 == b % 2 else 0
           for b in range(2 * k0)] for i in range(m2)]
    ok_iota = True
    for sign, extra in ((1, 0), (-1, 1)):
        Xs = Xp if sign == 1 else Xm
        XV = imul(Xs, VI)
        Phi = [[sum(WI[i][a] * (XV[i][b] // 2) for i in range(m2)) % 2
                for b in range(2 * k0)] for a in range(2 * k0)]
        D = [[B0[a][b] ^ (Jm[a][b] if extra else 0) for b in range(k0)]
             for a in range(k0)]
        for (i, j) in S:
            for a in range(k0):
                for b in range(k0):
                    if W[i][a] and V[j][b]:
                        D[a][b] ^= choice[(i, j)]
        iota = [[mu4(D[a // 2][b // 2])[a % 2][b % 2]
                 for b in range(2 * k0)] for a in range(2 * k0)]
        ok_iota = ok_iota and Phi == iota and f2_rank(f2_rows(Phi)) == 2 * k0
    check("obstruction matrices of X_+ and X_- equal iota(B_0 + D(y)) and "
          "iota(B_0 + D(y) + J), both invertible", ok_iota)
    red = degree_reduce(X0, X1)
    check("degree reduction places at most one entry per position",
          red is not None)
    Yent, nr, nc, occ = red
    check("degree reduction gives a square matrix", nr == nc)
    n2 = nr
    dr, dc = degrees(Yent, n2, n2)
    check("all degrees are 2 or 3", set(dr) | set(dc) <= {2, 3})
    deg2 = sum(1 for x in dr + dc if x == 2)
    check("at least a quarter of the vertices have degree 2",
          4 * deg2 >= 2 * n2)
    eY = [0] * (n2 - 2 * k0) + [1] * (2 * k0)
    check("Smith lists of Y_+ and Y_- are 0^(n2-2k0) 1^(2k0)",
          smith_of_signed(Yent, n2, "+") == (eY, 0) and
          smith_of_signed(Yent, n2, "-") == (eY, 0))
    eLY = [0] * (2 * n2 - 2 * k0) + [2] * (2 * k0)
    check("Smith list of the doubled matrix of Y is 0^(2n2-2k0) 2^(2k0)",
          smith_of_signed(Yent, n2, "L") == (eLY, 0))
    rowsY = [0] * n2
    for (r, c) in Yent:
        rowsY[r] |= 1 << c
    KY = f2_kernel(rowsY, n2)
    restr = [v & ((1 << m2) - 1) for v in KY]
    Kold = f2_kernel(f2_rows([[(X0[i][j] + X1[i][j]) % 2
                               for j in range(m2)] for i in range(m2)]), m2)
    check("binary kernel restricts bijectively onto the old kernel",
          len(KY) == len(Kold) == f2_rank(restr) and
          f2_rank(restr + Kold) == len(Kold))
    gY = signed_girth(2 * n2, signed_edges(Yent, n2))
    check("odd-sign girth does not decrease (Y: %s)" % gY,
          gY is not None and gY >= g_start)
    Z, N, gadgets = cubic_completion(Yent, n2)
    dr, dc = degrees(Z, N, N)
    check("cubic completion: square, every row and column has degree 3",
          set(dr) == {3} and set(dc) == {3})
    check("cubic completion: connected incidence graph", connected(Z, N, N))
    k = 4 * k0
    eA = [0] * (N - k) + [1] * k
    eL = [0] * (2 * N - k) + [2] * k
    sp = smith_of_signed(Z, N, "+")
    sm = smith_of_signed(Z, N, "-")
    sL = smith_of_signed(Z, N, "L")
    check("A_+ has 2-adic Smith list 0^(N-k) 1^k (N = %d, k = %d)" % (N, k),
          sp == (eA, 0))
    check("A_- has 2-adic Smith list 0^(N-k) 1^k", sm == (eA, 0))
    check("L_B has 2-adic Smith list 0^(2N-k) 2^k", sL == (eL, 0))
    rkA = sp[0].count(0)
    rkL = sL[0].count(0)
    delta = rkL - 2 * rkA
    check("Delta_F2 = rk L_B - 2 rk A_+ = 2 tau_2(A_+) - tau_2(L_B) = k",
          delta == k == 2 * (N - rkA) - (2 * N - rkL))
    check("the cubic pair is rigid (Delta_F2 = dim ker A)", delta == N - rkA)
    gZ = signed_girth(2 * N, signed_edges(Z, N))
    check("odd-sign girth of the cubic pair >= that of the start "
          "(g_sign = %s)" % gZ, gZ is not None and gZ >= g_start)
    info("orders: lift %d, degree-reduced %d (%d unit occurrences), cubic "
         "N = %d with %d gadgets" % (m2, n2, occ, N, gadgets))
    info("odd-sign girth: start %d, degree-reduced %d, cubic %d"
         % (g_start, gY, gZ))
    info("A_+, A_-: 0^%d 1^%d;  L_B: 0^%d 2^%d;  Delta_F2 = %d"
         % (sp[0].count(0), sp[0].count(1), sL[0].count(0), sL[0].count(2),
            delta))


# ===========================================================================
# 15.  Block-constant signs and the projection to the Tanner graph
# ===========================================================================

def sec_blocksign():
    section("15. Block-constant signs: odd walks project to the base graph")
    rng = Rng(15)
    ok_proj = ok_neg = True
    tested = 0
    while tested < 12:
        nl = 4
        nr_ = 4
        base = []
        for a in range(nl):
            for b in range(nr_):
                if rng.below(100) < 45:
                    base.append((a, nl + b, 1 if rng.below(4) == 0 else 0))
        g0 = signed_girth(nl + nr_, base)
        if g0 is None or len(base) < 6:
            continue
        tested += 1
        bsz = 2
        rows = (nl + nr_) * bsz
        edges = []
        cols0 = rows
        for e, (a, b, s) in enumerate(base):
            for end, left in ((a, True), (b, False)):
                for x in range(bsz):
                    for y in range(bsz):
                        if rng.below(100) < 75 or x == y:
                            sign = 1 if (s and left) else 0
                            edges.append((end * bsz + x,
                                          cols0 + e * bsz + y, sign))
        g1 = signed_girth(rows + len(base) * bsz, edges)
        ok_proj = ok_proj and g1 is not None and g1 >= 2 * g0
        e_odd = next(i for i, t in enumerate(base) if t[2])
        a = base[e_odd][0]
        bad = [t for t in edges]
        full = []
        for x in range(bsz):
            for y in range(bsz):
                full.append((a * bsz + x, cols0 + e_odd * bsz + y, 1))
        bad = [t for t in bad if not (t[0] // bsz == a and
                                      cols0 <= t[1] and
                                      (t[1] - cols0) // bsz == e_odd)]
        full[0] = (full[0][0], full[0][1], 0)
        g2 = signed_girth(rows + len(base) * bsz, bad + full)
        ok_neg = ok_neg and g2 == 4
    check("g_sign(blown-up binary graph) >= 2 g_sign(base) when signs are "
          "constant on blocks (12 random cases)", ok_proj)
    check("negative control: one unsigned entry in a signed full block "
          "creates an odd 4-cycle", ok_neg)


# ===========================================================================
# 16.  Counting constants of the random constructions, expansion algebra,
#      and 2-subgroups of GL_2 in characteristic two
# ===========================================================================

def binom(n, k):
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def m2_pow_check(F, X, e):
    R = [[1, 0], [0, 1]]
    while e:
        if e & 1:
            R = m2_mul(F, R, X)
        X = m2_mul(F, X, X)
        e >>= 1
    return R


def sec_counting(inst):
    section("16. Counting constants of the random constructions, expansion "
            "algebra, 2-subgroups of GL_2")
    # binomial estimate C(N,K) <= (3N/K)^K, i.e. C(N,K) K^K <= (3N)^K
    ok = True
    row = [1]
    for N in range(1, 161):
        row = [1] + [row[i] + row[i + 1] for i in range(len(row) - 1)] + [1]
        for K in range(1, N + 1):
            ok = ok and row[K] * K ** K <= (3 * N) ** K
    check("C(N,K) <= (3N/K)^K for 1 <= K <= N <= 160", ok)
    # ---- unique neighbours of sparse checks (sparse-check lemma)
    check("3^5 * 4^6 = 995,328 < 2^20", 3 ** 5 * 4 ** 6 == 995328 < (1 << 20))
    ok = True
    for c0 in (9, 10, 17, 64):
        for m in (100, 1000, 12345):
            for s in (1, 2, 3, 7, 11):
                lhs = Fraction(3 * m, s) * Fraction(3 * m, 2 * c0 * s) ** 4 * \
                    Fraction(4 * s * c0, m) ** 8
                ok = ok and lhs == 3 ** 5 * 4 ** 6 * c0 ** 4 * \
                    Fraction(s, m) ** 3
    check("(3m/s)(3m/(2 c0 s))^4 (4 s c0/m)^8 = 3^5 4^6 c0^4 (s/m)^3", ok)
    ok = True
    for c0 in range(2, 70):
        for m in range(c0, 600, 7):
            t0 = -((-m) // c0)
            ok = ok and t0 * c0 <= 2 * m
            for s in range(1, m // (8 * c0) + 1):
                ok = ok and 4 * s < t0
    check("t0 = ceil(m/c0) <= 2m/c0 for m >= c0, and 4s < t0 when "
          "8 c0 s <= m", ok)
    ok = True
    for c0 in range(9, 400):
        tau3 = min(Fraction(1, (8 * c0) ** 3),
                   Fraction(1, (1 << 21) * c0 ** 4))
        ok = ok and (1 << 20) * c0 ** 4 * tau3 <= Fraction(1, 2)
    check("tau^3 <= 2^-21 c0^-4 gives 2^20 c0^4 tau^3 <= 1/2 "
          "(9 <= c0 < 400)", ok)
    ok = True
    for k in range(1, 60):
        for num in (1, 2, 3):
            gamma = Fraction(num, k + num)
            c_lo = (8 * (k + num)) // num + 1
            for c0 in range(c_lo, c_lo + 25):
                ok = ok and c0 * gamma > 8 and \
                    gamma - Fraction(2, c0) > Fraction(3, 4) * gamma
    check("c0 > 8/gamma gives gamma - 2/c0 > (3/4) gamma", ok)
    # ---- short cycles through random matchings
    ok = True
    for D in range(1, 41):
        acc = 0
        for g in range(1, 31):
            acc += (1 << (g - 1)) * D ** g
            ok = ok and acc <= (2 * D) ** g
    check("sum_{l<=g} 2^(l-1) D^l <= (2D)^g for D <= 40, g <= 30", ok)
    ok_walk = ok_ear = True
    g = 8
    for p in (1, 16, 256):
        for sig in (1, 3, 9):
            for m in (50, 997):
                for D0 in (1, 3, 7):
                    Dm = max(D0, 4 * p * sig)
                    for l in range(1, 9):
                        for j in range(1, l + 1):
                            cnt = 2 * p * m * (2 * p * sig) ** (j - 1) * \
                                m ** (j - 1) * sig * D0 ** (l - j)
                            val = cnt * Fraction(2, m) ** j
                            ok_walk = ok_walk and \
                                val == (4 * p * sig) ** j * D0 ** (l - j) \
                                and val <= Dm ** l
                            ear = (1 << (l - 1)) * (2 * p * sig) ** j * \
                                m ** (j - 1) * 2 * g * sig * D0 ** (l - j)
                            ok_ear = ok_ear and \
                                ear * Fraction(2, m) ** j == \
                                (1 << (l - 1)) * (4 * p * sig) ** j * \
                                D0 ** (l - j) * Fraction(2 * g * sig, m)
    check("walk descriptions: 2pm(2p sigma)^(j-1) m^(j-1) sigma D0^(l-j) "
          "(2/m)^j = (4p sigma)^j D0^(l-j) <= D^l", ok_walk)
    check("ear descriptions contribute 2^(l-1)(4p sigma)^j D0^(l-j) "
          "2g sigma/m", ok_ear)
    ok_w = ok_p = True
    for D in (1, 2, 5, 64):
        for g in (1, 2, 3):
            for sig in (1, 2, 9):
                base = (2 * D) ** g
                for m in list(range(1, 3000, 37)) + [base ** 4,
                                                     base ** 4 + 1]:
                    x = Fraction(2 * g * sig * base, m)
                    if x <= 1:
                        ok_w = ok_w and base * x * (1 + x) <= \
                            Fraction(4 * g * sig * base ** 2, m)
                    if base ** 4 <= m and (2 * g * sig) ** 4 <= m ** 3:
                        ok_p = ok_p and 2 * g * sig * base <= m and \
                            Fraction(4 * g * sig * base ** 2, m) ** 2 <= \
                            Fraction((4 * g * sig) ** 2, m)
    check("witness bound (2D)^g x(1+x) <= 4 g sigma (2D)^(2g)/m for "
          "x = 2 g sigma (2D)^g/m <= 1", ok_w)
    check("(2D)^(4g) <= m and 2 g sigma <= m^(3/4) give the hypothesis of "
          "(b) and the bound 4 g sigma m^(-1/2)", ok_p)
    # ---- 128 random matchings expand
    check("6 * 48^4 = 31,850,496 < 2^25",
          6 * 48 ** 4 == 31850496 < (1 << 25))
    check("C(128a, 8a) <= 48^(8a) for 1 <= a <= 30",
          all(binom(128 * a, 8 * a) <= 48 ** (8 * a) for a in range(1, 31)))
    check("48^8 < 2^120, so 48^8 (s/2m)^120 < 1 for s <= m",
          48 ** 8 < (1 << 120))
    ok = True
    for m in (3, 5, 8):
        for s in range(1, m + 1):
            X = 48 ** 4 * Fraction(s, 2 * m) ** 60
            for a in range((s + 1) // 2, s + 1):
                b = s - a
                lhs = binom(128 * a, 8 * a) * Fraction(b, m) ** (120 * a)
                mid = (48 ** 8 * Fraction(s, 2 * m) ** 120) ** a
                ok = ok and lhs <= mid <= X ** s
    check("C(128a,8a)(b/m)^(120a) <= [48^8 (s/2m)^120]^a <= "
          "[48^4 (s/2m)^60]^s for b <= a, a + b = s <= m", ok)
    ok = all(Fraction(6 * m, s) * 48 ** 4 * Fraction(s, 2 * m) ** 60 ==
             Fraction(6 * 48 ** 4, 1 << 60) * Fraction(s, m) ** 59
             for m in (7, 100, 4096) for s in (1, 2, 5, 7))
    check("(6m/s) 48^4 (s/2m)^60 = 6*48^4*2^-60 (s/m)^59 and "
          "6*48^4*2^-60 < 2^-35",
          ok and Fraction(6 * 48 ** 4, 1 << 60) < Fraction(1, 1 << 35))
    tot = sum((Fraction(1, 1 << 35) * Fraction(s, 20) ** 59) ** s
              for s in range(1, 21))
    check("sum_{s<=m} [2^-35 (s/m)^59]^s < 2^-34 (m = 20)",
          tot < Fraction(1, 1 << 34))
    # ---- forcing expansion, blow-up, fibres, two copies, double cover
    ok = True
    for D1 in range(1, 200):
        ok = ok and Fraction(1, 4) >= Fraction(1, 3 * (1 + 4 * D1))
    check("forcing lemma: |S| < 4 beta also gives beta/|S| >= "
          "1/(3(1+4 D1))", ok)
    ok_b = ok_f = ok_t = ok_d = True
    for num in range(1, 13):
        for den in (1, 2, 3, 7, 50, 1000):
            phi = Fraction(num, den)
            ok_b = ok_b and fdiv(1, fdiv(1, phi) + 1) == fdiv(phi, 1 + phi)
            for H in (1, 2, 5, 40):
                ok_f = ok_f and H * ((1 + 3 * H) * fdiv(1, phi) + 1) == \
                    H * (1 + 3 * H) * fdiv(1, phi) + H
            ok_t = ok_t and 2 * fdiv(1, phi) + 12 * (2 * fdiv(1, phi) + 1) \
                == 26 * fdiv(1, phi) + 12
            ok_d = ok_d and fdiv(1, Fraction(1, 2) + 3 * fdiv(1, phi)) == \
                fdiv(2, 1 + 6 * fdiv(1, phi))
    check("blow-up: |S| <= beta(1/phi + 1) gives phi/(1+phi)", ok_b)
    check("fibres: H|F| + H beta <= H beta((1+3H)/phi + 1)", ok_f)
    check("two copies: 2/phi + 12(2/phi + 1) = 26/phi + 12", ok_t)
    check("double cover: k <= beta/2 + 3 beta/phi gives "
          "beta >= 2k/(1+6/phi)", ok_d)
    check("two copies: |V(G*)| = 2 n1 + 12 g <= 14 n1 when g <= n1",
          all(2 * n1 + 12 * gg <= 14 * n1 for n1 in range(1, 60)
              for gg in range(0, n1 + 1)))
    check("Cheeger with D = 3: phi^2/(2D) = phi^2/6",
          all(Fraction(k * k, 2 * 3) == Fraction(k * k, 6)
              for k in range(1, 30)))
    # ---- degree reduction: proportion of degree-2 vertices
    check("4/12.5 = 8/25 > 1/4",
          fdiv(4, Fraction(25, 2)) == Fraction(8, 25) > Fraction(1, 4))
    rng = Rng(1601)
    ok = True
    for trial in range(300):
        n = 1 + rng.below(6)
        X = [[0] * n for _ in range(n)]
        for i in range(n):
            X[i][rng.below(n)] = 4 + rng.below(4)
        for j in range(n):
            if all(X[i][j] == 0 for i in range(n)):
                X[rng.below(n)][j] = 4 + rng.below(4)
        for _ in range(rng.below(2 * n)):
            X[rng.below(n)][rng.below(n)] = 4 + rng.below(12)
        occ = sum(sum(r) for r in X)
        lr = [sum(r) for r in X]
        lc = [sum(X[i][j] for i in range(n)) for j in range(n)]
        splits = sum(max(l - 3, 0) for l in lr + lc)
        total = 2 * n + 4 * occ + 4 * splits
        ok = ok and 2 * n * 2 <= occ and splits <= 2 * occ and \
            2 * total <= 25 * occ and 25 * 4 * occ >= 8 * total
    check("vertex count 2n + 4 occ + 4 splits <= 12.5 occ, so degree-2 "
          "buffer vertices are >= 8/25 of all (300 random patterns)", ok)
    # ---- reduced pairs: bookkeeping of Proposition (reduced pairs)
    ok = True
    for m1 in range(1, 80):
        for m2 in range(1, 2 * m1 + 1):
            ok = ok and Fraction(m1, 2) >= Fraction(m2, 4) and \
                Fraction(m2, 4) == Fraction(3 * m2, 12) and \
                Fraction(m2, 2) == Fraction(3 * m2, 6)
    check("nullity and distance bookkeeping m1/2 >= m2/4 = m/12, "
          "m2/2 = m/6 for m = 3 m2", ok)
    ok = all(32 * 4718522 * ((1 << (3 * r)) - (1 << r)) <=
             32 * 4718522 * (1 << (3 * r)) for r in range(42, 120))
    check("n = 32|J|(Q^3-Q) <= 32|J| Q^3, so r >= (log2 n - log2(32|J|))/3",
          ok)
    # ---- 2-subgroups of GL_2(F_Q) and the commutator (remark on pro-p)
    ok = True
    for r in range(1, 200):
        Q = 1 << r
        odd = (Q - 1) * (Q - 1) * (Q + 1)
        ok = ok and odd % 2 == 1 and Q * odd == (Q * Q - 1) * (Q * Q - Q)
        if r >= 2:
            ok = ok and Q * (Q - 1) * (Q * Q - 1) > Q ** 3
    check("|GL_2(F_Q)| = Q (Q-1)^2 (Q+1) with odd cofactor, and "
          "|GL_2(F_Q)| > Q^3 for Q >= 4", ok)
    check("r_1 >= 42 gives 41 + 3 r_1 >= 167 > 128 = 8h, and the minimal "
          "r_2 = 253 exceeds 167", 41 + 3 * 42 == 167 > 8 * 16 and
          253 > 167)
    for (mm, modulus) in ((2, 0b111), (3, 0b1011)):
        Fq = GF(mm, modulus)
        Q = 1 << mm
        two_elems = 0
        ok_sq = True
        invols = []
        for a in range(Q):
            for b in range(Q):
                for c in range(Q):
                    for d in range(Q):
                        X = [[a, b], [c, d]]
                        if m2_det(Fq, X) == 0:
                            continue
                        if m2_pow_check(Fq, X, Q) == [[1, 0], [0, 1]]:
                            two_elems += 1
                            sq = m2_mul(Fq, X, X)
                            ok_sq = ok_sq and sq == [[1, 0], [0, 1]]
                            if X != [[1, 0], [0, 1]]:
                                invols.append(X)
        ok_ab = True
        for X in invols:
            for Y in invols:
                XY = m2_mul(Fq, X, Y)
                if m2_pow_check(Fq, XY, Q) == [[1, 0], [0, 1]]:
                    ok_ab = ok_ab and XY == m2_mul(Fq, Y, X)
        check("GL_2(F_%d): the %d elements of 2-power order all square to "
              "I, and two of them with product of 2-power order commute"
              % (Q, Q * Q), ok_sq and two_elems == Q * Q and ok_ab)
    labels = inst.J0
    a0, a, b = labels[0], labels[1], labels[2]
    word = [(a, 1), (b, 1), (a, -1), (b, -1)]
    seq, canc = word_to_alternating(word, a0)
    ok_alt = all(seq[i][1] == -seq[i + 1][1] and seq[i][0] != seq[i + 1][0]
                 for i in range(len(seq) - 1)) and 2 <= len(seq) <= 8
    f = (1 << 33) | 1
    while not bp_is_irreducible(f):
        f += 2
    Bm = [[1, 0], [0, 1]]
    for (c, e) in [(a0, -1), (a, 1), (a0, -1), (b, 1), (a, -1), (a0, 1),
                   (b, -1), (a0, 1)]:
        Bm = bm_mul(Bm, inst.Mat[c] if e == 1 else inst.Mat[inst.b[c]])
    Br = [[bp_mod(x, f) for x in r] for r in Bm]
    P4 = bp_mod(bp_pow(inst.P, 4), f)
    nonscalar = Br[0][1] != 0 or Br[1][0] != 0 or Br[0][0] != Br[1][1]
    check("commutator [s_a, s_b]: alternating sequence of length <= 8, "
          "entries of degree <= 8h, and at a node of degree 33 > 8h the "
          "image is not scalar (so not the identity)",
          ok_alt and bp_deg(f) == 33 and
          max(bp_deg(x) for r in Bm for x in r) <= 8 * inst.h and
          nonscalar and bp_mod(inst.P, f) != 0 and
          Br != [[P4, 0], [0, P4]])
    info("commutator of two generators reduces to %d alternating factors "
         "after %d cancellations" % (len(seq), canc))


# ===========================================================================
# main
# ===========================================================================

def main():
    ntraps, nsafe = run_self_audit()
    section("0. Zero-float self-audit")
    info("source passes; %d planted float patterns rejected, %d integer "
         "patterns accepted" % (ntraps, nsafe))
    _N_PASSED[0] += 1
    sec_parameters()
    sec_dimension_params()
    sec_fiveblock()
    sec_initial_shift()
    sec_evaluation()
    inst = MatchingInstance()
    sec_matchings(inst)
    sec_weights_codewords(inst)
    sec_nonscalar(inst)
    sec_pairs()
    sec_two_adic()
    sec_interp()
    sec_group_kernels()
    sec_zeros()
    sec_gadget()
    sec_pipeline()
    sec_blocksign()
    sec_counting(inst)
    sys.stdout.write("\n%d checks passed, %d failed\n"
                     % (_N_PASSED[0], len(_FAILED)))
    if _FAILED:
        sys.stdout.write("FAILED: %s\n" % "; ".join(_FAILED))
        return 1
    sys.stdout.write("ALL CHECKS PASSED\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
