#!/usr/bin/env python3
"""Exact verification script for the paper

    Multi-Pencil Non-Commutative Determinant Sums, Cartier Contraction,
    and Linear Finite-Flag Dimension Bounds.

Every rational inequality, explicit witness, algebraic identity and
finite-instance claim of the paper that admits a finite check is verified
here with exact arithmetic only: Python integers, fractions.Fraction,
modular arithmetic and finite-field arithmetic.  The script uses the
Python 3 standard library only and contains no floating-point arithmetic.

Usage:   python3 -B -W error verify.py

Exit status 0 means that every check passed.  Before running any check,
the script parses its own source and asserts the zero-float policy:
no float literals, no use of float, no true division outside the single
exact helper qdiv, no negative constant exponents, and only the integer
functions comb, gcd, isqrt, factorial and prod from the math module.
"""

import ast
import os
import sys
import time
from fractions import Fraction

ALLOWED_MATH = {"comb", "gcd", "isqrt", "factorial", "prod"}
ALLOWED_TIME = {"perf_counter_ns", "monotonic_ns"}
FORBIDDEN_MODULES = {"random", "decimal", "cmath", "statistics", "numpy",
                     "sympy", "scipy"}


def _zero_float_self_check():
    """Static check of this very file (zero-float policy)."""
    path = os.path.abspath(__file__)
    with open(path, "r", encoding="utf-8") as handle:
        source = handle.read()
    tree = ast.parse(source, filename=path)
    problems = []

    def bad(node, why):
        problems.append("line %d: %s" % (getattr(node, "lineno", 0), why))

    # True division is allowed only inside the exact helper qdiv.
    allowed_div_lines = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == "qdiv":
            for sub in ast.walk(node):
                if hasattr(sub, "lineno"):
                    allowed_div_lines.add(sub.lineno)

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in (
                "float", "complex"):
            bad(node, "float or complex literal")
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            bad(node, "use of %s" % node.id)
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if node.lineno not in allowed_div_lines:
                bad(node, "true division outside qdiv")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            bad(node, "in-place true division")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            right = node.right
            if isinstance(right, ast.UnaryOp) and isinstance(right.op,
                                                             ast.USub):
                bad(node, "negative exponent")
            if isinstance(right, ast.Constant) and not isinstance(
                    right.value, int):
                bad(node, "non-integer exponent")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) \
                and node.func.id == "pow" and len(node.args) == 2:
            bad(node, "two-argument pow")
        elif isinstance(node, ast.Attribute) and isinstance(node.value,
                                                            ast.Name):
            if node.value.id == "math" and node.attr not in ALLOWED_MATH:
                bad(node, "math.%s is not an exact integer function"
                    % node.attr)
            if node.value.id == "time" and node.attr not in ALLOWED_TIME:
                bad(node, "time.%s returns a float" % node.attr)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [alias.name for alias in node.names]
            if isinstance(node, ast.ImportFrom) and node.module:
                names.append(node.module)
            for name in names:
                if name.split(".")[0] in FORBIDDEN_MODULES:
                    bad(node, "forbidden import %s" % name)
    if problems:
        raise AssertionError("zero-float policy violated:\n  "
                             + "\n  ".join(problems))
    return "zero-float self-check of the verifier source (AST)"


def qdiv(a, b):
    """Exact rational quotient a/b (the only true division in this file)."""
    return Fraction(a) / Fraction(b)


class Rng:
    """Deterministic 64-bit linear congruential generator (integers only)."""

    def __init__(self, seed):
        self.state = (seed * 6364136223846793005
                      + 1442695040888963407) % (1 << 64)

    def next(self):
        self.state = (self.state * 6364136223846793005
                      + 1442695040888963407) % (1 << 64)
        return self.state >> 16

    def randrange(self, n):
        return self.next() % n

import itertools
import math


#=============================================================================
# Part I explicit families and products; Part IV centering
#=============================================================================

# ---------------------------------------------------------------------------
# Exact field arithmetic: prime fields, GF(2^k), rationals
# ---------------------------------------------------------------------------


class PrimeField:
    def __init__(self, p):
        self.p = p
        self.zero = 0
        self.one = 1

    def add(self, a, b):
        return (a + b) % self.p

    def sub(self, a, b):
        return (a - b) % self.p

    def mul(self, a, b):
        return (a * b) % self.p

    def neg(self, a):
        return (-a) % self.p

    def inv(self, a):
        assert a % self.p != 0
        return pow(a, self.p - 2, self.p)

    def elt(self, n):
        return n % self.p


class BinaryField:
    """GF(2^k) with elements encoded as bit masks; modulus given as a bit mask."""

    def __init__(self, k, modulus):
        self.k = k
        self.modulus = modulus
        self.zero = 0
        self.one = 1
        self.size = 1 << k

    def add(self, a, b):
        return a ^ b

    def sub(self, a, b):
        return a ^ b

    def neg(self, a):
        return a

    def mul(self, a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if (a >> self.k) & 1:
                a ^= self.modulus
        return r

    def inv(self, a):
        assert a != 0
        r, base, e = 1, a, self.size - 2
        while e:
            if e & 1:
                r = self.mul(r, base)
            base = self.mul(base, base)
            e >>= 1
        return r

    def elt(self, n):
        return n % 2


class RationalField:
    zero = Fraction(0)
    one = Fraction(1)

    def add(self, a, b):
        return a + b

    def sub(self, a, b):
        return a - b

    def mul(self, a, b):
        return a * b

    def neg(self, a):
        return -a

    def inv(self, a):
        assert a != 0
        return qdiv(1, a)

    def elt(self, n):
        return Fraction(n)


QQ = RationalField()


def charpoly(F, M):
    """Coefficients c[0..n] (low to high) of det(xI - M) over the field F (Hessenberg)."""
    n = len(M)
    A = [row[:] for row in M]
    for m in range(1, n - 1):
        piv = None
        for i in range(m, n):
            if A[i][m - 1] != F.zero:
                piv = i
                break
        if piv is None:
            continue
        if piv != m:
            A[piv], A[m] = A[m], A[piv]
            for r in range(n):
                A[r][piv], A[r][m] = A[r][m], A[r][piv]
        pinv = F.inv(A[m][m - 1])
        for i in range(m + 1, n):
            if A[i][m - 1] != F.zero:
                f = F.mul(A[i][m - 1], pinv)
                for c in range(n):
                    A[i][c] = F.sub(A[i][c], F.mul(f, A[m][c]))
                for r in range(n):
                    A[r][m] = F.add(A[r][m], F.mul(f, A[r][i]))
    P = [[F.one]]
    for k in range(1, n + 1):
        prev = P[k - 1]
        cur = [F.zero] * (k + 1)
        for idx, cf in enumerate(prev):
            cur[idx + 1] = F.add(cur[idx + 1], cf)
            cur[idx] = F.sub(cur[idx], F.mul(A[k - 1][k - 1], cf))
        prod = F.one
        for i in range(k - 1, 0, -1):
            prod = F.mul(prod, A[i][i - 1])
            coef = F.mul(A[i - 1][k - 1], prod)
            if coef != F.zero:
                for idx, cf in enumerate(P[i - 1]):
                    cur[idx] = F.sub(cur[idx], F.mul(coef, cf))
        P.append(cur)
    return P[n]


def det_one_plus_z(F, M):
    """Coefficients e_k(M) of det(I + zM), k = 0..n."""
    c = charpoly(F, M)
    n = len(M)
    return [c[n - k] if k % 2 == 0 else F.neg(c[n - k]) for k in range(n + 1)]


def matmul(F, X, Y):
    n, m, p = len(X), len(Y), len(Y[0])
    out = [[F.zero] * p for _ in range(n)]
    for i in range(n):
        Xi = X[i]
        oi = out[i]
        for k in range(m):
            a = Xi[k]
            if a != F.zero:
                Yk = Y[k]
                for j in range(p):
                    if Yk[j] != F.zero:
                        oi[j] = F.add(oi[j], F.mul(a, Yk[j]))
    return out


def transpose(X):
    return [list(r) for r in zip(*X)]


def blockdiag(F, blocks):
    n = sum(len(b) for b in blocks)
    out = [[F.zero] * n for _ in range(n)]
    off = 0
    for b in blocks:
        for i in range(len(b)):
            for j in range(len(b)):
                out[off + i][off + j] = b[i][j]
        off += len(b)
    return out


def kron_U_I(F, U, t):
    """U (x) I_t: block (r,s) equals u_rs I_t."""
    m, p = len(U), len(U[0])
    out = [[F.zero] * (p * t) for _ in range(m * t)]
    for r in range(m):
        for s in range(p):
            for a in range(t):
                out[r * t + a][s * t + a] = U[r][s]
    return out


def kron_I_U(F, U, t):
    """I_t (x) U = blockdiag(U, ..., U)."""
    m, p = len(U), len(U[0])
    out = [[F.zero] * (p * t) for _ in range(m * t)]
    for b in range(t):
        for r in range(m):
            for s in range(p):
                out[b * m + r][b * p + s] = U[r][s]
    return out


def lift(F, M):
    return [[F.elt(x) for x in row] for row in M]


def binary_family(t):
    A = [[0] * t for _ in range(t)]
    for i in range(t - 1):
        A[i][i + 1] = 1
    B = [[0] * t for _ in range(t)]
    B[t - 1][0] = 1
    B[t - 1][1] = 1
    B[t - 2][1] = 1
    return A, B


def family_components(F, blocks, U, t, kron="UxI"):
    """Homogeneous components (evaluated at U) of det(I+K W) - det(I+K^T W)."""
    K = blockdiag(F, [lift(F, b) for b in blocks])
    KT = transpose(K)
    W = kron_U_I(F, U, t) if kron == "UxI" else kron_I_U(F, U, t)
    e1 = det_one_plus_z(F, matmul(F, K, W))
    e2 = det_one_plus_z(F, matmul(F, KT, W))
    return [F.sub(a, b) for a, b in zip(e1, e2)]


def first_nonzero(F, vec):
    for k, v in enumerate(vec):
        if v != F.zero:
            return k
    return None


# ---------------------------------------------------------------------------
# Section: the binary family with order 3t-3
# ---------------------------------------------------------------------------


def transfer_matrix(t, ell):
    """Count paths: start j in {0,1}, ell A-steps, then one B-step, end j'."""
    T = [[0, 0], [0, 0]]
    for j in (0, 1):
        idx = j + ell
        if idx > t - 1:
            continue
        if idx == t - 1:
            T[j][0] += 1
            T[j][1] += 1
        if idx == t - 2:
            T[j][1] += 1
    return T


def mat2mul(X, Y):
    return [[X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]],
            [X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]]]


def check_det_transfer_matrices():
    X = [[1, 1], [0, 0]]
    Y = [[0, 1], [1, 1]]
    Z = [[0, 0], [0, 1]]
    for t in range(3, 12):
        for ell in range(0, 2 * t + 2):
            T = transfer_matrix(t, ell)
            expect = X if ell == t - 1 else Y if ell == t - 2 else Z if ell == t - 3 else [[0, 0], [0, 0]]
            assert T == expect, (t, ell)
        # cross-check against explicit integer matrices A_t, B_t
        A, B = binary_family(t)
        for ell in range(0, t + 1):
            P = [[int(i == j) for j in range(t)] for i in range(t)]
            for _ in range(ell):
                P = matmul(QQ, P, lift(QQ, A))
            P = matmul(QQ, P, lift(QQ, B))
            T = [[int(P[j][jp]) for jp in (0, 1)] for j in (0, 1)]
            assert T == transfer_matrix(t, ell)
            for j in (0, 1):
                for col in range(2, t):
                    assert P[j][col] == 0
    XYZ = mat2mul(mat2mul(X, Y), Z)
    XZY = mat2mul(mat2mul(X, Z), Y)
    ZYX = mat2mul(mat2mul(Z, Y), X)
    assert XYZ == [[0, 2], [0, 0]] and XZY == [[1, 1], [0, 0]]
    assert XYZ[0][0] + XYZ[1][1] == 0 and ZYX[0][0] + ZYX[1][1] == 1
    return "transfer matrices X, Y, Z for t = 3..11; tr(XYZ) = 0, tr(ZYX) = 1"


def _mul_letter(M, letter, t):
    """Right-multiply integer t x t matrix M by A_t (letter 0) or B_t (letter 1)."""
    out = [[0] * t for _ in range(t)]
    if letter == 0:
        for i in range(t):
            row = M[i]
            o = out[i]
            for j in range(1, t):
                o[j] = row[j - 1]
    else:
        for i in range(t):
            out[i][0] = M[i][t - 1]
            out[i][1] = M[i][t - 1] + M[i][t - 2]
    return out


def _mul_letter_T(M, letter, t):
    """Right-multiply M by A_t^T (letter 0) or B_t^T (letter 1)."""
    out = [[0] * t for _ in range(t)]
    if letter == 0:
        for i in range(t):
            for j in range(t - 1):
                out[i][j] = M[i][j + 1]
    else:
        for i in range(t):
            out[i][t - 1] = M[i][0] + M[i][1]
            out[i][t - 2] = M[i][1]
    return out


def _canon(word):
    n = len(word)
    return min(word[i:] + word[:i] for i in range(n))


def check_det_chirality_exhaustive():
    for t in range(3, 7):
        Lmax = 3 * t - 3
        ident = [[int(i == j) for j in range(t)] for i in range(t)]
        stack = [((), ident, ident)]
        chiral_at_max = set()
        while stack:
            word, M, MT = stack.pop()
            L = len(word)
            if L >= 1:
                tr1 = sum(M[i][i] for i in range(t))
                tr2 = sum(MT[i][i] for i in range(t))  # = tau(word reversed)
                if tr1 != tr2:
                    assert L == Lmax, (t, word)
                    chiral_at_max.add((_canon(word), tr1, tr2))
            if L < Lmax:
                for letter in (0, 1):
                    stack.append((word + (letter,), _mul_letter(M, letter, t), _mul_letter_T(MT, letter, t)))
        wt = tuple([0] * (t - 1) + [1] + [0] * (t - 2) + [1] + [0] * (t - 3) + [1])
        wr = tuple(reversed(wt))
        assert chiral_at_max == {(_canon(wt), 0, 1), (_canon(wr), 1, 0)}, (t, chiral_at_max)
    return "binary words: reversal-symmetric traces below 3t-3, only w_t and its reversal chiral at 3t-3 (t = 3..6)"


def check_det_chirality_runs():
    # Lemma on run-length sequences, checked through the transfer matrices for t = 3..12
    for t in range(3, 13):
        Lmax = 3 * t - 3
        nmax = Lmax // max(1, t - 2) + 1
        found = set()
        for n in range(1, nmax + 1):
            for ells in itertools.product(range(max(0, t - 3), t), repeat=n):
                L = n + sum(ells)
                if L > Lmax:
                    continue
                P = [[1, 0], [0, 1]]
                for ell in ells:
                    P = mat2mul(P, transfer_matrix(t, ell))
                Q = [[1, 0], [0, 1]]
                for ell in reversed(ells):
                    Q = mat2mul(Q, transfer_matrix(t, ell))
                if P[0][0] + P[1][1] != Q[0][0] + Q[1][1]:
                    assert L == Lmax and n == 3 and sorted(ells) == [t - 3, t - 2, t - 1]
                    found.add(_canon(ells))
        assert found == {_canon((t - 1, t - 2, t - 3)), _canon((t - 3, t - 2, t - 1))}
    return "run-length chirality lemma confirmed through transfer matrices for t = 3..12"


def _support_walk_coefficient(t):
    """Coefficient of mu_t in tr(M^L) - tr(M'^L), by enumerating closed walks on its support."""
    L = 3 * t - 3
    if t >= 4:
        seq = [1] * (t - 1) + [4] + [2] * (t - 2) + [5] + [3] * (t - 3) + [6]
    else:
        seq = [1, 1, 4, 2, 5, 6]
    assert len(seq) == L
    target = {}
    for k in range(L):
        e = (seq[k], seq[(k + 1) % L])
        target[e] = target.get(e, 0) + 1
    edges = sorted(target)
    out = {v: [w for (u, w) in edges if u == v] for v in range(1, 7)}
    A, B = binary_family(t)
    count = 0
    total = 0
    for start in range(1, 7):
        stack = [(start, (start,), {})]
        while stack:
            v, walk, used = stack.pop()
            if len(walk) == L:
                if target.get((v, start), 0) - used.get((v, start), 0) == 1 and \
                        all(used.get(e, 0) + (1 if e == (v, start) else 0) == target[e] for e in edges):
                    count += 1
                    word = [0 if s <= 3 else 1 for s in walk]
                    M = [[int(i == j) for j in range(t)] for i in range(t)]
                    MT = [row[:] for row in M]
                    for letter in word:
                        M = _mul_letter(M, letter, t)
                        MT = _mul_letter_T(MT, letter, t)
                    total += sum(M[i][i] for i in range(t)) - sum(MT[i][i] for i in range(t))
                continue
            for w in out[v]:
                e = (v, w)
                if used.get(e, 0) < target[e]:
                    nu = dict(used)
                    nu[e] = nu.get(e, 0) + 1
                    stack.append((w, walk + (w,), nu))
    return count, total


def check_det_certificate_monomial():
    for t in range(3, 7):
        L = 3 * t - 3
        count, total = _support_walk_coefficient(t)
        assert count == L, (t, count)
        assert total == -L, (t, total)
        # coefficient in e_L(M) - e_L(M') is (-1)^(L-1) * total / L = (-1)^L
        coeff = qdiv((-1) ** (L - 1) * total, L)
        assert coeff == (-1) ** L
    return "closed walks with monomial mu_t are the 3t-3 rotations; coefficient (-1)^(3t-3) (t = 3..6)"


def check_det_orders_random_points():
    Fp = PrimeField(10007)
    F256 = BinaryField(8, 0b100011011)
    rng = Rng(20261217)
    for t in (3, 4, 5):
        A, B = binary_family(t)
        blocks = [A, A, A, B, B, B]
        for F, size in ((Fp, 10007), (F256, 256)):
            U = [[rng.randrange(size) for _ in range(6)] for _ in range(6)]
            comps = family_components(F, blocks, U, t, "UxI")
            assert first_nonzero(F, comps) == 3 * t - 3, (t, size)
            comps2 = family_components(F, blocks, U, t, "IxU")
            assert first_nonzero(F, comps2) == 1, (t, size)
    return "order 3t-3 with U (x) I_t and order 1 with I_t (x) U at random points over F_10007 and GF(256), t = 3, 4, 5"


def check_det_kronecker_linear_part():
    expected = {3: ((3, 2), 1), 4: ((1, 4), 1), 5: ((2, 6), 1)}
    for t, ((r1, s1), val) in expected.items():
        A, B = binary_family(t)
        K = blockdiag(QQ, [lift(QQ, b) for b in [A, A, A, B, B, B]])
        KT = transpose(K)
        # linear coefficient of u_rs in det(I+K W) - det(I+K^T W), W = I_t (x) U, is tr(K W_rs) - tr(K^T W_rs)
        E = [[0] * 6 for _ in range(6)]
        E[r1 - 1][s1 - 1] = 1
        W = kron_I_U(QQ, lift(QQ, E), t)
        KW = matmul(QQ, K, W)
        KTW = matmul(QQ, KT, W)
        coeff = sum(KW[i][i] for i in range(6 * t)) - sum(KTW[i][i] for i in range(6 * t))
        assert coeff == val, (t, coeff)
    return "linear coefficients u_32 (t=3), u_14 (t=4), u_26 (t=5) equal 1 under I_t (x) U"


def check_det_two_sites():
    Fp = PrimeField(10007)
    rng = Rng(7)
    for t in (2, 3, 4):
        for _ in range(3):
            blocks = [[[rng.randrange(5) for _ in range(t)] for _ in range(t)] for _ in range(2)]
            U = [[rng.randrange(10007) for _ in range(2)] for _ in range(2)]
            comps = family_components(Fp, blocks, U, t, "UxI")
            assert all(c == 0 for c in comps)
    return "two sites: det(I+K(U(x)I)) = det(I+K^T(U(x)I)) for random blocks (t = 2, 3, 4)"


def _wcycle(w):
    t = len(w)
    M = [[0] * t for _ in range(t)]
    for i in range(t):
        M[i][(i + 1) % t] = w[i]
    return M


U_STAR_POSITIONS = [(1, 2), (2, 4), (4, 3), (3, 5), (5, 6), (6, 1), (1, 1), (1, 3), (2, 1)]


def _u_star():
    U = [[0] * 6 for _ in range(6)]
    for (r, s) in U_STAR_POSITIONS:
        U[r - 1][s - 1] = 1
    return U


def _bareiss_det(M):
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def _poly_from_values(xs, ys):
    """Exact Lagrange interpolation: coefficients (low to high) of the unique polynomial."""
    n = len(xs)
    coeffs = [Fraction(0)] * n
    for i in range(n):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n):
            if j != i:
                basis = [Fraction(0)] + basis
                for k in range(len(basis) - 1):
                    basis[k] -= xs[j] * basis[k + 1]
                denom *= (xs[i] - xs[j])
        for k in range(n):
            coeffs[k] += ys[i] * qdiv(basis[k], denom)
    return coeffs


def _weighted_components_bareiss(U, alpha=1):
    C = _wcycle([1, 2, 3])
    Cp = _wcycle([1, 3, 2])
    K = blockdiag(QQ, [lift(QQ, b) for b in [C, C, C, Cp, Cp, Cp]])
    KT = transpose(K)
    W = kron_U_I(QQ, lift(QQ, U), 3)
    M1 = matmul(QQ, K, W)
    M2 = matmul(QQ, KT, W)
    n = 18
    xs = list(range(n + 1))
    ys = []
    for z in xs:
        A1 = [[int(i == j) + alpha * z * int(M1[i][j]) for j in range(n)] for i in range(n)]
        A2 = [[int(i == j) + alpha * z * int(M2[i][j]) for j in range(n)] for i in range(n)]
        ys.append(_bareiss_det(A1) - _bareiss_det(A2))
    return _poly_from_values([Fraction(x) for x in xs], [Fraction(y) for y in ys])


def check_det_weighted_cycles():
    C = _wcycle([1, 2, 3])
    Cp = _wcycle([1, 3, 2])
    U = _u_star()
    comps = family_components(QQ, [C, C, C, Cp, Cp, Cp], lift(QQ, U), 3, "UxI")
    comps_b = _weighted_components_bareiss(U)
    assert [Fraction(c) for c in comps] == comps_b
    for k, v in enumerate(comps):
        if k % 3 != 0 or k < 6:
            assert v == 0, (k, v)
    assert (comps[6], comps[9], comps[12]) == (-5, -30, -180)
    # the hand computation of the chirality 129 - 124 = 5 for the word C C C' C C' C'
    def tau(word):
        P = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
        for letter in word:
            P = matmul(QQ, P, lift(QQ, C if letter == 0 else Cp))
        return sum(P[i][i] for i in range(3))
    w = (0, 0, 1, 0, 1, 1)
    assert tau(w) == 129 and tau(tuple(reversed(w))) == 124
    # degree-6 coefficient on the pure 6-cycle
    Ucyc = [[0] * 6 for _ in range(6)]
    for (r, s) in U_STAR_POSITIONS[:6]:
        Ucyc[r - 1][s - 1] = 1
    comps_c = family_components(QQ, [C, C, C, Cp, Cp, Cp], lift(QQ, Ucyc), 3, "UxI")
    assert comps_c[6] == -5
    return "weighted 3-cycles: only degrees 0 mod 3, D_6, D_9, D_12 at U_star = -5, -30, -180 (two exact algorithms)"


def _fusion_weights(alphas, t, s0):
    xs = [Fraction(a) ** t for a in alphas]
    ws = []
    for j in range(len(xs)):
        den = xs[j] ** s0
        for i in range(len(xs)):
            if i != j:
                den *= (xs[j] - xs[i])
        ws.append(qdiv(1, den))
    return ws


def check_det_fusion():
    C = _wcycle([1, 2, 3])
    Cp = _wcycle([1, 3, 2])
    U = _u_star()
    comps = family_components(QQ, [C, C, C, Cp, Cp, Cp], lift(QQ, U), 3, "UxI")
    expect_w = {1: [Fraction(1)], 2: [Fraction(-1, 7), Fraction(1, 448)],
                3: [Fraction(1, 182), Fraction(-1, 8512), Fraction(1, 360126)]}
    for k in (1, 2, 3):
        alphas = list(range(1, k + 1))
        ws = _fusion_weights(alphas, 3, 2)
        assert ws == expect_w[k]
        fused = [sum(w * Fraction(a) ** d for a, w in zip(alphas, ws)) * comps[d] for d in range(len(comps))]
        nz = [d for d in range(len(fused)) if fused[d] != 0]
        assert nz[0] == 3 * k + 3 and fused[3 * k + 3] == comps[3 * k + 3]
        # the symmetric-function identity behind the fusion lemma
        xs = [Fraction(a) ** 3 for a in alphas]
        for N in range(0, 12):
            lhs = Fraction(0)
            for j in range(k):
                den = Fraction(1)
                for i in range(k):
                    if i != j:
                        den *= (xs[j] - xs[i])
                lhs += qdiv(xs[j] ** N, den)
            h = Fraction(0)
            m = N - k + 1
            if m >= 0:
                for combo in itertools.combinations_with_replacement(range(k), m):
                    term = Fraction(1)
                    for idx in combo:
                        term *= xs[idx]
                    h += term
            assert lhs == h
    # the binary family is not z^3-sparse: degree-7 component nonzero, fusion gives order 7
    A, B = binary_family(3)
    U_sharp = [[0] * 6 for _ in range(6)]
    for (r, s) in [(1, 1), (1, 4), (4, 2), (2, 5), (5, 6), (6, 1), (4, 4)]:
        U_sharp[r - 1][s - 1] = 1
    comps_b = family_components(QQ, [A, A, A, B, B, B], lift(QQ, U_sharp), 3, "UxI")
    assert first_nonzero(QQ, comps_b) == 6 and comps_b[6] == 1 and comps_b[7] == 1
    ws = _fusion_weights([1, 2], 3, 2)
    assert sum(w * Fraction(a) ** 7 for a, w in zip([1, 2], ws)) == Fraction(1, 7)
    assert sum(w * Fraction(a) ** 6 for a, w in zip([1, 2], ws)) == 0
    return "Vandermonde fusion: orders 6, 9, 12 for R = 2, 4, 6; binary family degree-7 term survives (order 7)"


# ---------------------------------------------------------------------------
# Section: products of determinants
# ---------------------------------------------------------------------------
# Sparse polynomials: dict {exponent tuple: coefficient}


def poly_add(P, Q, F):
    out = dict(P)
    for k, v in Q.items():
        out[k] = F.add(out.get(k, F.zero), v)
        if out[k] == F.zero:
            del out[k]
    return out


def poly_mul(P, Q, F):
    out = {}
    for k1, v1 in P.items():
        for k2, v2 in Q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            out[k] = F.add(out.get(k, F.zero), F.mul(v1, v2))
            if out[k] == F.zero:
                del out[k]
    return out


def poly_scale(P, c, F):
    if c == F.zero:
        return {}
    return {k: F.mul(v, c) for k, v in P.items()}


def poly_det(M, F, nvars):
    """Determinant of a small matrix of sparse polynomials (Laplace expansion)."""
    n = len(M)
    if n == 1:
        return dict(M[0][0])
    out = {}
    for j in range(n):
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        term = poly_mul(M[0][j], poly_det(minor, F, nvars), F)
        if j % 2 == 1:
            term = poly_scale(term, F.neg(F.one), F)
        out = poly_add(out, term, F)
    return out


def det_I_plus_AU(A, F, m, p):
    """det(I_p + A U) for A in F^{p x m}, U = (u_rs) an m x p matrix of variables (index r*p+s)."""
    nv = m * p
    M = []
    for i in range(p):
        row = []
        for j in range(p):
            P = {}
            if i == j:
                P[tuple([0] * nv)] = F.one
            for k in range(m):
                if A[i][k] != F.zero:
                    e = [0] * nv
                    e[k * p + j] = 1
                    P = poly_add(P, {tuple(e): A[i][k]}, F)
            row.append(P)
        M.append(row)
    return poly_det(M, F, nv)


def poly_order(P):
    if not P:
        return None
    return min(sum(k) for k in P)


def check_det_trXUYU_lemma():
    for F, q in ((PrimeField(2), 2), (PrimeField(3), 3)):
        mats = [[[a, b], [c, d]] for a in range(q) for b in range(q) for c in range(q) for d in range(q)]
        for X in mats:
            for Y in mats:
                # tr(X U Y U) as a polynomial in the four entries of U
                P = {}
                for i in range(2):
                    for j in range(2):
                        for k in range(2):
                            for l in range(2):
                                c = F.mul(X[i][j], Y[k][l])
                                if c:
                                    e = [0] * 4
                                    e[j * 2 + k] += 1
                                    e[l * 2 + i] += 1
                                    P = poly_add(P, {tuple(e): c}, F)
                xz = any(v for row in X for v in row)
                yz = any(v for row in Y for v in row)
                assert (len(P) == 0) == (not xz or not yz)
    return "tr(XUYU) = 0 iff X = 0 or Y = 0, exhaustive for 2 x 2 over F_2 and F_3"


def check_det_two_products():
    # quadratic-part identity on random rectangular integer instances (over Q)
    rng = Rng(99)
    for (p, m) in ((2, 3), (3, 2), (2, 2)):
        for _ in range(4):
            A1 = [[Fraction(rng.randrange(7) - 3) for _ in range(m)] for _ in range(p)]
            A2 = [[Fraction(rng.randrange(7) - 3) for _ in range(m)] for _ in range(p)]
            B1 = [[Fraction(rng.randrange(7) - 3) for _ in range(m)] for _ in range(p)]
            B2 = [[A1[i][j] + A2[i][j] - B1[i][j] for j in range(m)] for i in range(p)]
            F = poly_add(poly_mul(det_I_plus_AU(A1, QQ, m, p), det_I_plus_AU(A2, QQ, m, p), QQ),
                         poly_scale(poly_mul(det_I_plus_AU(B1, QQ, m, p), det_I_plus_AU(B2, QQ, m, p), QQ),
                                    Fraction(-1), QQ), QQ)
            F2 = {k: v for k, v in F.items() if sum(k) == 2}
            assert all(sum(k) >= 2 for k in F)
            X = [[A1[i][j] - B1[i][j] for j in range(m)] for i in range(p)]
            Y = [[A2[i][j] - B1[i][j] for j in range(m)] for i in range(p)]
            T = {}
            for i in range(p):
                for j in range(m):
                    for k in range(p):
                        for l in range(m):
                            c = X[i][j] * Y[k][l]
                            if c:
                                e = [0] * (m * p)
                                e[j * p + k] += 1
                                e[l * p + i] += 1
                                T = poly_add(T, {tuple(e): c}, QQ)
            assert F2 == T
    # exhaustive theorem check over F_2 for 2 x 2 (m = p = 2)
    F = PrimeField(2)
    mats = [[[a, b], [c, d]] for a in range(2) for b in range(2) for c in range(2) for d in range(2)]
    dets = {}
    for i, A in enumerate(mats):
        dets[i] = det_I_plus_AU(A, F, 2, 2)
    worst = 0
    for i1, A1 in enumerate(mats):
        for i2, A2 in enumerate(mats):
            P1 = poly_mul(dets[i1], dets[i2], F)
            for j1, B1 in enumerate(mats):
                B2 = [[(A1[r][c] + A2[r][c] + B1[r][c]) % 2 for c in range(2)] for r in range(2)]
                j2 = mats.index(B2)
                Fp = poly_add(P1, poly_mul(dets[j1], dets[j2], F), F)
                o = poly_order(Fp)
                if o is not None:
                    worst = max(worst, o)
    assert worst == 2
    # sharpness example: det(I-U^2) - 1 has order 2 (F_2 and Q)
    for Fld in (PrimeField(2), QQ):
        I2 = [[Fld.one, Fld.zero], [Fld.zero, Fld.one]]
        mI2 = [[Fld.neg(Fld.one), Fld.zero], [Fld.zero, Fld.neg(Fld.one)]]
        P = poly_mul(det_I_plus_AU(I2, Fld, 2, 2), det_I_plus_AU(mI2, Fld, 2, 2), Fld)
        P = poly_add(P, {(0, 0, 0, 0): Fld.neg(Fld.one)}, Fld)
        assert poly_order(P) == 2
    return "two products: quadratic-part identity (rectangular, over Q), exhaustive ceiling 2 over F_2 (2 x 2), sharpness"


def check_det_invertible_factor_remarks():
    F = QQ

    def g(c):
        return det_I_plus_AU([[Fraction(c), Fraction(0)], [Fraction(0), Fraction(c)]], F, 2, 2)

    comb = poly_add(poly_add(poly_scale(g(2), Fraction(4, 3), F), poly_scale(g(-1), Fraction(1, 6), F), F),
                    poly_scale(g(3), Fraction(-1, 2), F), F)
    assert comb == g(1)
    lhs = poly_mul(g(1), poly_add(g(5), poly_scale(g(6), Fraction(-1), F), F), F)
    rhs = poly_add(poly_add(poly_scale(poly_mul(g(2), g(5), F), Fraction(4, 3), F),
                            poly_scale(poly_mul(g(-1), g(5), F), Fraction(1, 6), F), F),
                   poly_add(poly_scale(poly_mul(g(3), g(5), F), Fraction(-1, 2), F),
                            poly_scale(poly_mul(g(1), g(6), F), Fraction(-1), F), F), F)
    assert lhs == rhs and lhs != {}
    # singular-factor identity: 1 + u_ij = det(I + E_ji U)
    def unit(i, j):
        E = [[Fraction(0)] * 2 for _ in range(2)]
        E[j][i] = Fraction(1)
        return det_I_plus_AU(E, F, 2, 2)
    one = {(0, 0, 0, 0): Fraction(1)}
    expr = poly_add(poly_mul(unit(0, 0), unit(1, 1), F), poly_scale(poly_mul(unit(0, 1), unit(1, 0), F), Fraction(-1), F), F)
    expr = poly_add(expr, poly_add(unit(0, 1), unit(1, 0), F), F)
    expr = poly_add(expr, poly_scale(one, Fraction(-1), F), F)
    assert expr == g(1)
    for (i, j) in ((0, 0), (0, 1), (1, 0), (1, 1)):
        e = [0, 0, 0, 0]
        e[i * 2 + j] = 1
        assert unit(i, j) == {(0, 0, 0, 0): Fraction(1), tuple(e): Fraction(1)}
    return "divisibility without common factor (R = 4) and singular-factor representation of det(I_2+U)"


def check_det_invertible_factor_sharpness():
    rng = Rng(5)
    s = 3
    for R in (1, 2, 3, 4):
        alphas = list(range(1, R + 1))
        xs = [Fraction(a * a) for a in alphas]
        ws = []
        for qd in range(R):
            den = Fraction(1)
            for i in range(R):
                if i != qd:
                    den *= (xs[qd] - xs[i])
            ws.append(qdiv(1, den))
        U = [[Fraction(rng.randrange(11) - 5) for _ in range(s)] for _ in range(s)]
        total = [Fraction(0)] * (2 * s + 1)
        for a, w in zip(alphas, ws):
            e1 = det_one_plus_z(QQ, [[-a * U[i][j] for j in range(s)] for i in range(s)])
            e2 = det_one_plus_z(QQ, [[a * U[i][j] for j in range(s)] for i in range(s)])
            prod = [Fraction(0)] * (2 * s + 1)
            for i, c1 in enumerate(e1):
                for j, c2 in enumerate(e2):
                    prod[i + j] += c1 * c2
            for d in range(2 * s + 1):
                total[d] += w * prod[d]
        assert first_nonzero(QQ, total) == 2 * (R - 1), (R, total)
    return "sharpness of 2(R-1): Vandermonde sums of det(I - a^2 U^2), s = 3, R = 1..4"


def check_det_diagonalizable_lemma():
    def order_of(points, gamma, Fld, s):
        best = None
        for size in range(0, s + 1):
            for T in itertools.combinations(range(s), size):
                c = Fld.zero
                for pt, gm in zip(points, gamma):
                    term = gm
                    for i in T:
                        term = Fld.mul(term, pt[i])
                    c = Fld.add(c, term)
                if c != Fld.zero:
                    return size
        return best
    cases = 0
    for (q, s, ell) in ((2, 3, 3), (3, 2, 3), (3, 3, 2), (2, 4, 2)):
        Fld = PrimeField(q)
        pts = list(itertools.product(range(q), repeat=s))
        for points in itertools.product(pts, repeat=ell):
            for gamma in itertools.product(range(q), repeat=ell):
                o = order_of(points, gamma, Fld, s)
                if o is not None:
                    assert o <= ell - 1
                    cases += 1
    return "diagonal families: order <= (number of points) - 1, exhaustive small cases (%d nonzero sums)" % cases


# ---------------------------------------------------------------------------
# Section: the centering dichotomy
# ---------------------------------------------------------------------------


def qbinom(n, k, q):
    if k < 0 or k > n:
        return 0
    num, den = 1, 1
    for i in range(k):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


def check_cen_gl_gap():
    minimum = None
    argmin = []
    for q in (2, 3, 4, 5, 7, 8, 9):
        for e in range(2, 9):
            for k in range(1, e):
                for r in range(1, e):
                    counts = {j: q ** ((k - j) * (r - j)) * qbinom(r, j, q) * qbinom(e - r, k - j, q)
                              for j in range(max(0, k + r - e), min(k, r) + 1)}
                    total = qbinom(e, k, q)
                    assert sum(counts.values()) == total
                    ED = qdiv(sum(j * c for j, c in counts.items()), total)
                    EqD = qdiv(sum((q ** j - 1) * c for j, c in counts.items()), total)
                    assert EqD == qdiv((q ** k - 1) * (q ** r - 1), q ** e - 1)
                    mn = min(k * r, (e - k) * (e - r))
                    gap = qdiv(k * r, e) - ED
                    ratio = qdiv(gap, qdiv(mn, e))
                    assert ratio >= Fraction(1, 3)
                    if q >= 4:
                        assert ratio >= 1 - qdiv(2, q - 1)
                    assert qdiv(mn, e) >= Fraction(e) * qdiv(min(k, e - k), e) * qdiv(min(r, e - r), e)
                    assert qdiv(k * r, e) - max(0, k + r - e) == qdiv(mn, e)
                    if minimum is None or ratio < minimum:
                        minimum, argmin = ratio, [(q, e, k, r)]
                    elif ratio == minimum:
                        argmin.append((q, e, k, r))
    assert minimum == Fraction(1, 3) and argmin == [(2, 2, 1, 1)]
    return "intersection gap >= 1/3 for q in {2,3,4,5,7,8,9}, e <= 8; minimum 1/3 only at (2,2,1,1); large-q constant"


def _f2_subspaces(e):
    """All subspaces of F_2^e as frozensets of bit-mask vectors (via reduced echelon bases)."""
    out = set()
    vecs = list(range(1, 1 << e))
    out.add(frozenset([0]))
    frontier = {frozenset([0])}
    while frontier:
        new = set()
        for S in frontier:
            for v in vecs:
                if v not in S:
                    T = frozenset(S | {x ^ v for x in S})
                    if T not in out:
                        out.add(T)
                        new.add(T)
        frontier = new
    return out


def _dim_f2(S):
    return len(S).bit_length() - 1


def check_cen_gl_gap_bruteforce():
    for e in (2, 3, 4):
        subs = _f2_subspaces(e)
        by_dim = {}
        for S in subs:
            by_dim.setdefault(_dim_f2(S), []).append(S)
        for k in range(1, e):
            for r in range(1, e):
                U = by_dim[r][0]
                hist = {}
                for V in by_dim[k]:
                    j = _dim_f2(V & U)
                    hist[j] = hist.get(j, 0) + 1
                for j, c in hist.items():
                    assert c == 2 ** ((k - j) * (r - j)) * qbinom(r, j, 2) * qbinom(e - r, k - j, 2)
    return "intersection-count formula confirmed by enumeration of all subspaces of F_2^e, e <= 4"


def check_cen_polynomial_inequalities():
    for r in range(1, 80):
        v = (r - 3) * 2 ** r + r + 3
        assert v >= 0 and ((v == 0) == (r == 1))
        assert 3 * (r + 1) * (2 ** r - 1) <= 2 * r * (2 ** (r + 1) - 1)
    for r in range(2, 80):
        assert (7 * r - 18) * 2 ** r + 5 * r + 18 > 0
        assert 9 * (r + 2) * (2 ** r - 1) < 4 * r * (2 ** (r + 2) - 1)
    # Phi(q, k+r, k, r) decreasing in q and <= 2/3
    for k in range(1, 8):
        for r in range(1, 8):
            prev = None
            for q in range(2, 12):
                ph = qdiv(k + r, k * r) * qdiv((q ** k - 1) * (q ** r - 1), (q - 1) * (q ** (k + r) - 1))
                assert ph <= Fraction(2, 3)
                assert ph <= qdiv(2, q - 1)
                if prev is not None:
                    assert ph < prev
                prev = ph
            for q in range(2, 6):
                for e in range(k + r, k + r + 6):
                    ph_e = qdiv(e, k * r) * qdiv((q ** k - 1) * (q ** r - 1), (q - 1) * (q ** e - 1))
                    ph_0 = qdiv(k + r, k * r) * qdiv((q ** k - 1) * (q ** r - 1), (q - 1) * (q ** (k + r) - 1))
                    assert ph_e <= ph_0
    return "polynomial inequalities for k = 1, 2 (r < 80) and monotonicity of Phi in q and e"


def check_cen_jump_inequality():
    rng = Rng(314)
    for trial in range(400):
        e = 2 + rng.randrange(9)
        xs = [rng.randrange(41) - 20 for _ in range(e)]
        mean = qdiv(sum(xs), e)
        x = sorted([Fraction(v) - mean for v in xs], reverse=True)
        w = [x[k] - x[k + 1] for k in range(e - 1)]
        lhs = sum(w[k - 1] * min(k, e - k) for k in range(1, e))
        rhs = qdiv(sum(abs(v) for v in x), 2)
        assert lhs >= rhs
        for kk in range(1, e + 1):
            Sk = sum(x[:kk])
            formula = qdiv(sum(w[j - 1] * min(j, kk) * (e - max(j, kk)) for j in range(1, e)), e)
            assert Sk == formula
        if any(v != 0 for v in x):
            l1 = qdiv(sum(abs(v) for v in x), e)
            l2sq = qdiv(sum(v * v for v in x), e)
            linf = max(abs(v) for v in x)
            assert qdiv(l1, 2) >= qdiv(l2sq, 2 * linf)
    return "jump inequality and partial-sum identity on 400 random centered rational vectors"


def check_cen_isotropic_example():
    # isotropic systems over F_2: all lines of F_2^e with scores (e-1, -1, ..., -1), e = 3, 4,
    # and all planes of F_2^4 with scores (1, 1, -1, -1)
    for e, kind in ((3, 'lines'), (4, 'lines'), (4, 'planes')):
        subs = _f2_subspaces(e)
        if kind == 'lines':
            sites = [S for S in subs if _dim_f2(S) == 1]
            scores = [e - 1] + [-1] * (e - 1)
        else:
            sites = [S for S in subs if _dim_f2(S) == 2]
            scores = [1, 1, -1, -1]
        x = sorted([Fraction(v) for v in scores], reverse=True)
        w = [x[k] - x[k + 1] for k in range(e - 1)]
        jumps = [(k + 1, w[k]) for k in range(e - 1) if w[k] != 0]
        l2 = qdiv(sum(v * v for v in x), e)
        linf = max(abs(v) for v in x)
        d = len(sites)
        for U in subs:
            r = _dim_f2(U)
            if r == 0 or r == e:
                continue
            # each site has a single jump level (the site subspace itself)
            F = Fraction(0)
            for V in sites:
                kdim = _dim_f2(V)
                val = Fraction(x[-1] * r)
                for (kk, wk) in jumps:
                    assert kk == kdim
                    val += wk * _dim_f2(V & U)
                F += qdiv(val, e)
            F = qdiv(F, d)
            delta = -F
            qU = qdiv(min(r, e - r), e)
            bound = Fraction(1, 6) * qU * qdiv(l2, linf)
            assert delta >= bound
    return "isotropic examples over F_2 (all lines of F_2^3, F_2^4; all planes of F_2^4) satisfy the linear centering bound"


def _span_f2(vecs):
    S = {0}
    for v in vecs:
        S |= {x ^ v for x in S}
    return frozenset(S)


def _fano_sites():
    # v_i as bit masks: bit 0 = first coordinate
    vs = [0b001, 0b010, 0b011, 0b100, 0b101, 0b110]
    return vs


def check_cen_fano_instance():
    vs = _fano_sites()
    # base system on F_2^3: strictly super-centered
    for W in _f2_subspaces(3):
        dW = _dim_f2(W)
        val = qdiv(sum(1 for v in vs if v in W), 6) - qdiv(dW, 3)
        if 0 < dW < 3:
            assert val <= Fraction(-1, 6)
        else:
            assert val == 0
    # any five of the seven Fano points contain a frame
    pts = list(range(1, 8))
    for five in itertools.combinations(pts, 5):
        ok = False
        for four in itertools.combinations(five, 4):
            if all(a ^ b ^ c != 0 for a, b, c in itertools.combinations(four, 3)):
                ok = True
        assert ok
    # lifted system on F_2^6 = F_2^3 (+) F_2^3; vector (x, y) encoded as x | (y << 3)
    shift = {5: 0b001}  # N_6 v_6 = (1,0,0); sites indexed 0..5
    lifted_levels = []
    for i, v in enumerate(vs):
        nv = shift.get(i, 0)
        # g_i (l (+) l) = span{(v, 0), (N v, v)}
        lifted_levels.append(_span_f2([v, nv | (v << 3)]))
    subs = _f2_subspaces(6)
    U0 = frozenset(x for x in range(8))
    zeros = []
    count = 0
    for U in subs:
        dU = _dim_f2(U)
        if dU == 0 or dU == 6:
            continue
        count += 1
        # F_{hat X_i}(U) = (1/6)(-dim U + 3 dim(U cap L_i)), averaged over 6 sites
        val = qdiv(sum(3 * _dim_f2(U & L) - dU for L in lifted_levels), 36)
        assert val <= 0
        if val == 0:
            zeros.append(U)
        # per-site inequality (b) of the shear theorem
        U1 = frozenset(x for x in U if x < 8)
        U2 = frozenset(x >> 3 for x in U)
        for L, v in zip(lifted_levels, vs):
            lhs = qdiv(3 * _dim_f2(U & L) - dU, 6)
            base = lambda W: qdiv(3 * (1 if v in W else 0) - _dim_f2(W), 3)
            assert lhs <= qdiv(base(U1) + base(U2), 2)
    assert count == 2823 and zeros == [U0]
    # all 512 complements of U0 are graphs of M and strictly negative
    comps = 0
    for M in itertools.product(range(8), repeat=3):
        def Mv(y):
            out = 0
            for c in range(3):
                if (y >> c) & 1:
                    out ^= M[c]
            return out
        G = frozenset(Mv(y) | (y << 3) for y in range(8))
        val = qdiv(sum(3 * _dim_f2(G & L) - 3 for L in lifted_levels), 36)
        assert val < 0
        comps += 1
    assert comps == 512
    return "Fano instance: base strictly super-centered, 2823 subspaces of F_2^6 checked, unique zero U_0, 512 complements negative"


def _gf8():
    return BinaryField(3, 0b1011)


def _rank(F, rows):
    A = [r[:] for r in rows]
    rank = 0
    ncols = len(A[0]) if A else 0
    for c in range(ncols):
        piv = None
        for i in range(rank, len(A)):
            if A[i][c] != F.zero:
                piv = i
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = F.inv(A[rank][c])
        A[rank] = [F.mul(inv, x) for x in A[rank]]
        for i in range(len(A)):
            if i != rank and A[i][c] != F.zero:
                f = A[i][c]
                A[i] = [F.sub(x, F.mul(f, y)) for x, y in zip(A[i], A[rank])]
        rank += 1
    return rank


def check_cen_arc_instance():
    F = _gf8()
    vs = []
    for c in range(6):
        c2 = F.mul(c, c)
        vs.append([1, c, c2, F.mul(c2, c)])
    for four in itertools.combinations(range(6), 4):
        assert _rank(F, [vs[i] for i in four]) == 4
    # linear conditions on M (16 unknowns): phi((M - N_c) v_c) = 0 for phi in a basis of v_c^perp
    n5v5 = [1, 0, 0, 0]
    inv5 = F.inv(5)
    assert F.mul(inv5, vs[5][1]) == 1
    rows, rhs = [], []
    for c in range(6):
        v = vs[c]
        # basis of the annihilator of v: solve phi . v = 0
        perp = []
        # explicit annihilator basis: pivot on first coordinate (v[0] = 1)
        for j in range(1, 4):
            phi = [0, 0, 0, 0]
            phi[j] = 1
            phi[0] = v[j]  # phi(v) = v[j]*1 + 1*v[j] = 0 in characteristic 2
            perp.append(phi)
        Nv = n5v5 if c == 5 else [0, 0, 0, 0]
        for phi in perp:
            row = [0] * 16
            for a in range(4):
                for b in range(4):
                    row[a * 4 + b] = F.mul(phi[a], v[b])
            rows.append(row)
            val = 0
            for a in range(4):
                val ^= F.mul(phi[a], Nv[a])
            rhs.append(val)
    assert len(rows) == 18
    rA = _rank(F, rows)
    rAb = _rank(F, [r + [b] for r, b in zip(rows, rhs)])
    assert (rA, rAb) == (15, 16)
    # margins on all 10 bisections containing site 0, base and lifted (lifted computed in F_8^8)
    def span_dim(vectors):
        return _rank(F, vectors) if vectors else 0
    sheared = []
    for c in range(6):
        Nv = n5v5 if c == 5 else [0, 0, 0, 0]
        sheared.append([vs[c] + [0, 0, 0, 0], Nv + vs[c]])
    for S in itertools.combinations(range(6), 3):
        if 0 not in S:
            continue
        Sc = tuple(c for c in range(6) if c not in S)
        WS = [vs[c] for c in S]
        WSc = [vs[c] for c in Sc]
        assert span_dim(WS) == 3 and span_dim(WSc) == 3
        for c in range(6):
            assert (span_dim(WS + [vs[c]]) == 3) == (c in S)
        dint = span_dim(WS) + span_dim(WSc) - span_dim(WS + WSc)
        assert dint == 2

        def base_F(c, W):
            inside = span_dim(W + [vs[c]]) == span_dim(W)
            return qdiv(4 * (1 if inside else 0) - span_dim(W), 4)
        h = qdiv(sum(base_F(c, WS) for c in S) + sum(base_F(c, WSc) for c in Sc), 6)
        D2sq = qdiv(3 + 3 - 2 * dint, 4)
        assert h == Fraction(1, 4) and D2sq == Fraction(1, 2)
        gamma0_sq = qdiv(h * h, 3 * D2sq)
        assert gamma0_sq == Fraction(1, 24)

        def lifted_F(c, W):
            Wl = [w + [0, 0, 0, 0] for w in W]
            L = sheared[c]
            dimW = span_dim(Wl)
            dint_l = dimW + 2 - span_dim(Wl + L)
            return qdiv(4 * dint_l - dimW, 8)
        hh = qdiv(sum(lifted_F(c, WS) for c in S) + sum(lifted_F(c, WSc) for c in Sc), 6)
        D2sq_l = qdiv(3 + 3 - 2 * dint, 8)
        assert hh == Fraction(1, 8) and D2sq_l == Fraction(1, 4)
        gamma_sq = qdiv(hh * hh, 3 * D2sq_l)
        assert gamma_sq == Fraction(1, 48) and gamma_sq == gamma0_sq * Fraction(1, 2)
    return "six-arc instance over F_8: general position, rank 15 < 16, squared margins 1/24 -> 1/48 on all 10 bisections"


def check_cen_nonsplitting():
    U = _span_f2([0b11])      # (1,1) with bit 0 = first coordinate
    W = _span_f2([0b10])      # (0,1)
    U0 = _span_f2([0b01])
    assert _dim_f2(U & W) == 0
    U1, W1 = U & U0, W & U0
    U2 = frozenset((x >> 1) & 1 for x in U)
    W2 = frozenset((x >> 1) & 1 for x in W)
    assert _dim_f2(U1 & W1) + _dim_f2(frozenset(U2 & W2)) == 1
    return "non-splitting example in F_2^2"


def check_cen_generic_shear_count():
    assert 6 * (3 - 1) > 3 * 3 and 6 * (4 - 1) > 4 * 4
    return "overdetermination d(e0-1) > e0^2 holds for both instances (12 > 9, 18 > 16)"


#=============================================================================
# Part I thickness one and two; Part II site-local sums
#=============================================================================

_PEN_PRIME = 2147483647  # the prime 2^31 - 1


# ---------------------------------------------------------------------------
# Exact dense linear algebra over Q (entries int or Fraction)
# ---------------------------------------------------------------------------

def _pen_eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def _pen_zeros(r, c):
    return [[0] * c for _ in range(r)]


def _pen_mm(A, B):
    m = len(B)
    c = len(B[0]) if m else 0
    out = []
    for row in A:
        new = [0] * c
        for k in range(m):
            a = row[k]
            if a != 0:
                bk = B[k]
                for j in range(c):
                    if bk[j] != 0:
                        new[j] += a * bk[j]
        out.append(new)
    return out


def _pen_madd(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def _pen_mscale(c, A):
    return [[c * a for a in row] for row in A]


def _pen_transpose(A):
    return [list(col) for col in zip(*A)]


def _pen_sub(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def _pen_det_q(M):
    """Exact determinant by Gaussian elimination over Q."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        inv = qdiv(1, A[c][c])
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] * inv
                A[r] = [A[r][k] - f * A[c][k] for k in range(n)]
    return det


def _pen_inv_q(M):
    """Exact inverse by Gauss-Jordan elimination over Q."""
    n = len(M)
    A = [[Fraction(x) for x in row] + [Fraction(1 if i == j else 0)
                                       for j in range(n)]
         for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        inv = qdiv(1, A[c][c])
        A[c] = [x * inv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [A[r][k] - f * A[c][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def _pen_rank_q(M):
    A = [[Fraction(x) for x in row] for row in M]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    rank = 0
    for c in range(cols):
        piv = next((r for r in range(rank, rows) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = qdiv(1, A[rank][c])
        for r in range(rows):
            if r != rank and A[r][c] != 0:
                f = A[r][c] * inv
                A[r] = [A[r][k] - f * A[rank][k] for k in range(cols)]
        rank += 1
    return rank


def _pen_solve_q(M, rhs):
    """Solve M x = rhs for square invertible M over Q."""
    inv = _pen_inv_q(M)
    return [sum(inv[i][j] * rhs[j] for j in range(len(rhs)))
            for i in range(len(rhs))]


def _pen_rand_mat(rng, r, c, lo=-4, hi=4):
    return [[lo + rng.randrange(hi - lo + 1) for _ in range(c)]
            for _ in range(r)]


def _pen_rand_invertible(rng, n, lo=-3, hi=3):
    while True:
        M = _pen_rand_mat(rng, n, n, lo, hi)
        if _pen_det_q(M) != 0:
            return M


def _pen_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def _pen_ek(M, k):
    """Elementary symmetric function e_k(M): sum of principal k x k minors."""
    n = len(M)
    total = Fraction(0)
    for S in itertools.combinations(range(n), k):
        total += _pen_det_q(_pen_sub(M, S, S))
    return total


def _pen_blocks(A, B, C, D):
    """The block matrix [[A, B], [C, D]]."""
    top = [ra + rb for ra, rb in zip(A, B)]
    bot = [rc + rd for rc, rd in zip(C, D)]
    return top + bot


def _pen_I2_kron(U):
    """I_2 (x) U = diag(U, U)."""
    m, p = len(U), len(U[0])
    Z = _pen_zeros(m, p)
    return _pen_blocks(U, Z, Z, U)


# ---------------------------------------------------------------------------
# Sparse multivariate polynomials: dict exponent-tuple -> coefficient
# ---------------------------------------------------------------------------

def _pen_padd(P, Q):
    R = dict(P)
    for k, v in Q.items():
        w = R.get(k, 0) + v
        if w == 0:
            R.pop(k, None)
        else:
            R[k] = w
    return R


def _pen_pscale(c, P):
    if c == 0:
        return {}
    return {k: c * v for k, v in P.items()}


def _pen_pmul(P, Q):
    R = {}
    for k1, v1 in P.items():
        for k2, v2 in Q.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            w = R.get(k, 0) + v1 * v2
            if w == 0:
                R.pop(k, None)
            else:
                R[k] = w
    return R


def _pen_pconst(c, nv):
    return {} if c == 0 else {(0,) * nv: c}


def _pen_pvar(i, nv):
    e = [0] * nv
    e[i] = 1
    return {tuple(e): 1}


def _pen_pdet(M, nv):
    """Determinant of a small square matrix of polynomials (Laplace)."""
    n = len(M)
    if n == 0:
        return _pen_pconst(1, nv)
    if n == 1:
        return dict(M[0][0])
    total = {}
    for j in range(n):
        if not M[0][j]:
            continue
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        term = _pen_pmul(M[0][j], _pen_pdet(minor, nv))
        if j % 2 == 1:
            term = _pen_pscale(-1, term)
        total = _pen_padd(total, term)
    return total


def _pen_pord(P):
    return min(sum(k) for k in P) if P else None


def _pen_pcomp(P, deg):
    return {k: v for k, v in P.items() if sum(k) == deg}


def _pen_sym_matrix(rows, cols, nv, offset=0):
    """Matrix of independent variables x_{ab} -> index offset + a*cols + b."""
    return [[_pen_pvar(offset + a * cols + b, nv) for b in range(cols)]
            for a in range(rows)]


def _pen_scalar_times_sym(K, X, nv):
    """K (scalar matrix) times X (polynomial matrix)."""
    out = []
    for row in K:
        new = []
        for j in range(len(X[0])):
            acc = {}
            for k, a in enumerate(row):
                if a != 0 and X[k][j]:
                    acc = _pen_padd(acc, _pen_pscale(a, X[k][j]))
            new.append(acc)
        out.append(new)
    return out


def _pen_one_plus(M, nv):
    n = len(M)
    return [[_pen_padd(M[i][j], _pen_pconst(1 if i == j else 0, nv))
             for j in range(n)] for i in range(n)]


def _pen_sym_I2_kron(m, p, nv):
    """Symbolic I_2 (x) U for an m x p matrix U of variables a*p+b."""
    out = []
    for k in range(2 * m):
        row = []
        for j in range(2 * p):
            if k // m == j // p:
                row.append(_pen_pvar((k % m) * p + (j % p), nv))
            else:
                row.append({})
        out.append(row)
    return out


def _pen_sym_kron_I2(m, p, nv):
    """Symbolic U (x) I_2: the (r, s) block is u_{rs} I_2."""
    out = []
    for k in range(2 * m):
        row = []
        for j in range(2 * p):
            if k % 2 == j % 2:
                row.append(_pen_pvar((k // 2) * p + (j // 2), nv))
            else:
                row.append({})
        out.append(row)
    return out


def _pen_f_sym(K, m, p, convention="I2U"):
    """det(I + K (I_2 (x) U)) or det(I + K (U (x) I_2)) as a polynomial."""
    nv = m * p
    X = _pen_sym_I2_kron(m, p, nv) if convention == "I2U" else \
        _pen_sym_kron_I2(m, p, nv)
    return _pen_pdet(_pen_one_plus(_pen_scalar_times_sym(K, X, nv), nv), nv)


def _pen_family_K(A, B, C, D):
    return _pen_blocks(A, B, C, D)


# ---------------------------------------------------------------------------
# Linear algebra modulo a prime
# ---------------------------------------------------------------------------

def _pen_rref_mod(rows, ncols, p):
    """Reduced row echelon form; returns (nonzero rows, pivot columns)."""
    A = [[x % p for x in row] for row in rows]
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
        piv_cols.append(c)
        r += 1
    return A[:r], piv_cols


def _pen_rank_mod(rows, ncols, p):
    return len(_pen_rref_mod(rows, ncols, p)[1])


def _pen_null_mod(rows, ncols, p):
    """Basis of {x : rows . x = 0} modulo p."""
    R, piv = _pen_rref_mod(rows, ncols, p)
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        x = [0] * ncols
        x[f] = 1
        for i, c in enumerate(piv):
            x[c] = (-R[i][f]) % p
        basis.append(x)
    return basis


def _pen_in_span_mod(R, piv, v, p):
    """Membership of v in the row space given in reduced echelon form."""
    w = [x % p for x in v]
    for row, c in zip(R, piv):
        if w[c] != 0:
            f = w[c]
            w = [(x - f * y) % p for x, y in zip(w, row)]
    return all(x == 0 for x in w)


def _pen_det_mod(M, p):
    n = len(M)
    A = [[x % p for x in row] for row in M]
    det = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det = det * A[c][c] % p
        inv = pow(A[c][c], p - 2, p)
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] * inv % p
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[c])]
    return det % p


def _pen_inv_mod(M, p):
    n = len(M)
    A = [[x % p for x in row] + [1 if i == j else 0 for j in range(n)]
         for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        inv = pow(A[c][c], p - 2, p)
        A[c] = [(x * inv) % p for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


# ===========================================================================
# Thickness one
# ===========================================================================

def check_pen_vandermonde_sharpness():
    """sum_j c_j det(I_{r-1} + alpha_j X) = det X (sharpness of the ceiling)."""
    rng = Rng(101)
    for r in range(1, 7):
        alphas = list(range(r))  # pairwise distinct, zero allowed
        V = [[Fraction(a) ** k for a in alphas] for k in range(r)]
        rhs = [Fraction(1 if k == r - 1 else 0) for k in range(r)]
        c = _pen_solve_q(V, rhs)
        for k in range(r):
            assert sum(c[j] * Fraction(alphas[j]) ** k for j in range(r)) \
                == rhs[k]
        v = r - 1
        if v <= 3:
            nv = v * v
            X = _pen_sym_matrix(v, v, nv)
            total = {}
            for j in range(r):
                Mj = _pen_one_plus([[_pen_pscale(alphas[j], X[a][b])
                                     for b in range(v)] for a in range(v)],
                                   nv)
                total = _pen_padd(total, _pen_pscale(c[j], _pen_pdet(Mj, nv)))
            assert total == _pen_pdet(X, nv)
            if v >= 1:
                assert _pen_pord(total) == v
        for _ in range(3):
            Xn = _pen_rand_mat(rng, v, v)
            lhs = sum(c[j] * _pen_det_q(_pen_madd(
                _pen_eye(v), _pen_mscale(alphas[j], Xn))) for j in range(r))
            assert lhs == _pen_det_q(Xn)
    # the same identity over the field with five elements, r = 5 = |K|
    p = 5
    alphas = [0, 1, 2, 3, 4]
    V = [[pow(a, k, p) for a in alphas] for k in range(5)]
    Vinv = _pen_inv_mod(V, p)
    c = [Vinv[j][4] % p for j in range(5)]
    for k in range(5):
        assert sum(c[j] * pow(alphas[j], k, p) for j in range(5)) % p == \
            (1 if k == 4 else 0)
    for _ in range(5):
        Xn = [[rng.randrange(p) for _ in range(4)] for _ in range(4)]
        lhs = sum(c[j] * _pen_det_mod(
            [[(1 if a == b else 0) + alphas[j] * Xn[a][b] for b in range(4)]
             for a in range(4)], p) for j in range(5)) % p
        assert lhs == _pen_det_mod(Xn, p)
    return ("Vandermonde sums of r corank-zero determinants equal det X of "
            "order r-1 (r <= 6 over Q, r = 5 over F_5)")


def check_pen_corank_elimination():
    """det N(U) = sum_k w_k det(I_p + K_k U) (Lagrange elimination of corank)."""
    rng = Rng(202)
    for (s, h, m, p) in [(2, 1, 3, 2), (3, 2, 2, 3), (1, 3, 3, 3), (2, 2, 2, 2)]:
        W = s + h
        P = _pen_rand_invertible(rng, W)
        Q = _pen_rand_invertible(rng, W)
        Dz = [[1 if (i == j and i < s) else 0 for j in range(W)]
              for i in range(W)]
        N0 = _pen_mm(_pen_mm(_pen_inv_q(P), Dz), _pen_inv_q(Q))
        assert W - _pen_rank_q(N0) == h
        B = _pen_rand_mat(rng, W, m)
        C = _pen_rand_mat(rng, p, W)
        Bp = _pen_mm(P, B)
        Cp = _pen_mm(C, Q)
        lams = [k + 1 for k in range(h + 1)]
        dPQ = _pen_det_q(P) * _pen_det_q(Q)
        terms = []
        for k, lam in enumerate(lams):
            ell = Fraction(1)
            for l2, lam2 in enumerate(lams):
                if l2 != k:
                    ell *= qdiv(lam2, lam2 - lam)
            Dinv = [[(1 if i < s else qdiv(1, lam)) if i == j else 0
                     for j in range(W)] for i in range(W)]
            Kk = _pen_mm(_pen_mm(Cp, Dinv), Bp)
            wk = qdiv(ell * Fraction(lam) ** h, dPQ)
            terms.append((wk, Kk))
        for _ in range(3):
            U = [[qdiv(rng.randrange(19) - 9, 1 + rng.randrange(4))
                  for _ in range(p)] for _ in range(m)]
            lhs = _pen_det_q(_pen_madd(N0, _pen_mm(_pen_mm(B, U), C)))
            rhs = sum(wk * _pen_det_q(_pen_madd(_pen_eye(p), _pen_mm(Kk, U)))
                      for wk, Kk in terms)
            assert lhs == rhs
    return ("corank elimination: det N = sum of h+1 corank-zero determinants "
            "(Lagrange at lambda = 0 plus Sylvester), exact on random pencils")


def check_pen_minor_extraction():
    """Restriction of U to I_0 x J_0 turns det(I_p+YU) into det(I_v+Y[J0,I0]X)."""
    rng = Rng(303)
    for (p, m, v) in [(4, 5, 2), (3, 3, 3), (5, 4, 1)]:
        Y = _pen_rand_mat(rng, p, m)
        subs_m = list(itertools.combinations(range(m), v))
        subs_p = list(itertools.combinations(range(p), v))
        I0 = list(subs_m[rng.randrange(len(subs_m))])
        J0 = list(subs_p[rng.randrange(len(subs_p))])
        X = _pen_rand_mat(rng, v, v)
        U = _pen_zeros(m, p)
        for a, i in enumerate(I0):
            for b, j in enumerate(J0):
                U[i][j] = X[a][b]
        lhs = _pen_det_q(_pen_madd(_pen_eye(p), _pen_mm(Y, U)))
        rhs = _pen_det_q(_pen_madd(_pen_eye(v), _pen_mm(_pen_sub(Y, J0, I0),
                                                         X)))
        assert lhs == rhs
    # independence of the v x v minors of a generic matrix (diagonal monomials)
    for (m, p) in [(2, 3), (3, 3)]:
        nv = m * p
        U = _pen_sym_matrix(m, p, nv)
        for v in range(1, min(m, p) + 1):
            seen = set()
            for I in itertools.combinations(range(m), v):
                for J in itertools.combinations(range(p), v):
                    e = [0] * nv
                    for i, j in zip(I, J):
                        e[i * p + j] = 1
                    mono = tuple(e)
                    for I2 in itertools.combinations(range(m), v):
                        for J2 in itertools.combinations(range(p), v):
                            dm = _pen_pdet(_pen_sub(U, I2, J2), nv)
                            assert (mono in dm) == ((I2, J2) == (I, J))
                    seen.add(mono)
    return ("minor extraction and linear independence of the v x v minors "
            "via their diagonal monomials")


def check_pen_schur_reductions():
    """The two Schur-complement reductions of the induction step."""
    rng = Rng(404)
    for v in (2, 3, 4):
        for _ in range(3):
            a = 0
            while a == 0:
                a = rng.randrange(9) - 4
            a = Fraction(a)
            b = [rng.randrange(9) - 4 for _ in range(v - 1)]
            dv = [rng.randrange(9) - 4 for _ in range(v - 1)]
            M = _pen_rand_mat(rng, v - 1, v - 1)
            Xp = _pen_rand_mat(rng, v - 1, v - 1)

            def full(corner):
                return [[corner] + b] + [[dv[i]] + M[i] for i in range(v - 1)]

            def diag_with(x11):
                X = _pen_zeros(v, v)
                X[0][0] = x11
                for i in range(v - 1):
                    for j in range(v - 1):
                        X[i + 1][j + 1] = Xp[i][j]
                return X
            outer = [[qdiv(dv[i] * b[j], a) for j in range(v - 1)]
                     for i in range(v - 1)]
            # Case 1: K = [[1-a, b^T], [d, M]], X = diag(-1, X')
            K1 = full(1 - a)
            lhs = _pen_det_q(_pen_madd(_pen_eye(v), _pen_mm(K1, diag_with(-1))))
            rhs = a * _pen_det_q(_pen_madd(_pen_eye(v - 1), _pen_mm(
                _pen_madd(M, outer), Xp)))
            assert lhs == rhs
            # the term with K = I vanishes at X = diag(-1, X')
            assert _pen_det_q(_pen_madd(_pen_eye(v), diag_with(-1))) == 0
            # Case 2: K = [[a, b^T], [d, M]], coefficient of x_11
            K2 = full(a)
            vals = [_pen_det_q(_pen_madd(_pen_eye(v), _pen_mm(K2, diag_with(x))))
                    for x in (0, 1, 2)]
            assert vals[2] - vals[1] == vals[1] - vals[0]  # affine in x_11
            rhs2 = a * _pen_det_q(_pen_madd(_pen_eye(v - 1), _pen_mm(
                _pen_madd(M, _pen_mscale(-1, outer)), Xp)))
            assert vals[1] - vals[0] == rhs2
            # a term with K e_1 = 0 does not involve x_11
            K3 = [[0] + b] + [[0] + M[i] for i in range(v - 1)]
            w = [_pen_det_q(_pen_madd(_pen_eye(v), _pen_mm(K3, diag_with(x))))
                 for x in (0, 5)]
            assert w[0] == w[1]
    return ("Schur reductions of the induction (invertible and singular cases) "
            "on random rational instances")


def check_pen_not_sharp_remark():
    """For coranks (1, 0) and r = 2 the order is at most 1 (example family)."""
    # N_1 = diag(0) + u (corank 1), N_2 = 1 + 2u (corank 0); c_2 forced to 0.
    nv = 1
    u = _pen_pvar(0, nv)
    f1 = u
    f2 = _pen_padd(_pen_pconst(1, nv), _pen_pscale(2, u))
    for c1 in range(-3, 4):
        for c2 in range(-3, 4):
            F = _pen_padd(_pen_pscale(c1, f1), _pen_pscale(c2, f2))
            if F:
                assert _pen_pord(F) <= 1
    return "corank vector (1, 0) with r = 2: order at most 1 < 2"


# ===========================================================================
# Thickness two
# ===========================================================================

def check_pen_two_sharp_example():
    """f_K - f_K' = u11 det U for the explicit pair, both Kronecker orders."""
    m = p = 2
    nv = 4
    E = lambda i, j: [[1 if (a, b) == (i, j) else 0 for b in range(2)]
                      for a in range(2)]
    Z = _pen_zeros(2, 2)
    K = _pen_family_K(E(0, 0), E(0, 1), E(1, 0), Z)
    Kp = _pen_family_K(E(0, 0), E(1, 0), E(0, 1), Z)
    # as 4 x 4 matrices: K = E11+E14+E41, K' = E11+E23+E32
    K4 = [[1 if (i, j) in ((0, 0), (0, 3), (3, 0)) else 0 for j in range(4)]
          for i in range(4)]
    Kp4 = [[1 if (i, j) in ((0, 0), (1, 2), (2, 1)) else 0 for j in range(4)]
           for i in range(4)]
    assert K == K4 and Kp == Kp4
    # the perfect shuffle for m = t = 2 exchanges basis vectors 2 and 3
    sh = [0, 2, 1, 3]
    Pi = [[1 if sh[j] == i else 0 for j in range(4)] for i in range(4)]
    for M in (K, Kp):
        assert _pen_mm(Pi, M) == _pen_mm(M, Pi)
    u11, u12, u21, u22 = (_pen_pvar(i, nv) for i in range(4))
    detU = _pen_padd(_pen_pmul(u11, u22), _pen_pscale(-1, _pen_pmul(u12, u21)))
    target = _pen_pmul(u11, detU)
    for conv in ("I2U", "UI2"):
        fK = _pen_f_sym(K, m, p, conv)
        fKp = _pen_f_sym(Kp, m, p, conv)
        diff = _pen_padd(fK, _pen_pscale(-1, fKp))
        assert diff == target
        assert _pen_pord(diff) == 3
    assert target[(2, 0, 0, 1)] == 1
    # explicit determinants quoted in the text (I_2 (x) U order)
    one = _pen_pconst(1, nv)
    fK = _pen_f_sym(K, m, p, "I2U")
    assert fK == _pen_padd(_pen_padd(one, u11),
                           _pen_pscale(-1, _pen_pmul(u11, u22)))
    fKp = _pen_f_sym(Kp, m, p, "I2U")
    expect = _pen_padd(_pen_pmul(_pen_padd(one, u11),
                                 _pen_padd(one, _pen_pscale(-1, _pen_pmul(
                                     u11, u22)))),
                       _pen_pmul(u11, _pen_pmul(u12, u21)))
    assert fKp == expect
    # the cubic tr(HU(BUCU - CUBU)) equals u11 det U here (H = E11, B = E12,
    # C = E21); computed symbolically
    T = _pen_cubic_T_sym(E(0, 0), E(0, 1), E(1, 0), 2, 2)
    assert T == target
    return ("sharp pair for thickness two: det difference = u11 det U "
            "(order 3, coefficient 1, both Kronecker orders)")


def _pen_cubic_T_sym(H, B, C, m, p):
    """tr(H U (B U C U - C U B U)) as a polynomial in the m x p matrix U."""
    nv = m * p
    U = _pen_sym_matrix(m, p, nv)

    def smul(S, X):  # scalar p x m matrix S times polynomial m x p matrix X
        return _pen_scalar_times_sym(S, X, nv)

    def pmm(X, Y):
        out = []
        for i in range(len(X)):
            row = []
            for j in range(len(Y[0])):
                acc = {}
                for k in range(len(Y)):
                    if X[i][k] and Y[k][j]:
                        acc = _pen_padd(acc, _pen_pmul(X[i][k], Y[k][j]))
                row.append(acc)
            out.append(row)
        return out
    HU, BU, CU = smul(H, U), smul(B, U), smul(C, U)
    P1 = pmm(HU, pmm(BU, CU))
    P2 = pmm(HU, pmm(CU, BU))
    T = {}
    for i in range(len(P1)):
        T = _pen_padd(T, P1[i][i])
        T = _pen_padd(T, _pen_pscale(-1, P2[i][i]))
    return T


def check_pen_two_low_degrees():
    """Degree-1 and degree-2 components of f_v and the quadratic data."""
    rng = Rng(505)
    m = p = 2
    nv = 4
    for _ in range(3):
        A, B, C, D = (_pen_rand_mat(rng, p, m) for _ in range(4))
        f = _pen_f_sym(_pen_family_K(A, B, C, D), m, p, "I2U")
        S = _pen_madd(A, D)
        # degree one: tr(S U), coefficient of u_{ki} is S_{ik}
        lin = _pen_pcomp(f, 1)
        for i in range(p):
            for k in range(m):
                e = [0] * nv
                e[k * p + i] = 1
                assert lin.get(tuple(e), 0) == S[i][k]
        quad = _pen_pcomp(f, 2)
        positions = [(i, k) for i in range(p) for k in range(m)]

        def v(e):
            i, k = e
            return [[A[i][k], B[i][k]], [C[i][k], D[i][k]]]

        def q(M):
            return M[0][0] * M[1][1] - M[0][1] * M[1][0]

        def beta(M, N):
            return M[0][0] * N[1][1] + M[1][1] * N[0][0] \
                - M[0][1] * N[1][0] - M[1][0] * N[0][1]
        # e_2(SU) computed symbolically
        Ssym = _pen_scalar_times_sym(S, _pen_sym_matrix(m, p, nv), nv)
        e2S = {}
        for a, b in itertools.combinations(range(p), 2):
            e2S = _pen_padd(e2S, _pen_padd(
                _pen_pmul(Ssym[a][a], Ssym[b][b]),
                _pen_pscale(-1, _pen_pmul(Ssym[a][b], Ssym[b][a]))))
        Omega = _pen_padd(quad, _pen_pscale(-1, e2S))
        seen = {}
        for e1, e2 in itertools.combinations_with_replacement(positions, 2):
            (i, k), (i2, k2) = e1, e2
            mono = [0] * nv
            mono[k * p + i2] += 1
            mono[k2 * p + i] += 1
            mono = tuple(mono)
            assert mono not in seen
            seen[mono] = (e1, e2)
            want = q(v(e1)) if e1 == e2 else beta(v(e1), v(e2))
            assert Omega.get(mono, 0) == want
        assert len(seen) == len(_pen_monomials(nv, 2))
        assert all(mo in seen for mo in Omega)
    # the block identity for e_2 on random integer matrices
    for _ in range(4):
        X, Y, Zm, Wm = (_pen_rand_mat(rng, 3, 3) for _ in range(4))
        big = _pen_blocks(X, Y, Zm, Wm)
        lhs = _pen_ek(big, 2)
        rhs = _pen_ek(_pen_madd(X, Wm), 2) + _pen_trace(_pen_mm(X, Wm)) \
            - _pen_trace(_pen_mm(Y, Zm))
        assert lhs == rhs
        assert _pen_ek(_pen_madd(X, Wm), 2) == _pen_ek(X, 2) + _pen_ek(Wm, 2) \
            + _pen_trace(X) * _pen_trace(Wm) - _pen_trace(_pen_mm(X, Wm))
    return ("degree <= 2 components: tr(SU), e_2(SU) + Omega, Omega "
            "coefficients = polar form / determinant, pair-monomial bijection")


def _pen_monomials(nv, deg):
    out = []
    for combo in itertools.combinations_with_replacement(range(nv), deg):
        e = [0] * nv
        for i in combo:
            e[i] += 1
        out.append(tuple(e))
    return out


def check_pen_two_cubic_identity():
    """e_3 difference between a family and its transpose is tr(HU[BU,CU]U)."""
    rng = Rng(606)
    # symbolic, p = m = 2
    for _ in range(3):
        A, B, C, D = (_pen_rand_mat(rng, 2, 2) for _ in range(4))
        f1 = _pen_f_sym(_pen_family_K(A, B, C, D), 2, 2, "I2U")
        f2 = _pen_f_sym(_pen_family_K(A, C, B, D), 2, 2, "I2U")
        for deg in (0, 1, 2):
            assert _pen_pcomp(f1, deg) == _pen_pcomp(f2, deg)
        H = _pen_madd(A, _pen_mscale(-1, D))
        T = _pen_cubic_T_sym(H, B, C, 2, 2)
        d3 = _pen_padd(_pen_pcomp(f1, 3), _pen_pscale(-1, _pen_pcomp(f2, 3)))
        assert d3 == T
    # numeric, rectangular blocks
    for (p, m) in [(3, 2), (2, 3), (3, 3)]:
        for _ in range(2):
            A, B, C, D = (_pen_rand_mat(rng, p, m) for _ in range(4))
            U = _pen_rand_mat(rng, m, p)
            X = _pen_I2_kron(U)
            M1 = _pen_mm(_pen_family_K(A, B, C, D), X)
            M2 = _pen_mm(_pen_family_K(A, C, B, D), X)
            for k in (1, 2):
                assert _pen_ek(M1, k) == _pen_ek(M2, k)
            H = _pen_madd(A, _pen_mscale(-1, D))
            HU, BU, CU = _pen_mm(H, U), _pen_mm(B, U), _pen_mm(C, U)
            T = _pen_trace(_pen_mm(HU, _pen_mm(BU, CU))) \
                - _pen_trace(_pen_mm(HU, _pen_mm(CU, BU)))
            assert _pen_ek(M1, 3) - _pen_ek(M2, 3) == T
    return ("degree-3 identity e_3(v) - e_3(v^T) = tr(HU(BUCU - CUBU)) "
            "(symbolic for 2 x 2 blocks, exact numeric for rectangular)")


def check_pen_two_rank_two_test():
    """Coefficient of s1^2 s2 in T(s1 x1 y1^T + s2 x2 y2^T) is det Gamma."""
    rng = Rng(707)
    for (p, m) in [(2, 2), (3, 3), (3, 2)]:
        for _ in range(3):
            H, B, C = (_pen_rand_mat(rng, p, m) for _ in range(3))
            x1, x2 = ([rng.randrange(9) - 4 for _ in range(m)] for _ in range(2))
            y1, y2 = ([rng.randrange(9) - 4 for _ in range(p)] for _ in range(2))

            def T_at(s1, s2):
                U = [[s1 * x1[a] * y1[b] + s2 * x2[a] * y2[b] for b in range(p)]
                     for a in range(m)]
                HU, BU, CU = _pen_mm(H, U), _pen_mm(B, U), _pen_mm(C, U)
                return _pen_trace(_pen_mm(HU, _pen_mm(BU, CU))) \
                    - _pen_trace(_pen_mm(HU, _pen_mm(CU, BU)))
            c30, c03 = T_at(1, 0), T_at(0, 1)
            P1 = T_at(1, 1) - c30 - c03          # c21 + c12
            Q1 = T_at(1, 2) - c30 - 8 * c03      # 2 c21 + 4 c12
            c12 = qdiv(Q1 - 2 * P1, 2)
            c21 = P1 - c12

            def br(M, k, l):
                yk = y1 if k == 1 else y2
                xl = x1 if l == 1 else x2
                return sum(yk[i] * M[i][j] * xl[j] for i in range(p)
                           for j in range(m))
            Gam = [[br(M, 1, 1), br(M, 1, 2), br(M, 2, 1)] for M in (H, B, C)]
            assert c21 == _pen_det_q(Gam)
    return "rank-two test: [s1^2 s2] T(s1 x1 y1^T + s2 x2 y2^T) = det Gamma"


def check_pen_two_degenerate_cases():
    """If T = 0 (dim span{H,B,C} <= 2, or rank-one with a common row or column)
    then f_v = f_{v^T}; closed formulas of the rank-one cases."""
    rng = Rng(808)
    m = p = 2

    def ftr(A, B, C, D):
        f1 = _pen_f_sym(_pen_family_K(A, B, C, D), m, p, "I2U")
        f2 = _pen_f_sym(_pen_family_K(A, C, B, D), m, p, "I2U")
        return f1, f2
    cases = 0
    # span of dimension <= 2 with invertible and with singular P
    for zz in [None, (1, 2), (3, -1)]:
        H, B = _pen_rand_mat(rng, 2, 2), _pen_rand_mat(rng, 2, 2)
        D = _pen_rand_mat(rng, 2, 2)
        if zz is None:
            pi1, pi2, pi3 = 2, 3, 1          # det P = pi1 pi3 - pi2^2 != 0
        else:
            pi1, pi2, pi3 = zz[0] * zz[0], zz[0] * zz[1], zz[1] * zz[1]
        C = [[qdiv(pi1 * B[i][j] - pi2 * H[i][j], pi3) for j in range(2)]
             for i in range(2)]
        A = _pen_madd(D, H)
        assert _pen_cubic_T_sym(H, B, C, 2, 2) == {}
        f1, f2 = ftr(A, B, C, D)
        assert f1 == f2
        cases += 1
    # common column c0: H = c0 h^T, B = c0 b^T, C = c0 c^T
    for _ in range(2):
        c0 = [rng.randrange(7) - 3 for _ in range(p)]
        hv, bv, cv = ([rng.randrange(7) - 3 for _ in range(m)] for _ in range(3))
        H = [[c0[i] * hv[j] for j in range(m)] for i in range(p)]
        B = [[c0[i] * bv[j] for j in range(m)] for i in range(p)]
        C = [[c0[i] * cv[j] for j in range(m)] for i in range(p)]
        D = _pen_rand_mat(rng, p, m)
        A = _pen_madd(D, H)
        assert _pen_cubic_T_sym(H, B, C, m, p) == {}
        f1, f2 = ftr(A, B, C, D)
        assert f1 == f2
        for _ in range(2):
            U = [[qdiv(rng.randrange(11) - 5, 1 + rng.randrange(3))
                  for _ in range(p)] for _ in range(m)]
            G = _pen_madd(_pen_eye(p), _pen_mm(D, U))
            Gi = _pen_inv_q(G)
            UGc = [sum(_pen_mm(U, Gi)[a][b] * c0[b] for b in range(p))
                   for a in range(m)]
            hv_ = sum(hv[a] * UGc[a] for a in range(m))
            bv_ = sum(bv[a] * UGc[a] for a in range(m))
            cv_ = sum(cv[a] * UGc[a] for a in range(m))
            formula = _pen_det_q(G) ** 2 * ((1 + hv_) - bv_ * cv_)
            direct = _pen_det_q(_pen_madd(_pen_eye(2 * p), _pen_mm(
                _pen_family_K(A, B, C, D), _pen_I2_kron(U))))
            assert formula == direct
        cases += 1
    # common row r0: H = eta r0^T, B = b' r0^T, C = c' r0^T
    for _ in range(2):
        r0 = [rng.randrange(7) - 3 for _ in range(m)]
        eta, bq, cq = ([rng.randrange(7) - 3 for _ in range(p)] for _ in range(3))
        H = [[eta[i] * r0[j] for j in range(m)] for i in range(p)]
        B = [[bq[i] * r0[j] for j in range(m)] for i in range(p)]
        C = [[cq[i] * r0[j] for j in range(m)] for i in range(p)]
        D = _pen_rand_mat(rng, p, m)
        A = _pen_madd(D, H)
        assert _pen_cubic_T_sym(H, B, C, m, p) == {}
        f1, f2 = ftr(A, B, C, D)
        assert f1 == f2
        for _ in range(2):
            U = [[qdiv(rng.randrange(11) - 5, 1 + rng.randrange(3))
                  for _ in range(p)] for _ in range(m)]
            G = _pen_madd(_pen_eye(p), _pen_mm(D, U))
            Gi = _pen_inv_q(G)
            rUG = [sum(r0[a] * _pen_mm(U, Gi)[a][b] for a in range(m))
                   for b in range(p)]
            e_ = sum(rUG[b] * eta[b] for b in range(p))
            b_ = sum(rUG[b] * bq[b] for b in range(p))
            c_ = sum(rUG[b] * cq[b] for b in range(p))
            formula = _pen_det_q(G) ** 2 * ((1 + e_) - b_ * c_)
            direct = _pen_det_q(_pen_madd(_pen_eye(2 * p), _pen_mm(
                _pen_family_K(A, B, C, D), _pen_I2_kron(U))))
            assert formula == direct
        cases += 1
    return ("vanishing cubic forces f_v = f_{v^T} in %d explicit degenerate "
            "families; closed rank-one formulas verified" % cases)


def check_pen_two_chiral_exhaustive_f2():
    """Over F_2, for all H, B, C in F_2^{2x2} (and D = 0): the cubic
    tr(HU(BUCU - CUBU)) vanishes identically iff f_v = f_{v^T}."""
    m = p = 2
    mats = [[[(code >> (2 * a + b)) & 1 for b in range(2)] for a in range(2)]
            for code in range(16)]
    Z = _pen_zeros(2, 2)

    def red(P):
        return {k: v % 2 for k, v in P.items() if v % 2}
    vanish = 0
    for H in mats:
        for B in mats:
            for C in mats:
                T = red(_pen_cubic_T_sym(H, B, C, m, p))
                f1 = red(_pen_f_sym(_pen_family_K(H, B, C, Z), m, p, "I2U"))
                f2 = red(_pen_f_sym(_pen_family_K(H, C, B, Z), m, p, "I2U"))
                diff = red(_pen_padd(f1, _pen_pscale(-1, f2)))
                assert (not T) == (not diff)
                if T:
                    assert _pen_pord(diff) == 3 and red(_pen_pcomp(diff, 3)) == T
                else:
                    vanish += 1
    return ("characteristic 2, all 4096 triples (H, B, C): the difference "
            "f_v - f_{v^T} is zero iff its cubic vanishes, else of order 3 "
            "(%d vanishing triples)" % vanish)


def check_pen_two_slice_exhaustive_f2():
    """Over F_2, all 4096 matrices K = [[A, B], [C, 0]] with 2 x 2 blocks:
    two of them whose determinants agree in degrees <= 3 have equal
    determinants (Theorem on two pencils, exhaustively on this slice)."""
    m = p = 2
    mats = [[[(code >> (2 * a + b)) & 1 for b in range(2)] for a in range(2)]
            for code in range(16)]
    Z = _pen_zeros(2, 2)
    groups = {}
    for A in mats:
        for B in mats:
            for C in mats:
                f = _pen_f_sym(_pen_family_K(A, B, C, Z), m, p, "I2U")
                f = {k: v % 2 for k, v in f.items() if v % 2}
                low = tuple(sorted(k for k in f if sum(k) <= 3))
                full = tuple(sorted(f))
                groups.setdefault(low, set()).add(full)
    assert all(len(fulls) == 1 for fulls in groups.values())
    return ("characteristic 2, all 4096 pencils with D = 0: agreement in "
            "degrees <= 3 forces equality (%d classes)" % len(groups))


def check_pen_two_m2_algebra():
    """Identities in M_2: Cayley-Hamilton products, the anti-automorphism tau,
    the orthogonal vector omega and tau(M) = M + r(M) omega."""
    rng = Rng(909)

    def q(M):
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]

    def tr(M):
        return M[0][0] + M[1][1]

    def beta(M, N):
        return tr(M) * tr(N) - tr(_pen_mm(M, N))

    def lin(*pairs):
        out = _pen_zeros(2, 2)
        for c, M in pairs:
            out = _pen_madd(out, _pen_mscale(c, M))
        return out
    I = _pen_eye(2)
    done = 0
    while done < 6:
        X, Y = _pen_rand_mat(rng, 2, 2), _pen_rand_mat(rng, 2, 2)
        XY = _pen_mm(X, Y)
        b = beta(X, Y)
        tX, tY, qX, qY = tr(X), tr(Y), q(X), q(Y)
        assert _pen_mm(X, X) == lin((tX, X), (-qX, I))
        assert _pen_madd(XY, _pen_mm(Y, X)) == lin((tX, Y), (tY, X), (-b, I))
        assert _pen_mm(Y, X) == lin((-1, XY), (tY, X), (tX, Y), (-b, I))
        assert _pen_mm(X, XY) == lin((tX, XY), (-qX, Y))
        assert _pen_mm(XY, Y) == lin((tY, XY), (-qY, X))
        assert _pen_mm(Y, XY) == lin((qY, X), (tX * tY - b, Y), (-tX * qY, I))
        assert _pen_mm(XY, X) == lin((qX, Y), (tX * tY - b, X), (-tY * qX, I))
        assert _pen_mm(XY, XY) == lin((tX * tY - b, XY), (-qX * qY, I))
        # basis property (no common eigenvector for random X, Y)
        basis = [[M[0][0], M[0][1], M[1][0], M[1][1]] for M in (I, X, Y, XY)]
        if _pen_det_q(basis) == 0:
            continue
        # symmetric P with P X = X^T P and P Y = Y^T P: unknowns (x, y, w)
        rows = []
        for M in (X, Y):
            # (1,2) entry of P M - M^T P for P = [[x, y], [y, w]]
            rows.append([M[0][1], M[1][1] - M[0][0], -M[1][0]])
        sol = _pen_null_q(rows, 3)
        assert len(sol) == 1
        x, y, w = sol[0]
        P = [[x, y], [y, w]]
        assert _pen_det_q(P) != 0
        Pi = _pen_inv_q(P)

        def tau(M):
            return _pen_mm(_pen_mm(Pi, _pen_transpose(M)), P)
        assert tau(X) == [[Fraction(a) for a in r] for r in X]
        assert tau(Y) == [[Fraction(a) for a in r] for r in Y]
        assert tau(XY) != [[Fraction(a) for a in r] for r in XY]
        # omega spans the beta-orthogonal of span(I, X, Y)
        brow = []
        for M in (I, X, Y):
            # beta(M, N) as a linear form in N = (n11, n12, n21, n22)
            brow.append([M[1][1], -M[1][0], -M[0][1], M[0][0]])
        om = _pen_null_q(brow, 4)
        assert len(om) == 1
        omega = [[om[0][0], om[0][1]], [om[0][2], om[0][3]]]
        qo = q(omega)
        assert qo != 0 and beta(omega, omega) == 2 * qo
        for _ in range(3):
            Mr = _pen_rand_mat(rng, 2, 2)
            tM = tau(Mr)
            assert tau(tM) == [[Fraction(a) for a in r] for r in Mr]
            assert q(tM) == q(Mr)
            rM = qdiv(-beta(Mr, omega), qo)
            assert tM == _pen_madd(Mr, _pen_mscale(rM, omega))
        done += 1
    return ("M_2 algebra: product table in the basis I, X, Y, XY; tau fixes "
            "exactly span(I, X, Y); tau(M) = M + r(M) omega with q(omega) != 0")


def _pen_null_q(rows, ncols):
    """Basis of the rational null space of a matrix given by rows."""
    A = [[Fraction(x) for x in row] for row in rows]
    piv = []
    r = 0
    for c in range(ncols):
        pr = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = qdiv(1, A[r][c])
        A[r] = [x * inv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    out = []
    for f in range(ncols):
        if f in piv:
            continue
        x = [Fraction(0)] * ncols
        x[f] = Fraction(1)
        for i, c in enumerate(piv):
            x[c] = -A[i][f]
        out.append(x)
    return out


def check_pen_two_conjugation():
    """f_{g v g^{-1}} = f_v, and upper triangular families factor."""
    rng = Rng(1001)
    m = p = 2
    for _ in range(3):
        A, B, C, D = (_pen_rand_mat(rng, p, m) for _ in range(4))
        g = _pen_rand_invertible(rng, 2)
        gi = _pen_inv_q(g)
        new = [_pen_zeros(p, m) for _ in range(4)]
        for i in range(p):
            for k in range(m):
                v = [[A[i][k], B[i][k]], [C[i][k], D[i][k]]]
                w = _pen_mm(_pen_mm(g, v), gi)
                new[0][i][k], new[1][i][k] = w[0][0], w[0][1]
                new[2][i][k], new[3][i][k] = w[1][0], w[1][1]
        f1 = _pen_f_sym(_pen_family_K(A, B, C, D), m, p, "I2U")
        f2 = _pen_f_sym(_pen_family_K(*new), m, p, "I2U")
        assert f1 == f2
        # upper triangular: C = 0 gives det(I + AU) det(I + DU)
        fu = _pen_f_sym(_pen_family_K(A, B, _pen_zeros(p, m), D), m, p, "I2U")
        nv = m * p
        Us = _pen_sym_matrix(m, p, nv)
        fa = _pen_pdet(_pen_one_plus(_pen_scalar_times_sym(A, Us, nv), nv), nv)
        fd = _pen_pdet(_pen_one_plus(_pen_scalar_times_sym(D, Us, nv), nv), nv)
        assert fu == _pen_pmul(fa, fd)
    return ("simultaneous conjugation leaves det(I + K(I_2 (x) U)) unchanged; "
            "triangular families factor")


# ===========================================================================
# Sums of site-local determinants
# ===========================================================================

def check_pen_potential_inequality():
    """sum_{j>=0} (rho - j t)_+ >= rho^2/(2t), with the exact slack formula."""
    for t in range(1, 13):
        for rho in range(0, 151):
            total = sum(max(rho - j * t, 0) for j in range(rho // t + 2))
            assert 2 * t * total >= rho * rho
            q, s = divmod(rho, t)
            part = sum(rho - j * t for j in range(q + 1))
            assert 2 * t * part - rho * rho == q * t * t + s * (2 * t - s)
            assert t * (q + 1) * (q * t + 2 * s) - (q * t + s) ** 2 == \
                q * t * t + s * (2 * t - s)
    return "potential inequality 2t sum_j (rho - jt)_+ >= rho^2 (t <= 12, rho <= 150)"


def check_pen_corank_constants():
    """Arithmetic of the corank estimate and of the corollaries."""
    for d in range(1, 401):
        for t in range(1, 4):
            assert d * d * t + 2 * d * (d + 1) * t == (3 * d * d + 2 * d) * t
            assert (3 * d * d + 2 * d) * t <= 5 * d * d * t
            assert sum(s * t for s in range(d)) <= d * d * t
            assert d * (2 * d * t + 2 * d * t) == 4 * d * d * t
    assert 5 + 4 == 9 and 2 * 9 == 18 and 2 * 18 == 36
    for d in range(1, 60):
        for l in range(d + 1):
            assert 2 * 18 * l + 2 * 18 * (d - l) == 36 * d
    # normalizations, exact for d = 4^b (so that sqrt(d) = 2^b)
    for b in range(1, 9):
        d = 4 ** b
        sd = 2 ** b
        n = d * d
        for r in range(1, 12):
            lhs = qdiv(6 * r * d * sd + r - 1, n)
            assert lhs == qdiv(6 * r, sd) + qdiv(r - 1, d * d)
            assert qdiv(r - 1, d * d) <= qdiv(r, sd)
        for t in range(1, 6):
            W = n * t
            assert 6 * t ** 3 * d * sd == qdiv(6 * t * t * W, sd)
            # (E v^2)^{1/2} <= t^2 (36 d^3 t^2)^{1/2} = 6 t^3 d^{3/2}
            assert (t * t) ** 2 * 36 * d ** 3 * t * t == (6 * t ** 3 * d * sd) ** 2
    return ("constants of the corank estimate (5d^2t, 4d^2t, 9, 18, 36) and "
            "the normalizations 6r/sqrt(d) + (r-1)/d^2 and 6t^2 W/sqrt(d)")


def check_pen_maximal_minors():
    """Maximal minors of (I_n | A^T) are, up to sign, minors of A."""
    rng = Rng(1111)
    n = 3
    A = _pen_rand_mat(rng, n, n)
    At = _pen_transpose(A)
    Z = [list(_pen_eye(n)[i]) + At[i] for i in range(n)]
    for cols in itertools.combinations(range(2 * n), n):
        J = [c for c in cols if c < n]
        Kc = [c - n for c in cols if c >= n]
        val = _pen_det_q(_pen_sub(Z, range(n), cols))
        rest = [i for i in range(n) if i not in J]
        minor = _pen_det_q(_pen_sub(A, Kc, rest)) if Kc else Fraction(1)
        assert val in (minor, -minor)
    # a maximal minor of blockdiag(X, X) is a product of maximal minors
    X = _pen_rand_mat(rng, 2, 4)
    BD = [X[0] + [0] * 4, X[1] + [0] * 4, [0] * 4 + X[0], [0] * 4 + X[1]]
    for cols in itertools.combinations(range(8), 4):
        c1 = [c for c in cols if c < 4]
        c2 = [c - 4 for c in cols if c >= 4]
        val = _pen_det_q(_pen_sub(BD, range(4), cols))
        if len(c1) != 2:
            assert val == 0
        else:
            prod = _pen_det_q(_pen_sub(X, range(2), c1)) * \
                _pen_det_q(_pen_sub(X, range(2), c2))
            assert val in (prod, -prod)
    return ("chart determinants lie in the span of products of t minors "
            "(maximal minors of (I | A^T) and of block-diagonal matrices)")


def _pen_site_model(rng, d, t, p, structured):
    """Random site-local model: bases of D_i inside E^{Gamma_i}, embedded in
    E^Gamma; channel g of site i is i*2d + g, coordinate (channel, theta)."""
    n = d * d
    L = 2 * n * t
    W = n * t
    if structured:
        # site 0 holds H0^{Gamma_0} for the line H0 = span(e_1); the other
        # sites hold generic subspaces of equal dimensions
        rest = W - 2 * d
        dims = [2 * d] + [rest // (d - 1)] * (d - 1)
        for i in range(rest % (d - 1)):
            dims[1 + i] += 1
    else:
        dims = [d * t] * d
        for _ in range(4 * d):
            i, j = rng.randrange(d), rng.randrange(d)
            if i != j and dims[i] > 0 and dims[j] < 2 * d * t:
                dims[i] -= 1
                dims[j] += 1
    bases = []
    for i in range(d):
        width = 2 * d * t
        while True:
            if structured and i == 0:
                vecs = []
                for g in range(2 * d):
                    v = [0] * width
                    v[g * t] = 1
                    vecs.append(v)
            else:
                vecs = [[rng.randrange(p) for _ in range(width)]
                        for _ in range(dims[i])]
            if _pen_rank_mod(vecs, width, p) == dims[i]:
                break
        full = []
        for v in vecs:
            x = [0] * L
            x[i * width:(i + 1) * width] = v
            full.append(x)
        bases.append(full)
    return dims, bases


def _pen_apply_row(y, x, t):
    """y x = sum_gamma y_gamma x_gamma in E = F_p^t."""
    out = [0] * t
    for g, yg in enumerate(y):
        if yg:
            base = g * t
            for th in range(t):
                out[th] += yg * x[base + th]
    return out


def _pen_inter_dim(Dbasis, i, d, t, Hbasis, p):
    """dim(D_i cap H^{Gamma_i}) for H given by a basis of vectors in F_p^t."""
    if not Dbasis:
        return 0
    ann = _pen_null_mod(Hbasis, t, p) if Hbasis else \
        [[1 if a == b else 0 for b in range(t)] for a in range(t)]
    if not ann:
        return len(Dbasis)
    rows = []
    for g in range(i * 2 * d, (i + 1) * 2 * d):
        for f in ann:
            rows.append([sum(f[th] * x[g * t + th] for th in range(t)) % p
                         for x in Dbasis])
    return len(Dbasis) - _pen_rank_mod(rows, len(Dbasis), p)


def _pen_kernel_sequence(T, bases, ys, t, p):
    """Bases of R_k(T) and H_k(T) for k = 0..len(ys)."""
    R = [x for i in T for x in bases[i]]
    Rs, Hs = [R], [None]
    for y in ys:
        imgs = [_pen_apply_row(y, x, t) for x in R]
        if R:
            Hrref, _ = _pen_rref_mod(imgs, t, p)
            null = _pen_null_mod(_pen_transpose(imgs), len(R), p)
        else:
            Hrref, null = [], []
        newR = []
        for lam in null:
            v = [0] * len(R[0])
            for c, x in zip(lam, R):
                if c:
                    v = [(a + c * b) % p for a, b in zip(v, x)]
            newR.append(v)
        R = newR
        Rs.append(R)
        Hs.append(Hrref)
    return Rs, Hs


def check_pen_kernel_sequence_instances():
    """Lemmas on R_k, H_k, the potential and the internal corank, on random
    site-local models over F_p with random rows (exact modular arithmetic)."""
    p = _PEN_PRIME
    rng = Rng(1212)
    count = 0
    for (d, t, structured) in [(2, 1, False), (2, 2, False), (2, 2, True),
                               (2, 3, False), (3, 1, False), (3, 2, True),
                               (4, 1, False), (4, 2, True)]:
        n = d * d
        nch = 2 * n
        W = n * t
        dims, bases = _pen_site_model(rng, d, t, p, structured)
        assert sum(dims) == W
        allD = [x for i in range(d) for x in bases[i]]
        # the determinant is nonzero at a random frame, so balance holds
        Zr = [[rng.randrange(p) for _ in range(n)] for _ in range(nch)]
        Mz = [[sum(Zr[g][o] * x[g * t + th] for g in range(nch)) % p
               for x in allD] for o in range(n) for th in range(t)]
        assert _pen_det_mod(Mz, p) != 0
        ys = [[rng.randrange(p) for _ in range(nch)] for _ in range(nch)]
        Eb = [[1 if a == b else 0 for b in range(t)] for a in range(t)]
        seq = {}
        for size in range(d + 1):
            for T in itertools.combinations(range(d), size):
                Rs, Hs = _pen_kernel_sequence(T, bases, ys, t, p)
                rho = [len(R) for R in Rs]
                assert rho[nch] == 0
                for k in range(1, nch + 1):
                    Hrref = Hs[k]
                    assert len(Hrref) == rho[k - 1] - rho[k] <= t
                    piv = _pen_rref_mod(Hrref, t, p)[1] if Hrref else []
                    for x in Rs[k]:
                        for g in range(nch):
                            comp = x[g * t:(g + 1) * t]
                            assert _pen_in_span_mod(Hrref, piv, comp, p)
                    if k < nch:
                        for h in Hs[k + 1]:
                            assert _pen_in_span_mod(Hrref, piv, h, p)
                seq[T] = (rho, Hs)

        def Hbasis(T, j):
            return Eb if j <= 0 else seq[T][1][j]

        inter_cache = {}

        def inter(i, H):
            key = (i, tuple(tuple(row) for row in H))
            if key not in inter_cache:
                inter_cache[key] = _pen_inter_dim(bases[i], i, d, t, H, p)
            return inter_cache[key]

        g_cache = {}

        def g_i(i, T):
            if (i, T) not in g_cache:
                l = len(T)
                g_cache[(i, T)] = sum(inter(i, Hbasis(T, j)) - d * len(Hbasis(T, j))
                                      for j in range(d * l + 1, nch + 1))
            return g_cache[(i, T)]

        def Phi(T):
            l = len(T)
            return sum(seq[T][0][k] for k in range(d * l, nch + 1))
        for T in seq:
            assert sum(g_i(i, T) for i in range(d)) <= 0
            for i in range(d):
                if i in T:
                    continue
                Ti = tuple(sorted(T + (i,)))
                for k in range(nch + 1):
                    diff = seq[Ti][0][k] - seq[T][0][k]
                    bound = inter(i, Hbasis(T, k - 2 * d))
                    assert 0 <= diff <= bound
                assert Phi(Ti) - Phi(T) <= 5 * d * d * t + g_i(i, T)
                count += 1
        for T in seq:
            for T2 in seq:
                if len(T) == len(T2) and len(set(T) & set(T2)) == len(T) - 1:
                    for i in range(d):
                        assert abs(g_i(i, T) - g_i(i, T2)) <= 4 * d * d * t
        # internal corank of a random internal frame splits as in the proof
        for size in range(d + 1):
            for S in itertools.combinations(range(d), size):
                Sc = tuple(i for i in range(d) if i not in S)
                side = {i: (i in S) for i in range(d)}
                Zs = [[(rng.randrange(p) if side[g // (2 * d)] == side[o // d]
                        else 0) for o in range(n)] for g in range(nch)]
                Ms = [[sum(Zs[g][o] * x[g * t + th] for g in range(nch)) % p
                       for x in allD] for o in range(n) for th in range(t)]
                corank = W - _pen_rank_mod(Ms, W, p)
                l = len(S)
                assert corank == seq[S][0][d * l] + seq[Sc][0][d * (d - l)]
                assert corank * corank <= 36 * d ** 3 * t * t
        # chart factorization M(B; C) = (B^T (x) I_t) M(Z(C B^{-1}))
        Bm = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        while _pen_det_mod(Bm, p) == 0:
            Bm = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        Cm = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]

        def frame(top, bottom):
            # channel i*2d + s (s < d) is gamma_o for o = i*d + s;
            # channel i*2d + d + s is the row slot kappa = i*d + s
            Z = [[0] * n for _ in range(nch)]
            for i in range(d):
                for s in range(d):
                    for o in range(n):
                        Z[i * 2 * d + s][o] = top[i * d + s][o]
                        Z[i * 2 * d + d + s][o] = bottom[i * d + s][o]
            return Z

        def Mmat(Z):
            return [[sum(Z[g][o] * x[g * t + th] for g in range(nch)) % p
                     for x in allD] for o in range(n) for th in range(t)]
        Binv = _pen_inv_mod(Bm, p)
        Achart = [[sum(Cm[a][k] * Binv[k][b] for k in range(n)) % p
                   for b in range(n)] for a in range(n)]
        lhs = Mmat(frame(Bm, Cm))
        chart = Mmat(frame(_pen_eye(n), Achart))
        BtI = [[(Bm[o2][o] if th == th2 else 0) for o2 in range(n)
                for th2 in range(t)] for o in range(n) for th in range(t)]
        rhs = [[sum(BtI[r][k] * chart[k][c] for k in range(W)) % p
                for c in range(W)] for r in range(W)]
        assert lhs == rhs
    return ("kernel sequences on %d site additions: channel lemma, monotonicity, "
            "site-addition bound, potential steps, exchange bound, corank "
            "splitting and chart factorization" % count)


def check_pen_compression_sanity():
    """h <= order along a random direction <= h t^2 for random pencils."""
    p = _PEN_PRIME
    rng = Rng(1313)
    for (Wsz, h, t, m, q) in [(6, 1, 1, 2, 2), (6, 2, 2, 2, 2), (8, 3, 2, 2, 3),
                              (9, 2, 3, 2, 2)]:
        s = Wsz - h
        P = [[rng.randrange(p) for _ in range(Wsz)] for _ in range(s)]
        Q = [[rng.randrange(p) for _ in range(Wsz)] for _ in range(s)]
        N0 = [[sum(P[k][i] * Q[k][j] for k in range(s)) % p
               for j in range(Wsz)] for i in range(Wsz)]
        assert Wsz - _pen_rank_mod(N0, Wsz, p) == h
        B = [[rng.randrange(p) for _ in range(m * t)] for _ in range(Wsz)]
        C = [[rng.randrange(p) for _ in range(Wsz)] for _ in range(q * t)]
        Y0 = [[rng.randrange(p) for _ in range(q)] for _ in range(m)]
        YI = [[(Y0[a // t][b // t] if a % t == b % t else 0)
               for b in range(q * t)] for a in range(m * t)]
        R = [[sum(B[i][k] * sum(YI[k][l] * C[l][j] for l in range(q * t))
                  for k in range(m * t)) % p for j in range(Wsz)]
             for i in range(Wsz)]
        pts = list(range(1, Wsz + 2))
        vals = [_pen_det_mod([[(N0[i][j] + z * R[i][j]) % p for j in range(Wsz)]
                              for i in range(Wsz)], p) for z in pts]
        # interpolate the polynomial g(z) of degree <= Wsz
        Vm = [[pow(z, k, p) for k in range(Wsz + 1)] for z in pts]
        Vi = _pen_inv_mod(Vm, p)
        coeffs = [sum(Vi[k][j] * vals[j] for j in range(Wsz + 1)) % p
                  for k in range(Wsz + 1)]
        order = next(k for k in range(Wsz + 1) if coeffs[k] != 0)
        assert h <= order <= h * t * t
    return "compression sanity: corank h <= order <= h t^2 on random pencils"


#=============================================================================
# Part II Frobenius residues and Cartier contraction
#=============================================================================

# ----------------------------------------------------------------------------
# Polynomials over GF(2): sets of exponent tuples.
# ----------------------------------------------------------------------------

def fr_g2_mul(p, q):
    out = set()
    for a in p:
        for b in q:
            t = tuple(x + y for x, y in zip(a, b))
            if t in out:
                out.remove(t)
            else:
                out.add(t)
    return out


def fr_g2_pow(p, k, nvar):
    r = {tuple([0] * nvar)}
    for _ in range(k):
        r = fr_g2_mul(r, p)
    return r


def fr_g2_minor(rows, cols, k):
    """Determinant (over GF(2)) of the k x k generic matrix on the given rows and columns."""
    out = set()
    for perm in itertools.permutations(cols):
        e = [0] * (k * k)
        for r, c in zip(rows, perm):
            e[r * k + c] += 1
        out ^= {tuple(e)}
    return out


def fr_random_minor(rng, k):
    size = rng.randrange(k + 1)
    rows = sorted(itertools.islice(fr_shuffled(rng, list(range(k))), size))
    cols = sorted(itertools.islice(fr_shuffled(rng, list(range(k))), size))
    if size == 0:
        return {tuple([0] * (k * k))}
    return fr_g2_minor(rows, cols, k)


def fr_shuffled(rng, xs):
    xs = list(xs)
    for i in range(len(xs) - 1, 0, -1):
        j = rng.randrange(i + 1)
        xs[i], xs[j] = xs[j], xs[i]
    return xs


def fr_line_degree(poly, k):
    """z-degree of poly(A + z x y^T) over GF(2), with x, y, z indeterminates."""
    nv = k * k + 2 * k + 1
    entries = []
    for i in range(k):
        for j in range(k):
            a = [0] * nv
            a[i * k + j] = 1
            b = [0] * nv
            b[k * k + i] = 1
            b[k * k + k + j] = 1
            b[nv - 1] = 1
            entries.append({tuple(a), tuple(b)})
    total = set()
    cache = {}
    for mon in poly:
        term = {tuple([0] * nv)}
        for idx, ex in enumerate(mon):
            if ex:
                if (idx, ex) not in cache:
                    cache[(idx, ex)] = fr_g2_pow(entries[idx], ex, nv)
                term = fr_g2_mul(term, cache[(idx, ex)])
        total ^= term
    if not total:
        return -1
    return max(t[nv - 1] for t in total)


def check_fr_lucas():
    for r in range(128):
        for k in range(128):
            assert (math.comb(r, k) % 2 == 1) == ((k & r) == k)
    for r in range(64):
        assert fr_g2_pow({(0,), (1,)}, r, 1) == {(k,) for k in range(r + 1) if (k & r) == k}
    return "Lucas: binom(r,k) is odd iff k is digitwise below r (r,k<128); (1+X)^r over GF(2)"


# ----------------------------------------------------------------------------
# Rank-one line lemma
# ----------------------------------------------------------------------------

def fr_chain_cover(M, k):
    """Minimum chain cover (Dilworth, via bipartite matching) of the multiset M of positions."""
    elems = []
    for idx, m in enumerate(M):
        elems.extend([(idx // k, idx % k)] * m)
    ne = len(elems)
    succ = [[v for v in range(ne) if elems[u][0] < elems[v][0] and elems[u][1] < elems[v][1]]
            for u in range(ne)]
    match_r = [-1] * ne

    def augment(u, seen):
        for v in succ[u]:
            if not seen[v]:
                seen[v] = True
                if match_r[v] < 0 or augment(match_r[v], seen):
                    match_r[v] = u
                    return True
        return False

    for u in range(ne):
        augment(u, [False] * ne)
    nxt = [-1] * ne
    for v in range(ne):
        if match_r[v] >= 0:
            nxt[match_r[v]] = v
    has_pred = [False] * ne
    for u in range(ne):
        if nxt[u] >= 0:
            has_pred[nxt[u]] = True
    chains = []
    for u in range(ne):
        if not has_pred[u]:
            ch = []
            w = u
            while w >= 0:
                ch.append(elems[w])
                w = nxt[w]
            chains.append(ch)
    return chains


def fr_max_antichain_mass(M, k):
    pos = [(i, j) for i in range(k) for j in range(k)]
    best = 0
    for mask in range(1 << (k * k)):
        sel = [pos[t] for t in range(k * k) if mask >> t & 1]
        ok = all(not ((p[0] < q[0] and p[1] < q[1]) or (p[0] > q[0] and p[1] > q[1]))
                 for p, q in itertools.combinations(sel, 2))
        if ok:
            best = max(best, sum(M[p[0] * k + p[1]] for p in sel))
    return best


def check_fr_line_lemma():
    zero2 = (0, 0, 0, 0)
    det2 = {(1, 0, 0, 1), (0, 1, 1, 0)}
    assert fr_line_degree(det2, 2) == 1
    assert fr_line_degree({(1, 0, 0, 1)}, 2) == 2
    assert fr_line_degree({(0, 1, 1, 0)}, 2) == 2
    assert fr_line_degree({zero2}, 2) == 0
    rng = Rng(11)
    # forward direction on 3 x 3: products of at most ell minors have line degree <= ell
    for _ in range(12):
        ell = 1 + rng.randrange(3)
        poly = set()
        for _ in range(1 + rng.randrange(3)):
            prod = {tuple([0] * 9)}
            for _ in range(rng.randrange(ell + 1)):
                prod = fr_g2_mul(prod, fr_random_minor(rng, 3))
            poly ^= prod
        assert fr_line_degree(poly, 3) <= ell
    # reverse direction: the Dilworth descent of the proof, run on random elements of Pi_ell
    runs = 0
    for _ in range(40):
        ell = 1 + rng.randrange(3)
        poly = set()
        for _ in range(1 + rng.randrange(4)):
            prod = {tuple([0] * 9)}
            for _ in range(rng.randrange(ell + 1)):
                prod = fr_g2_mul(prod, fr_random_minor(rng, 3))
            poly ^= prod
        P = set(poly)
        while P:
            M = max(P)
            chains = fr_chain_cover(M, 3)
            assert len(chains) <= ell
            assert len(chains) == fr_max_antichain_mass(M, 3)
            prod = {tuple([0] * 9)}
            for ch in chains:
                prod = fr_g2_mul(prod, fr_g2_minor([p[0] for p in ch], [p[1] for p in ch], 3))
            assert max(prod) == M
            P ^= prod
            runs += 1
    return "rank-one line lemma: forward bound and Dilworth descent on random elements of Pi_l (3x3, %d steps)" % runs


def check_fr_antichain_lexleast():
    groups = {}
    for ent in itertools.product(range(3), repeat=9):
        rs = tuple(sum(ent[3 * i:3 * i + 3]) for i in range(3))
        cs = tuple(sum(ent[j::3]) for j in range(3))
        if max(rs) <= 2 and max(cs) <= 2:
            groups.setdefault((rs, cs), []).append(ent)
    tested = 0
    for key, mats in groups.items():
        least = min(mats)
        for U in mats:
            sup = [(t // 3, t % 3) for t in range(9) if U[t]]
            anti = all(not ((p[0] < q[0] and p[1] < q[1]) or (p[0] > q[0] and p[1] > q[1]))
                       for p, q in itertools.combinations(sup, 2))
            if anti:
                assert U == least
                tested += 1
    return "antichain claim: every antichain-supported 3x3 matrix is the unique lex-least one with its margins (%d cases)" % tested


# ----------------------------------------------------------------------------
# Frobenius residues
# ----------------------------------------------------------------------------

def fr_residues(G, Q):
    H = {}
    for mon in G:
        R = tuple(e % Q for e in mon)
        H.setdefault(R, set()).symmetric_difference_update({tuple(e // Q for e in mon)})
    return {R: h for R, h in H.items() if h}


def fr_maximal(H):
    out = []
    for R in H:
        if not any(R2 != R and all((r & r2) == r for r, r2 in zip(R, R2)) for R2 in H):
            out.append(R)
    return out


def fr_hasse(G, R):
    out = set()
    for M in G:
        if all((r & m) == r for r, m in zip(R, M)):
            out ^= {tuple(m - r for m, r in zip(M, R))}
    return out


def fr_vs(poly, crossing):
    return min(sum(m[t] for t in crossing) for m in poly)


def check_fr_residues():
    k = 2
    a11, a12, a21, a22 = ({(1, 0, 0, 0)}, {(0, 1, 0, 0)}, {(0, 0, 1, 0)}, {(0, 0, 0, 1)})
    det2 = {(1, 0, 0, 1), (0, 1, 1, 0)}
    G1 = fr_g2_mul(fr_g2_mul(a11, a22), det2)
    H1 = fr_residues(G1, 2)
    assert set(H1) == {(0, 0, 0, 0), (1, 1, 1, 1)}
    assert H1[(0, 0, 0, 0)] == {(1, 0, 0, 1)} and H1[(1, 1, 1, 1)] == {(0, 0, 0, 0)}
    assert fr_maximal(H1) == [(1, 1, 1, 1)]
    assert fr_line_degree(H1[(0, 0, 0, 0)], k) == 2 and fr_line_degree(G1, k) == 3
    G2 = fr_g2_pow(a11, 2, 4) ^ fr_g2_pow(a12, 3, 4)
    H2 = fr_residues(G2, 2)
    assert set(H2) == {(0, 0, 0, 0), (0, 1, 0, 0)} and fr_maximal(H2) == [(0, 1, 0, 0)]
    assert H2[(0, 1, 0, 0)] == {(0, 1, 0, 0)}
    assert all(m[1] > 0 for m in H2[(0, 1, 0, 0)])   # vanishes at the identity matrix
    assert any(m[1] == 0 and m[2] == 0 for m in G2)    # G2 does not
    # random elements: Hasse coefficient, membership, order inequality, residue mass
    rng = Rng(5)
    gens = [{(0, 0, 0, 0)}, a11, a12, a21, a22, det2]
    crossing = [1, 2]   # sites {row 1, col 1} and {row 2, col 2}; S = first site
    count = 0
    for _ in range(60):
        Q = 2 if rng.randrange(2) else 4
        s = 1 + rng.randrange(3)
        G = set()
        t = 0
        for _ in range(1 + rng.randrange(3)):
            Ls = []
            for _ in range(s):
                L = set()
                for g in gens:
                    if rng.randrange(2):
                        L ^= g
                Ls.append(L)
            exps = [rng.randrange(4) for _ in range(s)]
            t = max(t, sum(exps))
            term = {(0, 0, 0, 0)}
            for L, e in zip(Ls, exps):
                term = fr_g2_mul(term, fr_g2_pow(L, e, 4))
            G ^= term
        if not G or t == 0:
            continue
        H = fr_residues(G, Q)
        for R in H:
            assert sum(R) <= 2 * s * (Q - 1)
        for R in fr_maximal(H):
            assert fr_hasse(G, R) == {tuple(Q * e for e in h) for h in H[R]}
            assert fr_line_degree(H[R], k) <= t // Q
            assert fr_vs(G, crossing) <= sum(R[c] for c in crossing) + Q * fr_vs(H[R], crossing)
            count += 1
    return "maximal residues: Hasse coefficient = H_R^Q, line degree <= t/Q, order inequality, mass <= ns(Q-1) (%d residues)" % count


# ----------------------------------------------------------------------------
# Bisections and thickness one
# ----------------------------------------------------------------------------

def check_fr_bisection_moments():
    for d in (4, 6, 8, 10):
        sep = 2 * math.comb(d - 2, d // 2 - 1)
        assert qdiv(sep, math.comb(d, d // 2)) == qdiv(d, 2 * (d - 1))
        both = math.comb(d - 2, d // 2 - 2)
        assert qdiv(both, math.comb(d, d // 2)) == qdiv(d - 2, 4 * (d - 1))
    rng = Rng(3)
    for d in (4, 6, 8):
        bis = list(itertools.combinations(range(d), d // 2))
        for _ in range(25):
            w = [rng.randrange(2 * d + 1) - d for _ in range(d - 1)]
            w.append(-sum(w))
            if abs(w[-1]) > d:
                continue
            ev2 = qdiv(sum(sum(w[x] for x in S) ** 2 for S in bis), len(bis))
            assert ev2 == qdiv(d, 4 * (d - 1)) * sum(y * y for y in w)
        w = [d] * (d // 2) + [-d] * (d // 2)
        ev2 = qdiv(sum(sum(w[x] for x in S) ** 2 for S in bis), len(bis))
        n = d * d
        assert ev2 == qdiv(n * n, 4 * (d - 1))
        ev = qdiv(sum(abs(sum(w[x] for x in S)) for S in bis), len(bis))
        assert ev * ev <= qdiv(n * n, 4 * (d - 1))
    # crossing order of one minor equals |r_S - c_S| (sites with m slots of each kind)
    for d, m in ((2, 2), (4, 1), (2, 3)):
        nn = d * m
        bis = list(itertools.combinations(range(d), d // 2))
        for size in range(nn + 1):
            for I in itertools.combinations(range(nn), size):
                J = tuple(sorted(fr_shuffled(rng, range(nn))[:size]))
                for S in bis:
                    best = min(sum((r // m in S) != (c // m in S) for r, c in zip(I, p))
                               for p in itertools.permutations(J))
                    rs = sum(r // m in S for r in I)
                    cs = sum(c // m in S for c in J)
                    assert best == abs(rs - cs)
    return "bisections: crossing probability d/(2(d-1)), second moment d/(4(d-1)) sum w^2, minor order |r_S-c_S|"


# ----------------------------------------------------------------------------
# Thin estimate: combinatorics of splits, chains and counting
# ----------------------------------------------------------------------------

def fr_random_standard(rng, u, n):
    rows = []
    prev = None
    for _ in range(u):
        cand = sorted(fr_shuffled(rng, range(1, 2 * n + 1))[:n])
        row = cand if prev is None else [max(x, y) for x, y in zip(prev, cand)]
        rows.append(row)
        prev = row
    return rows


def fr_intervals(T, lo, hi):
    """Intervals of the block of ranks lo..hi-1 (0-based) of the standard tableau T."""
    u = len(T)
    parts = [[0]]
    for s in range(u - 1):
        if T[s][hi - 1] <= T[s + 1][lo]:
            parts.append([s + 1])
        else:
            parts[-1].append(s + 1)
    return parts


def check_fr_splits_and_chains():
    rng = Rng(21)
    for _ in range(150):
        u = 2 + rng.randrange(5)
        n = 8 if rng.randrange(2) else 16
        T = fr_random_standard(rng, u, n)
        for s in range(u):
            assert all(T[s][i] < T[s][i + 1] for i in range(n - 1))
        for s in range(u - 1):
            assert all(T[s][i] <= T[s + 1][i] for i in range(n))
        lo = rng.randrange(n)
        hi = lo + 1 + rng.randrange(n - lo)
        lo2 = lo + rng.randrange(hi - lo)
        hi2 = lo2 + 1 + rng.randrange(hi - lo2)
        for s in range(u - 1):
            if T[s][hi - 1] <= T[s + 1][lo]:
                assert T[s][hi2 - 1] <= T[s + 1][lo2]
            else:
                sp = (T[s][hi - 1] - T[s][lo]) + (T[s + 1][hi - 1] - T[s + 1][lo])
                assert all(0 <= T[s + 1][i] - T[s][i] <= sp for i in range(lo, hi))
        B = [2, 4, 8][rng.randrange(3)]
        for s in range(u):
            assert sum(T[s][j + B - 1] - T[s][j] for j in range(0, n, B)) < 2 * n
        # signed chains of the construction
        eps = {lbl: rng.randrange(2) for lbl in range(1, 2 * n + 1)}
        sign = [[None] * n for _ in range(u)]
        for j in range(0, n, B):
            for part in fr_intervals(T, j, j + B):
                pos = set(fr_shuffled(rng, range(j, j + B))[:B // 2])
                for s in part:
                    for i in range(j, j + B):
                        sign[s][i] = 1 if i in pos else 0
        chains = [[(0, i)] for i in range(n)]
        for s in range(u - 1):
            nxt_of = {}
            for j in range(0, n, B):
                split = T[s][j + B - 1] <= T[s + 1][j]
                if not split:
                    for i in range(j, j + B):
                        nxt_of[i] = i
                else:
                    for sg in (0, 1):
                        src = [i for i in range(j, j + B) if sign[s][i] == sg]
                        dst = fr_shuffled(rng, [i for i in range(j, j + B) if sign[s + 1][i] == sg])
                        assert len(src) == len(dst) == B // 2
                        for a, b in zip(src, dst):
                            nxt_of[a] = b
            for ch in chains:
                ch.append((s + 1, nxt_of[ch[-1][1]]))
        disagree = sum(eps[T[s][i]] != sign[s][i] for s in range(u) for i in range(n))
        crossing = 0
        positive = 0
        for ch in chains:
            labels = [T[s][i] for s, i in ch]
            assert all(labels[t] <= labels[t + 1] for t in range(u - 1))
            sg = {sign[s][i] for s, i in ch}
            assert len(sg) == 1
            sg = sg.pop()
            positive += sg
            crossing += sum(eps[T[s][i]] != sg for s, i in ch)
        assert positive == n // 2 and crossing == disagree
        assert sorted(i for ch in chains for s, i in ch if s == u - 1) == list(range(n))
    return "splits refine, displacement bound, span sum < 2n, signed chains are monotone and balanced"


def fr_log_ratio_ok(m, num, den):
    """Checks m <= sum log2(num_s/den_s), i.e. 2^m * prod den <= prod num (exact integers)."""
    return (1 << m) * math.prod(den) <= math.prod(num)


def check_fr_marking_entropy():
    cnt = 0
    for w in range(1, 15):
        for cuts in itertools.product((0, 1), repeat=w - 1):
            parts = []
            size = 1
            for c in cuts:
                if c:
                    parts.append(size)
                    size = 1
                else:
                    size += 1
            parts.append(size)
            mid = (w + 1) // 2
            acc = 0
            for p in parts:
                if acc < mid <= acc + p:
                    pstar = p
                acc += p
            mx = max(parts)
            assert w - pstar <= 2 * (w - mx)
            assert (1 << (w - mx)) * math.prod(p ** p for p in parts) <= w ** w
            cnt += 1
    rng = Rng(8)
    for _ in range(40):
        u = 2 + rng.randrange(7)
        n = 16
        T = fr_random_standard(rng, u, n)
        sizes = [16, 4, 1]
        for i in range(n):
            P = [fr_intervals(T, (i // b) * b, (i // b) * b + b) for b in sizes]
            P.append([[s] for s in range(u)])
            for lev in range(len(P) - 1):
                marked = 0
                for part in P[lev]:
                    smid = part[(len(part) + 1) // 2 - 1]
                    sub = [q for q in P[lev + 1] if smid in q][0]
                    assert set(sub) <= set(part)
                    marked += len(part) - len(sub)
                big = [len([q for q in P[lev] if s in q][0]) for s in range(u)]
                small = [len([q for q in P[lev + 1] if s in q][0]) for s in range(u)]
                assert fr_log_ratio_ok(marked, [x * x for x in big], [y * y for y in small])
        for lev in range(2):
            B, b = sizes[lev], sizes[lev + 1]
            disp = 0
            for j in range(0, n, B):
                for part in fr_intervals(T, j, j + B):
                    smid = part[(len(part) + 1) // 2 - 1]
                    for i in range(j, j + B):
                        jj = (i // b) * b
                        sub = [q for q in fr_intervals(T, jj, jj + b) if smid in q][0]
                        for s in part:
                            if s in sub:
                                disp += abs(T[s][i] - T[smid][i])
            assert disp <= 4 * n * b * u * u
        for h in (4, 8, 16):
            for w in (1, 2):
                for s in range(u):
                    near = sum(1 for lbl in T[s] if any(abs(2 * lbl - 1 - 2 * q * h) < 2 * w
                                                        for q in range(1, 2 * n // h)))
                    assert near <= 4 * n * w // h
    return "marking: w - w* <= 2(w - max) <= 2 sum w_j log(w/w_j) (%d compositions), telescoping, displacement, boundaries" % cnt


def fr_ilog2(x):
    return x.bit_length() - 1


def check_fr_thin_parameters():
    us = list(range(1, 41)) + [1 << e for e in range(6, 21)]
    main = 0
    for a in range(1, 401):
        lgL = max(1, (max(2, a) - 1).bit_length())
        L = 1 << lgL
        assert L >= max(2, a) and L // 2 < max(2, a) and L <= 2 * a
        for u in us:
            j = (u * L ** 4 - 1).bit_length()
            J = 1 << j
            assert J >= u * L ** 4 and J < 2 * u * L ** 4
            assert J < (2 * a * u) ** 5
            if a < 4 * j + 4:
                assert (1 << a) < (2 * a * u) ** 24
                continue
            main += 1
            retained = [k for k in range(0, 2 * a // j + 2)
                        if 2 * a - k * j >= a + 1 + 2 * lgL and 2 * a - (k + 1) * j >= 0]
            assert all(k in retained for k in range(0, a // (2 * j) + 1))
            assert 2 * j * len(retained) >= a
            for k in retained:
                lgB = 2 * a - k * j
                assert lgB - 2 * lgL >= a + 1 and lgB - 3 * lgL >= 0
    assert 1 + 16 <= 2 * 9 and 9 + 20 == 29
    return "thin estimate parameters: J<(2au)^5, trivial range a<24 log(2au), retained levels >= a/(2 log J) (%d main cases)" % main


def check_fr_main_constants():
    assert 4 * 29 == 116 and 116 + 1 == 117 and 117 * 49 == 5733
    assert 29 * 2 * 4 == 232 and 232 + 1 == 233
    for a in range(1, 25):
        for s in range(1, 25):
            for t in range(1, 161):
                if t < a * s:
                    assert 2 * a * t < (2 * a * s) ** 2
                    continue
                Q = 1
                while 2 * Q * a * s <= t:
                    Q *= 2
                assert a * s * Q <= t < 2 * a * s * Q
                u = t // Q
                assert u >= 1 and Q * u <= t and 2 * a * u < 4 * a * a * s <= (2 * a * s) ** 2
                assert s * Q * a <= t
    for a in range(1, 21):
        assert 4 ** a >= a
        for q in range(1, 31):
            assert 6 * a * q <= (2 * a * (q + 1)) ** 2
            for t in range(q, 121):
                M = 1
                while 2 * M * q <= t:
                    M *= 2
                assert q * M <= t < 2 * q * M
                u = (t + q * M) // M
                assert 1 <= u < 3 * q and M * u <= 2 * t and q * (M - 1) <= t
    for k in range(1, 1001):
        assert 2 ** k >= k + 1
    for jj in range(0, 40):
        assert 1 + 5 * jj + 2 ** jj < 7 * 2 ** jj
    for a in range(1, 3000):
        r = 0
        while (r + 1) ** 5 <= a:
            r += 1
        assert r ** 5 <= a < (r + 1) ** 5
    return "constants: 29, 117 = 4*29+1, 233 = 29*2*4+1, 5733 = 117*49, and the inequalities used for them"


# ----------------------------------------------------------------------------
# Standard tableaux: the surviving monomial
# ----------------------------------------------------------------------------

def fr_zpoly_add(p, q, c=1):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, 0) + c * v
        if out[k] == 0:
            del out[k]
    return out


def fr_zpoly_mul(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            t = tuple(i + j for i, j in zip(a, b))
            out[t] = out.get(t, 0) + x * y
            if out[t] == 0:
                del out[t]
    return out


def fr_perm_sign(p):
    sgn = 1
    p = list(p)
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]
            p[i], p[j] = p[j], p[i]
            sgn = -sgn
    return sgn


def fr_maxminor(rows, n, nv):
    out = {}
    for perm in itertools.permutations(range(n)):
        e = [0] * nv
        for k, c in enumerate(perm):
            e[(rows[k] - 1) * n + c] += 1
        out[tuple(e)] = fr_perm_sign(perm)
    return out


def fr_standard_tableaux(n, u):
    rows = list(itertools.combinations(range(1, 2 * n + 1), n))
    out = []

    def rec(prefix):
        if len(prefix) == u:
            out.append(tuple(prefix))
            return
        for r in rows:
            if not prefix or all(x <= y for x, y in zip(prefix[-1], r)):
                rec(prefix + [r])

    rec([])
    return out


def check_fr_tableau_forcing():
    rng = Rng(17)
    total = 0
    for n, u in ((2, 3), (3, 2), (2, 2)):
        nv = 2 * n * n
        tabs = fr_standard_tableaux(n, u)
        for _ in range(6):
            chosen = [tabs[rng.randrange(len(tabs))] for _ in range(4)]
            coef = {}
            for T in chosen:
                coef[T] = coef.get(T, 0) + 1 + rng.randrange(5)
            poly = {}
            for T, c in coef.items():
                prod = {tuple([0] * nv): 1}
                for row in T:
                    prod = fr_zpoly_mul(prod, fr_maxminor(row, n, nv))
                poly = fr_zpoly_add(poly, prod, c)
            T0 = max(coef)
            c0 = coef[T0]
            # all chain decompositions: monotone matchings between consecutive rows
            options = []
            for s in range(u - 1):
                opts = [p for p in itertools.permutations(range(n))
                        if all(T0[s][i] <= T0[s + 1][p[i]] for i in range(n))]
                assert opts
                options.append(opts)
            for match in itertools.product(*options):
                chains = []
                for i in range(n):
                    ch = [T0[0][i]]
                    r = i
                    for s in range(u - 1):
                        r = match[s][r]
                        ch.append(T0[s + 1][r])
                    chains.append(ch)
                for beta in itertools.permutations(range(n)):
                    e = [0] * nv
                    for ch, col in zip(chains, beta):
                        for lbl in ch:
                            e[(lbl - 1) * n + col] += 1
                    assert abs(poly.get(tuple(e), 0)) == c0
                    total += 1
    return "standard tableaux: every chain-decomposition monomial of the lex-greatest tableau has coefficient +-c_T (%d monomials)" % total


# ----------------------------------------------------------------------------
# Cartier operator in characteristic two (forms over GF(2)[x])
# ----------------------------------------------------------------------------

def fr_f_clean(out):
    return {I: p for I, p in out.items() if p}


def fr_f_add(a, b):
    out = {I: set(p) for I, p in a.items()}
    for I, p in b.items():
        out.setdefault(I, set()).symmetric_difference_update(p)
    return fr_f_clean(out)


def fr_f_d(form, N):
    out = {}
    for I, p in form.items():
        for e in p:
            for i in range(N):
                if i in I or e[i] % 2 == 0:
                    continue
                e2 = list(e)
                e2[i] -= 1
                J = tuple(sorted(I + (i,)))
                out.setdefault(J, set()).symmetric_difference_update({tuple(e2)})
    return fr_f_clean(out)


def fr_f_cbar(form, N, times=1):
    for _ in range(times):
        out = {}
        for I, p in form.items():
            for e in p:
                v = [e[k] + (1 if k in I else 0) for k in range(N)]
                if all(x % 2 == 0 for x in v):
                    e2 = tuple(v[k] // 2 - (1 if k in I else 0) for k in range(N))
                    out.setdefault(I, set()).symmetric_difference_update({e2})
        form = fr_f_clean(out)
    return form


def fr_f_wedge(a, b):
    out = {}
    for I, p in a.items():
        for J, q in b.items():
            if set(I) & set(J):
                continue
            out.setdefault(tuple(sorted(I + J)), set()).symmetric_difference_update(fr_g2_mul(p, q))
    return fr_f_clean(out)


def fr_f_pullback(form, h, M):
    dh = [fr_f_d({(): hi}, M) for hi in h]
    out = {}
    cache = {}
    for I, p in form.items():
        coefp = set()
        for e in p:
            term = {tuple([0] * M)}
            for i, ex in enumerate(e):
                if ex:
                    if (i, ex) not in cache:
                        cache[(i, ex)] = fr_g2_pow(h[i], ex, M)
                    term = fr_g2_mul(term, cache[(i, ex)])
            coefp ^= term
        if not coefp:
            continue
        w = {(): coefp}
        for i in I:
            w = fr_f_wedge(w, dh[i])
        out = fr_f_add(out, w)
    return out


def fr_rand_g2(rng, N, deg, terms):
    p = set()
    for _ in range(terms):
        p ^= {tuple(rng.randrange(deg + 1) for _ in range(N))}
    return p


def fr_square(p):
    return {tuple(2 * x for x in e) for e in p}


def fr_rand_closed(rng, N, j):
    """A random closed j-form: sum of g_I^2 x_I dx_I plus an exact form; also returns sum g_I dx_I."""
    beta0, cb = {}, {}
    for I in itertools.combinations(range(N), j):
        if rng.randrange(2):
            g = fr_rand_g2(rng, N, 2, 2)
            xI = tuple(1 if k in I else 0 for k in range(N))
            beta0 = fr_f_add(beta0, {I: fr_g2_mul(fr_square(g), {xI})})
            cb = fr_f_add(cb, {I: g})
    gamma = {}
    if j >= 1:
        for I in itertools.combinations(range(N), j - 1):
            gamma = fr_f_add(gamma, {I: fr_rand_g2(rng, N, 3, 3)})
    return fr_f_add(beta0, fr_f_d(gamma, N)), cb


def fr_rand_invertible(rng, N):
    while True:
        rows = [[rng.randrange(2) for _ in range(N)] for _ in range(N)]
        m = [r[:] for r in rows]
        rank = 0
        for c in range(N):
            piv = next((r for r in range(rank, N) if m[r][c]), None)
            if piv is None:
                continue
            m[rank], m[piv] = m[piv], m[rank]
            for r in range(N):
                if r != rank and m[r][c]:
                    m[r] = [x ^ y for x, y in zip(m[r], m[rank])]
            rank += 1
        if rank == N:
            return rows


def check_fr_cartier_char2():
    N = 3
    rng = Rng(99)
    zero = tuple([0] * N)
    for _ in range(30):
        h = fr_rand_g2(rng, N, 4, 4)
        dh = fr_f_d({(): h}, N)
        assert fr_f_cbar(fr_f_wedge({(): h}, dh), N) == dh
        for j in (0, 1, 2):
            gamma = {}
            for I in itertools.combinations(range(N), j):
                gamma = fr_f_add(gamma, {I: fr_rand_g2(rng, N, 4, 4)})
            assert fr_f_cbar(fr_f_d(gamma, N), N) == {}
    for _ in range(25):
        j = 1 + rng.randrange(2)
        beta, cb = fr_rand_closed(rng, N, j)
        assert fr_f_d(beta, N) == {}
        assert fr_f_cbar(beta, N) == cb
        alpha, ca = fr_rand_closed(rng, N, 1)
        assert fr_f_cbar(fr_f_wedge(alpha, beta), N) == fr_f_wedge(ca, cb)
        L = fr_rand_invertible(rng, N)
        h = [{tuple(1 if t == k else 0 for t in range(N)) for k in range(N) if L[i][k]} for i in range(N)]
        assert fr_f_pullback(fr_f_cbar(beta, N), h, N) == fr_f_cbar(fr_f_pullback(beta, h, N), N)
        hs = [fr_rand_g2(rng, 2, 3, 3) | {(0, 0)} for _ in range(N)]
        b1, _ = fr_rand_closed(rng, N, 1)
        assert fr_f_pullback(fr_f_cbar(b1, N), hs, 2) == fr_f_cbar(fr_f_pullback(b1, hs, 2), 2)
    ex = {(0,): {(1, 2, 0)}}
    assert fr_f_d(ex, N) == {} and fr_f_cbar(ex, N) == {(0,): {(0, 1, 0)}}
    assert fr_f_d(fr_f_cbar(ex, N), N) != {}
    for _ in range(200):
        e = tuple(rng.randrange(17) for _ in range(N))
        I = tuple(sorted(set(rng.randrange(N) for _ in range(rng.randrange(N + 1)))))
        for m in (1, 2, 3):
            M = 1 << m
            got = fr_f_cbar({I: {e}}, N, m)
            v = [e[k] + (1 if k in I else 0) for k in range(N)]
            if all(x % M == 0 for x in v):
                e2 = tuple(v[k] // M - (1 if k in I else 0) for k in range(N))
                assert got == {I: {e2}}
                assert all(M * e2[k] <= e[k] for k in range(N))
            else:
                assert got == {}
    xyz = (1, 1, 1)
    full = (0, 1, 2)
    assert fr_f_cbar({full: {xyz}}, N) == {full: {zero}}
    P = (2, 2, 2)
    for l in (1, 2):
        Pl = tuple(x * ((1 << l) - 1) for x in P)
        assert fr_f_cbar({full: {tuple(a + b for a, b in zip(xyz, Pl))}}, N, l) == {full: {xyz}}
    return "Cartier operator mod 2: C(h dh)=dh, C(exact)=0, closed decomposition, products, naturality, iterates"


# ----------------------------------------------------------------------------
# The 2-adic operator on integral polynomial forms (coefficient ring Z_2, sigma = id)
# ----------------------------------------------------------------------------

def fr_zf_add(a, b, c=1):
    out = {I: dict(p) for I, p in a.items()}
    for I, p in b.items():
        out[I] = fr_zpoly_add(out.get(I, {}), p, c)
    return {I: p for I, p in out.items() if p}


def fr_zf_d(form, N):
    out = {}
    for I, p in form.items():
        for e, c in p.items():
            for i in range(N):
                if i in I or e[i] == 0:
                    continue
                e2 = list(e)
                e2[i] -= 1
                sgn = -1 if sum(1 for t in I if t < i) % 2 else 1
                J = tuple(sorted(I + (i,)))
                out[J] = fr_zpoly_add(out.get(J, {}), {tuple(e2): sgn * c * e[i]})
    return {I: p for I, p in out.items() if p}


def fr_zf_C(form, N):
    out = {}
    for I, p in form.items():
        q = {}
        for e, c in p.items():
            if all((e[k] - (1 if k in I else 0)) % 2 == 0 for k in range(N)):
                q[tuple((e[k] - (1 if k in I else 0)) // 2 for k in range(N))] = c
        if q:
            out[I] = q
    return out


def fr_zf_Phi(form, N):
    return {I: {tuple(2 * e[k] + (1 if k in I else 0) for k in range(N)): c for e, c in p.items()}
            for I, p in form.items()}


def fr_zf_mulpoly(g, form):
    return {I: fr_zpoly_mul(g, p) for I, p in form.items() if fr_zpoly_mul(g, p)}


def fr_rand_zform(rng, N, j):
    form = {}
    for I in itertools.combinations(range(N), j):
        p = {}
        for _ in range(3):
            p = fr_zpoly_add(p, {tuple(rng.randrange(6) for _ in range(N)): rng.randrange(9) - 4})
        if p:
            form[I] = p
    return form


def check_fr_twoadic():
    N = 3
    rng = Rng(4)
    for _ in range(60):
        j = rng.randrange(3)
        al = fr_rand_zform(rng, N, j)
        lhs = fr_zf_C(fr_zf_d(al, N), N)
        rhs = fr_zf_d(fr_zf_C(al, N), N)
        assert lhs == {I: {e: 2 * c for e, c in p.items()} for I, p in rhs.items()}
        assert fr_zf_C(fr_zf_Phi(al, N), N) == al
        g = fr_rand_zform(rng, N, 0).get((), {tuple([0] * N): 1})
        phig = {tuple(2 * x for x in e): c for e, c in g.items()}
        assert fr_zf_C(fr_zf_mulpoly(phig, al), N) == {I: p for I, p in
                                                       fr_zf_mulpoly(g, fr_zf_C(al, N)).items() if p}
        red = {I: {e for e, c in p.items() if c % 2} for I, p in al.items()}
        red = fr_f_clean(red)
        cz = fr_zf_C(al, N)
        cred = fr_f_clean({I: {e for e, c in p.items() if c % 2} for I, p in cz.items()})
        assert cred == fr_f_cbar(red, N)
        for i in range(N):
            dphi = fr_zf_d({(): phig}, N).get((i,), {})
            dg = fr_zf_d({(): g}, N).get((i,), {})
            rhs2 = {tuple(2 * x + (1 if t == i else 0) for t, x in enumerate(e)): 2 * c for e, c in dg.items()}
            assert dphi == rhs2
    for k in range(1, 513):
        v2k = (k & -k).bit_length() - 1
        assert k - 1 - v2k >= 0 and k - v2k >= 1
        assert qdiv(1 << (k - 1), k).denominator % 2 == 1
    assert all(k - 1 - ((k & -k).bit_length() - 1) >= 8 for k in range(16, 513))
    return "2-adic operator: Cd = 2dC, C Phi = 1, semilinearity, reduction to the Cartier operator, log series integral"


def check_fr_inseparable_example():
    nv = 9

    def var(i, j):
        e = [0] * nv
        e[3 * i + j] = 1
        return {tuple(e): 1}

    def deriv(p, t):
        out = {}
        for e, c in p.items():
            if e[t]:
                e2 = list(e)
                e2[t] -= 1
                out = fr_zpoly_add(out, {tuple(e2): c * e[t]})
        return out

    offd = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
    funcs = [var(i, j) for i, j in offd]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        funcs.append(fr_zpoly_add(fr_zpoly_mul(var(i, i), var(j, j)), fr_zpoly_mul(var(i, j), var(j, i)), -1))
    colorder = [3 * i + j for i, j in offd] + [0, 4, 8]
    jac = [[deriv(f, t) for t in colorder] for f in funcs]
    memo = {}

    def det(r, mask):
        if r == nv:
            return {tuple([0] * nv): 1}
        if (r, mask) in memo:
            return memo[(r, mask)]
        acc = {}
        free = 0
        for c in range(nv):
            if mask >> c & 1:
                continue
            if jac[r][c]:
                term = fr_zpoly_mul(jac[r][c], det(r + 1, mask | (1 << c)))
                acc = fr_zpoly_add(acc, term, -1 if free % 2 else 1)
            free += 1
        memo[(r, mask)] = acc
        return acc

    D = det(0, 0)
    target = [0] * nv
    for i in range(3):
        target[3 * i + i] = 1
    assert D == {tuple(target): -2}
    assert all(c % 2 == 0 for c in D.values())
    E = [[1, 1, 0], [1, 0, 1], [0, 1, 1]]
    detE = sum(fr_perm_sign(p) * E[0][p[0]] * E[1][p[1]] * E[2][p[2]] for p in itertools.permutations(range(3)))
    assert detE == -2
    return "inseparable example: Jacobian of off-diagonals and principal 2x2 minors is -2 a11 a22 a33; exponent determinant -2"


def check_fr_extraction_order():
    rng = Rng(77)
    for _ in range(3000):
        N = 6
        m = 1 + rng.randrange(3)
        M = 1 << m
        I = [k for k in range(N) if rng.randrange(3) == 0]
        e2 = [rng.randrange(5) for _ in range(N)]
        e = [M * e2[k] + (M - 1 if k in I else 0) for k in range(N)]
        cross = [k for k in range(N) if rng.randrange(2)]
        lhs = M * sum(e2[k] for k in cross)
        rhs = sum(e[k] for k in cross) - (M - 1) * sum(1 for k in cross if k in I)
        assert lhs == rhs
        assert all(M * e2[k] <= e[k] for k in range(N))
    return "extraction: M * crossing(new) = crossing(old) - (M-1)|I cap crossing|, exponents shrink by M"


#=============================================================================
# Part III finite flags
#=============================================================================

# ---------------------------------------------------------------------------
# Finite-flag part.  Subspaces of F_2^n are frozensets of bitmask vectors;
# a flag is (levels, scores) with levels[k] = span of the first k+1 adapted
# basis vectors and scores sorted nonincreasingly.  All arithmetic is exact.
# ---------------------------------------------------------------------------


def _fl_add_vec(space, v):
    if v in space:
        return space
    return frozenset(space | {x ^ v for x in space})


def _fl_span(vecs):
    space = frozenset({0})
    for v in vecs:
        space = _fl_add_vec(space, v)
    return space


def _fl_sum(a, b):
    space = a
    for v in b:
        space = _fl_add_vec(space, v)
    return space


def _fl_dim(space):
    return len(space).bit_length() - 1


def _fl_all_subspaces(n):
    start = frozenset({0})
    seen = {start}
    frontier = [start]
    while frontier:
        nxt = []
        for sp in frontier:
            for v in range(1, 1 << n):
                if v not in sp:
                    t = _fl_add_vec(sp, v)
                    if t not in seen:
                        seen.add(t)
                        nxt.append(t)
        frontier = nxt
    return sorted(seen, key=lambda s: (len(s), sorted(s)))


def _fl_parity(x):
    return bin(x).count("1") & 1


def _fl_random_basis(rng, n):
    basis = []
    span = frozenset({0})
    while len(basis) < n:
        v = 1 + rng.randrange((1 << n) - 1)
        if v not in span:
            basis.append(v)
            span = _fl_add_vec(span, v)
    return basis


def _fl_flag(basis, scores):
    levels = [_fl_span(basis[:k]) for k in range(1, len(basis) + 1)]
    return levels, list(scores)


def _fl_eF(flag, u):
    """e times the indicator pairing F_X(U) (indicator formula of the level lemma)."""
    levels, x = flag
    n = len(x)
    val = x[n - 1] * _fl_dim(u)
    for k in range(n - 1):
        val += (x[k] - x[k + 1]) * _fl_dim(u & levels[k])
    return val


def _fl_sorted_scores(rng, n, lo, hi):
    return sorted((lo + rng.randrange(hi - lo + 1) for _ in range(n)), reverse=True)


def _fl_upper(basis, p, t):
    return _fl_span([basis[h] for h in range(len(p)) if p[h] > t])


def _fl_pairing(flag, basis, p):
    """e <X,P> for P adapted to `basis` with scores p, via the level decomposition."""
    n = len(p)
    order = sorted(range(n), key=lambda h: (-p[h], h))
    val = p[order[-1]] * _fl_eF(flag, _fl_span(basis))
    for k in range(1, n):
        jump = p[order[k - 1]] - p[order[k]]
        if jump:
            val += jump * _fl_eF(flag, _fl_span([basis[h] for h in order[:k]]))
    return val


def _fl_greedy_vector(flag, basis, sigma):
    y = [0] * len(sigma)
    prev = 0
    for k in range(1, len(sigma) + 1):
        cur = _fl_eF(flag, _fl_span([basis[h] for h in sigma[:k]]))
        y[sigma[k - 1]] = cur - prev
        prev = cur
    return y


def _fl_rank_f2(rows):
    pivots = {}
    for row in rows:
        while row:
            hb = row.bit_length() - 1
            if hb in pivots:
                row ^= pivots[hb]
            else:
                pivots[hb] = row
                break
    return len(pivots)


def _fl_center(rng, n, n_agents, positive_agent, subs):
    """Random centered integral system (one agent has only positive scores)."""
    agents = []
    for a in range(n_agents):
        lo, hi = (1, 3) if a == positive_agent else (-3, 3)
        agents.append(_fl_flag(_fl_random_basis(rng, n), _fl_sorted_scores(rng, n, lo, hi)))
    tot = {w: sum(_fl_eF(f, w) for f in agents) for w in subs}
    shift = max([0] + [-((-tot[w]) // _fl_dim(w)) for w in subs if _fl_dim(w) > 0])
    agents[0] = (agents[0][0], [s - shift for s in agents[0][1]])
    assert all(sum(_fl_eF(f, w) for f in agents) <= 0 for w in subs)
    return agents


def _fl_blocks(r):
    blocks = [[1]]
    s = 1
    while (1 << (s - 1)) < r:
        blocks.append(list(range((1 << (s - 1)) + 1, min(1 << s, r) + 1)))
        s += 1
    return blocks


def _fl_q2_mul(x, y):
    """Multiplication in Q(sqrt 2); (a, b) stands for a + b sqrt 2."""
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _fl_pow4(q):
    return Fraction(4 ** q) if q >= 0 else qdiv(1, 4 ** abs(q))


def _fl_ln2_bounds():
    lower = sum(qdiv(1, k * 2 ** k) for k in range(1, 30))
    return lower, lower + qdiv(1, 30 * 2 ** 29)


def _fl_abs_integral(a, b):
    """Exact integral of |t| over [a, b]."""
    if a >= 0:
        return (b * b - a * a) * Fraction(1, 2)
    if b <= 0:
        return (a * a - b * b) * Fraction(1, 2)
    return (a * a + b * b) * Fraction(1, 2)


# ---------------------------------------------------------------------------
# Structural checks on small binary instances
# ---------------------------------------------------------------------------


def check_fl_supermodular_and_increments():
    rng = Rng(101)
    subs = _fl_all_subspaces(4)
    assert len(subs) == 67
    sums = {(a, b): _fl_sum(a, b) for a in subs for b in subs}
    for _ in range(3):
        flag = _fl_flag(_fl_random_basis(rng, 4), _fl_sorted_scores(rng, 4, -5, 5))
        val = {u: _fl_eF(flag, u) for u in subs}
        for a in subs:
            for b in subs:
                assert val[a] + val[b] <= val[a & b] + val[sums[(a, b)]]
        levels, x = flag
        for a in subs:
            for b in subs:
                if a < b and _fl_dim(b) == _fl_dim(a) + 1:
                    k0 = min(k for k in range(4)
                             if _fl_dim(b & levels[k]) > _fl_dim(a & levels[k]))
                    assert val[b] - val[a] == x[k0]
    return "indicator pairings are supermodular, unit increments are scores (67 subspaces of F_2^4)"


def check_fl_greedy_rearrangement():
    rng = Rng(202)
    subs = _fl_all_subspaces(4)
    by_dim = [[s for s in subs if _fl_dim(s) == k] for k in range(5)]
    chains = [[s1, s2, s3] for s1 in by_dim[1] for s2 in by_dim[2] if s1 < s2
              for s3 in by_dim[3] if s2 < s3]
    assert len(chains) == 15 * 7 * 3
    full = frozenset(range(16))
    for _ in range(2):
        flag = _fl_flag(_fl_random_basis(rng, 4), _fl_sorted_scores(rng, 4, -6, 6))
        target = sorted(flag[1])
        for ch in chains:
            seq = [frozenset({0})] + ch + [full]
            incs = [_fl_eF(flag, seq[k + 1]) - _fl_eF(flag, seq[k]) for k in range(4)]
            assert sorted(incs) == target
    return "increments along all 315 complete flags of F_2^4 rearrange the scores"


def check_fl_apartment_bounds():
    rng = Rng(303)
    perms = list(itertools.permutations(range(4)))
    for _ in range(12):
        flag = _fl_flag(_fl_random_basis(rng, 4), _fl_sorted_scores(rng, 4, -6, 6))
        x = flag[1]
        basis = _fl_random_basis(rng, 4)
        p = [rng.randrange(11) - 5 for _ in range(4)]
        q = [rng.randrange(11) - 5 for _ in range(4)]
        ep, eq = _fl_pairing(flag, basis, p), _fl_pairing(flag, basis, q)
        values = [sum(p[h] * y[h] for h in range(4))
                  for y in (_fl_greedy_vector(flag, basis, s) for s in perms)]
        assert min(values) == ep
        tau = sorted(range(4), key=lambda h: (-p[h], h))
        yt = _fl_greedy_vector(flag, basis, tau)
        assert sum(p[h] * yt[h] for h in range(4)) == ep
        assert ep * ep <= sum(v * v for v in x) * sum(v * v for v in p)
        assert (ep - eq) ** 2 <= sum(v * v for v in x) * sum((p[h] - q[h]) ** 2 for h in range(4))
        eps = max(abs(p[h] - q[h]) for h in range(4))
        assert abs(ep - eq) <= eps * sum(abs(v) for v in x)
        assert _fl_pairing(flag, basis, [p[h] + q[h] for h in range(4)]) >= ep + eq
        pts = sorted(set(p) | set(q))
        tv = 0
        for j in range(len(pts) - 1):
            t = pts[j]
            diff = _fl_eF(flag, _fl_upper(basis, p, t)) - _fl_eF(flag, _fl_upper(basis, q, t))
            tv += (pts[j + 1] - pts[j]) * abs(diff)
        assert tv <= eps * sum(abs(v) for v in x)
    return "greedy minimum formula, Lipschitz bounds, concavity and threshold Lipschitz bound (F_2^4)"


def check_fl_threshold_identity():
    rng = Rng(404)
    d, n = 4, 3
    for _ in range(10):
        sites = [_fl_flag(_fl_random_basis(rng, n), _fl_sorted_scores(rng, n, -4, 4))
                 for _ in range(d)]
        sites[0][1][n - 1] -= sum(sum(f[1]) for f in sites)
        assert sum(sum(f[1]) for f in sites) == 0
        basis = _fl_random_basis(rng, n)
        y = [rng.randrange(9) - 4 for _ in range(n)]
        z = [rng.randrange(9) - 4 for _ in range(n)]
        sset = {0, 1}
        lhs = sum(_fl_pairing(sites[i], basis, y if i in sset else z) for i in range(d))
        pts = sorted(set(y) | set(z))
        rhs = 0
        for j in range(len(pts) - 1):
            t = pts[j]
            u, v = _fl_upper(basis, y, t), _fl_upper(basis, z, t)
            rhs += (pts[j + 1] - pts[j]) * sum(_fl_eF(sites[i], u if i in sset else v)
                                              for i in range(d))
        assert lhs == rhs
    return "threshold decomposition: the cut score is the integral of the threshold integrand"


def check_fl_compression_norm_identity():
    rng = Rng(414)
    for _ in range(40):
        e = 2 + rng.randrange(7)
        y = [rng.randrange(21) - 10 for _ in range(e)]
        med = sorted(y)[e // 2]
        assert sum(1 for v in y if v > med) * 2 <= e and sum(1 for v in y if v < med) * 2 <= e
        yh = [v - med for v in y]
        pts = sorted(set(yh) | {0})
        integral = Fraction(0)
        for j in range(len(pts) - 1):
            t = pts[j]
            dim_u = sum(1 for v in yh if v > t)
            qv = min(dim_u, e - dim_u)
            integral += 2 * qv * _fl_abs_integral(Fraction(pts[j]), Fraction(pts[j + 1]))
        assert integral == sum(v * v for v in yh)
    for anum in range(2, 200):
        a_val = Fraction(anum, 2)
        top = 2 * a_val + Fraction(1, 2)
        assert top * top - a_val * (2 * top + 1) == Fraction(1, 4) and top >= a_val
        assert a_val * a_val + a_val <= (a_val + Fraction(1, 2)) ** 2
        assert top <= 3 * a_val and 3 * a_val + 1 <= 4 * a_val
    for lo in range(-6, 7):
        for hi in range(lo, 7):
            a, b = Fraction(lo, 2), Fraction(hi, 2)
            assert _fl_abs_integral(a, b) <= (b - a) * (abs(a) + abs(b)) * Fraction(1, 2)
    return "compression: e N^2 = 2 int |t| e q(U_t) dt after a median shift, N_y <= 2A+1/2 <= 3A, N_z <= 4A"


def check_fl_layer_split():
    for big_d in list(range(2, 5000)) + [10 ** 6, 2 ** 40 + 3]:
        half = 0
        while 4 ** half < big_d:
            half += 1
        jj = 1 + half
        assert half == (1 + (big_d - 1).bit_length()) // 2
        assert jj <= big_d and 4 ** (jj - 1) >= big_d and 4 ** jj < 16 * big_d
    def psi(j, x):
        def clip(c):
            return max(-c, min(x, c))
        return clip(1) if j == 0 else clip(2 ** j) - clip(2 ** (j - 1))
    for jj in range(1, 7):
        top = 2 ** (jj - 1)
        for num in range(-6 * top, 6 * top + 1):
            x = Fraction(num, 6)
            parts = [psi(j, x) for j in range(jj)]
            assert sum(parts) == x
            assert all(abs(parts[j]) <= 2 ** j for j in range(jj))
            assert sum(abs(parts[j]) for j in range(1, jj)) <= abs(x)
            assert sum((2 ** j) * abs(parts[j]) for j in range(jj)) <= abs(x) + 2 * x * x
    return "layers: J<=D, c_(J-1)^2>=D, 2^J<4 sqrt D, sum psi_j = x, sum c_j|psi_j| <= |x|+2x^2"


def check_fl_dyadic_majorants():
    rng = Rng(505)
    runs = 0
    for (n, n_agents, r_choices, trials) in ((3, 2, (1, 2, 3), 6), (3, 3, (2, 3), 4),
                                             (4, 2, (3, 4), 4)):
        subs = _fl_all_subspaces(n)
        for trial in range(trials):
            agents = _fl_center(rng, n, n_agents, 1, subs)
            phi = [{w: _fl_eF(f, w) for w in subs} for f in agents]
            least = [f[1][n - 1] for f in agents]
            assert least[1] > 0 and -sum(least) >= 0
            beta = [max(abs(s) for s in f[1]) for f in agents]
            basis = _fl_random_basis(rng, n)
            r = r_choices[trial % len(r_choices)]
            cache = {}

            def g(k, T):
                kk = _fl_span(basis[k:])
                best = None
                for hsp in subs:
                    if hsp <= kk:
                        val = 0
                        for a in range(n_agents):
                            key = (hsp, T[a])
                            if key not in cache:
                                cache[key] = _fl_sum(hsp, _fl_span([basis[l - 1] for l in T[a]]))
                            val += phi[a][cache[key]]
                        best = val if best is None else max(best, val)
                return best

            def label_sets(k):
                subsets = [frozenset(c) for m in range(k + 1)
                           for c in itertools.combinations(range(1, k + 1), m)]
                return list(itertools.product(subsets, repeat=n_agents))

            b = {}
            for blk in _fl_blocks(r):
                k, kp = blk[-1], blk[0] - 1
                labels = [(a, l) for l in blk for a in range(n_agents)]
                olds = label_sets(kp)

                def p(e_set):
                    best = None
                    for T in olds:
                        TT = tuple(frozenset(T[a] | {l for (aa, l) in e_set if aa == a})
                                   for a in range(n_agents))
                        val = g(k, TT) - sum(b[(a, l)] for a in range(n_agents) for l in T[a])
                        best = val if best is None else max(best, val)
                    return best

                vals = [p(set(labels[:m])) for m in range(len(labels) + 1)]
                assert vals[0] <= 0 and vals[-1] <= 0
                incs = [vals[m + 1] - vals[m] for m in range(len(labels))]
                assert all(abs(incs[m]) <= beta[labels[m][0]] for m in range(len(labels)))
                total = sum(incs)
                adj = list(incs)
                for m in range(len(adj)):
                    if total > 0 and adj[m] > 0:
                        cut = min(adj[m], total)
                        adj[m] -= cut
                        total -= cut
                    elif total < 0 and adj[m] < 0:
                        cut = min(-adj[m], -total)
                        adj[m] += cut
                        total += cut
                assert total == 0 and sum(adj) == 0
                for m, label in enumerate(labels):
                    b[label] = adj[m]
                for T in label_sets(k):
                    assert g(k, T) <= sum(b[(a, l)] for a in range(n_agents) for l in T[a])
            assert all(abs(b[(a, l)]) <= beta[a] for (a, l) in b)
            runs += 1
    return "dyadic majorants: majorization at every endpoint, zero block sums, |b|<=beta (%d systems)" % runs


def check_fl_truncation_example():
    f = [0, -3, -4, -3, 0]
    incs = [f[k + 1] - f[k] for k in range(4)]
    assert incs == [-3, -1, 1, 3]
    assert all(f[k + 1] - f[k] <= f[k + 2] - f[k + 1] for k in range(3))
    for m in range(5):
        for e_set in itertools.combinations(range(4), m):
            assert f[len(e_set)] <= sum(incs[i] for i in e_set)
    assert sum(incs) == 0 and incs[0] + incs[1] == -4 and incs[2] + incs[3] == 4
    return "truncation example: block sum 0 but column sums -4 and 4"


def check_fl_joint_packing():
    rng = Rng(606)
    n = 3
    subs = _fl_all_subspaces(n)
    forms = list(range(1 << n))
    done = 0
    for trial in range(8):
        n_agents = 2
        agents = _fl_center(rng, n, n_agents, 1, subs)
        m_least = [f[1][n - 1] for f in agents]
        lam = -sum(m_least)
        assert lam >= 0
        jumps = [[(f[1][h] - f[1][h + 1], f[0][h]) for h in range(n - 1) if f[1][h] > f[1][h + 1]]
                 for f in agents]
        beta = [max(abs(s) for s in f[1]) for f in agents]
        basis = _fl_random_basis(rng, n)
        dual = [next(fm for fm in forms
                     if all(_fl_parity(fm & basis[m]) == (1 if m == t else 0) for m in range(n)))
                for t in range(n)]
        kp, k = (1, 2) if trial % 2 == 0 else (2, 3)
        block = list(range(kp + 1, k + 1))
        bold = {(a, l): rng.randrange(2 * beta[a] + 1) - beta[a]
                for a in range(n_agents) for l in range(1, kp + 1)}
        e_set = {(a, l) for a in range(n_agents) for l in block if rng.randrange(2)}
        e_a = [{l for (aa, l) in e_set if aa == a} for a in range(n_agents)]
        kk = _fl_span(basis[k:])
        hs = [hsp for hsp in subs if hsp <= kk]

        def tspan(ls):
            return _fl_span([basis[l - 1] for l in ls])

        olds = [frozenset(c) for mm in range(kp + 1) for c in itertools.combinations(range(1, kp + 1), mm)]
        best = None
        for T in itertools.product(olds, repeat=n_agents):
            for hsp in hs:
                val = sum(_fl_eF(agents[a], _fl_sum(hsp, tspan(T[a] | e_a[a])))
                          for a in range(n_agents))
                val -= sum(bold[(a, l)] for a in range(n_agents) for l in T[a])
                best = val if best is None else max(best, val)
        w = {key: bold[key] - m_least[key[0]] for key in bold}
        opt = [[l for l in range(1, kp + 1) if w[(a, l)] > 0] for a in range(n_agents)]
        forced = [[l for l in range(1, kp + 1) if w[(a, l)] <= 0] for a in range(n_agents)]
        cset = [sorted(set(forced[a]) | e_a[a]) for a in range(n_agents)]
        delta = None
        for T in itertools.product(*[[c for mm in range(len(opt[a]) + 1)
                                      for c in itertools.combinations(opt[a], mm)]
                                     for a in range(n_agents)]):
            for hsp in hs:
                val = -lam * _fl_dim(hsp)
                for a in range(n_agents):
                    space = _fl_sum(hsp, tspan(set(cset[a]) | set(T[a])))
                    val += sum(c * _fl_dim(space & lev) for (c, lev) in jumps[a])
                    val -= sum(w[(a, l)] for l in T[a])
                delta = val if delta is None else max(delta, val)
        const = sum(m_least[a] * len(e_a[a]) for a in range(n_agents))
        const -= sum(w[(a, l)] for a in range(n_agents) for l in forced[a])
        assert delta >= 0 and best == const + delta
        u = n * n + sum(len(o) for o in opt) + 1
        copies = [(a, lev) for a in range(n_agents) for (c, lev) in jumps[a] for _ in range(u * c)]
        col = 0
        layout = []
        for (a, lev) in copies:
            ys = {l: col + n + idx for idx, l in enumerate(cset[a] + opt[a])}
            layout.append((col, ys))
            col += n + len(ys)
        ann = {}
        success = False
        for seed in range(12):
            r2 = Rng(7000 + 31 * trial + seed)
            rows = []
            for ci, (a, lev) in enumerate(copies):
                x0, ys = layout[ci]
                for t in range(k):
                    rows.append(sum(1 << (x0 + j) for j in range(n) if dual[t] >> j & 1))
                if lev not in ann:
                    ann[lev] = [fm for fm in forms if all(_fl_parity(fm & vv) == 0 for vv in lev)]
                for fm in ann[lev]:
                    row = sum(1 << (x0 + j) for j in range(n) if fm >> j & 1)
                    for l, cidx in ys.items():
                        if _fl_parity(fm & basis[l - 1]):
                            row |= 1 << cidx
                    rows.append(row)
            for _ in range(u * lam):
                theta = [r2.randrange(2) for _ in copies]
                for j in range(n):
                    rows.append(sum(1 << (layout[ci][0] + j) for ci in range(len(copies)) if theta[ci]))
            for a in range(n_agents):
                for l in opt[a]:
                    for _ in range(u * w[(a, l)]):
                        rows.append(sum(1 << layout[ci][1][l] for ci in range(len(copies))
                                        if copies[ci][0] == a and r2.randrange(2)))
            nullity = col - _fl_rank_f2(rows)
            assert nullity >= u * delta
            if nullity < u * (delta + 1):
                success = True
                break
        assert success
        done += 1
    return "joint linear packing: exact optimum formula and floor(nullity/u) = optimum (%d F_2 instances)" % done


def check_fl_positive_least_scores():
    subs = _fl_all_subspaces(3)
    agents = [_fl_flag([1, 2, 4], [1, 1, 1]), _fl_flag([3, 6, 5], [-1, -1, -2])]
    assert all(sum(_fl_eF(f, w) for f in agents) <= 0 for w in subs)
    least = [f[1][-1] for f in agents]
    assert least[0] > 0 and -sum(least) == 1
    return "a centered system may have a positive least score; only lambda = -sum m_a >= 0 holds"


def check_fl_sign_tail():
    def matchings(items):
        if not items:
            yield []
            return
        for idx in range(1, len(items)):
            rest = items[1:idx] + items[idx + 1:]
            for mt in matchings(rest):
                yield [(items[0], items[idx])] + mt

    rng = Rng(808)
    for d in (6, 8):
        counts = {}
        all_m = list(matchings(list(range(d))))
        for mt in all_m:
            for orient in range(1 << (d // 2)):
                sset = frozenset(pr[(orient >> q) & 1] for q, pr in enumerate(mt))
                counts[sset] = counts.get(sset, 0) + 1
        assert len(counts) == math.comb(d, d // 2) and len(set(counts.values())) == 1
        for _ in range(5):
            w = [rng.randrange(21) - 10 for _ in range(d)]
            for mt in all_m:
                assert sum((w[i] - w[j]) ** 2 for (i, j) in mt) <= 2 * sum(v * v for v in w)
    d = 8
    bis = list(itertools.combinations(range(d), d // 2))
    for _ in range(20):
        w = [rng.randrange(21) - 10 for _ in range(d)]
        nw = sum(v * v for v in w)
        if nw == 0:
            continue
        sums = [sum((1 if i in sset else -1) * w[i] for i in range(d)) for sset in bis]
        for tnum in range(1, 13):
            tau = Fraction(tnum, 4)
            bad = sum(1 for sv in sums if sv * sv > tau * tau * nw)
            # (1 - x/64)^64 <= exp(-x) with x = tau^2/4
            assert qdiv(bad, len(bis)) <= 2 * (1 - tau * tau * qdiv(1, 256)) ** 64
    return "matching construction yields uniform bisections; two-sided sign tails below 2exp(-tau^2/4)"


def check_fl_frobenius_descent():
    mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    n = 3

    def close(vecs):
        space = {tuple([0] * n)}
        for v in vecs:
            if v in space:
                continue
            new = set(space)
            for c in (1, 2, 3):
                cv = tuple(mul[c][a] for a in v)
                new |= {tuple(s ^ t for s, t in zip(sv, cv)) for sv in space}
            space = new
        return frozenset(space)

    allv = list(itertools.product(range(4), repeat=n))
    subs = {close([])}
    frontier = list(subs)
    while frontier:
        nxt = []
        for sp in frontier:
            for v in allv:
                if v not in sp:
                    t = close(list(sp) + [v])
                    if t not in subs:
                        subs.add(t)
                        nxt.append(t)
        frontier = nxt
    assert len(subs) == 1 + 21 + 21 + 1
    dim4 = {1: 0, 4: 1, 16: 2, 64: 3}

    def rational(sp):
        return close([v for v in sp if all(c in (0, 1) for c in v)]) == sp

    rng = Rng(909)
    for _ in range(6):
        sites = []
        for _i in range(3):
            bb = _fl_random_basis(rng, n)
            vecs = [tuple((v >> j) & 1 for j in range(n)) for v in bb]
            sites.append(([close(vecs[:k]) for k in range(1, n + 1)],
                          _fl_sorted_scores(rng, n, -4, 4)))

        def tot(sp):
            val = 0
            for levels, x in sites:
                val += x[n - 1] * dim4[len(sp)]
                for k in range(n - 1):
                    val += (x[k] - x[k + 1]) * dim4[len(sp & levels[k])]
            return val

        best_all = max(tot(sp) for sp in subs)
        assert best_all == max(tot(sp) for sp in subs if rational(sp))
        maxers = [sp for sp in subs if tot(sp) == best_all]
        smallest = frozenset.intersection(*maxers)
        assert smallest in maxers and rational(smallest)
    return "F_4 descent: the least maximizer of a binary-site functional exists and is F_2-rational"


def check_fl_clean_band_support():
    rng = Rng(1010)
    for _ in range(300):
        e = 4 + rng.randrange(13)
        bnum = 1 + rng.randrange(4)
        beta = Fraction(bnum, 16)
        y = [rng.randrange(13) - 6 for _ in range(e)]
        z = [rng.randrange(13) - 6 for _ in range(e)]
        k = (bnum * e) // 16
        ordy = sorted(range(e), key=lambda h: (-y[h], h))
        ordz = sorted(range(e), key=lambda h: (-z[h], h))
        cset = set(ordy[:k]) | set(ordz[:k]) | set(ordy[e - k:]) | set(ordz[e - k:])
        assert len(cset) <= 4 * k
        for t2 in range(-14, 14):
            t = Fraction(t2, 2)
            du = sum(1 for v in y if v > t)
            dv = sum(1 for v in z if v > t)
            active = {h for h in range(e) if min(y[h], z[h]) <= t < max(y[h], z[h])}
            qu, qv = min(du, e - du), min(dv, e - dv)
            if qu <= beta * e and qv <= beta * e and len(active) < (1 - 2 * beta) * e:
                assert active <= cset
    return "middle band: on the clean part all active coordinates lie in a fixed set of size <= 4 beta e"


# ---------------------------------------------------------------------------
# Constants and exponent bookkeeping
# ---------------------------------------------------------------------------


def check_fl_dyadic_counting():
    for r in range(1, 2049):
        blocks = _fl_blocks(r)
        ends = [blk[-1] for blk in blocks]
        assert ends[-1] == r and sum(ends) < 3 * r
        assert [l for blk in blocks for l in blk] == list(range(1, r + 1))
        for blk in blocks:
            for pos in blk:
                assert pos <= blk[-1] <= 2 * pos - 1
        for s, blk in enumerate(blocks):
            assert sum(ends[:s + 1]) < 3 * blk[-1]
    return "dyadic blocks: endpoints up to kappa sum to < 3 kappa, block endpoint of l lies in [l, 2l-1]"


def check_fl_packing_constants():
    lo2, hi2 = _fl_ln2_bounds()
    assert Fraction(2, 3) < lo2 and hi2 < Fraction(7, 10) and lo2 * lo2 > Fraction(1, 4)
    assert 84 == 7 * 3 * 4 and 84 ** 2 == 7056 and 2 * 7056 == 14112 and 14113 <= 2 ** 14
    for d in range(2, 65, 2):
        for e in range(1, 17):
            big_d = d * e
            jj = 1
            while 4 ** (jj - 1) < big_d:
                jj += 1
            m_round = big_d ** 6
            gam = m_round * d * (2 ** jj - 1)
            assert gam ** 2 < 16 * m_round ** 2 * d * d * big_d
            u = e * e + e * d * jj + 1
            assert u <= 3 * big_d ** 2 and e * d * jj + 1 <= 2 * big_d ** 2
            assert (7 * e * u * gam) ** 2 < 7056 * big_d ** 19
            lam = (e * d * jj + 1) * (7 * e * u * gam) ** 2 + 1
            assert lam <= 14112 * big_d ** 21 + 1 <= big_d ** 35
            assert e * jj * big_d ** 4 <= m_round and big_d ** 37 >= 4
    for e in range(1, 60):
        for l in range(1, e + 1):
            # J l <= D^(1+l) and the exponent count 210e(2l-1) + (1+l) <= 422el
            assert l < 2 ** l and 210 * e * (2 * l - 1) + 1 + l <= 422 * e * l
    assert 422 + 1 == 423 and 4 * 423 == 1692 and 1692 + 8 == 1700 and 1700 < 42 ** 2
    assert 2 < 2 ** 2 and 3 + 42 + 1 == 46 and 46 + 2 == 48
    return "joint-packing constants: Gamma<4Md sqrt D, u<=3D^2, Lambda<=D^35, D^422el, 1700<42^2, 48"


def check_fl_charging_constants():
    lo2, _ = _fl_ln2_bounds()
    assert 28 == 7 * 2 * 2 and 28 ** 2 == 784 and 2 * 784 == 1568 and 1569 <= 2 ** 11
    for big_d in range(2, 3001):
        nbins = 0
        while 4 ** nbins <= 4 * big_d ** 11:
            nbins += 1
        assert 2 ** nbins <= big_d ** 8
    for d in range(2, 41, 2):
        for e in range(1, 13):
            big_d = d * e
            m_round = big_d ** 4
            beta_max = math.isqrt(m_round * m_round * big_d - 1) + 1  # ceil(M sqrt D)
            assert (beta_max - 1) ** 2 <= m_round * m_round * big_d  # beta <= M sqrt D + 1
            assert beta_max ** 2 <= 4 * big_d ** 9  # beta <= 2 D^(9/2)
            u = e * e + e * d + 1
            assert u <= 2 * big_d ** 2
            assert (7 * e * u * d * beta_max) ** 2 <= 784 * big_d ** 15
            lam = (e * d + 1) * (7 * e * u * d * beta_max) ** 2 + 1
            assert lam <= (big_d + 1) * 784 * big_d ** 15 + 1 <= 1569 * big_d ** 16 <= big_d ** 27
    for k in range(1, 200):
        assert 2 * k * 3 ** k <= 12 ** k
    assert 12 <= 2 ** 4 and 12 <= 2 ** 5 and 5 + 4 + 8 == 17 <= 336
    for e in range(1, 60):
        for k in range(1, e + 1):
            assert 162 * e * (2 * k - 1) + 4 * k + 8 <= 336 * e * k
    assert 336 + 1 == 337 and 4 * 337 == 1348 and 1348 + 8 == 1356
    assert _fl_q2_mul((2, 1), (1, Fraction(-1, 2))) == (1, 0)
    assert 2 < 2 ** 2 and 50 <= 64 and 169 ** 2 * 1356 <= 6224 ** 2 and 8 + 6224 + 1 < 6250
    assert Fraction(7, 6) ** 4 < 2 and 800 <= 841 and 29 + 140 == 169
    assert 2 ** 6 <= 2 ** 19 and lo2 > Fraction(1, 8)
    return "charging constants: bins, Lambda<=D^27, N_k<=D^336ek, E V^2<=1356eL, 169 sqrt1356<=6224, 6250"


def check_fl_middle_band_constants():
    for num in range(1, 4001):
        beta = Fraction(num, 16000)
        good = [q for q in range(-12, 24)
                if qdiv(1, 32 * beta) < _fl_pow4(q) <= qdiv(1, 8 * beta)]
        assert len(good) == 1
        s2 = _fl_pow4(good[0])
        assert (s2 >= 1) == (beta <= Fraction(1, 8))
        if beta > Fraction(1, 8):
            assert s2 == Fraction(1, 4)
        assert beta * s2 <= Fraction(1, 8) and 32 * beta * s2 > 1
        assert qdiv(1, 1 - 2 * beta) <= 2
    assert _fl_q2_mul((2, 1), (0, 4)) == (8, 8) and 128 <= 144 and 2 + 8 + 12 == 22
    assert (40 ** 2) * 2 == (20 ** 2) * 8 and 20 + 140 == 160
    assert 72 <= 81 and 968 <= 1024
    assert 160 ** 2 * 1356 <= 5892 ** 2 and 32 + 5892 < 6000
    assert 12000 ** 2 == 4 * 6000 ** 2 and 10 * 4 == 40
    # 1/2 + 2^(-7/6) < 1  since  (2^(-7/6))^6 = 2^(-7) < 2^(-6) = (1/2)^6
    assert qdiv(1, 2 ** 7) < Fraction(1, 2) ** 6
    return "middle-band constants: unique dyadic crossover s_* (= 1/2 on (1/8,1/4]), 22, 160, 6000"


def check_fl_exponent_tables():
    def vec(*xs):
        return tuple(Fraction(x) for x in xs)

    def add(*vs):
        return tuple(sum(c) for c in zip(*vs))

    def scale(c, v):
        return tuple(c * x for x in v)

    # exponents of (e, d, ln D)
    big_r = scale(Fraction(1, 5), vec(3, -1, -1))
    phi = scale(Fraction(1, 10), vec(4, -3, 2))
    assert add(vec(1, Fraction(-1, 2), 0), scale(-1, big_r)) == phi
    alpha = scale(Fraction(1, 4), add(vec(1, -1, 1), big_r))
    assert alpha == phi
    assert add(scale(Fraction(1, 2), add(vec(1, -1, 1), big_r)), scale(-1, alpha)) == phi
    ratio = scale(10, add(vec(1, Fraction(-1, 2), 0), scale(-1, phi)))
    assert ratio == scale(2, vec(3, -1, -1))
    # dimension bounds: exponents of (d, a) for e
    assert scale(Fraction(1, 4), vec(3, 10 * Fraction(-1, 2) - 2)) == vec(Fraction(3, 4), Fraction(-7, 4))
    assert scale(Fraction(3, 2), vec(Fraction(1, 2), Fraction(-1, 2) - Fraction(1, 3))) == \
        vec(Fraction(3, 4), Fraction(-5, 4))
    assert scale(Fraction(3, 2), vec(Fraction(1, 2), Fraction(-1, 2))) == vec(Fraction(3, 4), Fraction(-3, 4))
    # d^(3/4) a^(-7/4) versus d^(2/3) a^(-1): twelfth power of the ratio is d / a^9
    assert scale(12, add(vec(Fraction(3, 4), Fraction(-7, 4)), scale(-1, vec(Fraction(2, 3), -1)))) == vec(1, -9)
    holds = [a for a in range(1, 400) if 2 ** a > a ** 9]
    assert holds == [1] + list(range(52, 400))
    assert all((a + 1) ** 9 < 2 * a ** 9 for a in range(13, 400))
    # middle band: beta^(1/6) e^(2/3) at beta = m/e, and R = (beta e / L)^(1/3)
    assert Fraction(2, 3) - Fraction(1, 6) == Fraction(1, 2)
    big_r_mb = scale(Fraction(1, 3), vec(1, 1, -1))  # exponents of (beta, e, L)
    t1 = add(vec(Fraction(1, 2), 1, 0), scale(-1, big_r_mb))
    t2 = scale(Fraction(1, 2), add(vec(0, 1, 1), big_r_mb))
    assert t1 == t2 == vec(Fraction(1, 6), Fraction(2, 3), Fraction(1, 3))
    # charging: R = (e/L)^(1/3), e/R = sqrt(e L R)
    big_r_ch = scale(Fraction(1, 3), vec(1, -1))
    assert add(vec(1, 0), scale(-1, big_r_ch)) == scale(Fraction(1, 2), add(vec(1, 1), big_r_ch))
    # interpolation table for m = e^theta
    thetas = [Fraction(1), Fraction(2, 3), Fraction(1, 2), Fraction(1, 4), Fraction(0)]
    d_exp = [qdiv(3, 3 + th) for th in thetas]
    assert d_exp == [Fraction(3, 4), Fraction(9, 11), Fraction(6, 7), Fraction(12, 13), Fraction(1)]
    assert [x - Fraction(3, 4) for x in d_exp] == [0, Fraction(3, 44), Fraction(3, 28), Fraction(9, 52), Fraction(1, 4)]
    assert [qdiv(5, 3 + th) for th in thetas] == [Fraction(5, 4), Fraction(15, 11), Fraction(10, 7),
                                                   Fraction(20, 13), Fraction(5, 3)]
    for th in thetas:
        for ell in (0, 1):
            # e^(1+theta/3) >= d a^(-1) L^(-2/3) with L ~ a^ell
            assert scale(qdiv(3, 3 + th), vec(1, -1 - Fraction(2 * ell, 3))) == \
                vec(qdiv(3, 3 + th), -qdiv(3 + 2 * ell, 3 + th))
    # near-tight band: beta_0^(1/6) e^(2/3) L^(1/3) d^(-1/2) is free of e, L, d
    b0 = vec(Fraction(-4), Fraction(-2), Fraction(3))  # exponents (e, L, d) of beta_0
    assert add(scale(Fraction(1, 6), b0), vec(Fraction(2, 3), Fraction(1, 3), Fraction(-1, 2))) == vec(0, 0, 0)
    # quadratic centering constant and the p-th power algebra at p = 2
    assert 8 * 8 * 2 == 128
    for bnum in range(1, 6):
        for rr in range(1, 6):
            for ee in range(rr, 9):
                ba = Fraction(bnum, 3)
                assert ba * rr * qdiv(1, ee) <= ba * ee * (Fraction(rr, ee) ** 2)
    return "exponent algebra: Phi, d^(3/4)/a^(7/4), d^(3/4)/a^(5/4), a>=52, interpolation, beta_0, quadratic 128"


ALL_CHECKS = [
    check_det_transfer_matrices,
    check_det_chirality_exhaustive,
    check_det_chirality_runs,
    check_det_certificate_monomial,
    check_det_orders_random_points,
    check_det_kronecker_linear_part,
    check_det_two_sites,
    check_det_weighted_cycles,
    check_det_fusion,
    check_det_trXUYU_lemma,
    check_det_two_products,
    check_det_invertible_factor_remarks,
    check_det_invertible_factor_sharpness,
    check_det_diagonalizable_lemma,
    check_cen_gl_gap,
    check_cen_gl_gap_bruteforce,
    check_cen_polynomial_inequalities,
    check_cen_jump_inequality,
    check_cen_isotropic_example,
    check_cen_fano_instance,
    check_cen_arc_instance,
    check_cen_nonsplitting,
    check_cen_generic_shear_count,
    check_pen_vandermonde_sharpness,
    check_pen_corank_elimination,
    check_pen_minor_extraction,
    check_pen_schur_reductions,
    check_pen_not_sharp_remark,
    check_pen_two_sharp_example,
    check_pen_two_low_degrees,
    check_pen_two_cubic_identity,
    check_pen_two_rank_two_test,
    check_pen_two_degenerate_cases,
    check_pen_two_chiral_exhaustive_f2,
    check_pen_two_slice_exhaustive_f2,
    check_pen_two_m2_algebra,
    check_pen_two_conjugation,
    check_pen_potential_inequality,
    check_pen_corank_constants,
    check_pen_maximal_minors,
    check_pen_kernel_sequence_instances,
    check_pen_compression_sanity,
    check_fr_lucas,
    check_fr_line_lemma,
    check_fr_antichain_lexleast,
    check_fr_residues,
    check_fr_bisection_moments,
    check_fr_splits_and_chains,
    check_fr_marking_entropy,
    check_fr_thin_parameters,
    check_fr_main_constants,
    check_fr_tableau_forcing,
    check_fr_cartier_char2,
    check_fr_twoadic,
    check_fr_inseparable_example,
    check_fr_extraction_order,
    check_fl_supermodular_and_increments,
    check_fl_greedy_rearrangement,
    check_fl_apartment_bounds,
    check_fl_threshold_identity,
    check_fl_compression_norm_identity,
    check_fl_layer_split,
    check_fl_dyadic_majorants,
    check_fl_truncation_example,
    check_fl_joint_packing,
    check_fl_positive_least_scores,
    check_fl_sign_tail,
    check_fl_frobenius_descent,
    check_fl_clean_band_support,
    check_fl_dyadic_counting,
    check_fl_packing_constants,
    check_fl_charging_constants,
    check_fl_middle_band_constants,
    check_fl_exponent_tables,
]


def main():
    start = time.perf_counter_ns()
    checks = [_zero_float_self_check] + ALL_CHECKS
    for number, check in enumerate(checks, 1):
        t0 = time.perf_counter_ns()
        message = check()
        elapsed = (time.perf_counter_ns() - t0) // 1000000
        print("PASS %3d [%5d ms] %s" % (number, elapsed, message))
    total = (time.perf_counter_ns() - start) // 1000000
    print("ALL %d CHECKS PASSED in %d ms" % (len(checks), total))
    return 0


if __name__ == "__main__":
    sys.exit(main())
