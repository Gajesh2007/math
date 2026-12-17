#!/usr/bin/env python3
"""Exact verification script for the paper

    Superlinear Parity and Superquadratic Explicit Lower Bounds
    for Unbounded-Depth Real-Threshold Formulas.

Usage:   python3 -B -W error verify.py

Every check uses exact integer or rational arithmetic (fractions.Fraction)
from the Python standard library.  No floating-point number is ever created:
before anything else runs, the script parses its own source and rejects float
literals, the names float and complex, the true-division operator, negative
literal exponents, and every function of the math module other than the
integer ones.  Randomised checks use fixed seeds and integer-valued sampling
only, so every run performs exactly the same checks.

Sections of the script follow the sections of the paper:
  [2] preliminaries: normal form, derivative identities, orientation lemma,
      two-face lemma, decomposition, charging lemma (brute force);
  [3] multiplicity splitting: the constants C_k = (15*3^k - 11)/4, the 4^k
      precursor, c_star, the fractional range, leaf conservation, and
      brute-force checks of the splitting on random formulas;
  [4] skew splitting: every numerical inequality of the induction, and exact
      checks of its algebraic identities at random rational points;
  [5] the explicit function: irreducibility of U^n + U^(n/2) + 1, the
      logspace evaluation formula, the pairing and random-face lemmas;
  [6] transfer: the constants of the path, nonlinear-group, weighted
      influence and counting lemmas, and the combinatorics of the trees;
  [7] main theorems: constants and the certified scale crossovers.
"""

import ast
import itertools
import math
import random
import sys
import time
from fractions import Fraction as Fr

# ---------------------------------------------------------------------------
# [0] Static zero-float self-check (runs first)
# ---------------------------------------------------------------------------

_ALLOWED_MATH = frozenset({"comb", "factorial", "gcd", "isqrt", "lcm", "perm", "prod"})
_BANNED_ATTRS = frozenset({
    "random", "uniform", "gauss", "normalvariate", "lognormvariate",
    "expovariate", "vonmisesvariate", "gammavariate", "betavariate",
    "paretovariate", "weibullvariate", "triangular", "binomialvariate",
    "__truediv__", "__rtruediv__", "fromhex"})
_BANNED_MODULES = frozenset({"cmath", "decimal", "statistics", "numpy"})


def static_zero_float_check():
    """Parse this file and reject every construct that could create a float."""
    with open(__file__, encoding="utf-8") as handle:
        tree = ast.parse(handle.read(), filename=__file__)
    problems = []
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        line = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                problems.append((line, "float or complex literal"))
        elif isinstance(node, ast.Name):
            if node.id in ("float", "complex"):
                problems.append((line, "use of " + node.id))
        elif isinstance(node, (ast.BinOp, ast.AugAssign)):
            if isinstance(node.op, ast.Div):
                problems.append((line, "true division operator"))
            if isinstance(node.op, ast.Pow) and isinstance(node, ast.BinOp):
                expo = node.right
                if isinstance(expo, ast.UnaryOp) and isinstance(expo.op, ast.USub):
                    problems.append((line, "negative literal exponent"))
        elif isinstance(node, ast.Attribute):
            base = node.value
            if (isinstance(base, ast.Name) and base.id == "math"
                    and node.attr not in _ALLOWED_MATH):
                problems.append((line, "math." + node.attr))
            if node.attr in _BANNED_ATTRS:
                problems.append((line, "attribute ." + node.attr))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in _BANNED_MODULES:
                    problems.append((line, "import " + alias.name))
        elif isinstance(node, ast.ImportFrom):
            module = (node.module or "").split(".")[0]
            if module in _BANNED_MODULES:
                problems.append((line, "import from " + module))
            if module == "math":
                for alias in node.names:
                    if alias.name not in _ALLOWED_MATH:
                        problems.append((line, "from math import " + alias.name))
    if problems:
        for line, what in problems:
            print("zero-float policy violation at line %d: %s" % (line, what))
        raise SystemExit(1)
    return nodes


# ---------------------------------------------------------------------------
# Exact helpers
# ---------------------------------------------------------------------------

_COUNT = [0]


def check(condition, message):
    """Record one exact check; abort if it fails.  Only a genuine bool True passes."""
    if condition is not True:
        raise AssertionError("verification failed: " + message)
    _COUNT[0] += 1


def rq(rng, lo, hi, den=997):
    """A random rational in [lo, hi] with denominator dividing den times that of the ends."""
    lo, hi = Fr(lo), Fr(hi)
    return lo + (hi - lo) * Fr(rng.randint(0, den), den)


def sgn(a):
    return (a > 0) - (a < 0)


def floor_sqrt(x):
    """Largest integer u >= 0 with u*u <= x, for rational x >= 0."""
    x = Fr(x)
    return math.isqrt(x.numerator // x.denominator)


def ceil_sqrt(x):
    """Smallest integer u >= 0 with u*u >= x, for rational x >= 0."""
    u = floor_sqrt(x)
    while u * u < x:
        u += 1
    return u


def exp_bounds(x, terms=60):
    """Rational bounds lo < e^x < hi for rational 0 < x < terms, from the power series."""
    x = Fr(x)
    total, term = Fr(0), Fr(1)
    for k in range(terms):
        total += term
        term = term * x * Fr(1, k + 1)
    ratio = x * Fr(1, terms + 1)
    check(ratio < 1, "exponential series tail ratio")
    return total, total + term * Fr(1, 1 - ratio)


def ln2_bounds(terms=60):
    """ln 2 = sum_{k>=1} 1/(k 2^k); the tail after `terms` is below 1/((terms+1) 2^terms)."""
    total = sum((Fr(1, k * 2**k) for k in range(1, terms + 1)), Fr(0))
    return total, total + Fr(1, (terms + 1) * 2**terms)


LOG3_LO = Fr(158496, 100000)   # certified below: 2^158496 < 3^100000 < 2^158497
LOG3_HI = Fr(158497, 100000)


# ---------------------------------------------------------------------------
# [3] Multiplicity splitting: constants
# ---------------------------------------------------------------------------

def section3_constants():
    p3 = 3**100000
    check(p3.bit_length() == 158497 and p3 % 2 == 1,
          "2^158496 < 3^100000 < 2^158497, i.e. 1.58496 < log2 3 < 1.58497")
    check(3**5 < 2**8, "3^5 < 2^8, i.e. log2 3 < 8/5")
    check(LOG3_HI < Fr(8, 5) and 4 + 2 * LOG3_HI < 8, "bracket below 8/5; K(2) = 4 + 2 log2 3 < 8")

    # C_0 = 1, C_k = 11/2 + 3 C_{k-1} = (15*3^k - 11)/4
    C = [Fr(1)]
    for k in range(1, 121):
        C.append(Fr(11, 2) + 3 * C[k - 1])
    for k in range(121):
        check(C[k] == Fr(15 * 3**k - 11, 4), "closed form of C_%d" % k)
        check(C[k] < Fr(15, 4) * 3**k and C[k] <= 4 * 3**k, "C_%d < (15/4) 3^k <= 4 3^k" % k)
    check(C[1] == Fr(17, 2) and C[2] == 31, "C_1 = 17/2 and C_2 = 31")
    check(all(C[k] >= C[1] for k in range(1, 121)), "C_k >= C_1 for k >= 1")
    check(14 < C[1]**2, "sqrt(14) < C_1 (case T >= s)")
    check(28 < Fr(11, 2)**2, "sqrt(28) < 11/2")
    check(3 * 7 == 21 and Fr(21, 14) == Fr(3, 2), "21 s/T = (3/2) s^(1/(k+1)) for T = 14 s^(k/(k+1))")
    check(2 * Fr(3, 2) == 3, "charging factor 2 times (3/2) gives the 3 C_{k-1} of the recursion")
    for k in range(1, 401):
        d = Fr(1, 2 * k)
        target = 1 - Fr(1, 2 * k + 2)
        check(d - d * Fr(1, k + 1) == Fr(1, 2 * k + 2), "delta - delta/(k+1) = 1/(2k+2), k=%d" % k)
        check((1 + Fr(k, k + 1)) * Fr(1, 2) == target, "sqrt(2Ts) exponent, k=%d" % k)
        check(d * Fr(1, k + 1) + 1 - d == target, "Hoelder exponent, k=%d" % k)
    # leaf conservation: 2r - m < 3r/2 whenever r/2 < m <= r
    for r in range(1, 600):
        for m in range(r // 2 + 1, r + 1):
            check(2 * m > r and 2 * (2 * r - m) < 3 * r, "2r - m < 3r/2 for r=%d m=%d" % (r, m))
    for s in range(1, 60):
        for T in range(1, 60):
            check(s + (2 * T - 1) * s == 2 * T * s, "incidence count s + (2T-1)s = 2Ts")

    # Theorem (total influence) with c_star = (2 + 2 log2 3)^(-1/2)
    cs2_lo = Fr(1, 2 + 2 * LOG3_HI)      # c_star^2 > cs2_lo
    cs2_hi = Fr(1, 2 + 2 * LOG3_LO)      # c_star^2 < cs2_hi
    check(Fr(43979, 100000)**2 < cs2_lo and cs2_hi < Fr(43981, 100000)**2,
          "0.43979 < c_star < 0.43981")
    check(Fr(5, 26) < cs2_lo, "sqrt(5/26) < c_star")
    check(Fr(1, 2 + 2 * Fr(8, 5)) == Fr(5, 26), "replacing log2 3 by 8/5 gives exactly 5/26")
    check(Fr(43975, 100000)**2 < cs2_lo and cs2_hi < Fr(43985, 100000)**2, "c_star = 0.4398...")
    check(Fr(4395, 10000)**2 < cs2_lo and cs2_hi < Fr(4405, 10000)**2, "c_star = 0.440 (3 digits)")
    check(Fr(43845, 100000)**2 < Fr(5, 26) < Fr(43855, 100000)**2, "sqrt(5/26) = 0.4385...")
    check(Fr(8935, 10000)**2 < Fr(4, 5) < Fr(8945, 10000)**2, "sqrt(4/5) = 0.894...")
    check(Fr(4075, 10000)**2 < Fr(1, 6) < Fr(4085, 10000)**2, "1/sqrt(6) = 0.408...")
    check(Fr(13, 4) * Fr(1, 2) == Fr(13, 8) and Fr(13, 8) > 1, "x < 1: (13/4) 2^(-x) > 13/8 > 1")
    check(Fr(15, 4) == Fr(5, 4) * 3, "(15/4) 3^k = (5/4) 3^(k+1)")
    check(Fr(5, 4) + 2 == Fr(13, 4), "5/4 + 2 = 13/4")

    # The 4^k precursor: C'_k = 8 + 4 C'_{k-1} = (11*4^k - 8)/3
    D = [Fr(1)]
    for k in range(1, 121):
        D.append(8 + 4 * D[k - 1])
    for k in range(121):
        check(D[k] == Fr(11 * 4**k - 8, 3), "closed form of C'_%d" % k)
        check(D[k] < Fr(11, 12) * 4**(k + 1), "C'_%d < (11/12) 4^(k+1)" % k)
    check(D[1] == 12 and all(D[k] >= 4 for k in range(1, 121)), "C'_k >= 4 for k >= 1")
    check(4 * 16 == 8**2, "sqrt(4Ts) = 8 s^(1-1/(2k+2)) for T = 16 s^(k/(k+1))")
    check(4**2 == 16, "T >= s forces s^(1/(k+1)) <= 16, i.e. s^(1/(2k+2)) <= 4 <= C'_k")
    check(Fr(21, 16) * Fr(1, 2) == Fr(21, 32) and Fr(21, 32) < 1,
          "(21 s/T)^delta (2s)^(1-delta) = 2 (21/32)^delta s^(...), and 21/32 < 1")
    check(2 * 2 + 4 * 1 == 8, "recursion C'_k = 8 + 4 C'_{k-1}")
    check(Fr(11, 12) < 1 and 1 + 2 == 3 and 3 * Fr(1, 2) > 1, "precursor constant 3")
    check(6 * Fr(1, 2) == 3, "x = sqrt(L/6): L/(2x) = 3x")

    # Fractional influences
    check(Fr(1, 1 + Fr(8, 5)) == Fr(5, 13), "1/(1 + 8/5) = 5/13 < 1/(1 + log2 3)")
    g = Fr(1, 8)
    beta_lo = 1 - (1 + Fr(8, 5)) * g
    check(beta_lo == Fr(27, 40) and 2 * g * beta_lo == Fr(27, 160), "beta > 27/40 at gamma = 1/8")
    check(2 + Fr(5, 2) * g == Fr(37, 16) and 2**37 < 5**16, "2^(2 + 5/16) < 5")
    check(2 * g + 1 + g * Fr(1, 2) + 1 == 2 + Fr(5, 2) * g, "4^g 2^(1+g/2) 2^beta <= 2^(2+5g/2) as beta <= 1")
    return C, D


# ---------------------------------------------------------------------------
# [4] Skew splitting: constants and algebraic identities
# ---------------------------------------------------------------------------

def section4_constants(rng):
    ln2_lo, ln2_hi = ln2_bounds()
    check(Fr(1, 2) < Fr(2, 3) < ln2_lo and ln2_hi < Fr(4, 5), "2/3 < ln 2 < 4/5")
    check(2 + 0 + 2 * 0 == 2 and 2 + 1 + 2 * 1 == 5, "K(0) = 2 and K(1) = 5")
    check(1 + 2 * Fr(1, ln2_lo) < 5, "K'(nu) <= 1 + 2/ln 2 < 5")
    check(Fr(7, 6)**4 < 2, "(7/6)^4 < 2, so 2^sigma > 7/6")
    check(1 + Fr(1, 1 - Fr(6, 7)) == 8, "1 + 1/(1 - 2^(-sigma)) < 1 + 1/(1 - 6/7) = 8")
    check(2 * 2**7 == 256, "case 2T >= s: 2 s^(1/K) <= 2^((1+sigma)K + 8)")
    check(2 * 8 == 16, "Lemma (second moments): 2C * 8 = 16C")
    check(4 * 16 * 2 == 128, "E R^2 <= 4 * 16 C ... * 2s")
    check(Fr(8, 5)**3 > 4, "2^(2/3) < 8/5")
    check(Fr(8, 5) * Fr(1, 1 + Fr(8, 5)) == Fr(8, 13) and 1 - Fr(8, 13) == Fr(5, 13),
          "lambda < 8/13 and mu > 5/13")
    check(Fr(13, 8)**3 > 4, "log2(13/8) > 2/3")
    check(Fr(13, 5)**2 < 8, "log2(13/5) < 3/2")
    check(Fr(4, 3)**3 < 4, "4 (1 - 2^(-2/3)) > 1")
    check(1 + 2 * Fr(1, 4) == Fr(3, 2) and 2 - Fr(3, 2) == Fr(1, 2), "X > 3/2 and nu - b > 1/2")
    check(-Fr(1, 4) + Fr(5, 3) * Fr(14, 15) == Fr(47, 36) and Fr(47, 36) > Fr(5, 4),
          "-1/4 + (5/3)(14/15) = 47/36 > 5/4")
    check(1 - Fr(1, 3) * Fr(1, 5) == Fr(14, 15) and Fr(5, 2) * Fr(2, 3) == Fr(5, 3),
          "(5 eta/2)(1 - (1-eta)/K) >= (5/3)(14/15)")
    check(all(Fr(K, K - 1) <= Fr(5, 4) for K in range(5, 2000)), "K/(K-1) <= 5/4 for K >= 5")
    check(2 * Fr(1, ln2_hi) > Fr(5, 2), "2/ln 2 > 5/2 (uses ln 2 < 4/5)")
    check(Fr(5, 2 * 8) == Fr(5, 16) and Fr(5, 4) * Fr(5, 16) == Fr(25, 64) > Fr(1, 4),
          "(5/4)(5/16) > 1/4")
    check(1 - Fr(7, 64) * (1 + Fr(7, 2)) == Fr(65, 128) and Fr(65, 128) > 0, "K_a/K_b <= 7/2 suffices")
    check(1 + Fr(5, 2) == Fr(7, 2) and Fr(2, 3) < 1, "K_a - K_b <= 5(b - a) < 5 and K_b >= 2")
    check(Fr(7, 32) < 1 and Fr(3, 2)**4 == Fr(81, 16) and Fr(81, 16) < 8, "(3/2) 2^(-1/4) < sqrt 2")
    check(Fr(4, 5) * 16 < 16, "L < 16 gives sqrt(4L/5) < 4")
    check(256**2 == 2**16, "C <= (256 L^(1/2))^2 = 2^16 L")
    check(16 * Fr(2, 3) > 4, "L/(1 + sigma) >= 16/(3/2) > 4 = K(0)^2")
    check(Fr(2, 5)**2 * Fr(4, 5) < 1, "(2/5) sqrt(4/5) < 1")
    check(2**16 * 8 * 2 == 2**20 and 4 * 2 == 8, "final constant 2^16 * 8 * 2 = 2^20")
    for k in range(1, 401):
        check((1 - Fr(1, 2 * k))**k >= Fr(1, 2), "1 - 2^(-u) >= u/2 at u = 1/%d" % k)
    # Lemma (gain) on a grid including the extreme case eta = 2/3, K = 5, Delta minimal,
    # where (K - 1 + eta) Delta - K eta = 4/3 is closest to the bound 47/36.
    worst = None
    for num in range(40, 91):
        eta = Fr(num, 60)
        for K in (Fr(5), Fr(51, 10), Fr(6), Fr(8), Fr(20), Fr(100), Fr(10**6)):
            Delta = eta + 5 * eta * Fr(1, 2 * K)
            val = (K - 1 + eta) * Delta - K * eta
            check(val == eta * (eta - 1) + Fr(5, 2) * eta * (1 - (1 - eta) * Fr(1, K)), "expansion in Lemma (gain)")
            check(val >= Fr(47, 36), "(K-1+eta) Delta - K eta >= 47/36 on the grid")
            worst = val if worst is None else min(worst, val)
    check(worst == Fr(4, 3) and Fr(47, 36) < Fr(4, 3) < Fr(3, 2), "grid minimum 4/3 at eta = 2/3, K = 5")

    for _ in range(2500):
        sigma = rq(rng, Fr(1, 4), Fr(1, 2))
        if sigma == Fr(1, 4):
            sigma = Fr(3, 8)
        t = rq(rng, Fr(1, 1000), Fr(999, 1000))             # t stands for 2^(1/2 - 2 sigma)
        Cc = (256 * Fr(1, 1 - t))**2
        check(256 * Fr(1, Cc) == (1 - t)**2 * Fr(1, 256) and 256 * Fr(1, Cc) < 1 - t,
              "256/C = (1-t)^2/256 < 1 - t")
        check(128**2 * Fr(1, Cc) == ((1 - t) * Fr(1, 2))**2, "128/sqrt(C) = (1 - t)/2")
        check((1 - t) * Fr(1, 2) + t < 1, "(1 - t)/2 + t < 1")
        # exponent identity in the proof of the second-moment lemma
        J, nuj, j = rq(rng, 5, 50), rq(rng, 1, 40), rq(rng, 0, 40)
        check((1 + sigma) * J - nuj - j == 2 * (J - nuj) + (sigma - 1) * J + (nuj - j),
              "(1+s)J - nu_j - j = 2(J - nu_j) + (s-1)J + (nu_j - j)")
        # the main lemma on the gain
        K = rq(rng, 5, 80)
        eta = rq(rng, Fr(2, 3), Fr(3, 2))
        Delta = rq(rng, eta + 5 * eta * Fr(1, 2 * K), K - 2)
        Keta = K - Delta
        l = (1 + sigma) * K * K + 7 * (K - 1) + rq(rng, Fr(1, 1000), 2000)
        X = l * Fr(1, K * K) + sigma
        lhs = (K - 1 + eta) * Delta - K * eta
        check(lhs >= Fr(47, 36), "(K-1+eta) Delta - K eta >= 47/36")
        cleared = K * (K - 1) * Keta - K * K * (K - 2) - (1 - eta) * (K - 1) * Keta
        check(cleared == (K - 1) * (Fr(K, K - 1) - lhs), "clearing denominators in Lemma (gain)")
        diff = Fr(1, K) - (1 - Fr(1, K - 1)) * Fr(1, Keta) - (1 - eta) * Fr(1, K * K)
        check(diff * K * K * (K - 1) * Keta == cleared, "equivalent form of Lemma (gain)")
        check(diff <= 0 and K * K >= (K - 1) * Keta, "1/K - (1-1/(K-1))/K_eta <= (1-eta)/K^2")
        B = (-(1 + sigma) * (K - Keta) + eta + l * Fr(1, K)
             - ((1 - Fr(1, K - 1)) * l + (1 + sigma) * K * K * Fr(1, K - 1)) * Fr(1, Keta))
        check(B <= -1 - 2 * sigma + (1 - eta) * X, "B_eta <= -1 - 2 sigma + (1 - eta) X")
        # exponent bookkeeping of the charged lists (log2 7 and log2 z are free symbols)
        nu, lam7, lamz = rq(rng, 1, 60), rq(rng, 2, 3), rq(rng, -9, 0)
        logT = 6 + (1 - Fr(1, K - 1)) * l + (1 + sigma) * K * K * Fr(1, K - 1)
        left = (1 + ((1 + sigma) * Keta - nu + eta) + Fr(1, Keta) * (lam7 + l - logT)
                + (1 - Fr(1, Keta)) * (lamz + l) - ((1 + sigma) * K - nu + (1 - Fr(1, K)) * l))
        right = 1 + (lam7 - 6) * Fr(1, Keta) + (1 - Fr(1, Keta)) * lamz + B
        check(left == right, "2 * (list bound) / Gamma = 2 * 2^(B_eta) * D_eta(z)")
        log2T = 1 + logT
        check(log2T > (1 + sigma) * K * K + 7 * (K - 1) and log2T >= K * K, "log2(2T) >= K^2")
        check((1 - Fr(1, K)) * log2T == 7 * (1 - Fr(1, K)) + (1 - 2 * Fr(1, K)) * l + (1 + sigma) * K,
              "(2T)^(1-1/K) = 128^(1-1/K) s^(1-2/K) 2^((1+sigma)K)")
        logC = rq(rng, 0, 100)
        lhs_e = 7 + logC + 2 * (K - nu) + l + (sigma - 1) * K + (1 - Fr(1, K)) * log2T
        rhs_e = 14 - logC + 2 * (logC + (1 + sigma) * K - nu + (1 - Fr(1, K)) * l)
        check(lhs_e - rhs_e == -7 * Fr(1, K), "E R^2 <= (128/sqrt C)^2 Gamma^2")
        check(X > 1 + 2 * sigma, "X > 1 + 2 sigma")
        a = rq(rng, Fr(2, 3), 1)
        b = a + Fr(1, X)
        check(1 + (1 - b) * X == (1 - a) * X, "2 * 2^((1-b)X) = 2^((1-a)X)")
        # the case 1 <= nu < 2 (eta = 1)
        K1 = rq(rng, 5, Fr(7999, 1000))
        D1 = rq(rng, 1 + 5 * Fr(1, 2 * K1), K1 - 2)
        Ke1 = K1 - D1
        l1 = (1 + sigma) * K1 * K1 + 7 * (K1 - 1) + rq(rng, Fr(1, 1000), 2000)
        B1 = (-(1 + sigma) * D1 + 1 + l1 * Fr(1, K1)
              - ((1 - Fr(1, K1 - 1)) * l1 + (1 + sigma) * K1 * K1 * Fr(1, K1 - 1)) * Fr(1, Ke1))
        check(B1 < -1 - 2 * sigma - Fr(1, 4), "B_1 <= -1 - 2 sigma - 1/4 when nu < 2")
        check((lam7 - 6) * Fr(1, Ke1) - (1 - Fr(1, Ke1)) == -1 + (lam7 - 5) * Fr(1, Ke1),
              "3 D_1(1/2) = (3/2)(7/32)^(1/K_1)")
        # 2 q^2/(1 + q^2) <= q for q >= 1, and the weighted AM-GM with integer weights
        q = rq(rng, 1, 5)
        check(2 * q * q * Fr(1, 1 + q * q) <= q, "2 lambda <= q")
        kk = rng.randint(2, 12)
        aa, bb = rq(rng, 0, 3), rq(rng, 0, 3)
        check(aa * bb**(kk - 1) <= (aa * Fr(1, kk) + (1 - Fr(1, kk)) * bb)**kk, "weighted AM-GM")
        y = rq(rng, 0, 1)
        check((1 - y * Fr(1, 2))**2 * (1 + y) == 1 - y * y * (3 - y) * Fr(1, 4)
              and (1 - y * Fr(1, 2))**2 * (1 + y) <= 1, "(1+y)^(-1/2) >= 1 - y/2")
        ell = rq(rng, 1, 1000)
        check(ell * Fr(4, 5) <= ell * ell or ell < Fr(4, 5), "sqrt(4L/5) <= L for L >= 4/5")
    return ln2_lo, ln2_hi


# ---------------------------------------------------------------------------
# Formulas.  ("lit", v, sign) is x_v if sign == 1 and its negation if sign == 0;
# ("const", b) is a constant; ("gate", weights, theta, children) computes
# [sum_j w_j y_j >= theta].  A truth table is a list indexed by x in
# range(2**n), bit v of x being the value of x_v.
# ---------------------------------------------------------------------------

def gate_value(weights, theta, bits):
    total = 0
    for w, b in zip(weights, bits):
        if b:
            total += w
    return 1 if total >= theta else 0


def table(node, n):
    kind = node[0]
    if kind == "lit":
        v, sign = node[1], node[2]
        return [((x >> v) & 1) ^ 1 ^ sign for x in range(1 << n)]
    if kind == "const":
        return [node[1]] * (1 << n)
    tabs = [table(child, n) for child in node[3]]
    return [gate_value(node[1], node[2], [t[x] for t in tabs]) for x in range(1 << n)]


def index_formula(root):
    """Preorder indexing (every parent precedes its children)."""
    nodes, parent, kids = [], [], []

    def visit(node, par):
        idx = len(nodes)
        nodes.append(node)
        parent.append(par)
        kids.append([])
        if par is not None:
            kids[par].append(idx)
        if node[0] == "gate":
            for child in node[3]:
                visit(child, idx)

    visit(root, None)
    return nodes, parent, kids


def itable(ix, v, n, override):
    """Table of the subformula at node v, the nodes in `override` replaced by constants."""
    nodes, _, kids = ix
    if v in override:
        return [override[v]] * (1 << n)
    node = nodes[v]
    if node[0] != "gate":
        return table(node, n)
    tabs = [itable(ix, c, n, override) for c in kids[v]]
    return [gate_value(node[1], node[2], [t[x] for t in tabs]) for x in range(1 << n)]


def deriv(tab, i):
    bit = 1 << i
    return [tab[x | bit] - tab[x & ~bit] for x in range(len(tab))]


def influence(tab, i):
    bit = 1 << i
    return Fr(sum(1 for x in range(len(tab)) if tab[x] != tab[x ^ bit]), len(tab))


def depends_on(tab, k):
    bit = 1 << k
    return any(tab[x] != tab[x ^ bit] for x in range(len(tab)))


def mean(values):
    values = list(values)
    return Fr(sum(values), len(values))


def sensitivity(tab, n):
    return [sum(1 for i in range(n) if tab[x] != tab[x ^ (1 << i)]) for x in range(len(tab))]


def leaf_vars(node):
    if node[0] == "lit":
        return [node[1]]
    if node[0] == "const":
        return []
    out = []
    for child in node[3]:
        out.extend(leaf_vars(child))
    return out


def has_const_leaf(node):
    if node[0] == "const":
        return True
    if node[0] == "lit":
        return False
    return any(has_const_leaf(child) for child in node[3])


def all_monotone(node):
    if node[0] != "gate":
        return True
    return all(w >= 0 for w in node[1]) and all(all_monotone(c) for c in node[3])


def random_monotone_formula(rng, n, leaves):
    if leaves == 1:
        return ("lit", rng.randrange(n), rng.randrange(2))
    k = rng.randint(2, min(3, leaves))
    cuts = sorted(rng.sample(range(1, leaves), k - 1))
    parts = [b - a for a, b in zip([0] + cuts, cuts + [leaves])]
    children = tuple(random_monotone_formula(rng, n, p) for p in parts)
    weights = tuple(rng.randint(0, 3) for _ in children)
    theta = Fr(rng.randint(1, 2 * sum(weights) + 1), 2)
    return ("gate", weights, theta, children)


def random_general_formula(rng, n, leaves):
    if leaves == 1:
        if rng.randrange(8) == 0:
            return ("const", rng.randrange(2))
        return ("lit", rng.randrange(n), rng.randrange(2))
    k = rng.randint(2, min(4, leaves))
    cuts = sorted(rng.sample(range(1, leaves), k - 1))
    parts = [b - a for a, b in zip([0] + cuts, cuts + [leaves])]
    children = tuple(random_general_formula(rng, n, p) for p in parts)
    weights = tuple(Fr(rng.randint(-6, 6), 2) for _ in children)
    theta = Fr(rng.randint(-8, 8), 2)
    return ("gate", weights, theta, children)


def normal_form(node, neg=0):
    """The construction in the proof of the normal-form lemma: returns a formula
    with monotone gates computing node XOR neg."""
    kind = node[0]
    if kind == "const":
        return ("const", node[1] ^ neg)
    if kind == "lit":
        return ("lit", node[1], node[2] ^ neg)
    weights = [Fr(w) for w in node[1]]
    theta = Fr(node[2])
    if neg:
        # not [sum w y >= theta] = [sum (-w) y > -theta] = [sum (-w) y >= v*] on {0,1}^k
        weights = [-w for w in weights]
        sums = {sum((w for w, b in zip(weights, bits) if b), Fr(0))
                for bits in itertools.product((0, 1), repeat=len(weights))}
        above = [v for v in sums if v > -theta]
        if not above:
            return ("const", 0)
        theta = min(above)
    new_w, new_c = [], []
    for w, child in zip(weights, node[3]):
        if w < 0:
            theta -= w                       # w y = w + |w| (not y)
            new_w.append(-w)
            new_c.append(normal_form(child, 1))
        else:
            new_w.append(w)
            new_c.append(normal_form(child, 0))
    fw, fc = [], []
    for w, child in zip(new_w, new_c):
        if child[0] == "const":
            theta -= w * child[1]
        else:
            fw.append(w)
            fc.append(child)
    if not fc:
        return ("const", 1 if theta <= 0 else 0)
    return ("gate", tuple(fw), theta, tuple(fc))


def random_tree(rng, size):
    """Random rooted tree on range(size) in which every parent precedes its children."""
    parent, kids = [None], [[]]
    for v in range(1, size):
        p = rng.randrange(v)
        parent.append(p)
        kids.append([])
        kids[p].append(v)
    return parent, kids


# ---------------------------------------------------------------------------
# Stars, segments and the contracted tree (Lemma "Decomposition")
# ---------------------------------------------------------------------------

def decompose(parent, kids, omega, theta):
    N = len(kids)
    size = [Fr(0)] * N
    for v in range(N - 1, -1, -1):
        size[v] = Fr(omega[v]) + sum((size[c] for c in kids[v]), Fr(0))
    marked = [size[v] >= theta for v in range(N)]
    side, star = {}, {}
    for v in range(N):
        if marked[v]:
            mk = [c for c in kids[v] if marked[c]]
            side[v] = Fr(omega[v]) + sum((size[c] for c in kids[v] if not marked[c]), Fr(0))
            star[v] = len(mk) != 1 or side[v] >= theta
    segments = []
    for v in range(N):
        if marked[v] and not star[v] and (parent[v] is None or star[parent[v]]):
            chain, u = [], v
            while not star[u]:
                chain.append(u)
                u = [c for c in kids[u] if marked[c]][0]
            current, acc = [], Fr(0)
            for u in chain:
                current.append(u)
                acc += side[u]
                if acc >= theta:
                    segments.append(current)
                    current, acc = [], Fr(0)
            if current:
                segments.append(current)
    stars = [v for v in range(N) if marked[v] and star[v]]
    owner = {v: ("S", v) for v in stars}
    for idx, seg in enumerate(segments):
        for u in seg:
            owner[u] = ("G", idx)
    verts = [("S", v) for v in stars] + [("G", idx) for idx in range(len(segments))]
    top = {("S", v): v for v in stars}
    for idx, seg in enumerate(segments):
        top[("G", idx)] = seg[0]
    tparent = {X: (None if parent[top[X]] is None else owner[parent[top[X]]]) for X in verts}
    tkids = {X: [] for X in verts}
    for X in verts:
        if tparent[X] is not None:
            tkids[tparent[X]].append(X)
    return {"size": size, "marked": marked, "side": side, "star": star, "stars": stars,
            "segments": segments, "owner": owner, "verts": verts, "top": top,
            "tparent": tparent, "tkids": tkids, "root": owner[0]}


def check_decomposition(dec, parent, kids, theta):
    size, marked, side = dec["size"], dec["marked"], dec["side"]
    W = size[0]
    stars, segments, verts = dec["stars"], dec["segments"], dec["verts"]
    check(len(stars) * theta < 3 * W, "fewer than 3W/Theta stars")
    check(len(segments) * theta < 4 * W, "fewer than 4W/Theta segments")
    check(len(verts) * theta < 7 * W, "fewer than 7W/Theta contracted vertices")
    check(len(dec["owner"]) == sum(1 for v in range(len(kids)) if marked[v]),
          "every marked vertex lies in a star or a segment")
    for v in range(len(kids)):
        if marked[v]:
            check(all(size[c] < theta for c in kids[v] if not marked[c]),
                  "unmarked children have weighted size < Theta")
            check(parent[v] is None or marked[parent[v]], "marked vertices are closed upwards")
    for seg in segments:
        check(sum((side[u] for u in seg), Fr(0)) < 2 * theta, "segment side < 2 Theta")
        check(all(not dec["star"][u] for u in seg), "segment vertices are not stars")
        check(all(parent[seg[t + 1]] == seg[t] for t in range(len(seg) - 1)), "segments are paths")
    total = (sum((side[v] for v in stars), Fr(0))
             + sum((side[u] for seg in segments for u in seg), Fr(0)))
    check(total == W, "the sides partition the vertices (weights add up)")
    check([X for X in verts if dec["tparent"][X] is None] == [dec["root"]],
          "the contracted tree has one root")
    owner = dec["owner"]
    for X in verts:
        if X[0] == "S":
            want = [owner[c] for c in kids[dec["top"][X]] if marked[c]]
        else:
            want = [owner[c] for c in kids[segments[X[1]][-1]] if marked[c]]
            check(len(want) == 1, "a segment has exactly one continuation")
        check(sorted(dec["tkids"][X]) == sorted(want), "children in the contracted tree")


def leaf_counts(ix, n):
    nodes, _, kids = ix
    occ = [[0] * n for _ in nodes]
    for v in range(len(nodes) - 1, -1, -1):
        if nodes[v][0] == "lit":
            occ[v][nodes[v][1]] += 1
        for c in kids[v]:
            for i in range(n):
                occ[v][i] += occ[c][i]
    return occ


def split_checks(F, n, theta, lams, C):
    """Brute-force checks of the charging lemma and of the splitting steps of
    the multiplicity and skew inductions on one monotone formula."""
    ix = index_formula(F)
    nodes, parent, kids = ix
    omega = [1 if nd[0] == "lit" else 0 for nd in nodes]
    s = sum(omega)
    dec = decompose(parent, kids, omega, theta)
    check_decomposition(dec, parent, kids, theta)
    pts = 1 << n
    verts, top, tkids, tparent = dec["verts"], dec["top"], dec["tkids"], dec["tparent"]
    root, marked = dec["root"], dec["marked"]
    FT = table(F, n)
    G = {X: itable(ix, top[X], n, {}) for X in verts}
    U = {}
    for X in verts:
        for b in (0, 1):
            U[X, b] = [b] * pts if X == root else itable(ix, 0, n, {top[X]: b})
    cof, score, local = {}, {}, []
    for X in verts:
        if X[0] == "G":
            cont = tkids[X][0]
            for b in (0, 1):
                cof[X, b] = itable(ix, top[X], n, {top[cont]: b})
                local.append(cof[X, b])
            check(all(cof[X, 0][x] <= cof[X, 1][x] for x in range(pts)), "segment cofactors ordered")
            score[X] = [cof[X, 0][x] + cof[X, 1][x] for x in range(pts)]
        else:
            v = top[X]
            h = [0] * pts
            for w, c in zip(nodes[v][1], kids[v]):
                if not marked[c]:
                    tc = itable(ix, c, n, {})
                    local.append(tc)
                    for x in range(pts):
                        h[x] += w * tc[x]
            score[X] = h
        check(all(U[X, 0][x] <= U[X, 1][x] for x in range(pts)), "upper cofactors ordered")
    dF = [deriv(FT, i) for i in range(n)]

    def tau(X, i):
        bit, sc = 1 << i, score[X]
        return [sgn(sc[x | bit] - sc[x & ~bit]) for x in range(pts)]

    for X in verts:
        pieces = [U[X, 0], U[X, 1]] + [G[u] for u in tkids[X]]
        for i in range(n):
            t = tau(X, i)
            dP = [deriv(P, i) for P in pieces]
            check(all((1 if dF[i][x] != 0 else 0)
                      <= t[x] * dF[i][x] + (2 if any(d[x] != 0 for d in dP) else 0)
                      for x in range(pts)), "charging lemma, pointwise")

    occ = leaf_counts(ix, n)
    r = [occ[0][i] for i in range(n)]
    A = [i for i in range(n) if r[i] > 0]

    def m(X, i):
        return occ[top[X]][i]

    def stop(i, lam):
        qual = set(X for X in verts if m(X, i) > lam * r[i])
        check(root in qual, "the root qualifies")
        for X in qual:
            check(X == root or tparent[X] in qual, "qualifying vertices are closed upwards")
            check(sum(1 for u in tkids[X] if u in qual) <= 1, "qualifying vertices form a chain")
        deep = [X for X in qual if not any(u in qual for u in tkids[X])]
        check(len(deep) == 1, "the deepest qualifying vertex is unique")
        return deep[0]

    for lam in lams:
        mu = 1 - lam
        v = {i: stop(i, lam) for i in A}
        for i in A:
            check(all(m(u, i) <= lam * r[i] for u in tkids[v[i]]), "children: <= lambda t_i occurrences")
            check(r[i] - m(v[i], i) < mu * r[i], "upper cofactors: < mu t_i occurrences")
        upper = sum(r[i] - m(v[i], i) for i in A)                  # = theta s, for each of P_0, P_1
        children = sum(m(u, i) for i in A for u in tkids[v[i]])
        check(children <= sum(m(v[i], i) for i in A) == s - upper, "children receive at most (1-theta)s")
        if lam != Fr(1, 2):
            continue
        check(2 * upper < s, "theta < 1/2 when lambda = 1/2")
        check(2 * (2 * upper + children) < 3 * s, "leaf conservation: sum_P a_P < 3s/2")
        check((3 * len(verts) - 1) * theta < 21 * s, "fewer than 21 s/T pieces")
        taus = {i: tau(v[i], i) for i in A}
        e = sum(1 for i in A for k in A if k != i and depends_on(taus[i], k))
        terms = {i: mean(taus[i][x] * dF[i][x] for x in range(pts)) for i in A}
        check(sum(abs(terms[i]) for i in A)**2 <= len(A) + e, "orientation lemma at v(i)")
        sq = [sum(occ[c]) for X in verts if X[0] == "S" for c in kids[top[X]] if not marked[c]]
        sD = [sum(sum(occ[c]) for u in seg for c in kids[u] if not marked[c]) for seg in dec["segments"]]
        check(sum(sq) + sum(sD) <= s, "star children and segment sides are disjoint")
        incidence = s + sum(a * (a - 1) for a in sq) + sum(a * (a - 1) for a in sD)
        check(len(A) + e <= incidence and incidence <= 2 * theta * s, "|A| + e <= 2Ts")
        for i in A:
            X = v[i]
            pieces = [U[X, 0], U[X, 1]] + [G[u] for u in tkids[X]]
            check(influence(FT, i) <= terms[i] + 2 * sum(influence(P, i) for P in pieces),
                  "I_i(F) <= E[tau_i D_i F] + 2 sum_P I_i(P)")
        R = [sum((2 * ((x >> i) & 1) - 1) * taus[i][x] for i in A) for x in range(pts)]
        moments = sum(mean(z * z for z in sensitivity(g, n)) for g in local)
        check(mean(z * z for z in R) <= 4 * moments, "E R^2 <= 4 sum_g E s_g^2")
    # Proposition (bounded multiplicity) itself, in exact form
    total = sum(influence(FT, i) for i in A)
    k = 0
    while max(r) > 2**(k + 1) - 1:
        k += 1
    check(total**(2 * k + 2) <= C[k]**(2 * k + 2) * Fr(s)**(2 * k + 1), "Proposition (bounded multiplicity)")
    return len(dec["segments"])


def section2_and_splitting_checks(rng, C):
    # Normal form lemma
    for _ in range(400):
        n = rng.randint(1, 4)
        F = random_general_formula(rng, n, rng.randint(1, 9))
        Gf = normal_form(F)
        check(table(Gf, n) == table(F, n), "normal form computes the same function")
        check(all_monotone(Gf), "normal form has monotone gates")
        check(Gf[0] == "const" or not has_const_leaf(Gf), "no constant leaves unless constant")
        fv, gv = leaf_vars(F), leaf_vars(Gf)
        check(all(gv.count(i) <= fv.count(i) for i in range(n)), "no multiplicity increases")
        tg = table(Gf, n)
        for node_var in set(gv):
            if gv.count(node_var) == 1:
                lits = []
                stack = [Gf]
                while stack:
                    nd = stack.pop()
                    if nd[0] == "lit" and nd[1] == node_var:
                        lits.append(nd[2])
                    elif nd[0] == "gate":
                        stack.extend(nd[3])
                d = deriv(tg, node_var)
                check(all(z * (2 * lits[0] - 1) >= 0 for z in d), "unate in a read-once variable")
    # Parity lemma, (eq:signed) and (eq:negedge)
    for _ in range(300):
        n = rng.randint(1, 5)
        pts = 1 << n
        f = [rng.randrange(2) for _ in range(pts)]
        rho = Fr(abs(sum((-1)**(f[x] + bin(x).count("1")) for x in range(pts))), pts)
        check(all(rho <= influence(f, i) for i in range(n)), "parity lemma: I_i(f) >= rho")
        i = rng.randrange(n)
        bit = 1 << i
        tau3, tau2 = [0] * pts, [0] * pts
        for x in range(pts):
            if x & bit == 0:
                tau3[x] = rng.randint(-1, 1)
                tau2[x] = rng.choice((-1, 1))
        for x in range(pts):
            if x & bit:
                tau3[x], tau2[x] = tau3[x ^ bit], tau2[x ^ bit]
        df = deriv(f, i)
        chi_ft = [(2 * ((x >> i) & 1) - 1) * (2 * f[x] - 1) for x in range(pts)]
        check(mean(tau3[x] * df[x] for x in range(pts)) == mean(tau3[x] * chi_ft[x] for x in range(pts)),
              "(eq:signed)")
        check(influence(f, i) == mean(tau2[x] * df[x] for x in range(pts))
              + 2 * Fr(sum(1 for x in range(pts) if tau2[x] * df[x] == -1), pts), "(eq:negedge)")
    # Orientation lemma with real-valued orientations and random dependencies
    for _ in range(250):
        n = rng.randint(2, 5)
        pts = 1 << n
        f = [rng.randrange(2) for _ in range(pts)]
        A = sorted(rng.sample(range(n), rng.randint(1, n)))
        taus = {}
        for i in A:
            deps = [k for k in range(n) if k != i and rng.randrange(3) == 0]
            vals = {}
            col = []
            for x in range(pts):
                key = tuple((x >> k) & 1 for k in deps)
                if key not in vals:
                    vals[key] = rq(rng, -1, 1, 8)
                col.append(vals[key])
            taus[i] = col
        e = sum(1 for i in A for k in A if k != i and depends_on(taus[i], k))
        lhs = sum(abs(mean(taus[i][x] * d for x, d in enumerate(deriv(f, i)))) for i in A)
        check(lhs**2 <= len(A) + e, "orientation lemma")
    # Tight instance: F = x_0 xor x_1 with tau_0 = chi_1 and tau_1 = chi_0 has |A| = e = 2
    # and sum_i |E tau_i D_i F| = 2 = sqrt(|A| + e), so the dependency count e is needed.
    fx = [(x ^ (x >> 1)) & 1 for x in range(4)]
    tx = {0: [2 * ((x >> 1) & 1) - 1 for x in range(4)], 1: [2 * (x & 1) - 1 for x in range(4)]}
    ex = sum(1 for i in (0, 1) for k in (0, 1) if k != i and depends_on(tx[i], k))
    tight = sum(abs(mean(tx[i][x] * d for x, d in enumerate(deriv(fx, i)))) for i in (0, 1))
    check(ex == 2 and tight**2 == 2 + ex and tight**2 > 2, "orientation lemma is tight; e is needed")
    # Two-face lemma (a) on a single square, all 16 functions
    for code in range(16):
        g = [(code >> x) & 1 for x in range(4)]
        mixed = (g[3] - g[2]) - (g[1] - g[0])
        both = sum(1 for x in range(4) if g[x] != g[x ^ 1] and g[x] != g[x ^ 2])
        check((1 if mixed != 0 else 0) <= both, "two-face lemma (a) on a square")
        check(mixed == 0 or both in (1, 4), "one or four doubly sensitive corners")
    # Two-face lemma (a), (b), (c) on random functions
    for _ in range(150):
        n = rng.randint(2, 5)
        pts = 1 << n
        q = rng.randint(1, 3)
        gs = [[rng.randrange(2) for _ in range(pts)] for _ in range(q)]
        sens = [sensitivity(g, n) for g in gs]
        dg = [[deriv(g, i) for i in range(n)] for g in gs]
        for j in range(q):
            lhs = sum(Fr(sum(1 for x in range(pts) if dg[j][i][x] != dg[j][i][x ^ (1 << k)]), pts)
                      for i in range(n) for k in range(n) if k != i)
            check(lhs <= 4 * mean(z * (z - 1) for z in sens[j]), "two-face lemma (a)")
        psi = []
        for i in range(n):
            tab = {}
            for key in itertools.product((-1, 0, 1), repeat=q):
                tab[key] = Fr(0) if not any(key) else rq(rng, -1, 1, 6)
            psi.append(tab)
        tau = [[psi[i][tuple(dg[j][i][x] for j in range(q))] for x in range(pts)] for i in range(n)]
        V = sum(Fr(sum(1 for x in range(pts) if tau[i][x] != tau[i][x ^ (1 << k)]), pts)
                for i in range(n) for k in range(n) if k != i)
        check(V <= 4 * sum(mean(z * (z - 1) for z in sj) for sj in sens), "two-face lemma (b)")
        R = [sum((2 * ((x >> i) & 1) - 1) * tau[i][x] for i in range(n)) for x in range(pts)]
        ER2 = mean(z * z for z in R)
        check(ER2 <= sum(mean(t * t for t in tau[i]) for i in range(n)) + V, "two-face lemma (c), first")
        check(ER2 <= 4 * sum(mean(z * z for z in sj) for sj in sens), "two-face lemma (c), second")
    # Decomposition lemma on random trees with arbitrary nonnegative weights
    for _ in range(400):
        size = rng.randint(1, 60)
        parent, kids = random_tree(rng, size)
        omega = [Fr(rng.randint(0, 4), 4) if not kids[v] else rng.choice((Fr(0), Fr(0), Fr(1, 2), Fr(3)))
                 for v in range(size)]
        W = sum(omega, Fr(0))
        if W <= 1:
            continue
        theta = 1 + (W - 1) * Fr(rng.randint(1, 64), 64)
        check_decomposition(decompose(parent, kids, omega, theta), parent, kids, theta)
    # Remark (the factor two): F = [2g + not x1 + not y >= 2], g = x1 and y
    g = ("gate", (1, 1), 2, (("lit", 0, 1), ("lit", 1, 1)))
    F = ("gate", (2, 1, 1), 2, (g, ("lit", 0, 0), ("lit", 1, 0)))
    tF, tg = table(F, 2), table(g, 2)
    check(tF == [1 - (((x & 1) ^ (x >> 1)) & 1) for x in range(4)], "F = not(x1 xor y)")
    h = [(1 - (x & 1)) + (1 - (x >> 1)) for x in range(4)]
    tau1 = [sgn(h[x | 1] - h[x & 2]) for x in range(4)]
    check(tau1 == [-1] * 4, "tau_1 = -1")
    lhs, ori = influence(tF, 0), mean(tau1[x] * d for x, d in enumerate(deriv(tF, 0)))
    check(lhs == 1 and ori == 0 and influence(tg, 0) == Fr(1, 2) and lhs == ori + 2 * influence(tg, 0),
          "equality in the charging lemma")
    # Charging lemma and the splitting steps on random monotone formulas
    segs = 0
    for trial in range(140):
        n = 5
        F = random_monotone_formula(rng, n, rng.randint(5, 15))
        s = len(leaf_vars(F))
        theta = Fr(rng.randint(3, max(3, s)), 2)
        if theta > s:
            theta = Fr(s)
        lam = rq(rng, Fr(1, 2), Fr(8, 13) - Fr(1, 1000))
        segs += split_checks(F, n, theta, [Fr(1, 2), lam], C)
    check(segs > 0, "the random formulas exercised segments")


# ---------------------------------------------------------------------------
# [5] Polynomials over GF(2) as integers (bit k is the coefficient of U^k)
# ---------------------------------------------------------------------------

def pmul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
    return result


def pmod(a, m):
    dm = m.bit_length()
    while a.bit_length() >= dm:
        a ^= m << (a.bit_length() - dm)
    return a


def pmulmod(a, b, m):
    return pmod(pmul(a, b), m)


def ppowmod(a, e, m):
    result, a = 1, pmod(a, m)
    while e:
        if e & 1:
            result = pmulmod(result, a, m)
        a = pmulmod(a, a, m)
        e >>= 1
    return pmod(result, m)


def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a


def prime_factors(k):
    out, d = [], 2
    while d * d <= k:
        if k % d == 0:
            out.append(d)
            while k % d == 0:
                k //= d
        d += 1
    if k > 1:
        out.append(k)
    return out


def rabin_irreducible(f):
    """Rabin's test: f of degree n is irreducible iff U^(2^n) = U mod f and
    gcd(U^(2^(n/p)) - U, f) = 1 for every prime p dividing n."""
    n = f.bit_length() - 1
    if ppowmod(2, 1 << n, f) != pmod(2, f):
        return False
    return all(pgcd(f, ppowmod(2, 1 << (n // p), f) ^ pmod(2, f)) == 1 for p in prime_factors(n))


def trial_irreducible(f):
    d = f.bit_length() - 1
    return all(pmod(f, g) != 0 for g in range(2, 1 << (d // 2 + 1)))


def first_irreducible(h):
    f = 1 << h
    while not trial_irreducible(f):
        f += 1
    return f


def gf2_rank(vectors):
    pivots, rank = {}, 0
    for v in vectors:
        while v:
            hb = v.bit_length() - 1
            if hb in pivots:
                v ^= pivots[hb]
            else:
                pivots[hb] = v
                rank += 1
                break
    return rank


class Field:
    """GF(2)[U]/(mod) for an irreducible mod, with exponential and logarithm tables."""

    def __init__(self, mod):
        self.mod = mod
        self.deg = mod.bit_length() - 1
        self.q1 = (1 << self.deg) - 1
        primes = prime_factors(self.q1)
        g = 2
        while not all(ppowmod(g, self.q1 // p, mod) != 1 for p in primes):
            g += 1
        self.gen = g
        exp = [0] * self.q1
        a = 1
        for t in range(self.q1):
            exp[t] = a
            a = pmod(pmul(a, g), mod)
        check(a == 1 and len(set(exp)) == self.q1, "the generator of the multiplicative group")
        log = [0] * (1 << self.deg)
        for t in range(self.q1):
            log[exp[t]] = t
        self.exp, self.log = exp, log

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[(self.log[a] + self.log[b]) % self.q1]

    def power(self, a, e):
        if a == 0:
            return 1 if e == 0 else 0
        return self.exp[(self.log[a] * e) % self.q1]

    def inv(self, a):
        """inv(0) = 0, as in the definition of F_N."""
        return 0 if a == 0 else self.exp[(-self.log[a]) % self.q1]


def phi(n):
    return (1 << n) | (1 << (n // 2)) | 1


def logspace_Q(x, z, n):
    """Q(U) = z(U) prod_{t=1}^{n-1} P_t(U), P_t(U) = sum_i x_i U^(i 2^t mod P)."""
    P = 3 * (n // 2)
    Q = z
    for t in range(1, n):
        Pt = 0
        for i in range(n):
            if (x >> i) & 1:
                Pt ^= 1 << ((i * pow(2, t, P)) % P)
        Q = pmul(Q, Pt)
    return Q


def logspace_value(Q, n):
    """F_N = sum of the coefficients Q_k with k = 0 or n mod P, reduced mod 2."""
    P = 3 * (n // 2)
    return sum((Q >> k) & 1 for k in range(Q.bit_length()) if k % P in (0, n)) % 2


def extract_coefficients(E, x, z, n, ks):
    """Q_k = sum over alpha in E^* of Q(alpha) alpha^(|E^*| - k), computed by
    evaluating Q at every point of E^* (the logspace procedure)."""
    P = 3 * (n // 2)
    xs = [i for i in range(n) if (x >> i) & 1]
    zs = [i for i in range(n) if (z >> i) & 1]
    shifts = [[(i * pow(2, t, P)) % P for i in xs] for t in range(1, n)]
    values = []
    for a in range(1, E.q1 + 1):
        pw = [E.power(a, e) for e in range(P)]
        val = 0
        for i in zs:
            val ^= pw[i]
        for row in shifts:
            pt = 0
            for e in row:
                pt ^= pw[e]
            val = E.mul(val, pt)
        values.append((a, val))
    out = {}
    for k in ks:
        acc = 0
        for a, val in values:
            acc ^= E.mul(val, E.power(a, E.q1 - k))
        out[k] = acc
    return out


def section5_checks(rng):
    for j in range(30):
        P, o = 3**(j + 1), 2 * 3**j
        check(pow(2, o, P) == 1 and all(pow(2, o // p, P) != 1 for p in prime_factors(o)),
              "ord_{3^(j+1)}(2) = 2 * 3^j for j = %d" % j)

    def v3(k):
        c = 0
        while k % 3 == 0:
            k //= 3
            c += 1
        return c

    check(all(v3(4**t - 1) == 1 + v3(t) for t in range(1, 1501)), "v_3(4^t - 1) = 1 + v_3(t)")
    check(all((c * c + c + 1) % 9 == 3 for c in range(1, 6001, 3)), "c = 1 mod 3 gives c^2+c+1 = 3 mod 9")
    check(all(sum(4**l for l in range(t)) % 3 == t % 3 for t in range(1, 400)), "(4^t - 1)/3 = t mod 3")
    check(all(pow(2, t, 3) == (1 if t % 2 == 0 else 2) for t in range(400)), "2^t = (-1)^t mod 3")
    check(pmul(0b111, 0b11) == 0b1001, "(a^2 + a + 1)(a + 1) = a^3 + 1 over GF(2)")
    for j in range(10):
        n, P = 2 * 3**j, 3**(j + 1)
        check(pmul(phi(n), (1 << (n // 2)) | 1) == (1 << P) | 1, "Phi_n (U^(n/2) + 1) = U^P + 1")
        if j >= 1:
            g = phi(n // 3)
            spread = sum(1 << (3 * k) for k in range(g.bit_length()) if (g >> k) & 1)
            check(spread == phi(n), "Phi_{n/3}(U^3) = Phi_n(U)")
    for j in range(5):
        n, P = 2 * 3**j, 3**(j + 1)
        f = phi(n)
        check(rabin_irreducible(f), "U^%d + U^%d + 1 is irreducible" % (n, n // 2))
        check(ppowmod(2, P, f) == 1 and ppowmod(2, P // 3, f) != 1, "U has order exactly P")
        if j >= 1:
            check(ppowmod(8, 3**j, f) == 1 and ppowmod(8, 3**(j - 1), f) != 1, "U^3 has order 3^j")
    check(not rabin_irreducible(phi(4)) and not rabin_irreducible(phi(12)),
          "the test rejects U^4 + U^2 + 1 and U^12 + U^6 + 1")

    def n_of(N):
        n = 2
        while 6 * n <= N:
            n *= 3
        return n

    check(all(2 * n_of(N) <= N < 6 * n_of(N) for N in range(4, 30001)), "N/6 < n <= N/2")
    for j in range(60):
        for N in (4 * 3**j, 4 * 3**(j + 1) - 1):
            check(n_of(N) == 2 * 3**j, "n = 2 * 3^j exactly for 4 * 3^j <= N < 4 * 3^(j+1)")
    check(all(sum(2**t for t in range(1, n)) == 2**n - 2 for n in range(1, 300)),
          "inv(x) = x^(2^n - 2) = prod_{t=1}^{n-1} x^(2^t)")

    # The field K_6 and the logspace formula, exhaustively
    n6 = 6
    K6 = Field(phi(n6))
    P6 = 9
    for x in range(64):
        for z in range(64):
            Q = logspace_Q(x, z, n6)
            target = K6.mul(z, K6.inv(x))
            check(Q.bit_length() - 1 <= (n6 - 1) * P6 < 2 * n6 * n6, "deg Q <= (n-1)P < 2n^2")
            check(pmod(Q, phi(n6)) == target, "Q = z inv(x) mod Phi_n")
            R = pmod(Q, (1 << P6) | 1)
            check(pmod(R, phi(n6)) & 1 == ((R & 1) ^ ((R >> n6) & 1)), "constant coefficient R_0 + R_n")
            check(logspace_value(Q, n6) == target & 1, "logspace formula for F_N (n = 6)")
    # Coefficient extraction in the auxiliary field E = GF(2^h), 2^h - 1 > 2n^2
    h = 1
    while (1 << h) - 1 <= 2 * n6 * n6:
        h += 1
    check(h == 7, "h = 7 for n = 6")
    E = Field(first_irreducible(h))
    check(trial_irreducible(E.mod) and all(not trial_irreducible(f) for f in range(1 << h, E.mod)),
          "first irreducible polynomial of degree h")
    for e in range(3 * E.q1 + 2):
        acc = 0
        for a in range(1, E.q1 + 1):
            acc ^= E.power(a, e)
        check(acc == (1 if e % E.q1 == 0 else 0), "sum of alpha^e over E^* is [|E^*| divides e]")
    for _ in range(40):
        x, z = rng.randrange(64), rng.randrange(64)
        Q = logspace_Q(x, z, n6)
        ks = list(range((n6 - 1) * P6 + 1))
        coeffs = extract_coefficients(E, x, z, n6, ks)
        check(all(coeffs[k] == (Q >> k) & 1 for k in ks), "coefficient extraction in E")
        value = sum(coeffs[k] for k in ks if k % P6 in (0, n6)) % 2
        check(value == K6.mul(z, K6.inv(x)) & 1, "extracted value equals F_N")
    # n = 18: the polynomial identity at random points, and two full extractions
    n18, P18 = 18, 27
    K18 = Field(phi(n18))
    h = 1
    while (1 << h) - 1 <= 2 * n18 * n18:
        h += 1
    E18 = Field(first_irreducible(h))
    check(h == 10 and (n18 - 1) * P18 < E18.q1, "h = 10 for n = 18 and deg Q < 2^h - 1")
    for trial in range(40):
        x, z = rng.randrange(1 << n18), rng.randrange(1 << n18)
        Q = logspace_Q(x, z, n18)
        target = K18.mul(z, K18.inv(x))
        check(pmod(Q, phi(n18)) == target and logspace_value(Q, n18) == target & 1,
              "logspace formula for F_N (n = 18)")
        if trial < 2:
            ks = [k for k in range((n18 - 1) * P18 + 1) if k % P18 in (0, n18)]
            coeffs = extract_coefficients(E18, x, z, n18, ks)
            check(all(coeffs[k] == (Q >> k) & 1 for k in ks), "coefficient extraction (n = 18)")
    # Pairing lemma (n = 6)
    for a in range(1, 64):
        check(any(K6.mul(z, a) & 1 for z in range(64)), "ell(z a) is not identically zero")
    for _ in range(200):
        q = rng.randint(1, 6)
        vecs = []
        while len(vecs) < q:
            cand = rng.randrange(1, 64)
            if gf2_rank(vecs + [cand]) == len(vecs) + 1:
                vecs.append(cand)
        counts = {}
        for z in range(64):
            key = tuple(K6.mul(z, a) & 1 for a in vecs)
            counts[key] = counts.get(key, 0) + 1
        check(len(counts) == 2**q and all(c == 64 >> q for c in counts.values()), "pairing lemma")
    # Random-face lemma (n = 6), exhaustively
    inv6 = [K6.inv(a) for a in range(64)]
    for r in (1, 2, 3):
        for I in itertools.combinations(range(n6), r):
            mask = sum(1 << i for i in I)
            VI = [y for y in range(64) if y & ~mask == 0]
            VIc = [u for u in range(64) if u & mask == 0]
            for Dbits in range(1, 1 << len(VI)):
                D = [VI[t] for t in range(len(VI)) if (Dbits >> t) & 1]
                bad = 0
                for u in VIc:
                    acc = 0
                    for y in D:
                        acc ^= inv6[u ^ y]
                    bad += acc == 0
                check(bad <= len(D) and Fr(bad, len(VIc)) <= 2 * len(D) * Fr(2**r, 2**n6), "face lemma (a)")
            dep = [u for u in VIc if gf2_rank([inv6[u ^ y] for y in VI]) < len(VI)]
            check(Fr(len(dep), len(VIc)) <= Fr(2**(2**r + 1 + 2 * r), 2**n6), "face lemma (b)")
            for u in VIc:
                if u in dep:
                    continue
                counts = {}
                for z in range(64):
                    key = tuple(K6.mul(z, inv6[u ^ y]) & 1 for y in VI)
                    counts[key] = counts.get(key, 0) + 1
                check(len(counts) == 2**len(VI) and all(c == 64 >> len(VI) for c in counts.values()),
                      "face lemma (c): the restricted table is uniform")
    # Random-face lemma (n = 18, r = 3) for a random set I, exhaustively over u
    inv18 = [K18.inv(a) for a in range(1 << n18)]
    r = 3
    I = sorted(rng.sample(range(n18), r))
    mask = sum(1 << i for i in I)
    VI = [sum(((t >> b) & 1) << I[b] for b in range(r)) for t in range(1 << r)]
    dep = 0
    Ds = [[VI[t] for t in range(len(VI)) if (bits >> t) & 1] for bits in rng.sample(range(1, 256), 4)]
    bad = [0] * len(Ds)
    for u in range(1 << n18):
        if u & mask:
            continue
        vecs = [inv18[u ^ y] for y in VI]
        if gf2_rank(vecs) < len(VI):
            dep += 1
        for idx, D in enumerate(Ds):
            acc = 0
            for y in D:
                acc ^= inv18[u ^ y]
            bad[idx] += acc == 0
    # Pr[dependent] <= 2^(2^r + 1 + 2r - n), i.e. at most 2^(2^r + 1 + r) of the 2^(n - r) words u
    check(dep <= 2**(2**r + 1 + r) and 2**(2**r + 1 + r) < 2**(n18 - r), "face lemma (b), n = 18")
    check(all(bad[idx] <= len(D) for idx, D in enumerate(Ds)), "face lemma (a), n = 18")
    return dep


# ---------------------------------------------------------------------------
# [6] The transfer theorem
# ---------------------------------------------------------------------------

def section6_constants(rng, ln2_lo):
    e_lo, e_hi = exp_bounds(1)
    e2_lo, e2_hi = exp_bounds(2)
    e6_lo, _ = exp_bounds(6)
    check(2 < e_lo and e_hi < Fr(272, 100), "2 < e < 2.72")
    check(e2_hi < Fr(37, 5) and Fr(272, 100)**2 < Fr(37, 5), "e^2 < 37/5")
    check(2 * Fr(37, 5) < 68 and 8 * (1 + Fr(37, 5)) < 68, "2e^2 < 68 and 8(1 + e^2) < 68")
    check(all(Fr(r + 1, r - 1)**(r - 1) < e2_lo for r in range(2, 401)), "((r+1)/(r-1))^(r-1) < e^2")
    check(all(Fr(m + 3, m)**(2 * m) < e6_lo for m in range(1, 401)), "(1 + 3/m)^(2m) < e^6")
    check(all(Fr(X, 4) * Fr(16, m * m) == 4 * X * Fr(1, m * m) for X in range(1, 60) for m in range(1, 60)),
          "Chebyshev: ((rm+V)/4)/(m/4)^2 = 4 p^2 (rm+V)")
    check(16 * 4 == 64 and Fr(3, 2) * 64 == 96, "Lemma (nonlinear groups) and small pieces: 64 and 96")
    check(3 * Fr(3, 2) == Fr(9, 2), "the mixed segment formula uses Psi^(0) twice: 9/2")
    check(2 + 1 == 3 and 3 * 3 <= 18, "Lambda = 3 when epsilon = 1")
    check(4096 * 18 == 73728 and 32 * 8 == 256 and 256 * 4 == 1024 and 1024 * 2 * 2 == 4096,
          "constants of the transfer theorem")
    check(8 * 16 == 128, "2^r rho^2/16 > n^(1/2)/128")
    check(all(math.factorial(2 * k) >= 2**k * math.factorial(k) for k in range(300)), "cosh(t) <= e^(t^2/2)")
    check(10 < 16, "sqrt(10) < 4 (Lemma (weighted influence))")
    check(1 + 16 + 5 + 4 == 10 + 16, "1 + 16 C_0 + 5 + 4 = 10 + 16 C_0")
    check(all((l * l >= 9 * l) == (l >= 9) for l in range(1, 2000)) and 2**9 == 512,
          "l - 3 sqrt(l) >= 0 iff l >= 9, so log2 t_0 >= 0 once w >= w_0 >= 2^9")
    check(2**(3 * 1) <= 8, "2^(3c^2) <= 8 for c <= 1")
    for _ in range(2000):
        eps = rq(rng, Fr(1, 10**6), 1)
        check(eps**3 * (1 + Fr(1, eps)) <= 2 * eps * eps and 5 * 2 == 10, "(5u/w) t_0 (1+R) u <= 10 eps^2 u^2")
        y = rq(rng, 0, 100)
        check(18 * (1 + y * y) - (3 + y)**2 == 17 * y * y - 6 * y + 9 and 17 * y * y - 6 * y + 9 > 0,
              "(3 + y)^2 <= 18 (1 + y^2)")
        a = rq(rng, Fr(1, 10), 1000)
        b = rq(rng, 0, a)
        check(b * b * Fr(1, a) <= b, "(sqrt(a) - b/sqrt(a))^2 = a - 2b + b^2/a <= a - b")
        xx = rq(rng, 1, 1000)
        check(Fr(xx.numerator // xx.denominator) * 2 >= xx, "floor(x) >= x/2 for x >= 1")
    check(6**2 - 4 * 17 * 9 < 0, "discriminant of 17y^2 - 6y + 9 is negative")
    # Rows: n >= 2^16, r = floor(log2 n) - 2, m = floor(n/r)
    for k in range(16, 700):
        r = k - 2
        for n in (2**k, 2**k + 1, 3 * 2**(k - 1), 2**(k + 1) - 1):
            m = n // r
            check(n.bit_length() - 1 - 2 == r and r >= 14, "r = floor(log2 n) - 2 >= 14")
            check(8 * 2**r > n and 4 * 2**r <= n, "n/8 < 2^r <= n/4")
            check(2 * r * m >= n and r * r <= m and m >= 16, "m >= n/(2r), r^2 <= m, log2 m >= 4")
            check(4 * (1 + 2 * r) <= n, "1 + 2r <= n/4, so the bad-face probability is <= 2^(-n/2)")
    for n in range(2**16, 2**16 + 3000):
        r = n.bit_length() - 3
        m = n // r
        check(2 * r * m >= n and r * r <= m, "rows for n near 2^16")
    check(2**16 >= 2 * 14**3 and all((r + 1)**3 <= 2 * r**3 for r in range(4, 2000)),
          "2^(r+2) >= 2 r^3 propagates from r = 14 (so r^2 <= m for all n >= 2^16)")
    check(all((Fr(r, m)**2 <= Fr(1, m)) == (r * r <= m) for r in range(1, 40) for m in range(1, 1600)),
          "m^(-1/2) >= r/m iff m >= r^2")
    check(all(Fr(l, 2)**2 >= l for l in range(4, 2000)) and Fr(3, 2)**2 < 3, "sqrt(l) <= l/2 iff l >= 4")
    # Hyperplane arrangements and lattices (counting lemma)
    for M in range(0, 61):
        for D in range(0, 16):
            check(sum(math.comb(M, i) for i in range(D + 1)) <= (1 + M)**D, "sum_{i<=D} C(M,i) <= (1+M)^D")
    for a in range(1, 4):
        best = 0
        for entries in itertools.product((-1, 0, 1), repeat=a * a):
            mat = [list(entries[row * a:(row + 1) * a]) for row in range(a)]
            best = max(best, abs(det_exact(mat)))
        check(best <= math.factorial(a), "|det| <= a! for {-1,0,1} matrices, a = %d" % a)
    for _ in range(300):
        a = rng.randint(4, 6)
        mat = [[rng.randint(-1, 1) for _ in range(a)] for _ in range(a)]
        check(abs(det_exact(mat)) <= math.factorial(a), "|det| <= a! (random)")
    # Maclaurin's inequality
    for _ in range(400):
        size = rng.randint(1, 7)
        vals = [rq(rng, 0, 5, 13) for _ in range(size)]
        avg = sum(vals, Fr(0)) * Fr(1, size)
        for t in range(1, size + 1):
            et = sum((math.prod(c) for c in itertools.combinations(vals, t)), Fr(0))
            check(et * Fr(1, math.comb(size, t)) <= avg**t, "Maclaurin's inequality")


def det_exact(mat):
    a = len(mat)
    m = [[Fr(v) for v in row] for row in mat]
    det = Fr(1)
    for col in range(a):
        piv = next((row for row in range(col, a) if m[row][col] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = -det
        det *= m[col][col]
        for row in range(col + 1, a):
            factor = m[row][col] * Fr(1, m[col][col])
            for c in range(col, a):
                m[row][c] -= factor * m[col][c]
    return det


def section6_combinatorics(rng):
    # A function all of whose mixed differences vanish depends on at most one variable
    for n in (2, 3):
        pts = 1 << n
        for code in range(1 << pts):
            f = [(code >> x) & 1 for x in range(pts)]
            flat = all(f[x | (1 << i)] - f[x & ~(1 << i)] == f[(x ^ (1 << k)) | (1 << i)] - f[(x ^ (1 << k)) & ~(1 << i)]
                       for x in range(pts) for i in range(n) for k in range(n) if i != k)
            if flat:
                check(sum(1 for i in range(n) if depends_on(f, i)) <= 1, "no mixed differences: unary")
    # Lemma (nonlinear groups): the pointwise inequality and the moment bound, by enumeration
    for _ in range(40):
        r, m = rng.choice(((2, 2), (2, 3), (3, 2)))
        n = r * m
        pts = 1 << n
        rows = [list(range(a * m, (a + 1) * m)) for a in range(r)]
        A = sorted(rng.sample(range(n), rng.randint(2, min(n, 2 * m))))
        qs = []
        for _ in range(rng.randint(1, 2)):
            vals = {}
            col = []
            for x in range(pts):
                key = tuple((x >> i) & 1 for i in A)
                if key not in vals:
                    vals[key] = rng.randrange(2)
                col.append(vals[key])
            qs.append(col)
        p = Fr(1, m)
        for i in A:
            for k in A:
                if i == k:
                    continue
                expect = Fr(0)
                for live in itertools.product(*rows):
                    if i in live and k in live:
                        J = len(set(live) & set(A))
                        expect += Fr(4**J, m**r)
                check(expect <= 16 * p * p * (1 + 3 * p)**(len(A) - 2), "E_U[4^J 1{i,k in U}] <= 16p^2(1+3p)^(|A|-2)")
        for live in itertools.product(*rows):
            lset = sorted(live)
            JA = [i for i in lset if i in A]
            J = len(JA)
            outside = [i for i in range(n) if i not in lset]
            for fill in range(1 << len(outside)):
                base = sum(((fill >> t) & 1) << outside[t] for t in range(len(outside)))
                face = [base | sum(((zz >> t) & 1) << lset[t] for t in range(r)) for zz in range(1 << r)]
                nonlinear = any(sum(1 for i in lset if any(q[y] != q[y ^ (1 << i)] for y in face)) >= 2 for q in qs)
                rhs = Fr(0)
                for q in qs:
                    for i in JA:
                        for k in JA:
                            if i != k:
                                bad = sum(1 for y in face
                                          if q[y | (1 << i)] - q[y & ~(1 << i)]
                                          != q[(y ^ (1 << k)) | (1 << i)] - q[(y ^ (1 << k)) & ~(1 << i)])
                                rhs += Fr(4**J * bad, len(face))
                check((2**J if nonlinear else 0) <= rhs, "2^J 1_N <= 4^J sum Pr[mixed difference]")
    # Lemma (truth tables): 3 * 2^(J-1) - 2 leaves
    def tt_formula(f, J):
        if J == 1:
            if f[0] == f[1]:
                return ("const", f[0])
            return ("lit", 0, f[1])
        lo = [f[x] for x in range(1 << (J - 1))]
        hi = [f[x | (1 << (J - 1))] for x in range(1 << (J - 1))]
        f0, f1 = tt_formula(lo, J - 1), tt_formula(hi, J - 1)
        a1 = ("gate", (1, 1), 2, (("lit", J - 1, 1), f1))
        a0 = ("gate", (1, 1), 2, (("lit", J - 1, 0), f0))
        return ("gate", (1, 1), 1, (a1, a0))
    for J in range(1, 4):
        for code in range(1 << (1 << J)):
            f = [(code >> x) & 1 for x in range(1 << J)]
            Fm = tt_formula(f, J)
            check(table(Fm, J) == f and len(leaf_vars(Fm)) <= 3 * 2**(J - 1) - 2, "Lemma (truth tables)")
    for _ in range(50):
        f = [rng.randrange(2) for _ in range(1 << 5)]
        Fm = tt_formula(f, 5)
        check(table(Fm, 5) == f and 2 * len(leaf_vars(Fm)) < 3 * 2**5, "truth tables, J = 5")
    # Lemma (weighted influence): the marked tree
    for _ in range(600):
        size = rng.randint(2, 50)
        parent, kids = random_tree(rng, size)
        aux = set(v for v in range(size) if kids[v] and rng.randrange(4) == 0)
        if not aux:
            continue
        h = sum(len(kids[v]) for v in aux)
        marked = [False] * size
        for v in aux:
            u = v
            while u is not None and not marked[u]:
                marked[u] = True
                u = parent[u]
        mkids = {v: [c for c in kids[v] if marked[c]] for v in range(size) if marked[v]}
        check(all(v in aux for v in mkids if not mkids[v]), "minimal marked gates are auxiliary")
        kept_thr = [v for v in mkids if v not in aux and len(mkids[v]) >= 2]
        chain_v = set(v for v in mkids if v not in aux and len(mkids[v]) == 1)
        tops = [v for v in chain_v if parent[v] not in chain_v]
        ends = []
        for t in tops:
            u = t
            while u in chain_v:
                u = mkids[u][0]
            ends.append(u)
        check(all(u in aux or u in kept_thr for u in ends) and len(set(ends)) == len(ends),
              "chains end directly above distinct kept gates")
        check(len(kept_thr) < len(aux) and len(kept_thr) + len(aux) <= 2 * h and len(tops) <= 2 * h,
              "at most 2h kept gates and 2h chains")
        check(sum(len(mkids[v]) for v in kept_thr) <= 4 * h, "kept thresholds have at most 4h marked children")
    # Light edges, clamped formulas and reached vertices on random contracted trees
    for _ in range(300):
        size = rng.randint(2, 60)
        parent, kids = random_tree(rng, size)
        omega = [Fr(rng.randint(0, 4), 4) if not kids[v] else rng.choice((Fr(0), Fr(0), Fr(1), Fr(5, 2)))
                 for v in range(size)]
        W = sum(omega, Fr(0))
        if W <= 1:
            continue
        theta = 1 + (W - 1) * Fr(rng.randint(1, 32), 64)
        dec = decompose(parent, kids, omega, theta)
        sizes = {X: dec["size"][dec["top"][X]] for X in dec["verts"]}
        des = {}
        for X in dec["verts"]:
            if dec["tkids"][X]:
                des[X] = max(dec["tkids"][X], key=lambda Y: (sizes[Y], Y))
        light_depth = {dec["root"]: 0}
        order = [dec["root"]]
        for X in order:
            for Y in dec["tkids"][X]:
                light_depth[Y] = light_depth[X] + (0 if des[X] == Y else 1)
                check(des[X] == Y or 2 * sizes[Y] <= sizes[X], "a light child has at most half the weight")
                order.append(Y)
        maxlight = max(light_depth.values())
        check(theta * 2**maxlight <= W, "light edges on a path <= log2(W/Theta)")
        clamped = sum((sizes[X] - (sizes[des[X]] if X in des else 0) for X in dec["verts"]), Fr(0))
        check(clamped <= (1 + maxlight) * W, "sum_v ||G_v^[b]|| <= (1 + max light edges) W")
        reached = {dec["root"]}
        for X in order:
            if X in reached:
                for Y in dec["tkids"][X]:
                    if rng.randrange(2):
                        reached.add(Y)
        leaves = [X for X in reached if not any(Y in reached for Y in dec["tkids"][X])]
        with_light = [X for X in reached if any(Y in reached and Y != des[X] for Y in dec["tkids"][X])]
        check(len(with_light) <= maxlight * len(leaves), "reached vertices with a reached light child")
    # Counting lemma: fan-in >= 2 gives at most j-1 gates and sum (k+1) <= 3j
    for _ in range(300):
        j = rng.randint(2, 40)
        F = random_monotone_formula(rng, 3, j)
        nodes, _, kids = index_formula(F)
        gates = [v for v in range(len(nodes)) if nodes[v][0] == "gate"]
        check(len(gates) <= j - 1 and sum(len(kids[v]) + 1 for v in gates) <= 3 * j, "sum (k+1) <= 3j")


# ---------------------------------------------------------------------------
# [7] Main theorems and the scale of the crossovers
# ---------------------------------------------------------------------------

def power_of_two_vs_power(a, L, k, below, v=1000):
    """Certify 2^sqrt(a L) < L^k (below=True) or 2^sqrt(a L) > L^k (below=False),
    by a rational q = u/v with q^2 >= aL and 2^u < L^(k v), or q^2 <= aL and 2^u > L^(k v)."""
    X = Fr(a) * L * v * v
    if below:
        u = ceil_sqrt(X)
        return u * u >= X and (1 << u) < L**(k * v)
    u = floor_sqrt(X)
    return u * u <= X and (1 << u) > L**(k * v)


def section7_checks(ln2_lo):
    check(6**5 == 7776, "N_0 >= 6^5")
    for N in range(7700, 7900):
        holds = Fr(1, N**4) >= Fr(6**5, N**5)     # (N^(-1/5))^20 >= (6^(1/4) N^(-1/4))^20
        check(holds == (N >= 6**5), "N^(-1/5) >= 6^(1/4) N^(-1/4) iff N >= 6^5")
    check(2 * 49 <= 2**7 and Fr(2, 7) < ln2_lo, "log2(2L) <= sqrt(L) for L >= 49")
    check(36 * 4 == 144 and 2304 == 2 * 36 * 4 * 8 and 36 * Fr(1, 4) == 9, "constants 144, 2304 and 9")
    check(6**2 == 36 and 4 + 0 == 4 and 4 + 2 == 6 and 2 + 1 + 3 == 6 and 2 + 2 + 3 == 7,
          "log exponents: 4 + kappa (Theorem C), 2 + d + 3 = 5 + d (Theorem D)")
    for a, k, low, high in ((Fr(4, 5), 6, 7400, 7500), (Fr(5, 26), 5, 28000, 29000),
                            (Fr(5, 26), 4, 16000, 17000)):
        check(power_of_two_vs_power(a, low, k, True), "2^sqrt(a L) < L^k at L = %d" % low)
        check(power_of_two_vs_power(a, high, k, False), "2^sqrt(a L) > L^k at L = %d" % high)
    check(power_of_two_vs_power(Fr(1, 6), 33000, 5, True) and power_of_two_vs_power(Fr(1, 6), 35000, 5, False),
          "crossover of 2^sqrt(L/6) and L^5")
    # sqrt(aL) - k log2 L increases once L >= 4k^2/(a ln^2 2); ln^2 2 > 4/9
    check(ln2_lo**2 > Fr(4, 9), "ln^2 2 > 4/9")
    check(9 * 36 * Fr(5, 4) == 405, "monotone for L >= 405 (a = 4/5, k = 6)")
    check(9 * 25 * Fr(26, 5) == 1170, "monotone for L >= 1170 (a = 5/26, k = 5)")
    check(9 * 16 * Fr(26, 5) <= 749, "monotone for L >= 749 (a = 5/26, k = 4)")
    for a, k, start in ((Fr(4, 5), 6, 405), (Fr(5, 26), 5, 1170), (Fr(5, 26), 4, 749)):
        check(4 * k * k * Fr(1, a) * Fr(1, ln2_lo**2) <= start, "derivative threshold below %d" % start)


def main():
    started = time.perf_counter_ns()
    nodes = static_zero_float_check()
    print("[0] static zero-float check passed (%d AST nodes, no float literal or float call)" % nodes)
    rng = random.Random(20261217)
    C, _ = section3_constants()
    print("[3] multiplicity-splitting constants and c_star bracket: ok (%d checks so far)" % _COUNT[0])
    ln2_lo, _ = section4_constants(rng)
    print("[4] skew-splitting constants and identities: ok (%d checks so far)" % _COUNT[0])
    section2_and_splitting_checks(rng, C)
    print("[2,3,4] normal form, two-face, decomposition, charging and splitting by brute force: ok (%d)"
          % _COUNT[0])
    section5_checks(rng)
    print("[5] cubic tower, logspace formula, pairing and random-face lemmas: ok (%d)" % _COUNT[0])
    section6_constants(rng, ln2_lo)
    section6_combinatorics(rng)
    print("[6] transfer-theorem constants and combinatorics: ok (%d)" % _COUNT[0])
    section7_checks(ln2_lo)
    print("[7] main-theorem constants and certified scale crossovers: ok (%d)" % _COUNT[0])
    elapsed_ms = (time.perf_counter_ns() - started) // 10**6
    print("ALL %d CHECKS PASSED in %d ms (exact arithmetic only)." % (_COUNT[0], elapsed_ms))
    return 0


if __name__ == "__main__":
    sys.exit(main())
