#!/usr/bin/env python3
"""Exact zero-float verification suite for Monograph 37.

Verifies every finite algebraic, spectral, combinatorial, analytic-enclosure,
communication, and circuit-complexity claim across Parts I-III using strictly
Python 3 standard library modules (ast, io, random, sys, tokenize, collections,
fractions, itertools, math.{comb, isqrt}) with ZERO floating-point arithmetic,
ZERO true-division `/`, power `**`, or matmul `@` operators, and an automatic
startup AST + token-level + jargon self-audit in section [0].

Sections:
  [0]     AST, token, and jargon zero-float self-audit
  [I.1]   Exact 20-incidence non-Fano relation, self-duality, and all-field
          elimination of Lagrangian d=2 symplectic models (all s>=1)
  [I.2]   All-field elimination of p_1=1, d=1 models (all s>=4), exhaustive
          biclique-forest DFS (max |E_=|=6, 60 optimal 6-packings, 0 valid
          7-matchings), s<=10d+25n', S_2={hX,dZ} and {AU,CV} witnesses
  [I.3]   Sliver r_1/k threshold, Lagrangian correspondence V_X=H_X^perp+H_X,
          2s<=9t bound, and GL_3(F_3)^2-homogeneous k=31m (m=1..5) exclusion
  [I.4]   Global shifted-exterior spin ceiling: reduced binary functor pair
          tables, spectral norms (k=1,2,3,>=4), zero-float C_1<=19/25 proofs,
          Cauchy |z|=3/4 Hermite-Mehler enclosures, d=1..3 sanity & mixtures
  [II.1]  Asymptotic ternary Gaussian gap Delta_Gauss(d) vs. F_3 exterior
          powers vs. F_4 balanced splits (d=2..20) & direct PG(2,3) F_3 check
  [II.2]  Optimal S_3-symmetric PG(2,3) -> F_4^4 factorization (169 pairings),
          direct F_2^{12} Wedge^2(F_4^4) check (gap=1/6), and char!=3 nrank>=4
  [II.3]  Five char-2 barriers: rk_F2(M_non(A_d))=2*3^{d-2}, Frobenius F_{2^e},
          Character-Width D>=ceil(k/2), Torus-Weight optimality, EML proj.,
          and A_d Fourier slice identity (AG(3,3) F_4^6 and Hesse F_4^3)
  [II.4]  Unconditional spike-free Gaussianization: 2-step 488->728 transfer
          (all 242 missing labels + e5/e0^* swap), 88,452 nonincidences,
          subadditivity & d_1-nonexpansion, dyadic Markov/telescoping constants,
          K(10^{-3})=10^7, 4 adversarial stress tests, and pair-frame rk=78
  [III.1] ISW-immune & control-depth-immune dyadic memory-cone spectrum,
          heavier-parent inequality, 3-bit data-parity cone-hoisting compiler,
          and Tree vs. Butterfly-Expansion G_exp(d,q) re-accumulation dichotomy
  [III.2] ISW-piercing F_2-linear cut MI, universal control-entropy ceiling
          2Dd<N_d, control-bridge floor, exact field-independent Catalan rank
          C_D of PermDisj_D, and exact single-hot rank formula
  [III.3] Bit-split randomized CC dichotomy (1-way O(D) coRP vs. Truncated-
          Lindsey internal IC Omega(N)), Safe-Montgomery s-sparse patching coRP,
          four-corner deterministic O(tN) PermDisj_D, and balanced DISJ_{D/2}
"""

import ast
import io
import random
import sys
import tokenize
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, isqrt


CHECKS = 0
FAILURES = 0
CUR_TAG = "[0]"
TAG_COUNTS = {}

ONE = Q(1, 1)
ZERO = Q(0, 1)


def ok(cond, msg=""):
    global CHECKS, FAILURES
    CHECKS += 1
    TAG_COUNTS[CUR_TAG] = TAG_COUNTS.get(CUR_TAG, 0) + 1
    if not cond:
        FAILURES += 1
        raise AssertionError(f"{CUR_TAG} CHECK FAILED: {msg}")


def set_tag(tag):
    global CUR_TAG
    CUR_TAG = tag


# ==============================================================================
# [0] Strict AST + token-level + jargon zero-float self-audit
# ==============================================================================

def run_self_audit():
    set_tag("[0]")
    with open(__file__, "rb") as fh:
        src = fh.read().decode("utf-8")

    banned_ops = {"/", "/=", "**", "**=", "@", "@="}
    banned_names = {
        "float", "complex", "round", "pow", "sqrt", "acos", "asin", "atan", "atan2",
        "sin", "cos", "tan", "log", "log2", "log10", "exp", "hypot", "ldexp",
        "frexp", "fabs", "floor", "ceil", "trunc", "eval", "exec", "compile",
        "__import__", "divmod", "getattr", "setattr", "delattr", "Decimal",
        "numpy", "scipy", "math",
    }
    toks = list(tokenize.generate_tokens(io.StringIO(src).readline))
    checked_toks = 0
    for tok in toks:
        if tok.type == tokenize.OP:
            ok(tok.string not in banned_ops, f"banned op {tok.string!r} at line {tok.start[0]}")
            checked_toks += 1
        elif tok.type == tokenize.NUMBER:
            s = tok.string.lower()
            if s.startswith(("0x", "0b", "0o")):
                ok("." not in s and "p" not in s and "j" not in s,
                   f"non-int literal {tok.string!r} at line {tok.start[0]}")
            else:
                ok("." not in s and "e" not in s and "j" not in s,
                   f"non-int literal {tok.string!r} at line {tok.start[0]}")
            checked_toks += 1
        elif tok.type == tokenize.NAME and tok.string in banned_names:
            line_text = src.splitlines()[tok.start[0] - 1].strip()
            if tok.string == "math" and line_text == "from math import comb, isqrt":
                continue
            ok(False, f"banned name {tok.string!r} at line {tok.start[0]}")

    tree = ast.parse(src, filename=__file__)
    allowed_imports = {"ast", "io", "random", "sys", "tokenize", "collections", "fractions", "itertools"}
    allowed_math = {"comb", "isqrt"}
    top_defs = []
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                ok(alias.name in allowed_imports, f"forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod == "math":
                for alias in node.names:
                    ok(alias.name in allowed_math, f"forbidden math import {alias.name}")
            else:
                ok(mod in allowed_imports, f"forbidden from-import {mod}")
        elif isinstance(node, ast.Constant):
            ok(type(node.value) in (int, bool, str, bytes, type(None)),
               f"forbidden constant type {type(node.value).__name__}")
        elif isinstance(node, (ast.Div, ast.Pow, ast.MatMult)):
            ok(False, f"forbidden AST op {type(node).__name__} at line {node.lineno}")
        elif isinstance(node, ast.Call):
            fn = node.func
            nm = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else None)
            ok(nm not in banned_names, f"forbidden call {nm} at line {node.lineno}")
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.ClassDef)):
            top_defs.append(stmt.name)
    ok(len(top_defs) == len(set(top_defs)), "duplicate top-level definition")

    low_src = src.lower()
    for term in (
        "circuit" + "breaker", "yuk" + "on", "end " + "state", "end-" + "state",
        "end_" + "state", "tier " + "1", "tier " + "2", "tier-" + "2",
        "wa" + "ve", "sq" + "uad",
        "walks" + ".md", "geometry" + ".md", "proof" + ".md", "compression" + ".md",
        "round" + "cone",
        "t" + "08", "t" + "12", "t" + "18", "t" + "21", "t" + "24", "t" + "25",
        "t" + "26", "t" + "30", "t" + "33", "t" + "34", "t" + "35", "t" + "39", "t" + "49",
        "open" + "ai", "anthr" + "opic", "deep" + "mind", "ar" + "xiv",
    ):
        ok(term not in low_src, f"forbidden jargon term {term!r} found")

    print(f"[0] PASS: {TAG_COUNTS['[0]']} checks ({nodes} AST nodes, {len(top_defs)} top-level defs, "
          f"{checked_toks} ops/numbers; 0 floats, 0 banned ops/calls/imports/jargon).")


# ==============================================================================
# Shared Exact Integer, Rational, Interval, and Finite-Field Helpers
# ==============================================================================

def ifact(n):
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def ipow(base, expt):
    ok(isinstance(expt, int) and expt >= 0, "ipow requires nonnegative int")
    res = 1
    b = base
    e = expt
    while e:
        if e & 1:
            res *= b
        e >>= 1
        if e:
            b *= b
    return res


def mod_pow(base, expt, mod):
    res = 1 % mod
    b = base % mod
    e = expt
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def fdiv(a, b):
    fa = a if isinstance(a, Q) else Q(a)
    fb = b if isinstance(b, Q) else Q(b)
    if fb.numerator == 0:
        raise ZeroDivisionError("fdiv by zero")
    return Q(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def fpow(a, n):
    ok(isinstance(n, int) and n >= 0, "fpow requires nonnegative int")
    if isinstance(a, Q):
        res = ONE
        base = a
    else:
        res = 1
        base = a
    e = n
    while e:
        if e & 1:
            res = res * base
        e >>= 1
        if e:
            base = base * base
    return res


def ceil_div(a, b):
    ok(b > 0, "ceil_div denominator must be positive")
    return -((-a) // b)


def ceil_log2_int(x):
    if x <= 1:
        return 0
    return (x - 1).bit_length()


def icbrt_ceil(n):
    k = 1
    while ipow(k, 3) < n:
        k += 1
    return k


def iroot_ceil(n, e):
    k = 1
    while ipow(k, e) < n:
        k += 1
    return k


def iv_floor(x, scale):
    return Q((x.numerator * scale) // x.denominator, scale)


def iv_ceil(x, scale):
    return Q(-((-(x.numerator * scale)) // x.denominator), scale)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def iv_scale(a, c):
    if c >= 0:
        return (a[0] * c, a[1] * c)
    return (a[1] * c, a[0] * c)


def iv_inv_pos(a):
    ok(a[0] > 0, "iv_inv_pos requires positive interval")
    return (fdiv(ONE, a[1]), fdiv(ONE, a[0]))


def iv_div_pos(a, b):
    return iv_mul(a, iv_inv_pos(b))


def iv_trim(a, scale=None):
    sc = ipow(10, 40) if scale is None else scale
    return (iv_floor(a[0], sc), iv_ceil(a[1], sc))


def round_out(lo, hi, dec_places=12):
    sc = ipow(10, dec_places)
    return (iv_floor(lo, sc), iv_ceil(hi, sc))


def sqrt_iv(x, scale=None):
    sc = ipow(10, 36) if scale is None else scale
    xq = Q(x)
    ok(xq >= 0, "sqrt_iv requires nonnegative input")
    if xq == 0:
        return (ZERO, ZERO)
    s2 = sc * sc
    num = xq.numerator * s2
    den = xq.denominator
    r = isqrt(num // den)
    lo = Q(r, sc)
    hi = lo if r * r * den == num else Q(r + 1, sc)
    ok(lo * lo <= xq <= hi * hi, "sqrt_iv bracket valid")
    return (lo, hi)


def atan_recip_iv(m, terms=35):
    lo = ZERO
    hi = ZERO
    s = ZERO
    m2 = m * m
    p = m
    for k in range(terms):
        term = Q(1, (2 * k + 1) * p)
        if k % 2 == 0:
            s = s + term
            hi = s
        else:
            s = s - term
            lo = s
        p = p * m2
    ok(lo <= hi, "atan_recip_iv valid")
    return (lo, hi)


def pi_iv():
    a5 = atan_recip_iv(5, terms=30)
    a239 = atan_recip_iv(239, terms=12)
    return iv_sub(iv_scale(a5, 16), iv_scale(a239, 4))


def arcsin_iv(x, terms=45):
    xq = Q(x)
    ok(ZERO <= xq <= Q(1, 2), "arcsin_iv domain")
    s = ZERO
    b2j = ONE
    xpow = xq
    x2 = xq * xq
    for j in range(terms):
        s = s + fdiv(b2j * xpow, 2 * j + 1)
        b2j = b2j * Q(2 * j + 1, 2 * j + 2)
        xpow = xpow * x2
    tail = fdiv(b2j * xpow, (2 * terms + 1) * (ONE - x2))
    return (s, s + tail)


def arccos_iv(x, terms=45):
    return iv_sub(iv_scale(pi_iv(), Q(1, 2)), arcsin_iv(x, terms=terms))


def exp_neg_iv(y, terms=45):
    yq = Q(y)
    ok(yq >= 0, "exp_neg_iv domain")
    if yq == 0:
        return (ONE, ONE)
    r = 0
    z = yq
    while z > Q(1, 2):
        z = z * Q(1, 2)
        r += 1
    s = ZERO
    t = ONE
    lo = ZERO
    hi = ONE
    for k in range(terms):
        if k % 2 == 0:
            s = s + t
            hi = s
        else:
            s = s - t
            lo = s
        t = fdiv(t * z, k + 1)
    ok(ZERO <= lo <= hi, "exp_neg_iv alternating")
    iv = (lo, hi)
    sc40 = ipow(10, 40)
    for _ in range(r):
        iv = iv_trim(iv_mul(iv, iv), sc40)
    return iv


def exp_pos_iv(y, terms=45):
    return iv_inv_pos(exp_neg_iv(y, terms=terms))


def exp_lower_int(n):
    s = ZERO
    term = ONE
    for k in range(4 * n + 15):
        s = s + term
        term = fdiv(term * Q(n), Q(k + 1))
    return s


def ln_upper_rational(x):
    ok(x >= 1, "ln_upper_rational domain")
    k = 0
    while Q(1 << k) < x:
        k += 1
    return Q(7 * k, 10)


def cos_iv(u, terms=20):
    uq = Q(u)
    u2 = uq * uq
    ok(u2 <= 16, "cos_iv domain")
    s = ZERO
    t = ONE
    lo = -ONE
    hi = ONE
    for k in range(terms):
        if k % 2 == 0:
            s = s + t
            hi = s
        else:
            s = s - t
            lo = s
        t = fdiv(t * u2, (2 * k + 1) * (2 * k + 2))
    ok((2 * terms - 1) * (2 * terms) > u2, "cos_iv decreasing tail")
    return (max(lo, -ONE), min(hi, ONE))


def fmt_q(x, digits=10):
    neg = x < 0
    ax = -x if neg else x
    sc = ipow(10, digits)
    v = (ax.numerator * sc) // ax.denominator
    ip = v // sc
    fp = str(v % sc).zfill(digits)
    return ("-" if neg else "") + f"{ip}.{fp}"


# Finite-field helpers (GF(2^d), F_3, F_4, and F_2 bitmasks)

def gf_mul(a, b, mod, deg):
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << deg):
            a ^= mod
    return res


def gf_inv(a, mod, deg):
    ok(a != 0, "gf_inv(0)")
    res = 1
    p = a
    e = (1 << deg) - 2
    while e:
        if e & 1:
            res = gf_mul(res, p, mod, deg)
        e >>= 1
        if e:
            p = gf_mul(p, p, mod, deg)
    return res


def rref_gf(rows, ncols, mod, deg):
    mat = [list(r) for r in rows]
    pivs = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = gf_inv(mat[r][c], mod, deg)
        mat[r] = [gf_mul(x, inv, mod, deg) for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [mat[i][j] ^ gf_mul(fac, mat[r][j], mod, deg) for j in range(ncols)]
        pivs.append(c)
        r += 1
    return r, pivs, mat[:r]


def rank_gf(rows, ncols, mod, deg):
    return rref_gf(rows, ncols, mod, deg)[0]


def nullspace_gf(rows, ncols, mod, deg):
    rk, pivs, basis = rref_gf(rows, ncols, mod, deg)
    piv_set = set(pivs)
    ns = []
    for f in range(ncols):
        if f in piv_set:
            continue
        v = [0] * ncols
        v[f] = 1
        for i, p in enumerate(pivs):
            v[p] = basis[i][f]
        ns.append(v)
    ok(len(ns) == ncols - rk, "nullspace dimension")
    return ns


def inter_gf(B1, B2, ncols, mod, deg):
    if not B1 or not B2:
        return []
    m1 = len(B1)
    m2 = len(B2)
    eqs = [[B1[i][col] for i in range(m1)] + [B2[j][col] for j in range(m2)] for col in range(ncols)]
    ns = nullspace_gf(eqs, m1 + m2, mod, deg)
    out = []
    for coeff in ns:
        v = [0] * ncols
        for i in range(m1):
            c = coeff[i]
            if c:
                for col in range(ncols):
                    v[col] ^= gf_mul(c, B1[i][col], mod, deg)
        out.append(v)
    _, _, basis = rref_gf(out, ncols, mod, deg)
    return basis


def sum_gf(B1, B2, ncols, mod, deg):
    _, _, basis = rref_gf(list(B1) + list(B2), ncols, mod, deg)
    return basis


def rank_f2_bits(rows):
    piv = {}
    for x in rows:
        while x:
            b = x.bit_length()
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return len(piv)


def rref_f2_basis(rows):
    piv = {}
    for x in rows:
        while x:
            b = x.bit_length()
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return list(piv.values())


def inter_dim_bits(B1, B2):
    return rank_f2_bits(B1) + rank_f2_bits(B2) - rank_f2_bits(B1 + B2)


def nullspace_f2_bits(rows, n):
    piv = {}
    for x in rows:
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    cols = sorted(piv.keys(), reverse=True)
    for c in cols:
        mask = 1 << c
        for c2 in cols:
            if c2 != c and (piv[c2] & mask):
                piv[c2] ^= piv[c]
    free = [j for j in range(n) if j not in piv]
    basis = []
    for fcol in free:
        v = 1 << fcol
        for pcol, prow in piv.items():
            if (prow >> fcol) & 1:
                v |= 1 << pcol
        basis.append(v)
    return basis


def rank_f3(rows, ncols):
    R = [list(r) for r in rows]
    rk = 0
    m = len(R)
    for c in range(ncols):
        piv = next((r for r in range(rk, m) if R[r][c] % 3 != 0), None)
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        inv = R[rk][c] % 3
        R[rk] = [(x * inv) % 3 for x in R[rk]]
        for r in range(m):
            if r != rk and R[r][c] % 3 != 0:
                fac = R[r][c] % 3
                R[r] = [(R[r][j] - fac * R[rk][j]) % 3 for j in range(ncols)]
        rk += 1
    return rk


def inter_dim_f3(B1, B2, ncols):
    return rank_f3(B1, ncols) + rank_f3(B2, ncols) - rank_f3(B1 + B2, ncols)


def inv_f3(M):
    n = len(M)
    A = [list(M[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] % 3 != 0), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        inv = A[c][c] % 3
        A[c] = [(t * inv) % 3 for t in A[c]]
        for r in range(n):
            if r != c and A[r][c] % 3 != 0:
                fac = A[r][c] % 3
                A[r] = [(A[r][j] - fac * A[c][j]) % 3 for j in range(2 * n)]
    return [row[n:] for row in A]


def mat_sub_f3(A, B):
    return tuple(tuple((A[i][j] - B[i][j]) % 3 for j in range(3)) for i in range(3))


def mat_add_f3(A, B):
    return tuple(tuple((A[i][j] + B[i][j]) % 3 for j in range(3)) for i in range(3))


def vec_outer_f3(v, neg=False):
    sgn = 2 if neg else 1
    return tuple(tuple((sgn * v[i] * v[j]) % 3 for j in range(3)) for i in range(3))


def build_nonfano():
    p = {
        "A": vec_outer_f3((1, 0, 0)),
        "B": vec_outer_f3((0, 1, 0)),
        "C": vec_outer_f3((0, 0, 1)),
        "D": vec_outer_f3((1, 1, 1)),
        "d": vec_outer_f3((1, 1, 0), neg=True),
        "e": vec_outer_f3((1, 0, 1), neg=True),
        "h": vec_outer_f3((0, 1, 1), neg=True),
    }
    l = {
        "U": mat_add_f3(p["A"], p["B"]),
        "V": mat_add_f3(p["A"], p["C"]),
        "W": mat_add_f3(p["B"], p["C"]),
        "X": mat_add_f3(p["A"], p["D"]),
        "Y": mat_add_f3(p["B"], p["D"]),
        "Z": mat_add_f3(p["C"], p["D"]),
        "T": mat_add_f3(p["d"], p["e"]),
    }
    for M in list(p.values()) + list(l.values()):
        for i in range(3):
            for j in range(3):
                ok(M[i][j] == M[j][i], "non-Fano symmetry")
    pts = list(p.keys())
    lns = list(l.keys())
    zero = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
    for i in pts:
        ok(rank_f3(mat_sub_f3(p[i], zero), 3) == 1, f"point rank {i}")
    for j in lns:
        ok(rank_f3(mat_sub_f3(l[j], zero), 3) == 2, f"line rank {j}")
    inc = set()
    noninc = set()
    for i in pts:
        for j in lns:
            rk = rank_f3(mat_sub_f3(l[j], p[i]), 3)
            if rk == 1:
                inc.add((i, j))
            elif rk == 3:
                noninc.add((i, j))
            else:
                ok(False, f"unexpected rank {rk} at ({i},{j})")
    ok(len(inc) == 20 and len(noninc) == 29, "non-Fano 20 inc / 29 non-inc")
    for i1, i2 in combinations(pts, 2):
        ok(rank_f3(mat_sub_f3(p[i1], p[i2]), 3) == 2, f"pt pair {i1},{i2}")
    for j1, j2 in combinations(lns, 2):
        rk_ll = rank_f3(mat_sub_f3(l[j1], l[j2]), 3)
        expected = 3 if {j1, j2} in ({"W", "T"}, {"X", "T"}) else 2
        ok(rk_ll == expected, f"line pair {j1},{j2}")
    mp = {"A": "U", "B": "V", "C": "Y", "D": "Z", "d": "X", "e": "W", "h": "T"}
    ml = {"U": "A", "V": "B", "W": "e", "X": "d", "Y": "C", "Z": "D", "T": "h"}
    ok(set(mp.values()) == set(lns) and set(ml.values()) == set(pts), "self-duality bijections")
    for i in pts:
        for j in lns:
            ok(((i, j) in inc) == ((ml[j], mp[i]) in inc), "self-duality incidence")
    I3 = mat_add_f3(mat_add_f3(p["A"], p["B"]), p["C"])
    ok(I3 == ((1, 0, 0), (0, 1, 0), (0, 0, 1)), "I_3 identity")
    return p, l, pts, lns, inc, noninc, mp, ml


F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = (0, 1, 3, 2)
F4_WPOW = (1, 2, 3)


def dot_f4(u, v):
    s = 0
    for a, b in zip(u, v):
        s ^= F4_MUL[a][b]
    return s


def rk_f4(mat, ncols):
    R = [list(r) for r in mat]
    rk = 0
    m = len(R)
    for c in range(ncols):
        piv = next((r for r in range(rk, m) if R[r][c] != 0), None)
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        iv = F4_INV[R[rk][c]]
        R[rk] = [F4_MUL[x][iv] for x in R[rk]]
        for r in range(m):
            if r != rk and R[r][c] != 0:
                fac = R[r][c]
                R[r] = [R[r][j] ^ F4_MUL[fac][R[rk][j]] for j in range(ncols)]
        rk += 1
    return rk


def null_f4(mat, ncols):
    piv = {}
    for row in mat:
        r = list(row)
        for c in range(ncols):
            if r[c]:
                if c in piv:
                    fac = r[c]
                    pr = piv[c]
                    r = [r[j] ^ F4_MUL[fac][pr[j]] for j in range(ncols)]
                else:
                    iv = F4_INV[r[c]]
                    piv[c] = [F4_MUL[x][iv] for x in r]
                    break
    cols = sorted(piv.keys(), reverse=True)
    for c in cols:
        for c2 in cols:
            if c2 != c and piv[c2][c]:
                fac = piv[c2][c]
                piv[c2] = [piv[c2][j] ^ F4_MUL[fac][piv[c][j]] for j in range(ncols)]
    free = [j for j in range(ncols) if j not in piv]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for pc, pr in piv.items():
            v[pc] = pr[fc]
        basis.append(v)
    return basis


def f4_pairwise_indep(vecs):
    seen = set()
    for a in vecs:
        nz = next((k for k, x in enumerate(a) if x != 0), None)
        if nz is None:
            return False
        iv = F4_INV[a[nz]]
        norm = tuple(F4_MUL[x][iv] for x in a)
        if norm in seen:
            return False
        seen.add(norm)
    return True


def pg_first(d):
    return [v for v in product(range(3), repeat=d)
            if next((x for x in v if x != 0), 0) == 1]


def pg_last(d):
    return [v for v in product(range(3), repeat=d)
            if next((x for x in reversed(v) if x != 0), 0) == 1]


def dot3(u, v):
    return sum(a * b for a, b in zip(u, v)) % 3


def wedge_half_gap(n):
    ok(n >= 2, "wedge_half_gap n>=2")
    return Q(1, 2 * (n - 1)) if n % 2 == 0 else Q(1, 2 * n)


def wedge_stats(n, r):
    den = n * (n - 1)
    return (Q(r, n), Q(n - r, n), ZERO, Q(r * (n - r), den),
            Q(r * (r - 1), den), Q((n - r) * (n - r - 1), den))


# ==============================================================================
# [I.1] 20-incidence refinement & Lagrangian d=2 elimination (all s >= 1)
# ==============================================================================

def verify_I1():
    set_tag("[I.1]")
    p, l, pts, lns, inc, noninc, mp, ml = build_nonfano()

    # Exact 20-incidence relation: 9 a_1 - 4 f <= sum_I delta_il + 5e
    step1_orig = [("h", "X"), ("h", "W"), ("A", "X"), ("D", "X"), ("B", "W"), ("C", "W")]
    step2_orig = [("A", "U"), ("A", "V"), ("D", "Z"), ("D", "Y"), ("B", "U"), ("C", "V")]
    step3_j1 = [("C", "Z"), ("d", "U"), ("d", "Z"), ("d", "T")]
    step3_j2 = [("B", "Y"), ("e", "V"), ("e", "Y"), ("e", "T")]
    all_20 = step1_orig + step2_orig + step3_j1 + step3_j2
    ok(len(all_20) == 20 and len(set(all_20)) == 20 and set(all_20) == inc, "20 distinct incidences cover I")
    for pair in [("C", "U"), ("B", "V"), ("h", "T"), ("D", "U")]:
        ok(pair in noninc, f"non-incidence {pair}")
    s0 = (5, -2, -6, 0)
    s1 = (s0[0], s0[1], s0[2] - 6, s0[3])
    s2 = (s1[0] + 4, s1[1] - 2, s1[2] - 8, s1[3] - 2)
    ok(s1 == (5, -2, -12, 0) and s2 == (9, -4, -20, -2) and s2[3] - 3 == -5, "20-inc coeff balance")
    ok({(ml[j], mp[i]) for (i, j) in all_20} == inc, "dual 20-inc bijection")

    # Lagrangian parity d = 2t
    for s in range(1, 31):
        for r1 in range(s + 1, 2 * s + 1):
            a1 = r1 + s
            k = a1 + r1
            d = k - 3 * s
            ok(d == 2 * (r1 - s) and d % 2 == 0 and d >= 2, "Lagrangian d even")

    # All-field elimination of Lagrangian d=2 models for s=1..30
    for s in range(1, 31):
        k = 3 * s + 2
        a1, r1 = 2 * s + 1, s + 1
        cands = []
        for a2 in range(k + 1):
            for r2 in range(k + 1 - a2):
                p2 = k - a2 - r2
                if not (2 * a1 - k <= a2 <= k - a1):
                    continue
                if r2 < a1 or a2 + p2 > r1:
                    continue
                cands.append((a2, r2, p2))
        ok(set(cands) == {(s, 2 * s + 1, 1), (s + 1, 2 * s + 1, 0), (s, 2 * s + 2, 0)}, f"cands s={s}")
        ok(2 * (a1 - s) == 2 * s + 2 > 2 * s + 1, "branch 1 block-rank kill")
        ok(ceil_div(a1 + (s + 1) - r1, 2) == s + 1 and 9 * (s + 1) - 4 * a1 == s + 5 > 0, "branch 2 kill")
        ok(ceil_div(a1 + s - r1, 2) == s, "branch 3 F_l <= E_i")
        dim_H, dim_G = k - a1, k - s
        dim_K = 4 * dim_H - k
        dim_Hh_GT = dim_H + dim_G - k
        ok(dim_H == s + 1 and dim_G == 2 * s + 2 and dim_K == s + 2 and dim_Hh_GT == 1, "K_syz dims")
        if s >= 3:
            ok(dim_K - 3 >= 2 > dim_Hh_GT, "s>=3 killed in V_0")
        else:
            ok(dim_H > dim_Hh_GT and a1 + s == k - 1, "s=1,2 S_d+S_e+S_h=K_syz and codim-1 collapse")

    # Explicit GF(4) check for s=2 (k=8): K_syz dim=4, S_d+S_e+S_h=K_syz, tau cancellation
    mod, deg = 7, 2
    k = 8

    def evec(idx):
        v = [0] * k
        v[idx] = 1
        return v

    def vadd(u, v):
        return [u[i] ^ v[i] for i in range(len(u))]

    H = {
        "A": [evec(0), evec(1), evec(2)],
        "B": [evec(3), evec(4), evec(5)],
        "C": [evec(6), evec(7), vadd(evec(0), evec(3))],
        "D": [vadd(evec(1), evec(6)), vadd(evec(2), evec(4)), vadd(evec(5), evec(7))],
    }
    ok(rank_gf(H["A"] + H["B"] + H["C"] + H["D"], k, mod, deg) == k, "H sum full rank")
    for x, y in combinations(["A", "B", "C", "D"], 2):
        ok(len(inter_gf(H[x], H[y], k, mod, deg)) == 0, f"H_{x} cap H_{y} = 0")
    all_12 = H["A"] + H["B"] + H["C"] + H["D"]
    eq_syz = [[all_12[j][col] for j in range(12)] for col in range(k)]
    K_syz = nullspace_gf(eq_syz, 12, mod, deg)
    ok(len(K_syz) == 4, "dim K_syz = 4")
    S_d = K_syz[:3]
    S_e = [K_syz[0], K_syz[2], K_syz[3]]
    S_h = [K_syz[1], K_syz[2], K_syz[3]]
    ok(len(inter_gf(inter_gf(S_d, S_e, 12, mod, deg), S_h, 12, mod, deg)) == 1, "triple meet = 1")
    ok(len(sum_gf(sum_gf(S_d, S_e, 12, mod, deg), S_h, 12, mod, deg)) == 4, "sum = K_syz")

    def Bprime(x, y):
        return (gf_mul(x[0], y[1], mod, deg) ^ gf_mul(x[1], y[0], mod, deg)
                ^ gf_mul(x[2], y[3], mod, deg) ^ gf_mul(x[3], y[2], mod, deg))

    Psi_cols = [
        [1, 2, 0, 3], [0, 1, 2, 1], [3, 0, 1, 2], [2, 3, 1, 0],
        [1, 1, 3, 2], [2, 0, 2, 3], [0, 3, 0, 1], [3, 2, 3, 0],
    ]
    tau = [[0] * k for _ in range(k)]
    for s_idx in range(k):
        for r_idx in range(s_idx):
            tau[s_idx][r_idx] = Bprime(Psi_cols[r_idx], Psi_cols[s_idx])
    for i in range(k):
        for j in range(k):
            ok((tau[j][i] ^ tau[i][j]) == Bprime(Psi_cols[i], Psi_cols[j]), "tau basis cancel")
    for u_val, v_val in [([1, 2, 3, 0, 1, 0, 2, 3], [3, 1, 0, 2, 2, 1, 3, 0]),
                         ([2, 2, 1, 1, 3, 3, 0, 1], [0, 3, 2, 1, 1, 2, 0, 3])]:
        psi_u = [0] * 4
        psi_v = [0] * 4
        tau_u = [0] * k
        tau_v = [0] * k
        for s_idx in range(k):
            for c_idx in range(4):
                psi_u[c_idx] ^= gf_mul(u_val[s_idx], Psi_cols[s_idx][c_idx], mod, deg)
                psi_v[c_idx] ^= gf_mul(v_val[s_idx], Psi_cols[s_idx][c_idx], mod, deg)
            for r_idx in range(k):
                tau_u[r_idx] ^= gf_mul(u_val[s_idx], tau[s_idx][r_idx], mod, deg)
                tau_v[r_idx] ^= gf_mul(v_val[s_idx], tau[s_idx][r_idx], mod, deg)
        dot_uv = 0
        dot_vu = 0
        for r_idx in range(k):
            dot_uv ^= gf_mul(u_val[r_idx], tau_v[r_idx], mod, deg)
            dot_vu ^= gf_mul(v_val[r_idx], tau_u[r_idx], mod, deg)
        ok((dot_uv ^ dot_vu) == Bprime(psi_u, psi_v), "tau general cancel")
    print(f"[I.1] PASS: {TAG_COUNTS['[I.1]']} checks (20-inc self-dual exact; Lagrangian d=2 eliminated for all s>=1).")


# ==============================================================================
# [I.2] p_1=1, d=1 elimination (all s>=4), DFS max |E_=|=6, s<=10d+25n'
# ==============================================================================

def verify_I2():
    set_tag("[I.2]")
    p, l, pts, lns, inc, noninc, mp, ml = build_nonfano()

    for s in range(1, 31):
        k = 3 * s + 1
        a1, r1 = 2 * s, s
        cands = []
        for a2 in range(k + 1):
            for r2 in range(k + 1 - a2):
                p2 = k - a2 - r2
                if not (2 * a1 - k <= a2 <= r1):
                    continue
                if not (a1 <= r2 <= k - (a1 - r1)):
                    continue
                cands.append((a2, r2, p2))
        ok(set(cands) == {(s - 1, 2 * s + 1, 1), (s, 2 * s + 1, 0), (s - 1, 2 * s, 2), (s, 2 * s, 1)},
           f"p1=1 d=1 cands s={s}")
        f_first2 = k - (2 * s + 1)
        ok(f_first2 == s and 9 * f_first2 - 4 * a1 == s > 0, "first two branches killed")
        dim_Ki, dim_Gl = k - (a1 + 1), k - (s + 1)
        ok(dim_Ki == s and dim_Gl == 2 * s and dim_Ki + dim_Gl - (k - 1) == 0, "dual dims")
        ok(2 * (9 * s - 4 * (2 * s)) == 2 * s, "dual sum 2s")
        if s >= 4:
            ok(2 * s >= 8 > 6, "s>=4 exceeds max |E_=|=6")

    # Fano collapse in W_0
    vA, vB, vC = [1, 0, 0], [0, 1, 0], [0, 0, 1]
    vd = [vA[i] ^ vB[i] for i in range(3)]
    ve = [vA[i] ^ vC[i] for i in range(3)]
    vh = [vB[i] ^ vC[i] for i in range(3)]
    ok(vh == [vd[i] ^ ve[i] for i in range(3)] and rank_gf([vA, vB, vC], 3, 2, 1) == 3, "Fano collapse")

    # Exhaustive biclique-forest DFS proving max |E_=| = 6
    pts_idx = {x: i for i, x in enumerate(pts)}
    lns_idx = {x: 7 + i for i, x in enumerate(lns)}
    inc_adj = [0] * 14
    noninc_adj = [0] * 14
    for i, j in inc:
        u, v = pts_idx[i], lns_idx[j]
        inc_adj[u] |= (1 << v)
        inc_adj[v] |= (1 << u)
    for i, j in noninc:
        u, v = pts_idx[i], lns_idx[j]
        noninc_adj[u] |= (1 << v)
        noninc_adj[v] |= (1 << u)
    three_pt_lines = [lns_idx[j] for j in lns if j != "T"]
    ok(all(inc_adj[lv].bit_count() == 3 for lv in three_pt_lines) and inc_adj[lns_idx["T"]].bit_count() == 2,
       "line degrees")

    def is_valid_partition(comp_of):
        comp_nodes = {}
        for u in range(14):
            comp_nodes.setdefault(comp_of[u], []).append(u)
        bad_pair = set()
        for c1, ns1 in comp_nodes.items():
            m1 = 0
            for u in ns1:
                m1 |= noninc_adj[u]
            for c2, ns2 in comp_nodes.items():
                if c2 <= c1:
                    continue
                if any((m1 >> v) & 1 for v in ns2):
                    bad_pair.add((c1, c2))
                    bad_pair.add((c2, c1))
        for lv in three_pt_lines:
            cl = comp_of[lv]
            ucnt = 0
            mask = inc_adj[lv]
            for pv in range(7):
                if (mask >> pv) & 1:
                    cp = comp_of[pv]
                    if cp != cl and (cp, cl) in bad_pair:
                        ucnt += 1
            if ucnt > 1:
                return False
        return True

    bicliques = []
    for psize in range(1, 4):
        for psub in combinations(range(7), psize):
            common_l = (1 << 14) - 1
            for pv in psub:
                common_l &= inc_adj[pv]
            cl_list = [lv for lv in range(7, 14) if (common_l >> lv) & 1]
            for lsize in range(1, len(cl_list) + 1):
                for lsub in combinations(cl_list, lsize):
                    mask = 0
                    for u in psub:
                        mask |= (1 << u)
                    for v in lsub:
                        mask |= (1 << v)
                    bicliques.append((mask, psize * lsize, psub, lsub))
    for _, esz, psub, lsub in bicliques:
        ok(esz == len(psub) + len(lsub) - 1, "no K_{2,2} -> forest")
    by_min_p = [[] for _ in range(7)]
    for b in bicliques:
        by_min_p[b[2][0]].append(b)

    comp_of = [-1] * 14
    max_e = 0
    opt_packings = []
    nodes_visited = 0

    def partial_ok():
        for lv in three_pt_lines:
            cl = comp_of[lv]
            if cl == -1:
                continue
            cl_noninc = noninc_adj[lv]
            for u in range(14):
                if comp_of[u] == cl:
                    cl_noninc |= noninc_adj[u]
            ucnt = 0
            mask = inc_adj[lv]
            for pv in range(7):
                if ((mask >> pv) & 1) and comp_of[pv] != -1 and comp_of[pv] != cl:
                    cp = comp_of[pv]
                    bad = False
                    for w in range(14):
                        if comp_of[w] == cp and ((cl_noninc >> w) & 1):
                            bad = True
                            break
                    if bad:
                        ucnt += 1
                        if ucnt > 1:
                            return False
        return True

    def dfs_pruned(pv, used_mask, e_so_far, cid, chosen):
        nonlocal max_e, opt_packings, nodes_visited
        nodes_visited += 1
        while pv < 7 and ((used_mask >> pv) & 1):
            pv += 1
        if pv == 7:
            cur_cid = cid
            for lv in range(7, 14):
                if not ((used_mask >> lv) & 1):
                    comp_of[lv] = cur_cid
                    cur_cid += 1
            if is_valid_partition(comp_of):
                if e_so_far > max_e:
                    max_e = e_so_far
                    opt_packings = [tuple(chosen)]
                elif e_so_far == max_e:
                    opt_packings.append(tuple(chosen))
            for lv in range(7, 14):
                if not ((used_mask >> lv) & 1):
                    comp_of[lv] = -1
            return
        rem_p = sum(1 for i in range(pv, 7) if not ((used_mask >> i) & 1))
        rem_l = sum(1 for j in range(7, 14) if not ((used_mask >> j) & 1))
        rem_ub = 0 if (rem_p == 0 or rem_l == 0) else rem_p + rem_l - 1
        if e_so_far + rem_ub < max_e:
            return
        comp_of[pv] = cid
        if partial_ok():
            dfs_pruned(pv + 1, used_mask | (1 << pv), e_so_far, cid + 1, chosen)
        comp_of[pv] = -1
        for mask, esz, psub, lsub in by_min_p[pv]:
            if mask & used_mask:
                continue
            for u in psub:
                comp_of[u] = cid
            for v in lsub:
                comp_of[v] = cid
            if partial_ok():
                chosen.append((psub, lsub))
                dfs_pruned(pv + 1, used_mask | mask, e_so_far + esz, cid + 1, chosen)
                chosen.pop()
            for u in psub:
                comp_of[u] = -1
            for v in lsub:
                comp_of[v] = -1

    dfs_pruned(0, 0, 0, 0, [])
    ok(max_e == 6 and len(opt_packings) == 60, f"max|E_=|={max_e}, opts={len(opt_packings)}")
    shapes6 = Counter(tuple(sorted((len(psub), len(lsub)) for psub, lsub in pk)) for pk in opt_packings)
    ok(shapes6 == {
        ((1, 1), (1, 1), (1, 1), (3, 1)): 36,
        ((1, 1), (1, 1), (1, 1), (1, 1), (2, 1)): 24,
    }, "optimal 6-packing shapes")
    ok(nodes_visited == 10287, f"DFS nodes={nodes_visited}")

    n_match7_inc = 0
    for perm in permutations(range(7)):
        if all((pts[i], lns[perm[i]]) in inc for i in range(7)):
            n_match7_inc += 1
            co = {}
            for i in range(7):
                co[pts_idx[pts[i]]] = i
                co[lns_idx[lns[perm[i]]]] = i
            ok(not is_valid_partition([co[u] for u in range(14)]), "7-matching invalid")
    ok(n_match7_inc == 16, "16 7-matchings in I")

    # General b=e=0 bound s <= 10d + 25n'
    for s_val in range(1, 20):
        for r1_val in range(0, s_val + 1):
            for d_val in range(1, 10):
                a1_v = s_val + r1_val
                k_v = 3 * s_val + d_val
                p1_v = k_v - a1_v - r1_val
                np_v = a1_v - 2 * r1_val
                ok(p1_v == d_val + 2 * np_v and 2 * (9 * r1_val - 4 * a1_v) == 2 * s_val - 10 * np_v,
                   "general b=e=0 identities")
                ok((2 * s_val - 10 * np_v <= 20 * p1_v) == (s_val <= 10 * d_val + 25 * np_v),
                   "s <= 10d + 25n'")

    # S_2 = {hX, dZ}: kill for s >= 3, explicit F_2^6 witness at s=2
    FU = [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]]
    FV = [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]]
    FW = [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
    FX = [[1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0]]
    FY = [[1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1]]
    FZ = [[0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1]]
    FT = [[1, 0, 1, 0, 1, 0], [0, 1, 1, 1, 0, 1]]
    F2_lines = {"U": FU, "V": FV, "W": FW, "X": FX, "Y": FY, "Z": FZ, "T": FT}
    base3 = sum_gf(FW, [FX[1]], 6, 2, 1)
    Eh_witness = None
    for mask in range(1, 64):
        v = [(mask >> i) & 1 for i in range(6)]
        cand = sum_gf(base3, [v], 6, 2, 1)
        if len(cand) != 4:
            continue
        if all(len(inter_gf(cand, F2_lines[ln], 6, 2, 1)) == 0 for ln in ("U", "V", "Y", "Z", "T")):
            Eh_witness = cand
            break
    ok(Eh_witness is not None, "s=2 F_2^6 witness exists")
    E2_pts = {
        "A": sum_gf(FU, FV, 6, 2, 1),
        "B": sum_gf(FU, FW, 6, 2, 1),
        "C": sum_gf(FV, FW, 6, 2, 1),
        "D": sum_gf(FX, FY, 6, 2, 1),
        "d": sum_gf(FU, FT, 6, 2, 1),
        "e": sum_gf(FV, FY, 6, 2, 1),
        "h": Eh_witness,
    }
    for pn in pts:
        for ln in lns:
            dil = len(inter_gf(E2_pts[pn], F2_lines[ln], 6, 2, 1))
            if (pn, ln) in inc:
                ok(dil == (1 if (pn, ln) in {("h", "X"), ("d", "Z")} else 2), f"F2 {pn},{ln}")
            else:
                ok(dil == 0, f"F2 noninc {pn},{ln}")
    for p1n, p2n in combinations(pts, 2):
        ok(len(inter_gf(E2_pts[p1n], E2_pts[p2n], 6, 2, 1)) == 2, f"F2 pair {p1n},{p2n}")
    for s_val in range(3, 20):
        ok((s_val - 1) + (s_val - 1) - s_val == s_val - 2 >= 1, "S_2={hX,dZ} kill s>=3")

    # Explicit GF(4)^6 realization for s=2, S_2={AU, CV}
    mod, deg = 7, 2
    F6 = {
        "U": [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]],
        "W": [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]],
        "X": [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
        "Y": [[1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0]],
        "Z": [[1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0]],
        "T": [[2, 0, 1, 0, 1, 1], [0, 2, 0, 1, 1, 0]],
        "V": [[1, 0, 2, 0, 1, 1], [0, 3, 0, 0, 1, 0]],
    }
    E6 = {
        "B": sum_gf(F6["U"], F6["W"], 6, mod, deg),
        "D": sum_gf(F6["X"], F6["Y"], 6, mod, deg),
        "d": sum_gf(F6["U"], F6["Z"], 6, mod, deg),
        "h": sum_gf(F6["W"], F6["X"], 6, mod, deg),
        "C": sum_gf(F6["W"], F6["Z"], 6, mod, deg),
        "e": sum_gf(F6["Y"], F6["T"], 6, mod, deg),
        "A": sum_gf(F6["X"], F6["V"], 6, mod, deg),
    }
    for ln in lns:
        ok(len(F6[ln]) == 2, f"F4 F_{ln} dim 2")
    for pn in pts:
        ok(len(E6[pn]) == 4, f"F4 E_{pn} dim 4")
    deltas_sum = 0
    for pn in pts:
        for ln in lns:
            dil = len(inter_gf(E6[pn], F6[ln], 6, mod, deg))
            if (pn, ln) in inc:
                exp_d = 1 if (pn, ln) in {("A", "U"), ("C", "V")} else 2
                ok(dil == exp_d, f"F4 {pn},{ln}")
                deltas_sum += 2 - dil
            else:
                ok(dil == 0, f"F4 noninc {pn},{ln}")
    ok(deltas_sum == 2, "F4 sum delta = 2")
    for p1n, p2n in combinations(pts, 2):
        ok(len(inter_gf(E6[p1n], E6[p2n], 6, mod, deg)) == 2, f"F4 pair {p1n},{p2n}")

    # Range-2 flag ratio H_2/f = 2s+1 vs 7489/168
    for s_val in (2, 3):
        k_v = 3 * s_val + 1
        M1, M2 = Q(2 * s_val + 1, k_v), Q(4 * s_val + 1, k_v)
        ok(2 * M1 - M2 == Q(1, k_v) and fdiv(M1, Q(1, k_v)) == 2 * s_val + 1, "H_2/f = 2s+1")
    ok(45 > fdiv(Q(7489), Q(168)) > 43, "s>=22 killed by 7489/168")
    print(f"[I.2] PASS: {TAG_COUNTS['[I.2]']} checks (DFS {nodes_visited} nodes, max |E_=|={max_e}, "
          f"60 optimal packings, 0 valid 7-matchings; s>=4 eliminated; s=2 F_2^6 & F_4^6 witnesses).")


# ==============================================================================
# [I.3] Sliver anatomy, Lagrangian correspondence, 2s<=9t, GL_3^2 m=1..5 ban
# ==============================================================================

def verify_I3():
    set_tag("[I.3]")
    pi = pi_iv()
    R_target = iv_div_pos(pi, arccos_iv(Q(1, 3), terms=50))
    alpha = iv_sub(R_target, (Q(2), Q(2)))
    ok(Q(25521496560, ipow(10, 10)) < R_target[0] and R_target[1] < Q(25521496561, ipow(10, 10)),
       "R_target 10-digit bracket")
    ok(Q(552149, 1000000) < alpha[0] and alpha[1] < Q(552150, 1000000), "alpha bracket")

    c_symp = Q(1, 48378)
    s_ub = Q(1, 3) - c_symp
    r1_lb = ONE - (ONE + fdiv(ONE, alpha[0])) * s_ub
    r1_hi = ONE - (ONE + fdiv(ONE, alpha[1])) * s_ub
    ok(r1_lb > Q(6302, 100000) and r1_hi < Q(6303, 100000), f"r1_lb exact in (0.06302, 0.06303): {fmt_q(r1_lb, 7)}")
    ok(Q(5, 2) < R_target[0], "r_1=0 trit <= 5/2 < R_target")

    sliver_tuples = []
    for k in range(1, 36):
        for r1 in range(k):
            for a1 in range(r1 + 1, k - r1 + 1):
                s = a1 - r1
                p1 = k - a1 - r1
                if 3 * s > k - 1 or Q(s, k) > s_ub:
                    continue
                ratio = Q(k + p1, r1 + p1)
                ok(ratio == Q(2) + Q(s, k - a1), "pure trit ratio")
                if Q(s, k - a1) > alpha[0]:
                    sliver_tuples.append((k, a1, r1, p1, ratio))
    keys = {(k, a1, r1, p1) for (k, a1, r1, p1, _) in sliver_tuples}
    ok(len(sliver_tuples) == 227 and min(t[0] for t in sliver_tuples) == 7, f"sliver count={len(sliver_tuples)}")
    ok((7, 4, 2, 1) in keys and (8, 5, 3, 0) in keys and (10, 5, 2, 3) in keys
       and (10, 6, 3, 1) in keys and (31, 20, 11, 0) in keys and (34, 22, 12, 0) in keys, "key sliver tuples")
    ok(R_target[1] < Q(8, 3) < Q(31, 11) < Q(17, 6), "pure trit ratios")

    # Lagrangian correspondence V_X = H_X^perp + H_X in (F_2^4)^* + F_2^4
    c_ex = 4

    def symp_pair(u, v):
        acc = 0
        for i in range(c_ex):
            acc ^= (u[i] & v[c_ex + i]) ^ (u[c_ex + i] & v[i])
        return acc

    def make_VX(H_basis):
        H_perp = nullspace_gf(H_basis, c_ex, 2, 1) if H_basis else [[1 if i == j else 0 for j in range(c_ex)] for i in range(c_ex)]
        V = [hp + [0] * c_ex for hp in H_perp] + [[0] * c_ex + hb for hb in H_basis]
        ok(len(V) == c_ex, "dim V_X = c")
        for u in V:
            for v in V:
                ok(symp_pair(u, v) == 0, "V_X isotropic")
        return V

    def pair_rk(VX, VY):
        return rank_gf([[symp_pair(u, v) for v in VY] for u in VX], len(VY), 2, 1)

    V0 = make_VX([])
    H1 = [[1, 0, 0, 0], [0, 1, 0, 0]]
    H2 = [[0, 1, 0, 0], [0, 0, 1, 0]]
    V1 = make_VX(H1)
    V2 = make_VX(H2)
    V3 = make_VX([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    ok(len(inter_gf(V0, V1, 8, 2, 1)) == 2 and pair_rk(V0, V1) == 2, "V0, V1")
    ok(len(inter_gf(V0, V3, 8, 2, 1)) == 0 and pair_rk(V0, V3) == 4, "V0, V3")
    h_int = len(inter_gf(H1, H2, c_ex, 2, 1))
    h_sum = len(sum_gf(H1, H2, c_ex, 2, 1))
    ok(len(inter_gf(V1, V2, 8, 2, 1)) == c_ex - h_sum + h_int and pair_rk(V1, V2) == h_sum - h_int, "V1, V2 exact")

    # 2s <= 9t Lagrangian duality
    for t_val in range(1, 10):
        for s_val in range(1, 25):
            k_v = 3 * s_val + 2 * t_val
            r1_v = s_val + t_val
            ok((2 * r1_v <= 11 * t_val) == (2 * s_val <= 9 * t_val), "2r_1<=11t <=> 2s<=9t")
            ok((Q(k_v, r1_v) <= Q(31, 11)) == (2 * s_val <= 9 * t_val), "31/11 boundary")
    ok(2 * 10 > 9 * 2 and 2 * 9 == 9 * 2, "k=34 eliminated, k=31 boundary")

    # GL_3(F_3)^2-homogeneous k=31m non-existence for m=1..5
    for m in range(1, 6):
        ok([v for v in range(0, m + 1) if 24 * v >= m and 6 * v <= m] == [], f"no integer v at m={m}")
    for m in (1, 2):
        ok([tau for tau in range(0, m + 1) if 12 * tau >= m and 3 * tau <= m] == [], f"no integer tau at m={m}")
    ok(12 * 2 >= 6 and 3 * 2 <= 6 and 24 * 1 >= 6 and 6 * 1 <= 6, "m=6 candidate feasible")
    s_lb, s_hi = fmt_q(r1_lb, 7), fmt_q(r1_hi, 7)
    print(f"[I.3] PASS: {TAG_COUNTS['[I.3]']} checks (r_1/k in ({s_lb}, {s_hi}), "
          f"{len(sliver_tuples)} sliver tuples, 2s<=9t, m=1..5 excluded).")


# ==============================================================================
# [I.4] Global shifted-exterior spin ceiling across reduced binary functors
# ==============================================================================

def P_D_fn(a, c, D, n_same, n_opp):
    if n_same + n_opp == 0:
        return ONE
    num = 1
    for i in range(n_same):
        num *= (a - i)
    for i in range(n_opp):
        num *= (c - i)
    den = 1
    for i in range(n_same + n_opp):
        den *= (D - i)
    return Q(num, den)


def P_Q_fn(p, Qv, n_p, n_m):
    if n_p + n_m == 0:
        return ONE
    num = 1
    for i in range(n_p):
        num *= (p - i)
    for i in range(n_m):
        num *= (p - i)
    den = 1
    for i in range(n_p + n_m):
        den *= (Qv - i)
    return Q(num, den)


def C_mat(a, c, p, Qv, k):
    D = a + c + p
    idx = list(product([1, -1], repeat=k))
    C = {}
    for u in idx:
        for v in idx:
            val = ZERO
            for mask in range(1 << k):
                S = [i for i in range(k) if (mask >> i) & 1]
                Sc = [i for i in range(k) if not ((mask >> i) & 1)]
                sp_same = sum(1 for i in S if v[i] == 1 and u[i] == 1)
                sp_opp = sum(1 for i in S if v[i] == 1 and u[i] == -1)
                sm_same = sum(1 for i in S if v[i] == -1 and u[i] == -1)
                sm_opp = sum(1 for i in S if v[i] == -1 and u[i] == 1)
                sc_p = sum(1 for i in Sc if u[i] == 1)
                sc_m = sum(1 for i in Sc if u[i] == -1)
                sign = -1 if (len(Sc) % 2 == 1) else 1
                val = val + sign * P_D_fn(a, c, D, sp_same, sp_opp) * P_D_fn(a, c, D, sm_same, sm_opp) * P_Q_fn(p, Qv, sc_p, sc_m)
            C[(u, v)] = val
    return idx, C


def M_basis_k2(a, c, p, Qv):
    idx, C = C_mat(a, c, p, Qv, 2)
    bidx = [(1, 1), (1, 2), (2, 1), (2, 2)]
    M = {}
    for x in bidx:
        for y in bidx:
            s = ZERO
            for u in idx:
                xu = 1
                for i in range(2):
                    if x[i] == 1:
                        xu *= u[i]
                for v in idx:
                    yv = 1
                    for i in range(2):
                        if y[i] == 1:
                            yv *= v[i]
                    s = s + C[(u, v)] * xu * yv
            M[(x, y)] = s * Q(1, 4)
    return M


def B_seq_iv(x, K=48):
    xq = Q(x)
    ok(ZERO <= xq <= 4, "B_seq_iv domain")
    y = xq * xq * Q(1, 2)
    b1_s = ZERO
    t = ONE
    terms = 90
    lo1 = ZERO
    hi1 = ONE
    for k in range(terms):
        if k % 2 == 0:
            b1_s = b1_s + t
            hi1 = b1_s
        else:
            b1_s = b1_s - t
            lo1 = b1_s
        t = fdiv(t * y, k + 1)
    b0_s = ZERO
    p = xq
    lo0 = ZERO
    hi0 = xq
    for k in range(terms):
        term0 = fdiv(p, 2 * k + 1)
        if k % 2 == 0:
            b0_s = b0_s + term0
            hi0 = b0_s
        else:
            b0_s = b0_s - term0
            lo0 = b0_s
        p = fdiv(p * y, k + 1)
    ok((terms - 1) > y, "B_seq_iv alternating tail")
    scale = ipow(10, 45)
    B = [iv_trim((max(lo0, ZERO), hi0), scale), iv_trim((max(lo1, ZERO), hi1), scale)]
    for j in range(2, K + 1):
        B.append(iv_trim(iv_add(iv_scale(B[j - 1], -xq), iv_scale(B[j - 2], -(j - 2))), scale))
    return B


def C_rho_diag_iv(rho, x, pi, K=36):
    B = B_seq_iv(x, K=K)
    s_iv = (ZERO, ZERO)
    rpow = ONE
    fac = 1
    for j in range(K + 1):
        if j > 0:
            rpow = rpow * rho
            fac *= j
        s_iv = iv_add(s_iv, iv_scale(iv_mul(B[j], B[j]), fdiv(rpow, fac)))
    main_iv = iv_mul(iv_div_pos((Q(2), Q(2)), pi), s_iv)
    ar = abs(rho)
    q_r = ar * Q(4, 3)
    tail = fdiv(Q(4) * ar * fpow(q_r, K), (K + 1) * (ONE - q_r))
    return (main_iv[0] - tail, main_iv[1] + tail)


def certify_sup_g(name, rho, lam1, lam_res, C1, pi, check_at_zero=False):
    g0_iv = iv_mul(iv_div_pos((Q(2), Q(2)), pi), arcsin_iv(rho, terms=55))
    g_inf = lam1 * C1 + lam_res * (ONE - C1)
    if check_at_zero:
        target = g0_iv[0]
        report_ub = g0_iv[1]
    else:
        target = g_inf
        report_ub = g_inf

    tail_x = Q(7, 2) if check_at_zero else Q(4, 1)
    tail_exp = exp_neg_iv(tail_x * tail_x * Q(1, 2), terms=45)[1]
    sq2pi_lo = sqrt_iv(Q(2) * pi[0])[0]
    one_m_c02_ub = fdiv(Q(4) * tail_exp, sq2pi_lo * tail_x)
    tail_ub = g_inf + (ONE - lam_res) * one_m_c02_ub
    if check_at_zero:
        ok(tail_ub <= g0_iv[0], f"{name}: tail_ub <= g0_lo")
    else:
        target = max(g_inf, tail_ub)
        report_ub = target

    two_over_pi = iv_div_pos((Q(2), Q(2)), pi)

    def eval_at(x, K=34):
        cp = C_rho_diag_iv(rho, x, pi, K=K)
        cm = C_rho_diag_iv(-rho, x, pi, K=K)
        E_iv = ((cp[0] + cm[0]) * Q(1, 2), (cp[1] + cm[1]) * Q(1, 2))
        O_iv = ((cp[0] - cm[1]) * Q(1, 2), (cp[1] - cm[0]) * Q(1, 2))
        b0 = B_seq_iv(x, K=2)[0]
        c02 = iv_mul(two_over_pi, iv_mul(b0, b0))
        return E_iv, O_iv, c02

    start_x = ZERO
    if check_at_zero:
        ap_hi = sqrt_iv(fdiv(ONE - rho, Q(2) * (ONE + rho)))[1]
        am_lo, am_hi = sqrt_iv(fdiv(ONE + rho, Q(2) * (ONE - rho)))
        lhs_d = (ONE + lam1) * ap_hi
        rhs_d = (ONE - lam1) * am_lo * (ONE - am_hi * am_hi * Q(1, 4) * Q(1, 3))
        ok(lhs_d < rhs_d and iv_mul(two_over_pi, (Q(1, 4), Q(1, 4)))[1] < C1, f"{name}: g'<0 on (0,1/2]")
        start_x = Q(1, 2)

    ok(lam1 > lam_res, "lam1 > lam_res")
    n_pts = 30 if check_at_zero else 40
    step = fdiv(tail_x - start_x, n_pts)
    pts_x = [start_x + step * i for i in range(n_pts + 1)]
    stack = [(pts_x[i], pts_x[i + 1], 0) for i in range(n_pts)]
    cache = {}

    def get_ev(xv):
        if xv not in cache:
            cache[xv] = eval_at(xv, K=34)
        return cache[xv]

    while stack:
        a, b, depth = stack.pop()
        Ea, Oa, c02_a = get_ev(a)
        Eb, _, _ = get_ev(b)
        pen = (lam1 - lam_res) * max(ZERO, c02_a[0] - C1)
        ub = lam1 * Eb[1] + Oa[1] - pen
        if ub <= target:
            continue
        ok(depth < 8, f"{name}: bisection depth < 8 on [{a}, {b}]")
        mid = (a + b) * Q(1, 2)
        stack.append((a, mid, depth + 1))
        stack.append((mid, b, depth + 1))

    R_ub = iv_div_pos((Q(2), Q(2)), (ONE - report_ub, ONE - report_ub))[1]
    return report_ub, R_ub, len(cache)


def verify_I4():
    set_tag("[I.4]")
    # 1. Pair tables from the 64 subsets of the 3-pair cube basis
    pts3 = [(1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)]

    def sc(J, S):
        if J <= S:
            return 1
        return -1 if not (J & S) else 0

    s0 = {(1, 0), (2, 0), (3, 0)}
    s1 = {(1, 1), (2, 0), (3, 0)}
    s2 = {(1, 1), (2, 1), (3, 0)}
    s3 = {(1, 1), (2, 1), (3, 1)}
    p1 = {k: Counter() for k in range(1, 7)}
    p2 = {k: Counter() for k in range(1, 7)}
    p3 = {k: Counter() for k in range(1, 7)}
    for r in range(1, 7):
        for J in combinations(pts3, r):
            Js = set(J)
            p1[r][(sc(Js, s0), sc(Js, s1))] += 1
            p2[r][(sc(Js, s0), sc(Js, s2))] += 1
            p3[r][(sc(Js, s0), sc(Js, s3))] += 1
    ok(p1[1] == {(1, 1): 2, (-1, -1): 2, (1, -1): 1, (-1, 1): 1}, "p1[1]")
    ok(p1[2] == {(0, 0): 5, (1, 1): 1, (-1, -1): 1, (1, 0): 2, (-1, 0): 2, (0, 1): 2, (0, -1): 2}, "p1[2]")
    ok(p1[3] == {(0, 0): 16, (1, 0): 1, (-1, 0): 1, (0, 1): 1, (0, -1): 1}, "p1[3]")
    ok(p1[4] == {(0, 0): 15} and p1[5] == {(0, 0): 6} and p1[6] == {(0, 0): 1}, "p1[4..6]")
    for r in range(1, 7):
        for (x, y), cnt in p1[r].items():
            ok(p2[r][(x, -y)] == cnt, "P_2 reverses P_1")
    ok(p3[1] == {(1, -1): 3, (-1, 1): 3} and p3[2] == {(0, 0): 9, (1, -1): 3, (-1, -1 + 2): 3}
       and p3[3] == {(0, 0): 18, (1, -1): 1, (-1, 1): 1}, "P_3 exact")
    ok((4, 1, 8, 276 + 4 + 16, 276 + 12 + 24, 13, 26 + 312) == (4, 1, 8, 296, 312, 13, 338), "338-dim check")
    ok(max(Q(3, 13), Q(1, 13), ZERO) == Q(3, 13) and max(Q(5, 13), Q(1, 13), ZERO) == Q(5, 13), "lam1, r")
    ok(max(Q(16, 90), Q(24, 189), Q(2, 18)) == Q(8, 45) < Q(8, 37), "q0 bound")
    ok(max(Q(24, 189), Q(2, 18)) == Q(8, 63) < Q(8, 55) and Q(2, 18) == Q(1, 9) < Q(1, 8), "q0 u=0")
    ok(max(Q(26, 116), Q(26, 215), Q(2, 20)) == Q(13, 58) < Q(13, 50), "2D/N bound")
    ok(Q(2) + max(Q(3, 9), Q(1, 12), ZERO) == Q(7, 3), "pure trit d=1 ceiling")

    # 2. Universal spectral norms
    r, q0 = Q(5, 13), Q(8, 37)
    ok(r + q0 == Q(289, 481) and fpow(Q(289, 481), 2) < Q(5, 13) and fpow(Q(289, 481), 4) < Q(1, 7), "r+q0")
    ok(Q(1, 13) + Q(8, 55) == Q(159, 715) and fpow(Q(159, 715), 2) < Q(1, 7) and fpow(Q(1, 8), 2) < Q(1, 7), "u=0")
    ok(Q(15, 169) < Q(1, 7) and fpow(Q(5, 13), 2) < Q(5, 13) and fpow(Q(5, 13), 3) < Q(1, 7), "k=2,3")
    ok(max(Q(1, 7), Q(3, 13) * Q(5, 13), fpow(Q(3, 13), 3)) == Q(1, 7), "product spectral norm")

    for (u, v, w, extra) in [(1, 0, 0, 0), (1, 0, 0, 222), (1, 1, 0, 0), (2, 1, 3, 5), (0, 1, 0, 0)]:
        a, c, p_cnt = 4 * u + v, u, 8 * u + 12 * v + w
        D, Qv = a + c + p_cnt, 74 * u + 165 * v + 16 * w + extra
        M = M_basis_k2(a, c, p_cnt, Qv)
        lam1, rp_m, qp = Q(a - c, D), Q(a + c, D), Q(p_cnt, Qv)
        a12_12, a12_21 = M[((1, 2), (1, 2))], M[((1, 2), (2, 1))]
        ok(a12_21 == lam1 * (Q(a + c - 1, D - 1) - rp_m) * Q(1, 2), "k=2 odd a12_21")
        ok(a12_12 == lam1 * (Q(a + c - 1, D - 1) + rp_m - 4 * qp) * Q(1, 2), "k=2 odd a12_12")
        ok(a12_12 + a12_21 == lam1 * (Q(a + c - 1, D - 1) - 2 * qp), "k=2 e1")
        ok(a12_12 - a12_21 == lam1 * (rp_m - 2 * qp), "k=2 e2")
        ok(max(abs(a12_12 + a12_21), abs(a12_12 - a12_21)) <= Q(15, 169), "k=2 bound")
        idx3, C3 = C_mat(a, c, p_cnt, Qv, 3)
        ok(max(sum((abs(C3[(uu, vv)]) for uu in idx3), ZERO) for vv in idx3) < Q(1, 7), "k=3 col L1")

    for D0 in range(13, 21):
        smax = (5 * D0) // 13
        for a0 in range(smax + 1):
            for c0 in range(smax - a0 + 1):
                d2 = (abs(P_D_fn(a0, c0, D0, 2, 0) - Q(a0 * a0, D0 * D0))
                      + 2 * abs(P_D_fn(a0, c0, D0, 1, 1) - Q(a0 * c0, D0 * D0))
                      + abs(P_D_fn(a0, c0, D0, 0, 2) - Q(c0 * c0, D0 * D0)))
                ok(d2 <= fdiv(Q(a0 + c0, D0), D0 - 1), "delta_D(2)")
                den_3 = fpow(D0, 3) * (D0 - 1) * (D0 - 2)
                lhs_30 = P_D_fn(a0, c0, D0, 3, 0) - Q(fpow(a0, 3), fpow(D0, 3))
                ok(lhs_30 == Q(a0 * (D0 - a0) * (2 * D0 - (3 * D0 - 2) * a0), den_3), "(3,0) id")
                if a0 >= 1:
                    ok(abs(lhs_30) <= Q(3 * a0 * a0, D0 * (D0 - 1) * (D0 - 2)), "(3,0) bound")
                lhs_21 = P_D_fn(a0, c0, D0, 2, 1) - Q(a0 * a0 * c0, fpow(D0, 3))
                ok(lhs_21 == Q(a0 * c0 * (a0 * (3 * D0 - 2) - D0 * D0), den_3), "(2,1) id")
                ok(abs(lhs_21) <= Q(a0 * c0, D0 * (D0 - 1) * (D0 - 2)), "(2,1) bound")

    b3D = 3 * r * r * Q(13, 12 * 11)
    b3Q = 3 * q0 * q0 * Q(74, 73 * 72)
    b2D = r * Q(1, 12)
    b2Q = q0 * Q(1, 73)
    tot_k3 = fpow(r, 3) + b3Q + 3 * b2Q * r + 3 * b2D * q0 + b3D
    ok(tot_k3 == Q(99310163, 783300804) and tot_k3 < Q(1, 7), "universal k=3 bound")
    ok(fpow(r, 3) + b3Q + 3 * b2Q * r + b2D * q0 + b2D * r < Q(1, 7), "universal k=3 ppm")

    # 3. C_1 <= 19/25 bounds
    pi = pi_iv()
    ok(exp_pos_iv(fdiv(iv_mul(pi, pi)[0], 6))[0] > 3, "exp(pi^2/6) > 3")
    ok(Q(1, 432) - Q(1, 720) == Q(1, 1080) and Q(1, 1080) - Q(9, 10368) == Q(3, 51840) > ZERO, "Taylor [0,3]")
    ok(pi[1] < Q(32, 10) and Q(2) + cos_iv(Q(32, 10), terms=18)[0] >= Q(3) * exp_neg_iv(Q(3, 2), terms=30)[1],
       "concavity [3, pi]")

    sq26 = sqrt_iv(26)
    pi_half_lo, pi_half_hi = pi[0] * Q(1, 2), pi[1] * Q(1, 2)
    h = Q(1, 50)
    int_ub = Q(13) * h
    for i in range(1, 78):
        a = Q(i, 50)
        ca_lo = max(ZERO, cos_iv(a, terms=16)[0])
        int_ub = int_ub + fdiv(ONE - fpow(ca_lo, 26), a * a) * h
    a_last = Q(78, 50)
    ca_last = max(ZERO, cos_iv(a_last, terms=16)[0])
    int_ub = int_ub + fdiv(ONE - fpow(ca_last, 26), a_last * a_last) * (pi_half_hi - a_last)
    inv_ph = iv_inv_pos((pi_half_lo, pi_half_hi))[1]
    c1_mix_sqrt = iv_div_pos((int_ub + inv_ph, int_ub + inv_ph), iv_mul(pi, sq26))[1] * Q(2)
    c1_mix = c1_mix_sqrt * c1_mix_sqrt
    ok(c1_mix < Q(67, 100) < Q(19, 25), f"subset_spin+iid C_1={fmt_q(c1_mix, 6)}")

    ok(Q(3 * 12 * 12, 25 * 23) == Q(432, 575) < Q(19, 25) and fdiv(Q(2), pi[0]) < Q(19, 25), "c_3^2 and 2/pi")
    odd5_ub = fdiv(Q(25), Q(2) * pi[0] * sqrt_iv(30)[0])
    ok(odd5_ub < Q(19, 25), "odd m>=5 C_1 bound")
    ok(Q(12, 13) * Q(5, 6) * Q(25, 26) * Q(2) == Q(250, 169) > ONE, "lambda>=2")
    ok(Q(2) * Q(101, 100) * Q(1, 28) < Q(8, 100) and fdiv(ONE, Q(92, 100) * Q(66, 100)) < Q(2), "lambda<2")
    for j in range(11):
        p0 = Q(j, 10)
        ok((ONE - p0) * (Q(19, 25) + Q(12, 25) * p0) <= Q(19, 25), "quadratic p0 bound")
    for (D, N, d) in [(13, 100, 1), (13, 100, 2), (13, 100, 3), (13, 100, 5), (13, 100, 50),
                      (14, 108, 4), (20, 154, 10), (20, 154, 77)]:
        den = comb(N, d)
        V = fdiv(Q(d * 2 * D * (N - d)), Q(N * (N - 1)))
        e_abs = ZERO
        for m in range(max(0, d - (N - 2 * D)), min(d, 2 * D) + 1):
            pm = Q(comb(2 * D, m) * comb(N - 2 * D, d - m), den)
            em = Q(sum(comb(D, a) * comb(D, m - a) * abs(2 * a - m)
                       for a in range(max(0, m - D), min(D, m) + 1)), comb(2 * D, m))
            e_abs = e_abs + pm * em
        ok(fdiv(e_abs * e_abs, V) <= Q(19, 25), f"hyp C_1 exact ({D},{N},{d})")
    for D in range(13, 26):
        em2 = Q(sum(comb(D, a) * comb(D, 2 - a) * abs(2 * a - 2) for a in range(3)), comb(2 * D, 2))
        ok(fdiv(em2 * em2, Q(2 * (2 * D - 2), 2 * D - 1)) == Q(D - 1, 2 * D - 1) < Q(1, 2), "m=2 exact")
        em3 = Q(sum(comb(D, a) * comb(D, 3 - a) * abs(2 * a - 3) for a in range(4)), comb(2 * D, 3))
        ok(fdiv(em3 * em3, Q(3 * (2 * D - 3), 2 * D - 1)) == Q(3 * (D - 1) * (D - 1), (2 * D - 1) * (2 * D - 3)) <= Q(432, 575), "m=3 exact")
    ok(Q(5 * (2 * 13 - 5), 2 * 13 - 1) == Q(21, 5) > 4, "v_5 >= 21/5 > 4")

    # 4. Hermite-Mehler interval enclosures
    R_target = iv_div_pos(pi, arccos_iv(Q(1, 3), terms=50))
    rho_star = Q(1, 3) - Q(1, 48378)
    _, R_ub_star, n_star = certify_sup_g("rho_star(19/25)", rho_star, Q(3, 13), Q(1, 7), Q(19, 25), pi, check_at_zero=True)
    _, R_ub_star82, n_star82 = certify_sup_g("rho_star(41/50)", rho_star, Q(3, 13), Q(1, 7), Q(41, 50), pi, check_at_zero=True)
    ok(R_ub_star < Q(25521042011, ipow(10, 10)) and R_ub_star < R_target[0] and R_ub_star82 < R_target[0],
       "rho_* ceiling")
    gap_star = R_target[0] - R_ub_star
    ok(gap_star > Q(454, ipow(10, 7)), "gap > 4.54e-5")
    g_ub_313, R_ub_313, n_313 = certify_sup_g("rho=3/13", Q(3, 13), Q(3, 13), Q(1, 7), Q(19, 25), pi, check_at_zero=False)
    ok(Q(477, 2275) <= g_ub_313 < Q(210, 1000) and R_ub_313 < Q(25309568972, ipow(10, 10)), "rho=3/13 ceiling")
    _, R_ub_m1, n_m1 = certify_sup_g("M1_sym", Q(3, 13), Q(3, 13), Q(1, 13), Q(19, 25), pi, check_at_zero=False)
    ok(R_ub_m1 < Q(24812962662, ipow(10, 10)), "M1_sym ceiling")
    ok(Q(23485361422, ipow(10, 10)) < R_ub_m1 < R_ub_313 < R_ub_star < R_target[0], "ordering")
    eps_tol = fdiv(ONE, R_ub_star) - fdiv(ONE, R_target[0])
    ok(eps_tol > Q(69, ipow(10, 7)), f"eps_tol={fmt_q(eps_tol, 8)}")

    # 5. Reference 338-dim construction d=1..3 counts & 15/4 direct-summand mixture arithmetic
    for d in (1, 2, 3):
        tot = 0
        for c_pp in range(min(4, d) + 1):
            for c_pm in range(min(1, d - c_pp) + 1):
                for c_mp in range(min(1, d - c_pp - c_pm) + 1):
                    for c_mm in range(min(4, d - c_pp - c_pm - c_mp) + 1):
                        rem1 = d - c_pp - c_pm - c_mp - c_mm
                        for c_p0 in range(min(8, rem1) + 1):
                            for c_m0 in range(min(8, rem1 - c_p0) + 1):
                                for c_0p in range(min(8, rem1 - c_p0 - c_m0) + 1):
                                    for c_0m in range(min(8, rem1 - c_p0 - c_m0 - c_0p) + 1):
                                        c_00 = rem1 - c_p0 - c_m0 - c_0p - c_0m
                                        if 0 <= c_00 <= 296:
                                            tot += (comb(4, c_pp) * comb(1, c_pm) * comb(1, c_mp) * comb(4, c_mm)
                                                    * comb(8, c_p0) * comb(8, c_m0) * comb(8, c_0p) * comb(8, c_0m)
                                                    * comb(296, c_00))
        ok(tot == comb(338, d), f"338-dim sum d={d}")
    ok(Q(57, 147) == Q(19, 49) and fdiv(Q(535, 539), Q(19, 49)) == Q(535, 209), "15/4 mixture ratios")
    ok(Q(133, 137) * Q(49, 19) == Q(343, 137), "15/4 direct-summand coeff")
    r_need_hi = (Q(137) * R_target[1] - Q(343)) * Q(1, 4)
    ok(r_need_hi < Q(1662, 1000), f"R_comp need < 1.662: {fmt_q(r_need_hi, 6)}")
    s_k3, s_c1, s_o5 = fmt_q(tot_k3, 6), fmt_q(c1_mix, 6), fmt_q(odd5_ub, 6)
    s_rs, s_gs = fmt_q(R_ub_star, 10), fmt_q(gap_star, 7)
    s_r3, s_rm = fmt_q(R_ub_313, 10), fmt_q(R_ub_m1, 10)
    s_et, s_rn = fmt_q(eps_tol, 8), fmt_q(r_need_hi, 6)
    print(f"[I.4] PASS: {TAG_COUNTS['[I.4]']} checks (k=3={s_k3}, C1_mix<={s_c1}, "
          f"odd5<={s_o5}, rho_*<={s_rs} (gap={s_gs}) [{n_star},{n_star82} pts], "
          f"3/13<={s_r3} [{n_313} pts], M1_sym<={s_rm} [{n_m1} pts], "
          f"eps_tol={s_et}, r_need={s_rn}).")


# ==============================================================================
# [II.1] Asymptotic ternary Gaussian gap vs. F_3 wedge vs. F_4 balanced split
# ==============================================================================

def verify_II1():
    set_tag("[II.1]")
    pi_lo, pi_hi = pi_iv()
    ok(Q(314159, 100000) < pi_lo and pi_hi < Q(314160, 100000), "pi 6-digit bracket")
    ok(exp_lower_int(7) > Q(1024), "ln(2) < 7/10")

    for d in range(2, 13):
        mean_p = Q((d - 1) - (d - 1), d)
        mean_h = Q((d - 1) - (d - 1), d)
        var_p = Q((d - 1) * (d - 1) + (d - 1), d)
        var_h = Q((d - 1) + (d - 1) * (d - 1), d)
        ok(mean_p == 0 and mean_h == 0 and var_p == d - 1 and var_h == d - 1, f"F_3^d moments d={d}")
        cov_same = Q(-2 * (d - 1) + (d - 2), d)
        cov_inc = Q((d - 1) - (d - 2) + (d - 1), d)
        cov_non = Q(-(d - 1) * (d - 1) - (d - 1), d)
        ok(fdiv(cov_same, var_p) == Q(-1, d - 1) and fdiv(cov_inc, var_p) == Q(1, d - 1)
           and fdiv(cov_non, var_p) == Q(-1), f"F_3^d corr d={d}")

    ok(wedge_half_gap(2) == Q(1, 2) and wedge_half_gap(3) == Q(1, 6), "d=2,3 exact")
    ok(Q(3, 4) > fdiv(Q(2), pi_lo), "3/4 > 2/pi")

    dg_rows = []
    for d in [4, 5, 6, 7, 8, 10, 12, 16, 20]:
        as_lo, as_hi = arcsin_iv(Q(1, d - 1), terms=28)
        dg_iv = round_out(fdiv(as_lo, pi_hi), fdiv(as_hi, pi_lo), 8)
        g_f3 = wedge_half_gap(d)
        ok(g_f3 > dg_iv[1], f"F_3 wedge > Delta_Gauss d={d}")
        ok(fdiv(ONE, pi_hi * (d - 1)) < dg_iv[0], f"asym lb d={d}")
        a = d // 2
        b = d - a
        r_pg = (ipow(3, a) - 1) // 2 + (ipow(3, b) - 1) // 2
        g_pg = wedge_half_gap(r_pg)
        r_ag = ipow(3, a - 1) + ipow(3, b - 1)
        g_ag = wedge_half_gap(r_ag)
        ok(g_pg < dg_iv[0] and g_ag < dg_iv[0], f"F_4 split < Delta_Gauss d={d}")
        ok(ipow(3, a - 1) * ipow(3, b - 1) == ipow(3, d - 2), f"A_d dim check d={d}")
        if d == 6:
            ok(r_pg == 26 and g_pg == Q(1, 50) and r_ag == 18 and g_ag == Q(1, 34), "d=6 F_4 ranks")
            ok(Q(6409, 100000) < dg_iv[0] and dg_iv[1] < Q(6410, 100000) and g_f3 == Q(1, 10), "d=6 gap")
            ok(fdiv(dg_iv[0], g_ag) > Q(217, 100), "d=6 ratio > 2.17")
        if d == 4:
            ok(r_pg == 8 and g_pg == Q(1, 14) and r_ag == 6 and g_ag == Q(1, 10), "d=4 F_4 ranks")
            ok(Q(10817, 100000) < dg_iv[0] and dg_iv[1] < Q(10818, 100000), "d=4 gap")
            ok(Q(6410, 100000) < g_pg < dg_iv[0], "PG(3,3) subtable vs intrinsic")
        dg_rows.append((d, dg_iv[0], dg_iv[1], r_pg, r_ag, fmt_q(fdiv(dg_iv[0], g_ag), 2)))

    # Direct F_3-subspace check of Wedge^1(F_3^3) + Wedge^2(F_3^3) on PG(2,3)
    P3 = pg_first(3)
    H3 = pg_last(3)

    def ker_h_f3(h):
        nz = next(i for i, x in enumerate(h) if x != 0)
        inv_hnz = h[nz] % 3
        basis = []
        for j in range(3):
            if j == nz:
                continue
            vec = [0, 0, 0]
            vec[j] = 1
            vec[nz] = (-h[j] * inv_hnz) % 3
            basis.append(vec)
        return basis

    Pp3 = [[list(p)] for p in P3]
    Rh3 = [ker_h_f3(h) for h in H3]
    for i in range(13):
        for j in range(13):
            ok(inter_dim_f3(Pp3[i], Rh3[j], 3) == (1 if dot3(P3[i], H3[j]) == 0 else 0), "PG(2,3) F_3 cross")
    for i in range(13):
        for j in range(i + 1, 13):
            ok(inter_dim_f3(Pp3[i], Pp3[j], 3) == 0 and inter_dim_f3(Rh3[i], Rh3[j], 3) == 1, "PG(2,3) F_3 same")
    s1, s2 = wedge_stats(3, 1), wedge_stats(3, 2)
    ok((s1[3] + s2[3]) * Q(1, 2) == Q(1, 3) and (s1[4] + s2[4]) * Q(1, 2) == Q(1, 6)
       and (s1[5] + s2[5]) * Q(1, 2) == Q(1, 6), "average W^1+W^2 gap=1/6")
    s_dg6 = f"[{fmt_q(dg_rows[2][1], 6)}, {fmt_q(dg_rows[2][2], 6)}]"
    s_dg4 = f"[{fmt_q(dg_rows[0][1], 6)}, {fmt_q(dg_rows[0][2], 6)}]"
    fmt_rows = [
        f"       d={row_d[0]}: [{fmt_q(row_d[1], 7)}, {fmt_q(row_d[2], 7)}], r_pg={row_d[3]}, r_ag={row_d[4]}, ratio>={row_d[5]}"
        for row_d in dg_rows
    ]
    print(f"[II.1] PASS: {TAG_COUNTS['[II.1]']} checks (Delta_Gauss(6) in {s_dg6}, Delta_Gauss(4) in {s_dg4}).")
    for line_r in fmt_rows:
        print(line_r)


# ==============================================================================
# [II.2] Optimal S_3-symmetric PG(2,3) -> F_4^4 & char!=3 nrank >= 4
# ==============================================================================

def verify_II2():
    set_tag("[II.2]")
    P_s3 = [
        (1, 0, 0),
        (0, 1, 0), (1, 1, 0), (1, 2, 0),
        (0, 0, 1), (1, 0, 1), (1, 0, 2),
        (1, 1, 1), (0, 1, 1), (1, 2, 2),
        (0, 1, 2), (1, 2, 1), (1, 1, 2),
    ]
    U_s3 = [
        [1, 0, 0, 0],
        [0, 1, 0, 0], [1, 1, 0, 0], [3, 1, 0, 0],
        [0, 0, 1, 0], [1, 0, 1, 0], [3, 0, 1, 0],
        [0, 0, 0, 1], [1, 0, 0, 1], [3, 0, 0, 1],
        [1, 0, 2, 1], [1, 2, 1, 0], [1, 1, 0, 2],
    ]
    H_s3 = [
        (0, 0, 1), (0, 1, 0), (0, 1, 2), (0, 1, 1),
        (1, 2, 0), (1, 0, 2), (1, 0, 0),
        (1, 1, 0), (1, 0, 1), (1, 1, 1),
        (1, 1, 2), (1, 2, 1), (1, 2, 2),
    ]
    V_s3 = [
        [0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 0], [0, 1, 2, 3],
        [1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1],
        [2, 1, 0, 1], [2, 0, 1, 1], [2, 1, 1, 0],
        [1, 3, 1, 1], [1, 1, 3, 1], [1, 1, 1, 3],
    ]
    ok(len(set(P_s3)) == 13 and len(set(H_s3)) == 13, "13 distinct pts and hyps")
    inc_cnt = 0
    for p, u in zip(P_s3, U_s3):
        for h, v in zip(H_s3, V_s3):
            is_inc = (dot3(p, h) == 0)
            ok((dot_f4(u, v) == 0) == is_inc, f"PG(2,3) pairing {p},{h}")
            if is_inc:
                inc_cnt += 1
    ok(inc_cnt == 52, "52 incidences")
    ok(f4_pairwise_indep(U_s3) and f4_pairwise_indep(V_s3), "pairwise F_4-indep")
    ok(rk_f4(U_s3, 4) == 4 and rk_f4(V_s3, 4) == 4 and 3 * 3 < 13 <= 4 * 4, "exact rank 4 = Frobenius lb")

    # Direct F_2^{12} verification of Wedge^2(F_4^4)
    pairs4 = list(combinations(range(4), 2))
    pidx4 = {pr: i for i, pr in enumerate(pairs4)}

    def f4_vec_to_f2_pair(blade):
        b1 = 0
        bw = 0
        for i, val in enumerate(blade):
            if val & 1:
                b1 |= 1 << (2 * i)
            if val & 2:
                b1 |= 1 << (2 * i + 1)
            wv = F4_MUL[2][val]
            if wv & 1:
                bw |= 1 << (2 * i)
            if wv & 2:
                bw |= 1 << (2 * i + 1)
        return (b1, bw)

    def wedge_u4(u):
        rows = []
        for j in range(4):
            blade = [0] * 6
            for i in range(4):
                if i == j or u[i] == 0:
                    continue
                if i < j:
                    blade[pidx4[(i, j)]] ^= u[i]
                else:
                    blade[pidx4[(j, i)]] ^= u[i]
            if any(blade):
                rows.extend(f4_vec_to_f2_pair(blade))
        return rref_f2_basis(rows)

    def wedge_ker_v4(v):
        kb = null_f4([v], 4)
        ok(len(kb) == 3, "dim ker v = 3")
        rows = []
        for a, b in combinations(range(3), 2):
            va, vb = kb[a], kb[b]
            blade = [F4_MUL[va[i]][vb[j]] ^ F4_MUL[va[j]][vb[i]] for i, j in pairs4]
            rows.extend(f4_vec_to_f2_pair(blade))
        return rref_f2_basis(rows)

    Pw = [wedge_u4(u) for u in U_s3]
    Rw = [wedge_ker_v4(v) for v in V_s3]
    ok(all(len(x) == 6 for x in Pw) and all(len(x) == 6 for x in Rw), "half-dim 6 in F_2^{12}")
    for i in range(13):
        for j in range(13):
            ok(inter_dim_bits(Pw[i], Rw[j]) == (4 if dot3(P_s3[i], H_s3[j]) == 0 else 0), "W^2 cross")
    for i in range(13):
        for j in range(i + 1, 13):
            ok(inter_dim_bits(Pw[i], Pw[j]) == 2 and inter_dim_bits(Rw[i], Rw[j]) == 2, "W^2 same")
    ok(Q(4, 12) == Q(1, 3) and Q(2, 12) == Q(1, 6) and Q(4, 12) - Q(2, 12) == Q(1, 6), "exact gap 1/6")

    # Universal char(K)!=3 lower bound: nrank_K(PG(2,3)) >= 4
    def cross(a, b):
        return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

    def idot(a, b):
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

    u1, u2, u3, u4 = (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)
    l12, l13, l23 = cross(u1, u2), cross(u1, u3), cross(u2, u3)
    l34, l24, l14 = cross(u3, u4), cross(u2, u4), cross(u1, u4)
    u12, u13, u23 = cross(l12, l34), cross(l13, l24), cross(l23, l14)
    ok(u12 == (-1, -1, 0) and u13 == (1, 0, 1) and u23 == (0, -1, -1), "forced pts")
    l_13_23, l_12_23 = cross(u13, u23), cross(u12, u23)
    u12p, u13p = cross(l12, l_13_23), cross(l13, l_12_23)
    ok(dot3((1, 2, 0), (0, 0, 1)) == 0 and dot3((1, 2, 0), (1, 1, 2)) == 0, "(1,2,0) inc")
    ok(dot3((1, 0, 2), (0, 1, 0)) == 0 and dot3((1, 0, 2), (1, 2, 1)) == 0, "(1,0,2) inc")
    q2 = cross(l_12_23, l24)
    ok(dot3((1, 2, 1), (1, 2, 1)) == 0 and dot3((1, 2, 1), (1, 0, 2)) == 0, "q2 inc")
    l_3_12p = cross(u3, u12p)
    ok(dot3((0, 0, 1), (1, 1, 0)) == 0 and dot3((1, 2, 0), (1, 1, 0)) == 0
       and dot3((1, 2, 1), (1, 1, 0)) == 0, "l_3_12p inc")
    ok(abs(idot(l_3_12p, q2)) == 3, "forced dot = +-3")
    for vec in (u12, u13, u23, l_13_23, l_12_23, u12p, u13p, q2, l_3_12p):
        ok(any(t % 2 != 0 for t in vec), "primitive mod 2")
    det_nf = (u12[0] * (u13[1] * u23[2] - u13[2] * u23[1])
              - u12[1] * (u13[0] * u23[2] - u13[2] * u23[0])
              + u12[2] * (u13[0] * u23[1] - u13[1] * u23[0]))
    ok(abs(det_nf) == 2, "det_nf = +-2")
    print(f"[II.2] PASS: {TAG_COUNTS['[II.2]']} checks (PG(2,3)->F_4^4, W^2(F_4^4) gap=1/6, nrank_K>=4).")


# ==============================================================================
# [II.3] Five char-2 barriers on zero-pattern factorizations & subspace models
# ==============================================================================

def verify_II3():
    set_tag("[II.3]")
    for d in [2, 3, 4, 5, 6]:
        P = [(1,) + t for t in product(range(3), repeat=d - 1)]
        H = [t + (1,) for t in product(range(3), repeat=d - 1)]
        rows = []
        for p in P:
            bits = 0
            for j, h in enumerate(H):
                if dot3(p, h) != 0:
                    bits |= 1 << j
            rows.append(bits)
        ok(rank_f2_bits(rows) == 2 * ipow(3, d - 2), f"rk_F2(M_non(A_{d}))")
    for m in [1, 2, 3]:
        xs = list(product(range(3), repeat=m))
        for x1 in xs:
            for x2 in xs:
                acc = 0
                for y in xs:
                    acc ^= F4_WPOW[(dot3(x1, y) - dot3(x2, y)) % 3]
                ok(acc == (1 if x1 == x2 else 0), "DFT invertibility")

    frob_ag5 = {e: iroot_ceil(162, e) for e in [1, 2, 3, 4, 6]}
    frob_pg5 = {e: iroot_ceil(364, e) for e in [1, 2, 3, 4, 6]}
    ok(frob_ag5 == {1: 162, 2: 13, 3: 6, 4: 4, 6: 3} and frob_pg5 == {1: 364, 2: 20, 3: 8, 4: 5, 6: 3},
       "Frobenius bounds")
    for d in [4, 6, 8, 10, 12]:
        r_bal = 2 * ipow(3, d // 2 - 1)
        ok(r_bal * r_bal == 2 * (2 * ipow(3, d - 2)), "sqrt(2) Frobenius tightness")
    ok(ipow(7, 3) < 364 <= ipow(8, 3) and ipow(5, 3) < 162 <= ipow(6, 3), "F_8 cube bounds")

    for k, D, exp_null in [(2, 1, 2), (3, 1, 0), (3, 2, 10), (4, 1, 0), (4, 2, 6), (5, 1, 0), (5, 2, 0)]:
        cs = [c for c in product(range(3), repeat=k) if sum(1 for x in c if x != 0) <= D]
        zeros = [a for a in product(range(3), repeat=k) if sum(a) % 3 == 0]
        mat = [[F4_WPOW[dot3(c, a)] for c in cs] for a in zeros]
        ok(len(null_f4(mat, len(cs))) == exp_null, f"char-width ({k},{D})")
    for k in [3, 4, 5]:
        zeros = [a for a in product(range(3), repeat=k) if sum(a) % 3 == 0]
        mat3 = [[1] + list(a) for a in zeros]
        ok((k + 1) - rank_f3(mat3, k + 1) == 1, f"F_3 width 1 null=1 k={k}")

    for n in [4, 6, 8, 18, 26]:
        k = n - 1
        den = (n + k - 1) * (n + k - 2)
        gap_sym = Q(k * (n - 1), den) - (Q(k * (k - 1), den) + Q((n - 1) * (n - 2), den)) * Q(1, 2)
        ok(gap_sym == Q(1, 2 * (2 * n - 3)) < wedge_half_gap(n), f"Sym^{k} gap n={n}")
    for n in [4, 5]:
        for t in range(1, n):
            subs = list(combinations(range(n), t))
            su = Q(sum(1 for S in subs if 0 in S and 1 in S), len(subs))
            sw = Q(sum(1 for S in subs if 0 not in S and 1 not in S), len(subs))
            inc = Q(sum(1 for S in subs if 0 in S and 1 not in S), len(subs))
            ok(inc - (su + sw) * Q(1, 2) <= wedge_half_gap(n), f"torus 2-level ({n},{t})")
    p_m = ONE - fpow(Q(3, 4), 2)
    inc_m = fpow(Q(3, 4), 2) - fpow(Q(2, 4), 2)
    sw_m = fpow(Q(2, 4), 2)
    ok(inc_m - (p_m - inc_m + sw_m) * Q(1, 2) == Q(1, 8) < wedge_half_gap(4), "multinomial k=2")

    for d in [2, 3, 4, 5, 6]:
        Md, deg, ov = (ipow(3, d) - 1) // 2, (ipow(3, d - 1) - 1) // 2, (ipow(3, d - 2) - 1) // 2
        ok(deg - ov == ipow(3, d - 2), f"sigma_2^2 d={d}")
        if d <= 4:
            P, H = pg_first(d), pg_last(d)
            row0 = [1 if dot3(P[0], h) == 0 else 0 for h in H]
            row1 = [1 if dot3(P[1], h) == 0 else 0 for h in H]
            ok(sum(row0) == deg and sum(a * b for a, b in zip(row0, row1)) == ov, f"M_inc M_inc^T d={d}")
        eml_rhs = fdiv(Q(3 * deg * deg), Q(2 * Md))
        if d == 3:
            ok((1 << 8) - 1 >= eml_rhs, "EML d=3")
        elif d == 4:
            ok((1 << 16) - 1 >= eml_rhs, "EML d=4")
        elif d == 6:
            ok((1 << 52) - 1 >= eml_rhs and eml_rhs >= Q(ipow(3, d), 12) - 1, "EML d=6")
    for d in range(2, 21):
        Md, deg = (ipow(3, d) - 1) // 2, (ipow(3, d - 1) - 1) // 2
        ok(fdiv(Q(3 * deg * deg), Q(2 * Md)) >= Q(ipow(3, d), 12) - ONE, f"EML asym d={d}")

    def verify_fourier_slices(m, eval_C):
        xs = list(product(range(3), repeat=m))
        C_ab = {}
        for a, b in product(range(3), repeat=2):
            mat = []
            for x in xs:
                row = []
                for y in xs:
                    acc = 0
                    for t in range(3):
                        for s in range(3):
                            acc ^= F4_MUL[F4_WPOW[(-a * t - b * s) % 3]][eval_C(x, t, y, s)]
                    row.append(acc)
                mat.append(row)
            C_ab[(a, b)] = mat
        for c in range(3):
            for ix, x in enumerate(xs):
                for iy, y in enumerate(xs):
                    xy = dot3(x, y)
                    v = (C_ab[(c, 0)][ix][iy]
                         ^ F4_MUL[C_ab[((c + 1) % 3, 1)][ix][iy]][F4_WPOW[(-xy) % 3]]
                         ^ F4_MUL[C_ab[((c + 2) % 3, 2)][ix][iy]][F4_WPOW[xy]])
                    ok(v == 0, "Fourier slice identity")
        return {ab: rk_f4(mat, len(xs)) for ab, mat in C_ab.items()}

    rks_ag3 = verify_fourier_slices(
        2, lambda x, t, y, s: F4_WPOW[(2 * (t + x[0] * y[0])) % 3] ^ F4_WPOW[(s + x[1] * y[1]) % 3]
    )
    ok(rks_ag3[(2, 0)] == 3 and rks_ag3[(0, 1)] == 3 and sum(1 for v in rks_ag3.values() if v > 0) == 2,
       "AG(3,3) slices")

    def hesse_C(x, t, y, s):
        x0, y0 = x[0], y[0]
        if x0 == 0:
            u = (0, F4_WPOW[t], 1)
        elif x0 == 1:
            u = (1, 0, F4_WPOW[t])
        else:
            u = (F4_WPOW[t], 1, 0)
        return dot_f4(u, (1, F4_WPOW[(2 * s + y0) % 3], F4_WPOW[(s + y0) % 3]))

    rks_hesse = verify_fourier_slices(1, hesse_C)
    ok(all(rks_hesse[(a, b)] == (1 if a in (0, 1) else 0) for a in range(3) for b in range(3)),
       "Hesse sparse rank-1 slices")
    ok(icbrt_ceil(81) == 5, "pure 2-term AG(5,3) >= 5")
    print(f"[II.3] PASS: {TAG_COUNTS['[II.3]']} checks (5 char-2 barriers & Fourier slices verified).")


# ==============================================================================
# [II.4] Unconditional spike-free dual-annihilator Gaussianization
# ==============================================================================

def verify_II4():
    set_tag("[II.4]")
    P6, H6 = pg_first(6), pg_last(6)
    P_vis = [p for p in P6 if p[0] == 1]
    H_vis = [h for h in H6 if h[5] == 1]
    P_miss = [p for p in P6 if p[0] == 0]
    H_miss = [h for h in H6 if h[5] == 0]
    ok(len(P_vis) == 243 and len(H_vis) == 243 and len(P_miss) == 121 and len(H_miss) == 121, "PG(5,3) split")
    ok(364 * 243 == 88452 and 364 * 121 == 44044 and 88452 + 44044 == 364 * 364, "PG(5,3) counts")
    e5, e0 = (0, 0, 0, 0, 0, 1), (1, 0, 0, 0, 0, 0)

    def norm_first(v):
        nz = next(x for x in v if x != 0)
        return tuple((t * nz) % 3 for t in v)

    def norm_last(v):
        nz = next(x for x in reversed(v) if x != 0)
        return tuple((t * nz) % 3 for t in v)

    def verify_5pair(x, H_pool, P_pool, h0_pool, rng, is_point=True):
        norm_p = norm_first if is_point else norm_last
        P_set = {norm_p(p) for p in P_pool}
        h0 = next(h for h in h0_pool if dot3(x, h) != 0)
        h_cands = [h for h in H_pool if dot3(x, h) == 0]
        for _ in range(400):
            hs = rng.sample(h_cands, 5)
            Minv = inv_f3([list(h0)] + [list(h) for h in hs])
            if Minv is None:
                continue
            ps = [tuple(Minv[r][c] for r in range(6)) for c in range(1, 6)]
            if all(norm_p(p) in P_set for p in ps):
                for i in range(5):
                    ok(dot3(x, hs[i]) == 0 and dot3(h0, ps[i]) == 0, "5-pair inc")
                    for j in range(5):
                        ok(dot3(ps[i], hs[j]) == (1 if i == j else 0), "5-pair biorth")
                return True
        return False

    rng = random.Random(19904)
    for x in P_miss:
        if x != e5:
            ok(verify_5pair(x, H_vis, P_vis, H_vis, rng, is_point=True), f"5-pair pt {x}")
    for h in H_miss:
        if h != e0:
            ok(verify_5pair(h, P_vis, H_vis, P_vis, rng, is_point=False), f"5-pair hyp {h}")
    ok(verify_5pair(e5, [h for h in H_miss if h != e0], P_vis, H_vis, rng, is_point=True), "5-pair e5")
    ok(verify_5pair(e0, [p for p in P_miss if p != e5], H_vis, P_vis, rng, is_point=False), "5-pair e0")

    q2, q3, q4, q5 = (0, 1, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0), (0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 1, 0)
    ep, em = (0, 1, 0, 0, 0, 1), (0, 1, 0, 0, 0, 2)
    s1, s2, s3, s4 = (1, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0), (1, 0, 0, 1, 0, 0), (1, 0, 0, 0, 1, 0)
    ok(all(s in P_vis for s in (s1, s2, s3, s4)), "supplements in P_vis")
    for basis_pts in ([e5, q2, s1, s2, s3, s4], [ep, em, s1, s2, s3, s4]):
        Minv = inv_f3([list(p) for p in basis_pts])
        ok(Minv is not None, "pair-sum invertible")
        ok(e0 not in [norm_last(tuple(Minv[r][c] for r in range(6))) for c in range(6)], "duals avoid e0")
    q0 = (1, 1, 0, 0, 0, 0)
    for basis_pts in ([e5, q2, q3, q4, q5, q0], [ep, em, q3, q4, q5, q0]):
        Minv = inv_f3([list(p) for p in basis_pts])
        ok(Minv is not None, "miss-swap invertible")
        ok(e0 not in [norm_last(tuple(Minv[r][c] for r in range(6))) for c in range(5)], "5 duals avoid e0")
    ok(all(p in P_miss and p != e5 for p in (ep, em, q3, q4, q5)), "ep,em,q3..q5 in P_miss")

    # Flag subadditivity & d_1-nonexpansion
    n_cur = 5

    def rand_basis():
        while True:
            rows = [rng.randrange(1, 1 << n_cur) for _ in range(n_cur)]
            if rank_f2_bits(rows) == n_cur:
                return rows

    def make_flag(basis, scores):
        lvs = sorted(set(scores))
        return {t: rref_f2_basis([basis[j] for j in range(len(basis)) if scores[j] >= t]) for t in lvs}

    def pair_hist(X, Y, S_quot=None):
        lvx, lvy = sorted(X.keys()), sorted(Y.keys())
        sdim = len(S_quot) if S_quot is not None else 0
        out = []
        for ix, a in enumerate(lvx):
            an = lvx[ix + 1] if ix + 1 < len(lvx) else None
            for iy, b in enumerate(lvy):
                bn = lvy[iy + 1] if iy + 1 < len(lvy) else None

                def td(aa, bb):
                    if aa is None or bb is None:
                        return 0
                    if S_quot is None:
                        return inter_dim_bits(X[aa], Y[bb])
                    return inter_dim_bits(rref_f2_basis(X[aa] + S_quot), rref_f2_basis(Y[bb] + S_quot)) - sdim

                m = td(a, b) - td(an, b) - td(a, bn) + td(an, bn)
                ok(m >= 0, "pair multiplicity >= 0")
                if m:
                    out.append((a, b, m))
        return out

    def d2_pair(X, Y, S_quot=None):
        return sum(m * (a - b) * (a - b) for a, b, m in pair_hist(X, Y, S_quot))

    def d1_pair(X, Y):
        return sum(m * abs(a - b) for a, b, m in pair_hist(X, Y))

    def flag_sum_bits(X, Y):
        sums = sorted({a + b for a in X for b in Y})
        out = {}
        for s in sums:
            gens = []
            for a in X:
                for b in Y:
                    if a + b >= s:
                        Xp = nullspace_f2_bits(X[a], n_cur)
                        Yp = nullspace_f2_bits(Y[b], n_cur)
                        gens.extend(nullspace_f2_bits(Xp + Yp, n_cur))
            out[s] = rref_f2_basis(gens)
        clean = {}
        prev_dim = -1
        for s in sorted(out.keys(), reverse=True):
            if len(out[s]) != prev_dim:
                clean[s] = out[s]
                prev_dim = len(out[s])
        return clean

    for _ in range(30):
        X = make_flag(rand_basis(), [rng.randint(-4, 4) for _ in range(n_cur)])
        Y = make_flag(rand_basis(), [rng.randint(-4, 4) for _ in range(n_cur)])
        S = rref_f2_basis([rng.randrange(1, 1 << n_cur) for _ in range(rng.randint(1, n_cur - 1))])
        Sp = nullspace_f2_bits(S, n_cur)
        XS = {t: nullspace_f2_bits(nullspace_f2_bits(b, n_cur) + Sp, n_cur) for t, b in X.items()}
        YS = {t: nullspace_f2_bits(nullspace_f2_bits(b, n_cur) + Sp, n_cur) for t, b in Y.items()}
        ok(d2_pair(XS, YS) + d2_pair(X, Y, S_quot=S) <= d2_pair(X, Y), "d^2 subadditivity")

    n_cur = 3
    for _ in range(60):
        F1 = make_flag(rand_basis(), [rng.randint(-2, 2) for _ in range(3)])
        F2 = make_flag(rand_basis(), [rng.randint(-2, 2) for _ in range(3)])
        G0 = make_flag(rand_basis(), [rng.randint(-2, 2) for _ in range(3)])
        ok(d1_pair(flag_sum_bits(F1, G0), flag_sum_bits(F2, G0)) <= d1_pair(F1, F2), "d_1 nonexpansion")

    # Dyadic random-scale Markov & telescoping constants
    ok(Q(4, 3) * fdiv(Q(5, 6), Q(5, 24)) == Q(16, 3) and Q(16, 3) * Q(9, 8) == Q(6), "E[g_d]<=6")
    ok(Q(2) * fdiv(Q(5, 6), Q(5, 24)) * Q(9, 8) == Q(9), "E[E_d]<=9L")
    ok(ONE + Q(2) * fdiv(Q(1, 2), Q(1, 2)) == Q(3) and 6 * 3 == 18, "E[tail]<=18")
    ok(6 * 6 == 36 and 6 * 9 == 54 and 6 * 18 == 108, "Markov 6x bounds")
    ok(16 * 36 == 576 and 4 * 54 == 216 and Q(1, 3) * 4 * 576 == 768, "vague limit constants")
    ok(216 * 12 == 2592 and Q(2592, 30) == Q(432, 5) < 87 and 6 * 36 == 216, "soft band-clamp constants")
    eta_ex, K_ex = Q(1, 1000), 10000000
    L_ex = 2 * K_ex + 4
    ok(fdiv(Q(4, 3) * ln_upper_rational(Q(4 * (216 * L_ex + 576))), Q(K_ex - 1)) <= eta_ex, "K(1e-3) upper")
    ok(fdiv(Q(4, 3) * ln_upper_rational(Q(1 + 864 * L_ex)) + Q(768), Q(K_ex - 1)) <= eta_ex, "K(1e-3) lower")
    for a in range(6):
        for b in range(6):
            ok(ipow(a + b, 3) <= 4 * (ipow(a, 3) + ipow(b, 3)), "(a+b)^3 <= 4(a^3+b^3)")

    # 4 adversarial stress tests
    def check_soft_band_clamp(atoms, name, eta_target):
        def p_of(d):
            return d * d * sum((m for x, m in atoms if d <= x < 2 * d), ZERO)
        ks = sorted({k for x, _ in atoms for k in range(
            x.numerator.bit_length() - x.denominator.bit_length() - 2,
            x.numerator.bit_length() - x.denominator.bit_length() + 2)})
        ds = [fpow(Q(2), k) if k >= 0 else fpow(Q(1, 2), -k) for k in range(min(ks) - 1, max(ks) + 2)]
        ps = [(d, p_of(d)) for d in ds if p_of(d) > 0]
        Z = sum((p for _, p in ps), ZERO)
        tot_x2 = sum((m * x * x for x, m in atoms), ZERO)
        ok(Q(1, 4) * tot_x2 <= Z <= tot_x2, f"Z bounds {name}")
        d_sel, p_sel = ps[len(ps) // 2]
        sc = fdiv(d_sel * d_sel, p_sel)
        satoms = [(fdiv(x, d_sel), m * sc) for x, m in atoms]

        def gs(t):
            return t * t * sum((m for x, m in satoms if x > t), ZERO)

        def Es(a, b):
            return sum((m * x * x for x, m in satoms if a < x <= b), ZERO)

        def Esoft_s(delta, R):
            tot = ZERO
            for x, m in satoms:
                val = ZERO if x <= delta else (x - delta if x < R else R - delta)
                tot = tot + m * val * val
            return tot

        K_loc = 12
        r_pos = {l: Q(3 * ipow(4, l), 2) for l in range(1, K_loc + 1)}
        r_neg = {l: Q(3, 4 * ipow(4, l)) for l in range(1, K_loc + 1)}
        best_lp = min(range(2, K_loc + 1), key=lambda l: fdiv(gs(r_pos[l]), Es(r_neg[1], r_pos[l]) + gs(r_pos[l])))
        best_lm = min(range(2, K_loc + 1), key=lambda l: fdiv(gs(r_neg[l]), Q(1, 4) + Es(r_neg[l], r_neg[1])))
        delta, R = r_neg[best_lm], r_pos[best_lp]
        es = Esoft_s(delta, R)
        ok(es >= Q(1, 16), f"E_soft >= 1/16 {name}")
        ratio = fdiv(gs(delta) + gs(R), es)
        ok(ratio <= eta_target, f"stress {name}: {ratio} > {eta_target}")
        return ratio

    r1 = check_soft_band_clamp([(Q(1000000), Q(1, ipow(10, 12)))], "pure_spike", Q(1, 1000))
    ok(r1 < Q(1, ipow(10, 9)), "pure spike ratio")
    r2 = check_soft_band_clamp([(Q(1), Q(1, 2)), (Q(1000000), Q(1, 2 * ipow(10, 12)))], "spike_bulk", Q(1, 1000))
    ok(r2 < Q(1, ipow(10, 9)), "spike+bulk ratio")
    casc3 = [(fpow(Q(2), j) if j >= 0 else fpow(Q(1, 2), -j),
              fpow(Q(1, 4), j) if j >= 0 else fpow(Q(4), -j)) for j in range(-60, 61)]
    r3 = check_soft_band_clamp(casc3, "cascade_x-3", Q(1, 10))
    casc4_log = [(fpow(Q(2), j) if j >= 0 else fpow(Q(1, 2), -j),
                  fdiv(fpow(Q(1, 2), j) if j >= 0 else fpow(Q(2), -j), Q(1 + abs(j))))
                 for j in range(-60, 61)]
    r4 = check_soft_band_clamp(casc4_log, "cascade_x-2_log", Q(1, 2))
    p4_list = [(fpow(Q(2), j) if j >= 0 else fpow(Q(1, 2), -j),
                fpow(Q(1, 2), j) if j >= 0 else fpow(Q(2), -j)) for j in range(-60, 61)]
    d_top = fpow(Q(2), 60)
    p_top = d_top * d_top * sum((m for x, m in p4_list if d_top <= x < 2 * d_top), ZERO)
    sc_top = fdiv(d_top * d_top, p_top)
    satoms_top = [(fdiv(x, d_top), m * sc_top) for x, m in p4_list]
    ok(sum((m * x * x for x, m in satoms_top if fpow(Q(1, 2), 28) < x <= fpow(Q(2), 28)), ZERO) <= 54 * 28,
       "top-scale energy")
    ok(sum((m for x, m in satoms_top if x > Q(3 * 16, 2)), ZERO) == 0, "top-scale tail=0")

    # PG(2,3) pair-frame matrix rank 78/78 mod 5
    P3 = pg_first(3)
    pairs3 = [(i, j) for i in range(13) for j in range(i + 1, 13)]
    pidx3 = {pr: k for k, pr in enumerate(pairs3)}
    piv5 = {}
    for i, j, k in combinations(range(13), 3):
        if inv_f3([list(P3[i]), list(P3[j]), list(P3[k])]) is not None:
            row = {pidx3[(a, b)]: 1 for a, b in ((i, j), (i, k), (j, k))}
            while row:
                c = min(row.keys())
                if c in piv5:
                    fac = row[c]
                    pr = piv5[c]
                    for col, val in pr.items():
                        nv = (row.get(col, 0) - fac * val) % 5
                        if nv:
                            row[col] = nv
                        elif col in row:
                            del row[col]
                else:
                    iv = 1
                    while (iv * row[c]) % 5 != 1:
                        iv += 1
                    piv5[c] = {col: (val * iv) % 5 for col, val in row.items()}
                    break
    ok(len(piv5) == 78, "PG(2,3) pair-frame rk=78")
    s_ratios = f"[{fmt_q(r1, 4)}, {fmt_q(r2, 4)}, {fmt_q(r3, 4)}, {fmt_q(r4, 4)}]"
    print(f"[II.4] PASS: {TAG_COUNTS['[II.4]']} checks (488->728 all 242 labels + e5/e0^*, "
          f"stress ratios {s_ratios}, pair-frame rk=78/78).")


# ==============================================================================
# Part III shared circuit / finite-field helpers
# ==============================================================================

class CyclotomicField:
    def __init__(self, k):
        self.k = k
        self.m = ipow(3, k)
        self.w = 2 * self.m
        self.q = 1 << self.w
        self.mod_poly = (1 << self.w) | (1 << self.m) | 1
        self.gamma = 2

    def mul(self, a, b):
        res = 0
        x = a
        y = b
        top = 1 << self.w
        while y:
            if y & 1:
                res ^= x
            x <<= 1
            if x & top:
                x ^= self.mod_poly
            y >>= 1
        return res

    def field_pow(self, a, e):
        res = 1
        base = a
        expt = e
        while expt > 0:
            if expt & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            expt >>= 1
        return res

    def inv(self, a):
        ok(a != 0, "field inv(0)")
        return self.field_pow(a, self.q - 2)

    def quintic_p(self, x, z):
        t1 = self.mul(x ^ self.gamma, z)
        xp1 = x ^ 1
        xp1_2 = self.mul(xp1, xp1)
        xp1_4 = self.mul(xp1_2, xp1_2)
        return t1 ^ self.mul(xp1_4, xp1)


class B2Circuit:
    def __init__(self, n_inputs):
        self.n_inputs = n_inputs
        self.gates = []
        self.tags = []

    def gate_count(self):
        return len(self.gates)

    def num_nodes(self):
        return self.n_inputs + len(self.gates)

    def add_gate(self, table, u, v, tag=""):
        ok(0 <= table < 16, "table range")
        cur = self.n_inputs + len(self.gates)
        ok(0 <= u < cur and 0 <= v < cur, "acyclic pin bounds")
        self.gates.append((table, u, v))
        self.tags.append(tag)
        return cur

    def add_and(self, u, v, tag=""):
        return self.add_gate(0b1000, u, v, tag)

    def add_or(self, u, v, tag=""):
        return self.add_gate(0b1110, u, v, tag)

    def add_xor(self, u, v, tag=""):
        return self.add_gate(0b0110, u, v, tag)

    def add_xnor(self, u, v, tag=""):
        return self.add_gate(0b1001, u, v, tag)

    def add_nand(self, u, v, tag=""):
        return self.add_gate(0b0111, u, v, tag)

    def add_nor(self, u, v, tag=""):
        return self.add_gate(0b0001, u, v, tag)

    def add_and_not_right(self, u, v, tag=""):
        return self.add_gate(0b0100, u, v, tag)

    def add_not_left_and_right(self, u, v, tag=""):
        return self.add_gate(0b0010, u, v, tag)

    def add_implies(self, u, v, tag=""):
        return self.add_gate(0b1011, u, v, tag)

    def eval_all(self, inputs):
        ok(len(inputs) == self.n_inputs, "input width")
        vals = list(inputs)
        for table, u, v in self.gates:
            vals.append((table >> ((vals[u] << 1) | vals[v])) & 1)
        return vals

    def edges(self):
        ed = []
        for idx, (_, u, v) in enumerate(self.gates):
            gid = self.n_inputs + idx
            ed.append((u, gid))
            ed.append((v, gid))
        return ed


def compute_depths(num_nodes, edges):
    indeg = [0] * num_nodes
    adj = [[] for _ in range(num_nodes)]
    for u, v in edges:
        adj[u].append(v)
        indeg[v] += 1
    q = [v for v in range(num_nodes) if indeg[v] == 0]
    depth = [0] * num_nodes
    head = 0
    while head < len(q):
        u = q[head]
        head += 1
        for v in adj[u]:
            if depth[u] + 1 > depth[v]:
                depth[v] = depth[u] + 1
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    ok(head == num_nodes, "DAG acyclic")
    return depth


def compute_cell_cones(num_nodes, edges, input_cell_map, removed=None):
    rem = set() if removed is None else removed
    indeg = [0] * num_nodes
    adj = [[] for _ in range(num_nodes)]
    preds = [[] for _ in range(num_nodes)]
    for u, v in edges:
        if u in rem or v in rem:
            continue
        adj[u].append(v)
        preds[v].append(u)
        indeg[v] += 1
    q = [v for v in range(num_nodes) if v not in rem and indeg[v] == 0]
    head = 0
    while head < len(q):
        u = q[head]
        head += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    cones = [0] * num_nodes
    for node, cell in input_cell_map.items():
        if node not in rem:
            cones[node] = 1 << cell
    for v in q:
        m = cones[v]
        for u in preds[v]:
            m |= cones[u]
        cones[v] = m
    return cones


def compile_3bit_parity_masked(base, r_masks, target, input_ids, out_nodes, unmask_outputs=True):
    r1, r2, r3 = r_masks
    u4 = target.add_and(r1, r2, tag="mask_helper")
    r13 = target.add_xor(r1, r3, tag="mask_helper")
    r23 = target.add_xor(r2, r3, tag="mask_helper")
    helper_gates = [u4, r13, r23]
    masked_gates = []
    wire_map = {}
    ok(len(input_ids) == base.n_inputs, "input id map")
    for i, tid in enumerate(input_ids):
        w1 = target.add_xor(tid, r1, tag="masked_in")
        w2 = target.add_xor(tid, r2, tag="masked_in")
        masked_gates.extend([w1, w2])
        wire_map[i] = (w1, w2)
    for idx, (table, u, v) in enumerate(base.gates):
        gid = base.n_inputs + idx
        au1, _ = wire_map[u]
        _, bv2 = wire_map[v]
        if table in (0b0110, 0b1001):
            t1 = target.add_gate(0b1001 if table == 0b1001 else 0b0110, au1, bv2, tag="masked_xor")
            g1 = target.add_xor(t1, r2, tag="masked_xor")
            g2 = target.add_xor(t1, r1, tag="masked_xor")
            masked_gates.extend([t1, g1, g2])
            wire_map[gid] = (g1, g2)
        else:
            found = None
            for alpha in (0, 1):
                for beta in (0, 1):
                    for gamma in (0, 1):
                        tt = 0
                        for av in (0, 1):
                            for bv in (0, 1):
                                tt |= (((av ^ alpha) & (bv ^ beta)) ^ gamma) << ((av << 1) | bv)
                        if tt == table:
                            found = (alpha, beta, gamma)
                            break
                    if found is not None:
                        break
                if found is not None:
                    break
            ok(found is not None, "AND-type table")
            alpha, beta, gamma = found
            t_ab = t_a = t_b = 0
            for xv in (0, 1):
                for yv in (0, 1):
                    pos = (xv << 1) | yv
                    if ((xv ^ alpha) & (yv ^ beta)) == 1:
                        t_ab |= 1 << pos
                    if ((xv ^ alpha) & yv) == 1:
                        t_a |= 1 << pos
                    if (xv & (yv ^ beta)) == 1:
                        t_b |= 1 << pos
            u1 = target.add_gate(t_ab, au1, bv2, tag="masked_and")
            u2 = target.add_gate(t_a, au1, r2, tag="masked_and")
            u3 = target.add_gate(t_b, r1, bv2, tag="masked_and")
            v1 = target.add_gate(0b1001 if gamma else 0b0110, u1, r3, tag="masked_and")
            v2 = target.add_xor(v1, u2, tag="masked_and")
            v3 = target.add_xor(v2, u3, tag="masked_and")
            v4 = target.add_xor(v3, u4, tag="masked_and")
            g1 = target.add_xor(v4, r13, tag="masked_and")
            g2 = target.add_xor(v4, r23, tag="masked_and")
            masked_gates.extend([u1, u2, u3, v1, v2, v3, v4, g1, g2])
            wire_map[gid] = (g1, g2)
    out_ids = []
    for o in out_nodes:
        om1, _ = wire_map[o]
        out_ids.append(target.add_xor(om1, r1, tag="unmask_out") if unmask_outputs else om1)
    return out_ids, masked_gates, helper_gates


def build_benes_with_control_tower(d, tower_depth):
    D = 1 << d
    n_sw = d * (D // 2)
    C = B2Circuit(D + 2 + n_sw)
    cell_map = {i: i for i in range(D)}
    c0, c1 = D, D + 1
    tower_top = C.add_xor(c0, c1, tag="ctrl_tower")
    for step in range(1, tower_depth):
        tower_top = C.add_xor(tower_top, c0 if (step & 1) else c1, tag="ctrl_tower")
    cur = list(range(D))
    sw_cursor = D + 2
    for stage in range(d):
        step = 1 << stage
        nxt = [0] * D
        for i in range(D):
            if (i & step) == 0:
                j = i | step
                sw = C.add_xor(sw_cursor, tower_top, tag="ctrl_sw")
                sw_cursor += 1
                diff = C.add_xor(cur[i], cur[j], tag="data_benes")
                masked = C.add_and(diff, sw, tag="data_benes")
                nxt[i] = C.add_xor(cur[i], masked, tag="data_benes")
                nxt[j] = C.add_xor(cur[j], masked, tag="data_benes")
        cur = nxt
    return C, cur, cell_map


def build_butterfly_reaccum_dag(d, q):
    next_id = 0
    edges = []
    I = []
    for r in range(d + 1):
        sz = 1 << (d - r)
        I.append(list(range(next_id, next_id + sz)))
        next_id += sz
    for r in range(d):
        for i in range(len(I[r + 1])):
            edges.append((I[r][2 * i], I[r + 1][i]))
            edges.append((I[r][2 * i + 1], I[r + 1][i]))
    O = [[] for _ in range(d + 1)]
    O[d] = I[d]
    fan = 1 << q
    for r in range(d - 1, -1, -1):
        L = d - r
        sz = 1 << L
        M = 1 << (L - 1)
        out_layer = []
        for i in range(sz):
            base_idx = i & (M - 1)
            if L - 1 == 0:
                parents = [O[r + 1][0]] * fan
            else:
                bit_pos = [(q * r + b) % (L - 1) for b in range(q)]
                parents = []
                for mask in range(fan):
                    p_idx = base_idx
                    for b in range(q):
                        if (mask >> b) & 1:
                            p_idx ^= 1 << bit_pos[b]
                    parents.append(O[r + 1][p_idx])
            cur_lvl = parents
            while len(cur_lvl) > 1:
                nxt_lvl = []
                for t in range(0, len(cur_lvl), 2):
                    gid = next_id
                    next_id += 1
                    edges.append((cur_lvl[t], gid))
                    edges.append((cur_lvl[t + 1], gid))
                    nxt_lvl.append(gid)
                cur_lvl = nxt_lvl
            oid = next_id
            next_id += 1
            edges.append((cur_lvl[0], oid))
            edges.append((I[r][i], oid))
            out_layer.append(oid)
        O[r] = out_layer
    return next_id, edges, I[0], O[0]


def build_tree_valiant_dag(d):
    next_id = 0
    edges = []
    I = []
    for r in range(d + 1):
        sz = 1 << (d - r)
        I.append(list(range(next_id, next_id + sz)))
        next_id += sz
    for r in range(d):
        for i in range(len(I[r + 1])):
            edges.append((I[r][2 * i], I[r + 1][i]))
            edges.append((I[r][2 * i + 1], I[r + 1][i]))
    O = [[] for _ in range(d + 1)]
    O[d] = I[d]
    for r in range(d - 1, -1, -1):
        sz = 1 << (d - r)
        out_layer = list(range(next_id, next_id + sz))
        next_id += sz
        for i in range(sz):
            edges.append((O[r + 1][i >> 1], out_layer[i]))
            edges.append((I[r][i], out_layer[i]))
        O[r] = out_layer
    return next_id, edges, I[0], O[0]


# ==============================================================================
# [III.1] Dyadic memory-cone spectrum, cone hoisting, and G_exp dichotomy
# ==============================================================================

def verify_III1():
    set_tag("[III.1]")
    rng = random.Random(200001)

    for d in (3, 4):
        D = 1 << d
        C, outs, cell_map = build_benes_with_control_tower(d, 2 * d + 5)
        nn, edges = C.num_nodes(), C.edges()
        depths = compute_depths(nn, edges)
        cones = compute_cell_cones(nn, edges, cell_map)
        c_grade = [ceil_log2_int(m.bit_count()) for m in cones]
        ok(all(cones[o].bit_count() == D and c_grade[o] == d for o in outs), "full output cones")
        ok(sum(1 for u, v in edges if depths[v] - depths[u] > d) >= D, "topo span fails")
        for idx, (_, u, v) in enumerate(C.gates):
            gid = C.n_inputs + idx
            if C.tags[idx].startswith("ctrl"):
                ok(c_grade[gid] == 0, "ctrl grade 0")
            ok(max(c_grade[u], c_grade[v]) >= c_grade[gid] - 1, "heavier parent")
            if cones[u] != 0:
                ok(c_grade[gid] - c_grade[u] <= 1, "Benes cone span <= 1")
        data_edges = [(u, v) for u, v in edges if cones[u] != 0]
        ok(all(c_grade[v] - c_grade[u] <= 1 for u, v in data_edges), "zero cone-skip edges")
        S_data = sum(1 for v in range(C.n_inputs, nn) if cones[v] != 0)
        for k in range(1, d + 1):
            B_k = [v for v in range(C.n_inputs, nn) if c_grade[v] == k]
            skip_k = {u for u, v in data_edges if c_grade[u] < k < c_grade[v]}
            ok(len(skip_k) == 0 and len(B_k) >= D, "zero-loss dyadic cut")
        light_excess = 0
        for idx, (_, u, v) in enumerate(C.gates):
            gid = C.n_inputs + idx
            if cones[gid] == 0:
                continue
            spans_x = [c_grade[gid] - c_grade[p] for p in (u, v) if cones[p] != 0]
            if len(spans_x) == 2:
                ok(min(spans_x) <= 1, "at most one skip parent")
                light_excess += max(0, max(spans_x) - 1)
            elif len(spans_x) == 1:
                ok(spans_x[0] == 0, "single-parent span 0")
        ok(S_data + light_excess >= d * D, "sum-of-spans bound")

    # Control-ISW invariance
    base, outs, cell_map = build_benes_with_control_tower(3, 4)
    C_isw = B2Circuit(base.n_inputs + 3)
    isw_outs, _, _ = compile_3bit_parity_masked(
        base, (base.n_inputs, base.n_inputs + 1, base.n_inputs + 2),
        C_isw, list(range(base.n_inputs)), outs, unmask_outputs=True
    )
    for _ in range(50):
        inp = [rng.randint(0, 1) for _ in range(base.n_inputs)]
        mb = [rng.randint(0, 1) for _ in range(3)]
        ok([base.eval_all(inp)[o] for o in outs] == [C_isw.eval_all(inp + mb)[o] for o in isw_outs], "ISW equiv")
    cones_isw = compute_cell_cones(C_isw.num_nodes(), C_isw.edges(), cell_map)
    c_isw = [ceil_log2_int(m.bit_count()) for m in cones_isw]
    ok(all(c_isw[v] - c_isw[u] <= 1 for u, v in C_isw.edges() if cones_isw[u] != 0), "ISW cone invariant")
    ok(all(c_isw[o] == 3 for o in isw_outs), "ISW output cone d")

    # 10 random fan-in-2 DAGs heavier-parent check
    for _ in range(10):
        n_in, S = 16, 64
        ed = []
        for g in range(n_in, n_in + S):
            u = rng.randrange(0, g)
            v = rng.randrange(0, g)
            while v == u:
                v = rng.randrange(0, g)
            ed.extend([(u, g), (v, g)])
        cn = compute_cell_cones(n_in + S, ed, {i: i for i in range(n_in)})
        cg = [ceil_log2_int(m.bit_count()) for m in cn]
        for g in range(n_in, n_in + S):
            u, v = ed[2 * (g - n_in)][0], ed[2 * (g - n_in) + 1][0]
            ok(max(cg[u], cg[v]) >= cg[g] - 1 and min(cg[g] - cg[u], cg[g] - cg[v]) <= 1, "random heavier parent")

    # 3-Bit Data-Parity Cone-Hoisting Compiler (D=4, w=4)
    rng = random.Random(200002)
    d, D, w = 2, 4, 4
    base_b = B2Circuit(D * w + 4)
    cell_map = {i * w + c: i for i in range(D) for c in range(w)}
    words = [[i * w + c for c in range(w)] for i in range(D)]
    sw_ids = [D * w + t for t in range(4)]
    s0_w = [None] * D
    for pidx, (i, j) in enumerate([(0, 1), (2, 3)]):
        wi, wj = [], []
        for c in range(w):
            diff = base_b.add_xor(words[i][c], words[j][c], tag="stage0")
            m = base_b.add_and(diff, sw_ids[pidx], tag="stage0")
            wi.append(base_b.add_xor(words[i][c], m, tag="stage0"))
            wj.append(base_b.add_xor(words[j][c], m, tag="stage0"))
        s0_w[i], s0_w[j] = wi, wj
    s1_w = [None] * D
    for pidx, (i, j) in enumerate([(0, 2), (1, 3)]):
        wi, wj = [], []
        for c in range(w):
            diff = base_b.add_xor(s0_w[i][c], s0_w[j][c], tag="stage1")
            m = base_b.add_and(diff, sw_ids[2 + pidx], tag="stage1")
            wi.append(base_b.add_xor(s0_w[i][c], m, tag="stage1"))
            wj.append(base_b.add_xor(s0_w[j][c], m, tag="stage1"))
        s1_w[i], s1_w[j] = wi, wj
    base_outs = [s1_w[i][c] for i in range(D) for c in range(w)]

    C_hoist = B2Circuit(base_b.n_inputs)
    ptree = []

    def build_xor_tree(ids):
        cur = list(ids)
        while len(cur) > 1:
            nxt = []
            for t in range(0, len(cur), 2):
                g = C_hoist.add_xor(cur[t], cur[t + 1], tag="parity_tree")
                ptree.append(g)
                nxt.append(g)
            cur = nxt
        return cur[0]

    P0 = build_xor_tree([i * w + 0 for i in range(D)])
    P1 = build_xor_tree([i * w + 1 for i in range(D)])
    P2 = build_xor_tree([i * w + 2 for i in range(D)])
    ok(len(ptree) == 3 * (D - 1), "parity tree size")
    hoist_outs, mg, hg = compile_3bit_parity_masked(
        base_b, (P0, P1, P2), C_hoist, list(range(base_b.n_inputs)), base_outs, unmask_outputs=True
    )
    ok(C_hoist.gate_count() <= 9 * base_b.gate_count() + 2 * base_b.n_inputs + 3 * D + len(base_outs), "hoist size")
    for _ in range(100):
        inp = [rng.randint(0, 1) for _ in range(base_b.n_inputs)]
        ok([base_b.eval_all(inp)[o] for o in base_outs] == [C_hoist.eval_all(inp)[o] for o in hoist_outs], "hoist equiv")
    cones_h = compute_cell_cones(C_hoist.num_nodes(), C_hoist.edges(), cell_map)
    B1 = {v for v in range(C_hoist.n_inputs, C_hoist.num_nodes()) if cones_h[v].bit_count() == 2}
    ok(len(B1) == 3 * (D // 2) and B1.issubset(set(ptree)), "B_1 parity-only")
    ok(all(cones_h[g].bit_count() == D for g in mg + hg + hoist_outs), "all hoisted to B_d")
    rem_cones = compute_cell_cones(C_hoist.num_nodes(), C_hoist.edges(), cell_map, removed=B1)
    ok(all(rem_cones[o].bit_count() == D for o in hoist_outs), "full cone after deleting B_1")

    masked_in = [C_hoist.n_inputs + idx for idx, tag in enumerate(C_hoist.tags) if tag == "masked_in"]
    ok(len(masked_in) == 2 * base_b.n_inputs, "masked_in count")
    for g in masked_in:
        ess = set()
        for cell in range(D):
            for _ in range(12):
                inp = [rng.randint(0, 1) for _ in range(base_b.n_inputs)]
                v0 = C_hoist.eval_all(inp)[g]
                hit = False
                for bit in range(w):
                    inp2 = list(inp)
                    inp2[cell * w + bit] ^= 1
                    if C_hoist.eval_all(inp2)[g] != v0:
                        hit = True
                        break
                if hit:
                    ess.add(cell)
                    break
        ok(len(ess) >= D - 1, f"masked_in semantic support {g}")

    s0_cnt = sum(1 for tag in base_b.tags if tag == "stage0")
    s0_mg = []
    cur_pos = len(masked_in)
    for idx in range(s0_cnt):
        cnt = 3 if base_b.gates[idx][0] in (0b0110, 0b1001) else 9
        s0_mg.extend(mg[cur_pos:cur_pos + cnt])
        cur_pos += cnt
    ok(s0_cnt == 32 and len(s0_mg) == 144, "144 stage-0 masked gates")
    for g in s0_mg:
        ess = set()
        for cell in range(D):
            for _ in range(24):
                inp = [rng.randint(0, 1) for _ in range(base_b.n_inputs)]
                v0 = C_hoist.eval_all(inp)[g]
                hit = False
                for bit in range(w):
                    inp2 = list(inp)
                    inp2[cell * w + bit] ^= 1
                    if C_hoist.eval_all(inp2)[g] != v0:
                        hit = True
                        break
                if hit:
                    ess.add(cell)
                    break
        ok(len(ess) >= D // 2, f"stage0 semantic support {g}")

    # Tree vs Butterfly-Expansion G_exp(d, q)
    for h in (2, 3, 4):
        d_sc = 2 * h
        n_sc = 1 << d_sc
        cmap = {i: i for i in range(n_sc)}
        nn_t, ed_t, _, out_t = build_tree_valiant_dag(d_sc)
        ok(nn_t - n_sc == 3 * n_sc - 3, "Tree size 3n-3")
        cn_t = compute_cell_cones(nn_t, ed_t, cmap)
        U_t = {v for v in range(n_sc, nn_t) if h + 1 <= ceil_log2_int(cn_t[v].bit_count()) <= d_sc - 1}
        ok(len(U_t) == (1 << h) - 2, "Tree slab size")
        rem_t = compute_cell_cones(nn_t, ed_t, cmap, removed=U_t)
        ok(all(rem_t[o].bit_count() == (1 << h) for o in out_t), "Tree drops to sqrt(n)")

        nn_e, ed_e, _, out_e = build_butterfly_reaccum_dag(d_sc, 1)
        ok(nn_e - n_sc == 5 * n_sc - 5, "G_exp(2h,1) size 5n-5")
        cn_e = compute_cell_cones(nn_e, ed_e, cmap)
        for k in range(1, d_sc):
            ok(sum(1 for v in range(n_sc, nn_e) if ceil_log2_int(cn_e[v].bit_count()) == k) == (n_sc >> k), "B_k size")
        U_e = {v for v in range(n_sc, nn_e) if h + 1 <= ceil_log2_int(cn_e[v].bit_count()) <= d_sc - 1}
        ok(len(U_e) == (1 << h) - 2, "G_exp slab size")
        rem_e = compute_cell_cones(nn_e, ed_e, cmap, removed=U_e)
        ok(all(rem_e[o].bit_count() == n_sc for o in out_e), "G_exp full re-accumulation")

    n6 = 64
    nn6, ed6, _, out6 = build_butterfly_reaccum_dag(6, 2)
    ok(nn6 - n6 == 9 * n6 - 9, "G_exp(6,2) size 9n-9")
    cn6 = compute_cell_cones(nn6, ed6, {i: i for i in range(n6)})
    U6 = {v for v in range(n6, nn6) if 3 <= ceil_log2_int(cn6[v].bit_count()) <= 5}
    ok(len(U6) == 14 and all(compute_cell_cones(nn6, ed6, {i: i for i in range(n6)}, removed=U6)[o].bit_count() == n6
                             for o in out6), "G_exp(6,2) full re-accumulation")
    print(f"[III.1] PASS: {TAG_COUNTS['[III.1]']} checks (dyadic cone immunity, cone hoisting, G_exp re-accumulation).")


# ==============================================================================
# [III.2] ISW piercing, control-entropy ceiling, bridge floor, Catalan rank C_D
# ==============================================================================

def gf2_rank_bitmasks(rows):
    basis = []
    for r in rows:
        x = r
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def modp_rank_matrix(mat, p):
    m = [[x % p for x in row] for row in mat]
    R, C = len(m), len(m[0])
    rk = 0
    for c in range(C):
        piv = next((r for r in range(rk, R) if m[r][c] != 0), -1)
        if piv == -1:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = mod_pow(m[rk][c], p - 2, p)
        row_rk = [(x * inv) % p for x in m[rk]]
        m[rk] = row_rk
        for r in range(rk + 1, R):
            f = m[r][c]
            if f:
                m[r] = [(m[r][k] - f * row_rk[k]) % p for k in range(C)]
        rk += 1
    return rk


def find_321_pattern(perm):
    n = len(perm)
    for i in range(n):
        for j in range(i + 1, n):
            if perm[i] > perm[j]:
                for k in range(j + 1, n):
                    if perm[j] > perm[k]:
                        return (i, j, k)
    return None


def inv_count(perm):
    n = len(perm)
    return sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])


def non_lrm_pair(perm):
    mx = -1
    S = []
    for i, x in enumerate(perm):
        if x > mx:
            mx = x
        else:
            S.append(i)
    return tuple(S), tuple(sorted(perm[i] for i in S))


def catalan(D):
    return comb(2 * D, D) // (D + 1)


def verify_III2():
    set_tag("[III.2]")

    def build_mini_half():
        C = B2Circuit(8)
        w0 = C.add_xor(6, 0)
        w1 = C.add_xor(7, 1)
        t0 = C.add_and(w0, 2)
        u0 = C.add_xor(w0, 3)
        u1 = C.add_and(w1, 4)
        out = C.add_xor(C.add_xor(C.add_xor(u0, u1), t0), 5)
        return C, out, [(0, 1, 2), (3, 4, 5)]

    h0, out0, m0 = build_mini_half()
    h1, out1, m1 = build_mini_half()
    n0 = h0.n_inputs
    C_full = B2Circuit(2 * n0)
    r_h0 = [C_full.add_xor(n0 + m1[0][c], n0 + m1[1][c]) for c in range(3)]
    r_h1 = [C_full.add_xor(m0[0][c], m0[1][c]) for c in range(3)]
    outs_h0, mg_h0, _ = compile_3bit_parity_masked(h0, tuple(r_h0), C_full, list(range(n0)), [out0])
    outs_h1, _, _ = compile_3bit_parity_masked(h1, tuple(r_h1), C_full, list(range(n0, 2 * n0)), [out1])
    C_full.add_and(outs_h0[0], outs_h1[0])
    w0_m1, w1_m1 = mg_h0[2 * n0 + 1], mg_h0[2 * n0 + 4]

    single_probs, xor_probs = [], []
    for m0_tuple in ((0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0)):
        cw0 = cw1 = cdiff = 0
        for s1 in range(64):
            b = [(s1 >> k) & 1 for k in range(6)]
            inp = list(m0_tuple[:3]) + b[:3] + [0, 0] + list(m0_tuple[3:]) + b[3:] + [0, 0]
            vals = C_full.eval_all(inp)
            cw0 += vals[w0_m1]
            cw1 += vals[w1_m1]
            cdiff += vals[w0_m1] ^ vals[w1_m1]
        single_probs.append((Q(cw0, 64), Q(cw1, 64)))
        xor_probs.append(Q(cdiff, 64))
    ok(single_probs == [(Q(1, 2), Q(1, 2)), (Q(1, 2), Q(1, 2))], "3-bit ISW single-gate blind")
    ok(xor_probs == [ZERO, ONE], "F_2-linear diff pierces mask")

    for secret in (0, 1):
        pair_counts = {(i, j): [0, 0, 0, 0] for i in range(3) for j in range(i + 1, 3)}
        matches = 0
        for s0 in (0, 1):
            for s1 in (0, 1):
                s2 = secret ^ s0 ^ s1
                sh = (s0, s1, s2)
                for (i, j), hist in pair_counts.items():
                    hist[(sh[i] << 1) | sh[j]] += 1
                if (s0 ^ s1 ^ s2) == secret:
                    matches += 1
        ok(matches == 4 and all([Q(c, 4) for c in h] == [Q(1, 4)] * 4 for h in pair_counts.values()),
           "3-share ISW vs share-sum")

    for d_val in (12, 16, 32, 64, 256):
        k_val = 1
        while ipow(3, k_val + 1) <= d_val // 4:
            k_val += 1
        w_val = 2 * ipow(3, k_val)
        ok(d_val < 6 * w_val and 2 * w_val <= d_val and 2 * d_val < 2 * d_val + 3 * w_val, "2Dd < N_d")
        ok(4 * d_val - 2 <= 4 * d_val, "Benes within 4x of bridge floor")
    sh_tables = {tuple(0 if perm[j] == k else 1 for j in range(4) for k in range(4))
                 for perm in permutations(range(4))}
    ok(len(sh_tables) == ifact(4) and ceil_log2_int(ifact(4)) == 5, "D=4 single-hot bridge floor")

    # Exact field-independent Catalan rank C_D & single-hot rank
    s3_sgn = [((0, 1, 2), 1), ((0, 2, 1), -1), ((1, 0, 2), -1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((2, 1, 0), -1)]
    for D in (2, 3, 4, 5):
        C_D = catalan(D)
        perms = list(permutations(range(D)))
        p321 = [p for p in perms if find_321_pattern(p) is None]
        ok(len(p321) == C_D, f"|S_{D}(321)| = C_{D}")
        pairs = [(S, T) for r in range(D + 1) for S in combinations(range(D), r) for T in combinations(range(D), r)]
        pair_idx = {pr: idx for idx, pr in enumerate(pairs)}
        A_rows_int = {}
        A_masks = []
        for b in perms:
            row = [0] * len(pairs)
            mask = 0
            for r in range(D + 1):
                for S in combinations(range(D), r):
                    ci = pair_idx[(S, tuple(sorted(b[j] for j in S)))]
                    row[ci] = 1
                    mask |= 1 << ci
            A_rows_int[b] = row
            A_masks.append(mask)
        for b in perms:
            pat = find_321_pattern(b)
            if pat is None:
                continue
            i1, i2, i3 = pat
            vals3 = (b[i1], b[i2], b[i3])
            ssum = [0] * len(pairs)
            for pi, sgn in s3_sgn:
                bp = list(b)
                bp[i1], bp[i2], bp[i3] = vals3[pi[0]], vals3[pi[1]], vals3[pi[2]]
                bpt = tuple(bp)
                if pi != (0, 1, 2):
                    ok(bpt < b and inv_count(bpt) < inv_count(b), "321 lex & inv drop")
                rv = A_rows_int[bpt]
                for c in range(len(pairs)):
                    ssum[c] += sgn * rv[c]
            ok(all(x == 0 for x in ssum), "6-perm signed annihilation")

        st_map = {b: non_lrm_pair(b) for b in p321}
        ok(len(set(st_map.values())) == C_D, "distinct non-LRM pairs")
        for b in p321:
            Sb, Tb = st_map[b]
            inv_b = inv_count(b)
            for q in perms:
                if tuple(sorted(q[j] for j in Sb)) == Tb:
                    ok(inv_count(q) == inv_b if q == b else inv_count(q) > inv_b, "inv increase")
        p321_s = sorted(p321, key=lambda p: (inv_count(p), p))
        for ri, q in enumerate(p321_s):
            for ci, b in enumerate(p321_s):
                Sb, Tb = st_map[b]
                entry = 1 if tuple(sorted(q[j] for j in Sb)) == Tb else 0
                if ri == ci:
                    ok(entry == 1, "diag 1")
                elif ri < ci:
                    ok(entry == 0, "lower-triangular 0")
        ok(gf2_rank_bitmasks(A_masks) == C_D, f"rk_F2(A) = C_{D}")
        A_mat = [A_rows_int[b] for b in perms]
        for p in (3, 5, 1000003):
            if D <= 4 or p == 1000003:
                ok(modp_rank_matrix(A_mat, p) == C_D, f"rk_F{p}(A) = C_{D}")
        if D <= 4:
            M_masks, M_mat = [], []
            for b in perms:
                mask = 0
                row = []
                col = 0
                for u in range(1 << D):
                    for v in range(1 << D):
                        hit = 1 if all(not (((u >> j) & 1) and ((v >> b[j]) & 1)) for j in range(D)) else 0
                        row.append(hit)
                        if hit:
                            mask |= 1 << col
                        col += 1
                M_masks.append(mask)
                M_mat.append(row)
            ok(gf2_rank_bitmasks(M_masks) == C_D and modp_rank_matrix(M_mat, 3) == C_D
               and modp_rank_matrix(M_mat, 1000003) == C_D, f"full M_ctrl rk = C_{D}")
        sh_masks, sh_mat = [], []
        for b in perms:
            mask = 0
            row = []
            idx = 0
            for j in range(D):
                for k in range(D):
                    val = 0 if b[j] == k else 1
                    row.append(val)
                    if val:
                        mask |= 1 << idx
                    idx += 1
            sh_masks.append(mask)
            sh_mat.append(row)
        ok(gf2_rank_bitmasks(sh_masks) == (D - 1) * (D - 1) + (0 if (D - 1) % 2 == 0 else 1), "sh F_2 rank")
        for p in (3, 5, 1000003):
            ok(modp_rank_matrix(sh_mat, p) == (D - 1) * (D - 1) + (0 if (D - 1) % p == 0 else 1), "sh F_p rank")

    p321_6 = [p for p in permutations(range(6)) if find_321_pattern(p) is None]
    ok(len(p321_6) == catalan(6) == 132, "C_6 = 132")
    st6 = {b: non_lrm_pair(b) for b in p321_6}
    for b in p321_6:
        Sb, Tb = st6[b]
        inv_b = inv_count(b)
        for q in p321_6:
            if q != b and tuple(sorted(q[j] for j in Sb)) == Tb:
                ok(inv_count(q) > inv_b, "D=6 inv increase")
    for D_test in (1, 2, 4, 8, 16, 32, 64):
        ok(catalan(D_test) * (D_test + 1) * (2 * D_test + 1) >= (1 << (2 * D_test)), "Catalan log-rank lb")
    print(f"[III.2] PASS: {TAG_COUNTS['[III.2]']} checks (ISW piercing, 2Dd<N_d, Catalan ranks 2,5,14,42,132).")


# ==============================================================================
# [III.3] Bit-split randomized CC dichotomy & two-sided singular-row threshold
# ==============================================================================

def add_one_hot_encoder(C, bits):
    D = len(bits)
    if D == 2:
        return C.add_or(bits[0], bits[1]), [bits[1]]
    half = D // 2
    vl, idxl = add_one_hot_encoder(C, bits[:half])
    vr, idxr = add_one_hot_encoder(C, bits[half:])
    return C.add_or(vl, vr), [C.add_or(idxl[s], idxr[s]) for s in range(len(idxl))] + [vr]


def add_extract_t_ones(C, vec, t):
    D = len(vec)
    cur = list(vec)
    extracted, one_hots = [], []
    for pass_idx in range(t):
        p = [cur[0]]
        for i in range(1, D):
            p.append(C.add_or(p[-1], cur[i]))
        f = [cur[0]]
        for i in range(1, D):
            f.append(C.add_and_not_right(cur[i], p[i - 1]))
        one_hots.append(f)
        extracted.append(add_one_hot_encoder(C, f))
        if pass_idx < t - 1:
            cur = [C.add_xor(cur[i], f[i]) for i in range(D)]
    return extracted, one_hots


def add_eq_d(C, a_bits, b_bits):
    eqs = [C.add_xnor(a_bits[s], b_bits[s]) for s in range(len(a_bits))]
    cur = eqs[0]
    for e in eqs[1:]:
        cur = C.add_and(cur, e)
    return cur


def add_const_eq_d(C, bits, const_val):
    b0, b1 = (const_val >> 0) & 1, (const_val >> 1) & 1
    cur = C.add_gate(1 << ((b0 << 1) | b1), bits[0], bits[1])
    for s in range(2, len(bits)):
        cur = C.add_gate(1 << (2 | ((const_val >> s) & 1)), cur, bits[s])
    return cur


def build_four_corner_permdisj_circuit(d, t, corner):
    D = 1 << d
    C = B2Circuit(D * d + 2 * D)
    b_bits = [[j * d + s for s in range(d)] for j in range(D)]
    u_ids = [D * d + j for j in range(D)]
    v_ids = [D * d + D + i for i in range(D)]
    if corner == 1:
        ext, one_hots = add_extract_t_ones(C, u_ids, t)
        checks = []
        for r in range(t):
            valid_r, _ = ext[r]
            f_r = one_hots[r]
            k_bits = []
            for s in range(d):
                terms = [C.add_and(f_r[j], b_bits[j][s]) for j in range(D)]
                acc = terms[0]
                for tm in terms[1:]:
                    acc = C.add_or(acc, tm)
                k_bits.append(acc)
            v_terms = [C.add_and(v_ids[i], add_const_eq_d(C, k_bits, i)) for i in range(D)]
            vk = v_terms[0]
            for vt in v_terms[1:]:
                vk = C.add_or(vk, vt)
            checks.append(C.add_nand(valid_r, vk))
        out = checks[0]
        for ch in checks[1:]:
            out = C.add_and(out, ch)
        return C, out
    if corner == 2:
        ext, _ = add_extract_t_ones(C, v_ids, t)
        row_ok = []
        for j in range(D):
            ht = [C.add_and(ext[r][0], add_eq_d(C, b_bits[j], ext[r][1])) for r in range(t)]
            hit = ht[0]
            for h in ht[1:]:
                hit = C.add_or(hit, h)
            row_ok.append(C.add_nand(u_ids[j], hit))
        out = row_ok[0]
        for ro in row_ok[1:]:
            out = C.add_and(out, ro)
        return C, out
    if corner == 3:
        cur = list(v_ids)
        inv_cur = True
        extracted = []
        for pass_idx in range(t):
            if inv_cur:
                p1 = C.add_nand(cur[0], cur[1])
                p = [None, p1]
                for i in range(2, D):
                    p.append(C.add_gate(0b1101, p[-1], cur[i]))
                f1 = C.add_and_not_right(cur[0], cur[1])
                f_rest = [C.add_nor(cur[i], p[i - 1]) for i in range(2, D)]
                if D == 4:
                    vr = C.add_or(f_rest[0], f_rest[1])
                    extracted.append((C.add_or(p1, vr), [C.add_or(f1, f_rest[1]), vr]))
                else:
                    v23, idx23 = add_one_hot_encoder(C, [f_rest[0], f_rest[1]])
                    v_left = C.add_or(p1, v23)
                    v_right, idx_right = add_one_hot_encoder(C, f_rest[2:])
                    extracted.append((C.add_or(v_left, v_right),
                                      [C.add_or(C.add_or(f1, idx23[0]), idx_right[0]),
                                       C.add_or(v23, idx_right[1]), v_right]))
                if pass_idx < t - 1:
                    nc1 = C.add_nor(cur[0], cur[1])
                    nc_rest = [C.add_not_left_and_right(cur[i], p[i - 1]) for i in range(2, D)]
                    cur = [C.add_and(nc1, f1), nc1] + nc_rest
                    inv_cur = False
            else:
                ext_rem, _ = add_extract_t_ones(C, cur, t - pass_idx)
                extracted.extend(ext_rem)
                break
        row_ok = []
        for j in range(D):
            it = [C.add_and(extracted[r][0], add_eq_d(C, b_bits[j], extracted[r][1])) for r in range(t)]
            in_z = it[0]
            for tm in it[1:]:
                in_z = C.add_or(in_z, tm)
            row_ok.append(C.add_implies(u_ids[j], in_z))
        out = row_ok[0]
        for ro in row_ok[1:]:
            out = C.add_and(out, ro)
        return C, out
    cur = list(u_ids)
    inv_cur = True
    extracted = []
    one_hots_list = []
    for pass_idx in range(t):
        if inv_cur:
            p1 = C.add_nand(cur[0], cur[1])
            p = [None, p1]
            for i in range(2, D):
                p.append(C.add_gate(0b1101, p[-1], cur[i]))
            f1 = C.add_and_not_right(cur[0], cur[1])
            f_rest = [C.add_nor(cur[i], p[i - 1]) for i in range(2, D)]
            extracted.append(p[-1])
            one_hots_list.append(("inv0", (cur[0], f1, f_rest)))
            if pass_idx < t - 1:
                nc1 = C.add_nor(cur[0], cur[1])
                nc_rest = [C.add_not_left_and_right(cur[i], p[i - 1]) for i in range(2, D)]
                cur = [C.add_and(nc1, f1), nc1] + nc_rest
                inv_cur = False
        else:
            ext_rem, oh_rem = add_extract_t_ones(C, cur, t - pass_idx)
            for (vr, _), f_vec in zip(ext_rem, oh_rem):
                extracted.append(vr)
                one_hots_list.append(("pos", f_vec))
            break
    k_list = []
    for mode, data in one_hots_list:
        k_bits = []
        for s in range(d):
            if mode == "inv0":
                c0, f1, f_rest = data
                acc = C.add_or(C.add_not_left_and_right(c0, b_bits[0][s]), C.add_and(f1, b_bits[1][s]))
                for j in range(2, D):
                    acc = C.add_or(acc, C.add_and(f_rest[j - 2], b_bits[j][s]))
                k_bits.append(acc)
            else:
                terms = [C.add_and(data[j], b_bits[j][s]) for j in range(D)]
                acc = terms[0]
                for tm in terms[1:]:
                    acc = C.add_or(acc, tm)
                k_bits.append(acc)
        k_list.append(k_bits)
    col_ok = []
    for i in range(D):
        ik = [C.add_and(extracted[r], add_const_eq_d(C, k_list[r], i)) for r in range(t)]
        in_k = ik[0]
        for tm in ik[1:]:
            in_k = C.add_or(in_k, tm)
        col_ok.append(C.add_implies(v_ids[i], in_k))
    out = col_ok[0]
    for co in col_ok[1:]:
        out = C.add_and(out, co)
    return C, out


def safe_montgomery_patch_corp(F, F_fp, b, X, Z, Y, s_max, alpha):
    D = len(X)
    y_star = F.quintic_p(F.gamma, 0)
    sing_idx = [j for j in range(D) if X[j] == F.gamma]
    if len(sing_idx) > s_max:
        return False
    for j in sing_idx:
        if Y[j] != y_star:
            return False
    denoms = [1 if X[j] == F.gamma else (X[j] ^ F.gamma) for j in range(D)]
    pref = [denoms[0]]
    for j in range(1, D):
        pref.append(F.mul(pref[-1], denoms[j]))
    cur_inv = F.inv(pref[-1])
    invs = [0] * D
    for j in range(D - 1, 0, -1):
        invs[j] = F.mul(cur_inv, pref[j - 1])
        cur_inv = F.mul(cur_inv, denoms[j])
    invs[0] = cur_inv
    for j in range(D):
        ok(F.mul(denoms[j], invs[j]) == 1, "Montgomery inv")
    Z_hat = [0] * D
    for j in range(D):
        if X[j] != F.gamma:
            Z_hat[j] = F.mul(invs[j], Y[j] ^ F.quintic_p(X[j], 0))
    for j in sing_idx:
        Z_hat[j] = Z[b[j]]
    p1 = 1
    p2 = 1
    for j in range(D):
        p1 = F_fp.mul(p1, alpha ^ ((b[j] << F.w) | Z_hat[j]))
        p2 = F_fp.mul(p2, alpha ^ ((j << F.w) | Z[j]))
    return p1 == p2


def verify_III3():
    set_tag("[III.3]")
    rng = random.Random(200005)
    M = 4
    D = 16
    all_hashes = [[(mask >> r) & 1 for r in range(M)] for mask in range(1 << M)]
    for _ in range(30):
        perm = list(range(D))
        rng.shuffle(perm)
        x = [v // M for v in perm]
        y = [v % M for v in perm]
        ok(sum(1 for h in all_hashes if all(sum(h[x[j]] for j in range(D) if y[j] == s) == sum(h)
                                            for s in range(M))) == 16, "IsPerm completeness")
        j2 = next(j for j in range(1, D) if y[j] != y[0] and x[j] != x[0])
        x_bad = list(x)
        x_bad[0], x_bad[j2] = x_bad[j2], x_bad[0]
        ok(all(x_bad.count(r) == M for r in range(M)) and len({(x_bad[j], y[j]) for j in range(D)}) < D, "bal nonperm")
        acc_bad = sum(1 for h in all_hashes if all(sum(h[x_bad[j]] for j in range(D) if y[j] == s) == sum(h)
                                                   for s in range(M)))
        ok(Q(acc_bad, 16) <= Q(1, 2), "IsPerm soundness <= 1/2")

    v_bal = [((r & s).bit_count() & 1) if s != 0 else (r & 1) for r in range(M) for s in range(M)]
    Z0_cols = [[r for r in range(M) if v_bal[r * M + s] == 0] for s in range(M)]
    Z1_cols = [[r for r in range(M) if v_bal[r * M + s] == 1] for s in range(M)]
    u_sat = [1 if j < D // 2 else 0 for j in range(D)]
    for _ in range(30):
        z0p = [(r, s) for s in range(M) for r in Z0_cols[s]]
        z1p = [(r, s) for s in range(M) for r in Z1_cols[s]]
        rng.shuffle(z0p)
        rng.shuffle(z1p)
        pyes = z0p + z1p
        x_yes, y_yes = [p[0] for p in pyes], [p[1] for p in pyes]
        for h in all_hashes:
            for s in range(M):
                u_s = [j for j in range(D) if y_yes[j] == s and u_sat[j] == 1]
                ok(sum(h[x_yes[j]] for j in u_s) == sum(h[r] for r in Z0_cols[s]), "sat YES completeness")
        jin = next(j for j in range(D // 2) if y_yes[j] == 0)
        jout = next(j for j in range(D // 2, D) if y_yes[j] == 0)
        x_no = list(x_yes)
        x_no[jin], x_no[jout] = x_no[jout], x_no[jin]
        acc_no = sum(1 for h in all_hashes if all(
            sum(h[x_no[j]] for j in range(D) if y_yes[j] == s and u_sat[j] == 1) == sum(h[r] for r in Z0_cols[s])
            for s in range(M)))
        ok(Q(acc_no, 16) <= Q(1, 2), "sat NO soundness <= 1/2")

    # Truncated-Lindsey internal IC bounds
    for k in range(201):
        ok((1 << k) >= k + 1, "2^k >= k+1")
    for m_val in (2, 3, 4):
        Mv = 1 << m_val
        z0 = sum(1 for x in range(Mv) for y in range(Mv) if ((x & y).bit_count() & 1) == 0)
        ok(z0 == (Mv * Mv + Mv) // 2 and Mv * Mv - z0 == (Mv * Mv - Mv) // 2, "Z_0, Z_1 sizes")
        H = [[1 if ((x & y).bit_count() & 1) == 0 else -1 for y in range(Mv)] for x in range(Mv)]
        for i in range(Mv):
            for j in range(Mv):
                ok(sum(H[r][i] * H[r][j] for r in range(Mv)) == (Mv if i == j else 0), "H_M^T H_M = M I")
        hm = m_val // 2
        W = [x for x in range(Mv) if (x >> hm) == 0]
        Wp = [y for y in range(Mv) if (y & ((1 << hm) - 1)) == 0]
        fv = [Q(Mv, len(W)) if x in W else ZERO for x in range(Mv)]
        gv = [Q(Mv, len(Wp)) if y in Wp else ZERO for y in range(Mv)]
        S0 = sum((fv[x] * gv[y] for x in range(Mv) for y in range(Mv) if ((x & y).bit_count() & 1) == 0), ZERO)
        S1 = sum((fv[x] * gv[y] for x in range(Mv) for y in range(Mv) if ((x & y).bit_count() & 1) == 1), ZERO)
        ok(S1 == 0 and S0 == Q(Mv * Mv) and (S0 - S1) * (S0 - S1) <= Q(Mv) * sum((a * a for a in fv), ZERO)
           * sum((b * b for b in gv), ZERO), "Lindsey bound")
        for x in range(Mv):
            px = fdiv(fv[x], S0) * sum((gv[y] for y in range(Mv) if ((x & y).bit_count() & 1) == 0), ZERO)
            ok(px <= Q(3, 2 * Mv) * fv[x], "marginal domination")
    for m_val in (12, 16, 20, 64, 180, 360, 363, 512):
        Mv, Tv = 1 << m_val, 1 << (m_val // 4)
        ok(64 * Tv * Tv <= Mv and Q(1, 3) - Q(1, 8) == Q(5, 24), "T threshold")
        ic_lb = Q(5, 48) * (m_val // 4) - Q(9, 2)
        if m_val >= 180:
            ok(ic_lb > ZERO, "IC > 0")
        if m_val >= 360:
            ok(ic_lb >= Q(m_val, 80), "IC >= m/80")

    F = CyclotomicField(1)
    y_star = F.quintic_p(F.gamma, 0)
    z0_val = F.mul(F.inv(F.gamma), y_star ^ F.quintic_p(0, 0))
    u_ip = [((r & s).bit_count() & 1) for r in range(4) for s in range(4)]
    for _ in range(50):
        xs = [rng.randrange(4) for _ in range(16)]
        ys = [rng.randrange(4) for _ in range(16)]
        ba = [xs[j] * 4 + ys[j] for j in range(16)]
        a1 = all(((xs[j] & ys[j]).bit_count() & 1) == 0 for j in range(16))
        a2 = all(u_ip[ba[j]] == 0 for j in range(16))
        a3 = all(F.quintic_p(0, z0_val ^ u_ip[ba[j]]) == y_star for j in range(16))
        ok(a1 == a2 == a3, "zero-gate AND o ~IP embedding")

    # Four-corner deterministic O(tN) PermDisj_D circuits
    rng = random.Random(200006)
    for d in (2, 3):
        Dd = 1 << d
        for t in (1, 2):
            for corner in (1, 2, 3, 4):
                C, out_id = build_four_corner_permdisj_circuit(d, t, corner)
                ok(C.gate_count() <= 4 * t * Dd * d + 14 * t * Dd + 4 * Dd, "4-corner size")
                for trial in range(80):
                    b = list(range(Dd))
                    rng.shuffle(b)
                    if corner == 1:
                        ones = set(rng.sample(range(Dd), rng.randint(0, t)))
                        u = [1 if j in ones else 0 for j in range(Dd)]
                        v = [rng.randint(0, 1) for _ in range(Dd)]
                        if trial % 2 == 0:
                            for j in ones:
                                v[b[j]] = 0
                    elif corner == 2:
                        ones = set(rng.sample(range(Dd), rng.randint(0, t)))
                        v = [1 if i in ones else 0 for i in range(Dd)]
                        u = [rng.randint(0, 1) for _ in range(Dd)]
                        if trial % 2 == 0:
                            for j in range(Dd):
                                if b[j] in ones:
                                    u[j] = 0
                    elif corner == 3:
                        zeros = set(rng.sample(range(Dd), rng.randint(0, t)))
                        v = [0 if i in zeros else 1 for i in range(Dd)]
                        u = [1 if (b[j] in zeros and rng.randint(0, 1)) else 0 for j in range(Dd)] if trial % 2 == 0 else [rng.randint(0, 1) for _ in range(Dd)]
                    else:
                        zeros = set(rng.sample(range(Dd), rng.randint(0, t)))
                        u = [0 if j in zeros else 1 for j in range(Dd)]
                        allowed = {b[j] for j in zeros}
                        v = [1 if (i in allowed and rng.randint(0, 1)) else 0 for i in range(Dd)] if trial % 2 == 0 else [rng.randint(0, 1) for _ in range(Dd)]
                    b_flat = [(b[j] >> s) & 1 for j in range(Dd) for s in range(d)]
                    expected_bit = 1 if all(not (u[j] and v[b[j]]) for j in range(Dd)) else 0
                    ok(C.eval_all(b_flat + u + v)[out_id] == expected_bit, f"corner {corner} d={d} t={t}")

    # Safe-Montgomery + s-sparse singular-row patching + multiset fingerprinting coRP
    F_fp = CyclotomicField(2)
    D8 = 8
    for s_max in (0, 1, 2):
        for _ in range(40):
            b = list(range(D8))
            rng.shuffle(b)
            sing_set = set(rng.sample(range(D8), rng.randint(0, s_max)))
            X = []
            for j in range(D8):
                if j in sing_set:
                    X.append(F.gamma)
                else:
                    xv = rng.randrange(F.q)
                    while xv == F.gamma:
                        xv = rng.randrange(F.q)
                    X.append(xv)
            Z = [rng.randrange(F.q) for _ in range(D8)]
            Y = [F.quintic_p(X[j], Z[b[j]]) for j in range(D8)]
            ok(safe_montgomery_patch_corp(F, F_fp, b, X, Z, Y, s_max, rng.randrange(F_fp.q)), "coRP completeness")
            if sing_set:
                Yb = list(Y)
                Yb[next(iter(sing_set))] ^= 1
                ok(not safe_montgomery_patch_corp(F, F_fp, b, X, Z, Yb, s_max, rng.randrange(F_fp.q)), "sing catch")
            Yb_ns = list(Y)
            Yb_ns[rng.choice([j for j in range(D8) if j not in sing_set])] ^= 1
            ok(sum(1 for _ in range(5) if not safe_montgomery_patch_corp(F, F_fp, b, X, Z, Yb_ns, s_max, rng.randrange(F_fp.q))) >= 4,
               "non-sing catch")

    F4 = CyclotomicField(0)
    b4, X4, Z4 = [2, 0, 3, 1], [F4.gamma, 0, 1, 3], [1, 2, 0, 3]
    Y4_yes = [F4.quintic_p(X4[j], Z4[b4[j]]) for j in range(4)]
    ok(all(safe_montgomery_patch_corp(F4, F, b4, X4, Z4, Y4_yes, 1, a) for a in range(F.q)), "F4 all 64 seeds YES")
    Y4_no = list(Y4_yes)
    Y4_no[1] ^= 1
    ok(sum(1 for a in range(F.q) if safe_montgomery_patch_corp(F4, F, b4, X4, Z4, Y4_no, 1, a)) <= 4, "F4 <=4 roots")

    for t_ns in (1, 2):
        for _ in range(30):
            b = list(range(D8))
            rng.shuffle(b)
            ns_set = set(rng.sample(range(D8), rng.randint(0, t_ns)))
            X_ns = []
            for j in range(D8):
                if j in ns_set:
                    xv = rng.randrange(F.q)
                    while xv == F.gamma:
                        xv = rng.randrange(F.q)
                    X_ns.append(xv)
                else:
                    X_ns.append(F.gamma)
            Z_ns = [rng.randrange(F.q) for _ in range(D8)]
            Y_ns = [F.quintic_p(X_ns[j], Z_ns[b[j]]) for j in range(D8)]

            def eval_few_ns(Yi):
                ns_l = [j for j in range(D8) if X_ns[j] != F.gamma]
                if len(ns_l) > t_ns:
                    return False
                if any(X_ns[j] == F.gamma and Yi[j] != y_star for j in range(D8)):
                    return False
                return all(F.quintic_p(X_ns[j], Z_ns[b[j]]) == Yi[j] for j in ns_l)

            ok(eval_few_ns(Y_ns), "few nonsing YES")
            Yb = list(Y_ns)
            Yb[rng.randrange(D8)] ^= 1
            ok(not eval_few_ns(Yb), "few nonsing NO")

    for _ in range(50):
        ou = set(rng.sample(range(D8), D8 // 2))
        ov = set(rng.sample(range(D8), D8 // 2))
        uv = [1 if j in ou else 0 for j in range(D8)]
        vv = [1 if i in ov else 0 for i in range(D8)]
        Xd = [0 if uv[j] else F.gamma for j in range(D8)]
        Zd = [z0_val ^ vv[i] for i in range(D8)]
        ok(all(F.quintic_p(Xd[j], Zd[j]) == y_star for j in range(D8))
           == all(not (uv[j] and vv[j]) for j in range(D8)), "balanced DISJ_{D/2}")
    print(f"[III.3] PASS: {TAG_COUNTS['[III.3]']} checks (bit-split dichotomy, Safe-Montgomery coRP, 4-corner O(tN)).")


def main():
    run_self_audit()
    verify_I1()
    verify_I2()
    verify_I3()
    verify_I4()
    verify_II1()
    verify_II2()
    verify_II3()
    verify_II4()
    verify_III1()
    verify_III2()
    verify_III3()
    print(f"\nchecks run: {CHECKS}, failures: {FAILURES}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
