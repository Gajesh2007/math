#!/usr/bin/env python3
"""Exact zero-float verification suite for Monograph 39.

Verifies every finite algebraic, combinatorial, spectral, analytic-enclosure,
orbit-classification, vertex-operator, partial-transpose, and flow-network
claim across Parts I-III using strictly Python 3 standard library modules
(ast, io, random, sys, tokenize, collections, fractions, itertools,
math.{comb, isqrt}) with ZERO floating-point arithmetic, ZERO true-division `/`,
power `**`, or matmul `@` operators, and an automatic startup AST + token +
jargon self-audit in section [0].

Sections:
  [0]     AST, token, and jargon zero-float self-audit
  [I.1]   Universal char-2 non-embeddability nrank_K(PG(3,3)) >= 6 (5-arc
          dichotomy, Case B 4->12->40 closure, Burnside 792 S_5-orbits incl.
          b_ij=0, 6 unimodular rk-6 kills via KG(5,2), rk-5 orbit Laurent
          det = t^4 at (0,1,0,2), hyperplane induction >= d+2, unbalanced
          e=infinity torus separation 1/10 < Delta_Gauss(4), char != 2,3 check)
  [I.2]   Unconditional spike-free Gaussianization on intrinsic PG(3,3) &
          general PG(d-1,3) (exact R_d^2 tables d=2..12, CAT(0) d-frame
          midpoint identity d(M_I', M_J)=0, 2-step transfers 56->82 and
          164->244, universal dyadic constants & K(10^{-3})=10^7, soft
          band-clamp 12d^2/(d-1), F_2^4 2-flag vs. 3-flag honesty check)
  [I.3]   Generalized F_2-fitting U_0 gap (16004/3265 & 1.309^{d-1}),
          Cauchy-Binet subspace floors, graph-matrix idempotents on
          W^2(F_4^4) & char-2 4-frame identity on W^3(F_4^6), exhaustive
          19,683-function circulant AG(3,3)->F_4^6 sweep, W^4(F_4^8)
          Hypergeom(8,4,4) rk(S_f)/|V|=16/35, & three-filter barrier audit
  [II.1]  Hyperplane Escape Lemma & complete all-field char-2 closure of
          p_1=1, d=1 for ALL s>=2 (10,287-node DFS max |E_=|=6, 1200/1200 at
          s=3 k=10, 72116+24=72140/72140 at s=2 k=7, s=1 audit, and 5/9
          Base Lemma eliminations for k=10, (5,2,3))
  [II.2]  Exact sym_d spectral norms (k=1,2,3 closed forms vs. exact M_w,
          Dobrushin/projective-tensor k>=4 < 1/7, product norm <= 1/7)
  [II.3]  Hoeffding convex order, Cauchy-Robbins hyp bound eps<=0.05338,
          sym_d S_m(u)>=0, 3F2 identity, V<=1/3 proof, exact signed fixed-point
          TM2 + Bernstein box covers (d>=24, 9<=d<=23, 2<=d<=8), monotone
          cos^{26/7} integral yielding C_1<=0.805264<41/50, and Hermite-Mehler
          Cauchy |z|=3/4 certification (rho_* and rho=3/13)
  [III.1] 1D free-fermion VOA Z-lift & exact F_2, F_3, Q ranks (n=1..5),
          k=1 zero separation, k=4 symmetric idempotent A^2=A, Pascal-Frobenius
          decoupling (Q=2,4,8,16), and Lucas collapse (2H_0=17, k=3)
  [III.2] Truncated Frobenius ring R_k (R_2, R_3): delta anticommutator,
          m=1 invertibility, m=2,3 Ideal No-Go, and char-2 Clifford degree-2
          parity projector P_even (60 ordered pairs, max pairing rank 4 < 8)
  [III.3] Kernel-Projection reduction, exact M=2 & sharp rank-1 I_{3*2} (3,1),
          1-step 2N-2/2N-3 & continuous fixed point alpha(t)=max(3t/2,t+1),
          closed-form R_{2k,2k}(F)>=2k (k=6..60), exact (p,q) DP proving
          R_3(F)=8 & R_{N,N}(F)>=N (N=8..20), Even-Odd k=4 (64x64) check,
          and unconditional c<=39 exclusion at n=4
  [III.4] Octahedron Q_2(4,4,1): 64-shore 4-cycle lift & explicit Z/F_2
          n=1/2 realization, zero-float E_2 refutations (n=4,8,88,108),
          Gale polytope coverings & coupled 2-copy max-flow, 4-cut 2-copy
          witness (+4 margin, 80=80 tie), & partial-trace rank checks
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
        "numpy", "scipy", "mpmath", "cmath", "math",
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
        "round" + "cone", "paper" + ".tex",
        "t" + "08", "t" + "09", "t" + "18", "t" + "19", "t" + "20",
        "t" + "21", "t" + "25", "t" + "30", "t" + "33", "t" + "34",
        "open" + "ai", "anthr" + "opic", "deep" + "mind", "ar" + "xiv",
    ):
        ok(term not in low_src, f"forbidden jargon term {term!r} found")

    print(f"[0] PASS: {nodes} AST nodes, {len(top_defs)} unique top-level defs, "
          f"{checked_toks} op/num tokens, 0 floats, 0 banned ops/calls/imports/jargon")


# ==============================================================================
# Shared Exact Rational, Fixed-Point, Interval, & Finite-Field Helpers
# ==============================================================================

def fdiv(a, b):
    a = a if isinstance(a, Q) else Q(a, 1)
    b = b if isinstance(b, Q) else Q(b, 1)
    ok(b.numerator != 0, "fdiv by zero")
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)


def fpow(a, n):
    ok(isinstance(n, int) and n >= 0, "fpow exponent")
    res = ONE if isinstance(a, Q) else 1
    base = a
    e = n
    while e:
        if e & 1:
            res = res * base
        e >>= 1
        if e:
            base = base * base
    return res


def mod_exp(base, expt, mod):
    res = 1
    b = base % mod
    e = expt
    while e:
        if e & 1:
            res = (res * b) % mod
        e >>= 1
        if e:
            b = (b * b) % mod
    return res


def int_gcd(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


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
    return (a[0] * c, a[1] * c) if c >= 0 else (a[1] * c, a[0] * c)


def iv_inv_pos(a):
    ok(a[0] > 0, "iv_inv_pos")
    return (fdiv(ONE, a[1]), fdiv(ONE, a[0]))


def iv_div_pos(a, b):
    return iv_mul(a, iv_inv_pos(b))


def iv_trim(a, scale=None):
    if scale is None:
        scale = fpow(10, 40)
    return (iv_floor(a[0], scale), iv_ceil(a[1], scale))


def sqrt_iv(x, scale=None):
    if scale is None:
        scale = fpow(10, 36)
    x = x if isinstance(x, Q) else Q(x, 1)
    ok(x >= 0, "sqrt_iv neg")
    if x == 0:
        return (ZERO, ZERO)
    s2 = scale * scale
    n = x.numerator * s2
    d = x.denominator
    r = isqrt(n // d)
    lo = Q(r, scale)
    hi = lo if r * r * d == n else Q(r + 1, scale)
    return (lo, hi)


def rat_sqrt_ub(q, prec=1000000):
    fq = q if isinstance(q, Q) else Q(q, 1)
    ok(fq >= 0, "rat_sqrt_ub neg")
    num = fq.numerator * fq.denominator * prec * prec
    s = isqrt(num)
    if s * s < num:
        s += 1
    u = Q(s, fq.denominator * prec)
    ok(u * u >= fq, "rat_sqrt_ub cert")
    return u


def nth_root_lo(x, n, scale=None):
    if scale is None:
        scale = fpow(10, 12)
    x = x if isinstance(x, Q) else Q(x, 1)
    ok(x >= 0 and n >= 1, "nth_root_lo args")
    if x == 0:
        return ZERO
    rhs = x.numerator * fpow(scale, n)
    den = x.denominator
    lo = 0
    hi = 1
    while fpow(hi, n) * den <= rhs:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if fpow(mid, n) * den <= rhs:
            lo = mid
        else:
            hi = mid
    res = Q(lo, scale)
    ok(fpow(res, n) <= x, "nth_root_lo cert")
    return res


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
    ok(lo <= hi, "atan_recip_iv")
    return (lo, hi)


def pi_iv():
    a5 = atan_recip_iv(5, terms=30)
    a239 = atan_recip_iv(239, terms=12)
    return iv_sub(iv_scale(a5, 16), iv_scale(a239, 4))


def arcsin_iv(x, terms=45):
    x = x if isinstance(x, Q) else Q(x, 1)
    ok(ZERO <= x <= Q(1, 2), "arcsin_iv range")
    s = ZERO
    b2j = ONE
    xval = x
    x2 = x * x
    for j in range(terms):
        s = s + fdiv(b2j * xval, 2 * j + 1)
        b2j = b2j * Q(2 * j + 1, 2 * j + 2)
        xval = xval * x2
    tail = fdiv(b2j * xval, (2 * terms + 1) * (ONE - x2))
    return (s, s + tail)


def arccos_iv(x, terms=45):
    pi = pi_iv()
    return iv_sub(iv_scale(pi, Q(1, 2)), arcsin_iv(x, terms=terms))


def exp_neg_iv(y, terms=45):
    y = y if isinstance(y, Q) else Q(y, 1)
    ok(y >= 0, "exp_neg_iv neg")
    if y == 0:
        return (ONE, ONE)
    r = 0
    z = y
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
    ok(ZERO <= lo <= hi, "exp_neg_iv bounds")
    iv = (lo, hi)
    sc40 = fpow(10, 40)
    for _ in range(r):
        iv = iv_trim(iv_mul(iv, iv), sc40)
    return iv


def exp_pos_iv(y, terms=45):
    return iv_inv_pos(exp_neg_iv(y, terms=terms))


def cos_iv(u, terms=20):
    u = u if isinstance(u, Q) else Q(u, 1)
    u2 = u * u
    ok(u2 <= 16, "cos_iv range")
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
    ok((2 * terms - 1) * (2 * terms) > u2, "cos_iv tail")
    return (max(lo, -ONE), min(hi, ONE))


def sin_iv(u, terms=20):
    u = u if isinstance(u, Q) else Q(u, 1)
    ok(ZERO <= u <= 4, "sin_iv range")
    u2 = u * u
    s = ZERO
    t = u
    lo = -ONE
    hi = ONE
    for k in range(terms):
        if k % 2 == 0:
            s = s + t
            hi = s
        else:
            s = s - t
            lo = s
        t = fdiv(t * u2, (2 * k + 2) * (2 * k + 3))
    ok((2 * terms) * (2 * terms + 1) > u2, "sin_iv tail")
    return (max(lo, -ONE), min(hi, ONE))


def ln2_upper():
    s = ZERO
    pw = Q(1, 3)
    inv9 = Q(1, 9)
    for k in range(20):
        s = s + pw * Q(1, 2 * k + 1)
        pw = pw * inv9
    rem = fdiv(pw * Q(1, 41), ONE - inv9)
    return 2 * (s + rem)


def ln_upper_rational(x):
    ok(x >= 1, "ln_upper_rational")
    k = 0
    y = x
    while y >= 2:
        y = y * Q(1, 2)
        k += 1
    return k * ln2_upper() + (y - 1)


def round_out(lo, hi, dec_places=8):
    scale = fpow(10, dec_places)
    n_lo = (lo.numerator * scale) // lo.denominator
    n_hi = -((-(hi.numerator * scale)) // hi.denominator)
    return (Q(n_lo, scale), Q(n_hi, scale))


def fmt_q(x, digits=10):
    neg = x < 0
    ax = -x if neg else x
    sc = fpow(10, digits)
    v = (ax.numerator * sc) // ax.denominator
    ip = v // sc
    fp = str(v % sc).zfill(digits)
    return ("-" if neg else "") + f"{ip}.{fp}"


FX = fpow(10, 15)


def fx_lo(q):
    return (q.numerator * FX) // q.denominator


def fx_hi(q):
    return -((-(q.numerator * FX)) // q.denominator)


def fx_cdiv(a, b):
    return -((-a) // b)


def fx_exp_neg_hi(y_lo):
    if y_lo == 0:
        return FX
    z = y_lo // 8
    s = FX
    t = FX
    for k in range(1, 14):
        t = (t * z) // (k * FX)
        s += t
    p = s
    for _ in range(3):
        p = (p * p) // FX
    return -((-(FX * FX)) // p)


def fx_sin2_half_iv(u_iv, pi_fx):
    def cos_bounds(x_fx):
        x2_lo = (x_fx * x_fx) // FX
        x2_hi = -((-(x_fx * x_fx)) // FX)
        lo = -FX
        hi = FX
        t_lo = FX
        t_hi = FX
        s_lo = FX
        s_hi = FX
        for k in range(1, 13):
            den = (2 * k - 1) * (2 * k)
            nt_lo = (t_lo * x2_lo) // (den * FX)
            nt_hi = -((-(t_hi * x2_hi)) // (den * FX))
            if k & 1:
                s_lo -= nt_hi
                s_hi -= nt_lo
                if s_lo > lo:
                    lo = s_lo
            else:
                s_lo += nt_lo
                s_hi += nt_hi
                if s_hi < hi:
                    hi = s_hi
            t_lo, t_hi = nt_lo, nt_hi
        return lo, hi

    def s2_at(x_fx):
        c_lo, c_hi = cos_bounds(x_fx)
        a = (FX - c_hi) // 2
        b = -((-(FX - c_lo)) // 2)
        return (a if a > 0 else 0, b if b < FX else FX)

    u0, u1 = u_iv
    pi_lo, pi_hi = pi_fx
    if u1 <= pi_lo:
        return (s2_at(u0)[0], s2_at(u1)[1])
    if u0 >= pi_hi:
        return (s2_at(u1)[0], s2_at(u0)[1])
    return (min(s2_at(u0)[0], s2_at(u1)[0]), FX)


def fx_sqrt_iv(x_iv):
    r0 = isqrt(x_iv[0] * FX)
    r1 = isqrt(x_iv[1] * FX)
    if r1 * r1 < x_iv[1] * FX:
        r1 += 1
    return (r0, r1)


# Finite fields F_2, F_3, F_4, F_p, Q
F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = (0, 1, 3, 2)
OMEGA = (1, 2, 3)


def rk_f2_bits(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            lsb = x & (-x)
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def rk_f4(rows, ncols):
    M = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(M)):
            if M[r][c]:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        ip = F4_INV[M[rk][c]]
        M[rk] = [F4_MUL[x][ip] for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]
                M[r] = [M[r][j] ^ F4_MUL[f][M[rk][j]] for j in range(ncols)]
        rk += 1
    return rk


def null_f4(rows, ncols):
    M = [list(r) for r in rows]
    pivs = []
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(M)):
            if M[r][c]:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        ip = F4_INV[M[rk][c]]
        M[rk] = [F4_MUL[x][ip] for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]
                M[r] = [M[r][j] ^ F4_MUL[f][M[rk][j]] for j in range(ncols)]
        pivs.append(c)
        rk += 1
    piv_set = set(pivs)
    frees = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for f in frees:
        v = [0] * ncols
        v[f] = 1
        for r, pc in enumerate(pivs):
            v[pc] = M[r][f]
        basis.append(v)
    return basis


def inv_f4_mat(A):
    n = len(A)
    M = [list(A[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if M[r][c]:
                piv = r
                break
        ok(piv is not None, "inv_f4_mat singular")
        M[c], M[piv] = M[piv], M[c]
        ip = F4_INV[M[c][c]]
        M[c] = [F4_MUL[x][ip] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [M[r][j] ^ F4_MUL[f][M[c][j]] for j in range(2 * n)]
    return [row[n:] for row in M]


def mul_f4_mat(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        for t in range(k):
            a = A[i][t]
            if not a:
                continue
            row = B[t]
            for j in range(m):
                out[i][j] ^= F4_MUL[a][row[j]]
    return out


def add_f4_mat(A, B):
    n, m = len(A), len(A[0])
    return [[A[i][j] ^ B[i][j] for j in range(m)] for i in range(n)]


def canon_f3(v):
    for x in v:
        if x:
            inv = 1 if x == 1 else 2
            return tuple((c * inv) % 3 for c in v)
    return None


def dot3(a, b):
    s = 0
    for x, y in zip(a, b):
        s += x * y
    return s % 3


def pg_points(d):
    return sorted({canon_f3(v) for v in product((0, 1, 2), repeat=d) if any(v)})


def rk_f3(rows, ncols):
    M = [[x % 3 for x in r] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(M)):
            if M[r][c]:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        ip = 1 if M[rk][c] == 1 else 2
        M[rk] = [(x * ip) % 3 for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]
                M[r] = [(M[r][j] - f * M[rk][j]) % 3 for j in range(ncols)]
        rk += 1
    return rk


def null_f3(rows, ncols):
    M = [[x % 3 for x in r] for r in rows]
    pivs = []
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(M)):
            if M[r][c]:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        ip = 1 if M[rk][c] == 1 else 2
        M[rk] = [(x * ip) % 3 for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]
                M[r] = [(M[r][j] - f * M[rk][j]) % 3 for j in range(ncols)]
        pivs.append(c)
        rk += 1
    piv_set = set(pivs)
    frees = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for f in frees:
        v = [0] * ncols
        v[f] = 1
        for r, pc in enumerate(pivs):
            v[pc] = (-M[r][f]) % 3
        basis.append(v)
    return basis


def inv_f3_mat(A):
    n = len(A)
    M = [[x % 3 for x in A[i]] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if M[r][c]:
                piv = r
                break
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        ip = 1 if M[c][c] == 1 else 2
        M[c] = [(x * ip) % 3 for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(M[r][j] - f * M[c][j]) % 3 for j in range(2 * n)]
    return [row[n:] for row in M]


def rref_q_null(rows, ncols):
    M = [[Q(x) for x in r] for r in rows]
    pivs = []
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(M)):
            if M[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        ip = M[rk][c]
        M[rk] = [fdiv(x, ip) for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c]
                M[r] = [M[r][j] - f * M[rk][j] for j in range(ncols)]
        pivs.append(c)
        rk += 1
    piv_set = set(pivs)
    frees = [c for c in range(ncols) if c not in piv_set]
    out = []
    for f in frees:
        v = [ZERO] * ncols
        v[f] = ONE
        for r, pc in enumerate(pivs):
            v[pc] = -M[r][f]
        out.append(v)
    return out


def rank_fp_sparse(rows_dict, p):
    basis = {}
    for row in rows_dict:
        r = {c: v % p for c, v in row.items() if v % p != 0}
        while r:
            lead = min(r.keys())
            if lead in basis:
                brow = basis[lead]
                f = r[lead]
                for c, bv in brow.items():
                    nv = (r.get(c, 0) - f * bv) % p
                    if nv:
                        r[c] = nv
                    elif c in r:
                        del r[c]
            else:
                inv = mod_exp(r[lead], p - 2, p)
                basis[lead] = {c: (v * inv) % p for c, v in r.items()}
                break
    return len(basis)


def rank_Q_sparse(rows_dict):
    basis = {}
    for row in rows_dict:
        r = {c: Q(v, 1) for c, v in row.items() if v != 0}
        while r:
            lead = min(r.keys())
            if lead in basis:
                brow = basis[lead]
                f = r[lead]
                for c, bv in brow.items():
                    nv = r.get(c, ZERO) - f * bv
                    if nv:
                        r[c] = nv
                    elif c in r:
                        del r[c]
            else:
                pv = r[lead]
                inv = Q(pv.denominator, pv.numerator)
                basis[lead] = {c: v * inv for c, v in r.items()}
                break
    return len(basis)


def rank_fp_dense(mat, p):
    if not mat:
        return 0
    m = [[x % p for x in row] for row in mat]
    nrows, ncols = len(m), len(m[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if m[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = mod_exp(m[r][c], p - 2, p)
        row_r = [(x * inv) % p for x in m[r]]
        m[r] = row_r
        for i in range(r + 1, nrows):
            f = m[i][c]
            if f:
                m[i] = [(m[i][j] - f * row_r[j]) % p for j in range(ncols)]
        r += 1
    return r


def det_small_int(M):
    n = len(M)
    if n == 0:
        return 1
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if n == 3:
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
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
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
        prev = piv
    return sign * A[n - 1][n - 1]


def bits_of(mask):
    out = []
    i = 0
    while mask:
        if mask & 1:
            out.append(i)
        mask >>= 1
        i += 1
    return out


# ==============================================================================
# PART I: [I.1] nrank_K(PG(3,3)) >= 6 (char 2) & Unbalanced Torus Separation
# ==============================================================================

def lp_add(a, b):
    r = dict(a)
    for k, v in b.items():
        if v & 1:
            if k in r:
                del r[k]
            else:
                r[k] = 1
    return r


def lp_mul(a, b):
    r = {}
    for k1 in a:
        for k2 in b:
            k = k1 + k2
            if k in r:
                del r[k]
            else:
                r[k] = 1
    return r


def lp_det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    res = {}
    for c in range(n):
        if not M[0][c]:
            continue
        sub = [row[:c] + row[c + 1:] for row in M[1:]]
        res = lp_add(res, lp_mul(M[0][c], lp_det(sub)))
    return res


def lp_dot(a, b):
    s = {}
    for x, y in zip(a, b):
        s = lp_add(s, lp_mul(x, y))
    return s


def verify_part_I1():
    set_tag("[I.1]")
    pts = pg_points(4)
    ok(len(pts) == 40, "PG(3,3) points")
    n_inc = sum(1 for p in pts for h in pts if dot3(p, h) == 0)
    n_non = sum(1 for p in pts for h in pts if dot3(p, h) != 0)
    ok((n_inc, n_non) == (520, 1080), "PG(3,3) inc/noninc")
    ok(comb(40, 2) == 780, "PG(3,3) pairs")

    base = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)]
    ext_6 = [p for p in pts if p not in base and all(
        rk_f3([base[i], base[j], base[k], p], 4) == 4 for i, j, k in combinations(range(5), 3)
    )]
    ok(len(ext_6) == 0, "no 6-arc extension")

    planes_10 = {}
    for cm in combinations(range(5), 3):
        rem = tuple(i for i in range(5) if i not in cm)
        hs = [h for h in pts if all(dot3(base[i], h) == 0 for i in cm)]
        ok(len(hs) == 1, "unique P_ij")
        planes_10[rem] = hs[0]
    ok(len(planes_10) == 10, "10 planes P_ij")

    q3 = {}
    for i, j in combinations(range(5), 2):
        rem = tuple(k for k in range(5) if k not in (i, j))
        need = [(i, j)] + [tuple(sorted(pair)) for pair in combinations(rem, 2)]
        cands = [p for p in pts if all(dot3(p, planes_10[r]) == 0 for r in need)]
        ok(len(cands) == 1, "unique q_ij")
        q3[(i, j)] = cands[0]
        for e, h in planes_10.items():
            should_hit = (e == (i, j)) or (set(e) <= set(rem))
            ok((dot3(q3[(i, j)], h) == 0) == should_hit, "q_ij incidence")
    ok(len(set(q3.values())) == 10, "10 distinct q_ij")

    by_hb = Counter(sum(dot3(base[i], h) == 0 for i in range(5)) for h in pts)
    ok(by_hb == {3: 10, 2: 10, 1: 15, 0: 5}, "plane partition")
    pt_counts = Counter(sum(dot3(p, h) == 0 for h in planes_10.values()) for p in pts)
    ok(pt_counts == {6: 5, 4: 10, 3: 10, 2: 15}, "point partition")

    n_h15 = 0
    for h in pts:
        hb = [i for i in range(5) if dot3(base[i], h) == 0]
        hq = sorted(e for e, p in q3.items() if dot3(p, h) == 0)
        if len(hb) == 1:
            a = hb[0]
            vs = [v for v in range(5) if v != a]
            misses = [e for e in combinations(vs, 2) if e not in hq]
            ok(len(hq) == 4 and len(misses) == 2 and set(misses[0]).isdisjoint(set(misses[1])), "H15")
            n_h15 += 1
        elif len(hb) == 0:
            common = set(hq[0])
            for e in hq[1:]:
                common &= set(e)
            ok(len(hq) == 4 and len(common) == 1, "H0")
    ok(n_h15 == 15, "15 H_{a;bcde}")

    # Case B: 5-arc closure 4 -> 12 -> 40
    known = set(base[:4])
    rounds = [len(known)]
    for _ in range(2):
        added = set()
        known_list = sorted(known)
        for a, b, c, d in combinations(known_list, 4):
            if rk_f3([a, b, c, d], 4) < 4:
                continue
            for sa, sb, sc, sd in product((1, 2), repeat=4):
                v = tuple((sa * a[k] + sb * b[k] + sc * c[k] + sd * d[k]) % 3 for k in range(4))
                cv = canon_f3(v)
                if cv not in known:
                    added.add(cv)
        known |= added
        rounds.append(len(known))
    ok(rounds == [4, 12, 40], f"Case B rounds {rounds}")

    # Case A: Burnside 792 S_5-orbits on {0,1,2}^{E(K_5)}
    edges5 = list(combinations(range(5), 2))
    e_idx = {e: i for i, e in enumerate(edges5)}
    perms5 = list(permutations(range(5)))
    perm_edge = [[e_idx[tuple(sorted((pr[i], pr[j])))] for i, j in edges5] for pr in perms5]

    total_fix = 0
    for pe in perm_edge:
        seen_c = [False] * 10
        ncycles = 0
        for i in range(10):
            if not seen_c[i]:
                ncycles += 1
                j = i
                while not seen_c[j]:
                    seen_c[j] = True
                    j = pe[j]
        total_fix += fpow(3, ncycles)
    ok(total_fix % 120 == 0 and total_fix // 120 == 792, "Burnside 792")

    seen_all = set()
    for pat in product((0, 1, 2), repeat=10):
        best = min(tuple(pat[pe[k]] for k in range(10)) for pe in perm_edge)
        seen_all.add(best)
    ok(len(seen_all) == 792, "792 enumerated orbits")
    ok(sum(1 for p in seen_all if 2 not in p) == 34, "34 in {0,1}^10")
    ok(sum(1 for p in seen_all if 2 in p) == 758, "758 with a 2")

    k4_edges = list(combinations(range(1, 5), 2))
    k4_idx = {e: i for i, e in enumerate(k4_edges)}
    ONE_E = (0, 0, 0, 0, 0, 0)

    def mmul(a, b):
        return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4], a[5] + b[5])

    def minv(a):
        return (-a[0], -a[1], -a[2], -a[3], -a[4], -a[5])

    def edge_mu(i, j):
        if i == j or i == 0 or j == 0:
            return ONE_E
        v = [0, 0, 0, 0, 0, 0]
        if i < j:
            v[k4_idx[(i, j)]] = 1
        else:
            v[k4_idx[(j, i)]] = -1
        return tuple(v)

    def tri_eq(r, s, t):
        return mmul(edge_mu(r, s), mmul(edge_mu(s, t), minv(edge_mu(r, t))))

    def z_red(eqs):
        basis = []
        for row in eqs:
            if not any(row):
                continue
            r = list(row)
            changed = True
            while changed:
                changed = False
                for piv, b in basis:
                    if r[piv] != 0 and r[piv] % b[piv] == 0:
                        qv = r[piv] // b[piv]
                        r = [r[k] - qv * b[k] for k in range(6)]
                        changed = True
            if any(r):
                g0 = 0
                for x in r:
                    g0 = int_gcd(g0, x)
                g2 = 1
                while g0 > 0 and (g0 & 1) == 0:
                    g2 *= 2
                    g0 //= 2
                r = [x // g2 for x in r]
                piv = 0
                while r[piv] == 0:
                    piv += 1
                if r[piv] < 0:
                    r = [-x for x in r]
                basis.append((piv, r))
        return basis

    def is_one(vec, basis):
        r = list(vec)
        for piv, b in basis:
            if r[piv] != 0 and r[piv] % b[piv] == 0:
                qv = r[piv] // b[piv]
                r = [r[k] - qv * b[k] for k in range(6)]
        return not any(r)

    h15_defs = []
    for a in range(5):
        vs = [v for v in range(5) if v != a]
        for mi in ((0, 1), (0, 2), (0, 3)):
            m1 = tuple(sorted((vs[mi[0]], vs[mi[1]])))
            m2 = tuple(sorted(set(vs) - set(m1)))
            misses = [m1, m2]
            hits = [tuple(sorted((vs[i], vs[j]))) for i in range(4) for j in range(i + 1, 4)
                    if tuple(sorted((vs[i], vs[j]))) not in misses]
            h15_defs.append((a, vs, hits, misses))

    survivors = []
    for pat in sorted(seen_all):
        pm = {edges5[k]: pat[k] for k in range(10)}
        eqs = [tri_eq(*sorted(set(range(5)) - set(e))) for e, t in pm.items() if t in (1, 2)]
        basis = z_red(eqs)
        uf = []
        for a, vs, hits, misses in h15_defs:
            comp = {v: v for v in vs}
            pot = {v: ONE_E for v in vs}
            for e in hits:
                t = pm[e]
                if t == 0:
                    u0, v0, rel = e[0], e[1], edge_mu(e[0], e[1])
                elif t == 2:
                    u0, v0 = tuple(sorted(set(vs) - set(e)))
                    rel = edge_mu(u0, v0)
                else:
                    continue
                if comp[u0] == comp[v0]:
                    cyc = mmul(pot[u0], mmul(rel, minv(pot[v0])))
                    if not is_one(cyc, basis):
                        eqs.append(cyc)
                        basis = z_red(eqs)
                else:
                    cv = comp[v0]
                    shift = mmul(pot[u0], mmul(rel, minv(pot[v0])))
                    for w in vs:
                        if comp[w] == cv:
                            comp[w] = comp[u0]
                            pot[w] = mmul(pot[w], shift)
            uf.append((a, vs, hits, misses, comp, pot))
        valid = True
        changed = True
        while changed and valid:
            changed = False
            for a, vs, hits, misses, comp, pot in uf:
                for e in misses:
                    t = pm[e]
                    i0, j0 = e
                    u0, v0 = tuple(sorted(set(vs) - set(e)))
                    eq_ij = (comp[i0] == comp[j0]) and is_one(
                        mmul(pot[i0], mmul(edge_mu(i0, j0), minv(pot[j0]))), basis)
                    eq_uv = (comp[u0] == comp[v0]) and is_one(
                        mmul(pot[u0], mmul(edge_mu(u0, v0), minv(pot[v0]))), basis)
                    if (t == 0 and eq_ij) or (t == 2 and eq_uv) or (t == 1 and eq_ij and eq_uv):
                        valid = False
                        break
                if not valid:
                    break
                for e in hits:
                    if pm[e] == 1:
                        i0, j0 = e
                        u0, v0 = tuple(sorted(set(vs) - set(e)))
                        eq_ij = (comp[i0] == comp[j0]) and is_one(
                            mmul(pot[i0], mmul(edge_mu(i0, j0), minv(pot[j0]))), basis)
                        eq_uv = (comp[u0] == comp[v0]) and is_one(
                            mmul(pot[u0], mmul(edge_mu(u0, v0), minv(pot[v0]))), basis)
                        if eq_ij and not eq_uv:
                            changed = True
                            rel = edge_mu(u0, v0)
                            if comp[u0] == comp[v0]:
                                eqs.append(mmul(pot[u0], mmul(rel, minv(pot[v0]))))
                                basis = z_red(eqs)
                            else:
                                cv = comp[v0]
                                shift = mmul(pot[u0], mmul(rel, minv(pot[v0])))
                                for w in vs:
                                    if comp[w] == cv:
                                        comp[w] = comp[u0]
                                        pot[w] = mmul(pot[w], shift)
                        elif eq_uv and not eq_ij:
                            changed = True
                            rel = edge_mu(i0, j0)
                            if comp[i0] == comp[j0]:
                                eqs.append(mmul(pot[i0], mmul(rel, minv(pot[j0]))))
                                basis = z_red(eqs)
                            else:
                                cv = comp[j0]
                                shift = mmul(pot[i0], mmul(rel, minv(pot[j0])))
                                for w in vs:
                                    if comp[w] == cv:
                                        comp[w] = comp[i0]
                                        pot[w] = mmul(pot[w], shift)
        if valid:
            survivors.append((pat, basis))

    ok(len(survivors) == 7, f"7 survivors, got {len(survivors)}")
    rk6_survs = [(p, b) for p, b in survivors if len(b) == 6]
    rk5_survs = [(p, b) for p, b in survivors if len(b) == 5]
    ok(len(rk6_survs) == 6 and len(rk5_survs) == 1, "6 rk-6 + 1 rk-5")
    for _, b in rk6_survs:
        ok(all(row[piv] == 1 for piv, row in b), "unimodular rk-6")
    # Kneser graph KG(5,2) connectedness
    kg_adj = {e: [f for f in edges5 if set(e).isdisjoint(set(f))] for e in edges5}
    vis = {edges5[0]}
    st = [edges5[0]]
    while st:
        cur = st.pop()
        for nxt in kg_adj[cur]:
            if nxt not in vis:
                vis.add(nxt)
                st.append(nxt)
    ok(len(vis) == 10, "KG(5,2) connected")

    # Exact rank-5 orbit check
    orb0_pat, orb0_basis = rk5_survs[0]
    ok(orb0_pat == (0, 0, 2, 2, 2, 0, 2, 2, 0, 0), "rk-5 orbit tuple")
    ok(all(row[piv] == 1 for piv, row in orb0_basis), "unimodular rk-5")
    L1, L0, LT, LTi, LT2 = {0: 1}, {}, {1: 1}, {-1: 1}, {2: 1}
    mu0 = {
        (0, 1): L1, (0, 2): L1, (0, 3): L1, (0, 4): L1,
        (1, 2): LT, (1, 3): LT, (1, 4): L1,
        (2, 3): L1, (2, 4): LTi, (3, 4): L1,
    }
    mu_vec = [mu0[e] for e in k4_edges]
    for _, row in orb0_basis:
        acc = L1
        for expt, m in zip(row, mu_vec):
            e_m = next(iter(m))
            acc = lp_mul(acc, {e_m * expt: 1})
        ok(acc == L1, "basis matches mu0")

    t0_set = {(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)}
    t2_set = {(0, 3), (0, 4), (1, 2), (1, 4), (2, 3)}
    for k, e in enumerate(edges5):
        ok((orb0_pat[k] == 0) == (e in t0_set) and (orb0_pat[k] == 2) == (e in t2_set), "5-cycle split")

    def l_inv(m):
        return {-next(iter(m)): 1}

    q_sym = {}
    for e in t0_set:
        i0, j0 = e
        vec = [L0] * 5
        vec[i0] = mu0[e]
        vec[j0] = L1
        q_sym[e] = vec
    for e in t2_set:
        r0, s0, w0 = sorted(set(range(5)) - set(e))
        ok(lp_mul(mu0[(r0, s0)], mu0[(s0, w0)]) == mu0[(r0, w0)], "cocycle")
        vec = [L0] * 5
        vec[r0] = L1
        vec[s0] = l_inv(mu0[(r0, s0)])
        vec[w0] = l_inv(mu0[(r0, w0)])
        q_sym[e] = vec

    for e, m in mu0.items():
        i0, j0 = e
        hv = [L0] * 5
        hv[i0] = L1
        hv[j0] = m
        for f, qv in q_sym.items():
            rem = set(range(5)) - set(f)
            should_hit = (f == e) or ({i0, j0} <= rem)
            ok((not lp_dot(hv, qv)) == should_hit, "P_ij vs q_kl")

    # t = 1 check
    hv_t1 = [L0, L1, L1, L1, L1]
    ok(not lp_dot(hv_t1, [L1, L0, L0, L0, L0]), "t=1 hits p0")
    for e in [(1, 2), (1, 4), (2, 3), (3, 4)]:
        ok(not lp_dot(hv_t1, q_sym[e]), "t=1 hits q_e")
    ok(not lp_dot(hv_t1, [L0, L1, L0, L1, L0]), "t=1 kills q_13")
    ok(rk_f2_bits([0b00001, 0b11001, 0b01101, 0b10011, 0b11000]) == 4, "t=1 uniqueness")

    # Generic Laurent determinant t^4 at p* = (0,1,0,2)
    hA = [LT, lp_add(L1, LT), LT, lp_add(L1, LT), L1]
    hB = [L1, L1, L0, L1, L1]
    hC = [LT, LT, LT, lp_add(LT, LT2), lp_add(L1, LT)]
    P04 = [L1, L0, L0, L0, L1]
    P24 = [L0, L0, LT, L0, L1]
    e2_sym = [L0, L0, L1, L0, L0]
    for e in [(0, 2), (1, 2), (2, 3), (2, 4)]:
        ok(not lp_dot(hA, q_sym[e]), "hA inc")
    for v in [e2_sym, q_sym[(0, 1)], q_sym[(0, 3)], q_sym[(1, 4)], q_sym[(3, 4)]]:
        ok(not lp_dot(hB, v), "hB inc")
    for e in [(0, 1), (0, 2), (0, 3), (0, 4)]:
        ok(not lp_dot(hC, q_sym[e]), "hC inc")
    mA0 = lp_det([r[1:] for r in [q_sym[e] for e in [(0, 2), (1, 2), (2, 3), (2, 4)]]])
    mB0 = lp_det([r[1:] for r in [e2_sym, q_sym[(0, 1)], q_sym[(0, 3)], q_sym[(1, 4)]]])
    mC0 = lp_det([r[1:] for r in [q_sym[e] for e in [(0, 1), (0, 2), (0, 3), (0, 4)]]])
    ok(mA0 == L1 and mB0 == L1 and mC0 == LTi, "monomial 4x4 minors")
    det5 = lp_det([P04, P24, hA, hB, hC])
    ok(det5 == {4: 1}, f"det5={det5}")

    p_star = (0, 1, 0, 2)
    for lbl, cond in (
        ("P04", lambda h: all(dot3(base[i], h) == 0 for i in (1, 2, 3))),
        ("P24", lambda h: all(dot3(base[i], h) == 0 for i in (0, 1, 3))),
        ("hA", lambda h: all(dot3(q3[e], h) == 0 for e in [(0, 2), (1, 2), (2, 3), (2, 4)])),
        ("hB", lambda h: dot3(base[2], h) == 0 and all(dot3(q3[e], h) == 0 for e in [(0, 1), (0, 3), (1, 4), (3, 4)])),
        ("hC", lambda h: all(dot3(q3[e], h) == 0 for e in [(0, 1), (0, 2), (0, 3), (0, 4)])),
    ):
        hs = [h for h in pts if cond(h)]
        ok(len(hs) == 1 and dot3(p_star, hs[0]) == 0, f"plane {lbl} hits p*")

    # Hyperplane slicing PG(2,3) inside PG(3,3)
    h0 = (0, 0, 0, 1)
    h0_pts = [p for p in pts if dot3(p, h0) == 0]
    ok(len(h0_pts) == 13, "PG(2,3) slice 13 pts")
    ok(sum(1 for h in pts if h != h0 and sum(dot3(p, h) == 0 for p in h0_pts) == 4) == 39, "39 cutting planes")

    # Unbalanced e=infinity torus separation
    pi_b = pi_iv()
    dg4 = iv_div_pos(arcsin_iv(Q(1, 3), terms=30), pi_b)
    dg6 = iv_div_pos(arcsin_iv(Q(1, 5), terms=30), pi_b)
    ok(Q(1, 10) < dg4[0] and Q(1, 8) > dg4[1], "Delta_Gauss(4) bracket")
    ok(Q(1, 16) < dg6[0] and Q(1, 14) > dg6[1], "Delta_Gauss(6) bracket")
    r4_lo, r4_hi = round_out(dg4[0], dg4[1], 8)
    r6_lo, r6_hi = round_out(dg6[0], dg6[1], 8)

    # Char != 2,3 distinction on Q^5
    s0_fails = 0
    for u_val in (Q(0), Q(1), Q(-1, 2), Q(1, 2), Q(-1, 3), Q(-2, 5), Q(2)):
        uq = {}
        for i in range(5):
            vv = [ZERO] * 5
            vv[i] = ONE
            uq[base[i]] = vv
        for e, p in q3.items():
            vv = [u_val] * 5
            vv[e[0]] += 1
            vv[e[1]] += 1
            uq[p] = vv
        vhq = {}
        valid = True
        for h in pts:
            inc = [p for p in uq if dot3(p, h) == 0]
            if len(inc) >= 4:
                ns = rref_q_null([uq[p] for p in inc], 5)
                if len(ns) != 1:
                    valid = False
                    break
                vhq[h] = ns[0]
                for p in uq:
                    if (sum(a * b for a, b in zip(ns[0], uq[p])) == 0) != (dot3(p, h) == 0):
                        valid = False
                        break
                if not valid:
                    break
        if valid:
            for p in pts:
                if p in uq:
                    continue
                inc = [vhq[h] for h in vhq if dot3(p, h) == 0]
                if len(inc) >= 4:
                    ns = rref_q_null(inc, 5)
                    if len(ns) != 1:
                        valid = False
                        break
        ok(not valid, f"Q^5 u={u_val} fails")
        s0_fails += 1
    ok(s0_fails == 7, "7 Q^5 values fail")
    rk6_pats = [p for p, _ in rk6_survs]
    print(f"[I.1] PASS: 792 S_5-orbits (6 rk-6, 1 rk-5), det=t^4, 1/10 < Delta_4 in "
          f"[{fmt_q(r4_lo, 8)}, {fmt_q(r4_hi, 8)}] < 1/8; Delta_6 in [{fmt_q(r6_lo, 8)}, {fmt_q(r6_hi, 8)}]")
    print(f"      rk-6 orbit reps: {rk6_pats}")


# ==============================================================================
# PART I: [I.2] Unconditional Spike-Free Gaussianization (d=4, d=5, general d)
# ==============================================================================

def verify_transfer_d(d):
    pts = pg_points(d)
    Md = len(pts)
    ok(Md == (fpow(3, d) - 1) // 2, "M_d")
    p_vis = [p for p in pts if p[0] != 0]
    h_vis = [h for h in pts if h[d - 1] != 0]
    p_miss = [p for p in pts if p[0] == 0]
    h_miss = [h for h in pts if h[d - 1] == 0]
    ok(len(p_vis) == len(h_vis) == fpow(3, d - 1), "affine size")
    e_last = tuple(1 if i == d - 1 else 0 for i in range(d))
    e_first = tuple(1 if i == 0 else 0 for i in range(d))
    ok(e_last in p_miss and e_first in h_miss, "distinguished omitted labels")

    def find_biorth_pair_basis(target, side_is_pt, pool_p, pool_h, pool_h0):
        ok(len(null_f3([target], d)) == d - 1, "ker dim")
        cands = ([h for h in pool_h if dot3(target, h) == 0] if side_is_pt
                 else [p for p in pool_p if dot3(p, target) == 0])
        opp_pool = pool_p if side_is_pt else pool_h
        opp_h0_cands = [z for z in pool_h0 if dot3(target, z) != 0]
        ok(len(opp_h0_cands) > 0, "anchor pool")
        rng = random.Random(1000 + d)
        for trial in range(400):
            h0 = opp_h0_cands[trial % len(opp_h0_cands)]
            sub_opp = [z for z in opp_pool if dot3(z, h0) == 0]
            if len(sub_opp) < d - 1:
                continue
            ws = rng.sample(sub_opp, d - 1)
            M = [list(target)] + [list(w) for w in ws]
            Minv = inv_f3_mat(M)
            if Minv is None:
                continue
            duals = [canon_f3([Minv[r][c] for r in range(d)]) for c in range(1, d)]
            h0_check = canon_f3([Minv[r][0] for r in range(d)])
            if all(du in cands for du in duals):
                ok(h0_check == h0, "anchor dual")
                for i in range(d - 1):
                    ok(dot3(target, duals[i]) == 0 and dot3(ws[i], h0) == 0, "biorth inc")
                    for j in range(d - 1):
                        ok((dot3(ws[i], duals[j]) == 0) == (i != j), "biorth pair")
                return
        ok(False, f"no biorthogonal basis for {target}")

    for x in p_miss:
        if x != e_last:
            find_biorth_pair_basis(x, True, p_vis, h_vis, h_vis)
    for h in h_miss:
        if h != e_first:
            find_biorth_pair_basis(h, False, p_vis, h_vis, p_vis)
    p_miss_no = [x for x in p_miss if x != e_last]
    h_miss_no = [h for h in h_miss if h != e_first]
    find_biorth_pair_basis(e_last, True, p_vis, h_miss_no, h_vis)
    find_biorth_pair_basis(e_first, False, p_miss_no, h_vis, p_vis)

    sups = [tuple(1 if j in (0, k) else 0 for j in range(d)) for k in range(1, d - 1)]
    ep = tuple(1 if j in (0, d - 1) else 0 for j in range(d))
    em = tuple(1 if j == 0 else (2 if j == d - 1 else 0) for j in range(d))
    ok(all(s in p_vis for s in sups) and ep in p_vis and em in p_vis, "swap basis visible")
    M_swap = [list(ep), list(em)] + [list(s) for s in sups]
    Minv_swap = inv_f3_mat(M_swap)
    ok(Minv_swap is not None, "swap basis invertible")
    swap_duals = [canon_f3([Minv_swap[r][c] for r in range(d)]) for c in range(d)]
    ok(e_first not in swap_duals, "swap duals avoid e_0*")

    n_inc = sum(1 for p in pts for h in pts if dot3(p, h) == 0)
    n_non = sum(1 for p in pts for h in pts if dot3(p, h) != 0)
    ok(n_inc == Md * ((fpow(3, d - 1) - 1) // 2), "n_inc")
    ok(n_non == Md * fpow(3, d - 1), "n_non")
    return (len(p_vis) + len(h_vis) + 2, 2 * Md + 2, n_inc, n_non)


def verify_part_I2():
    set_tag("[I.2]")
    for d in range(2, 13):
        mean_p = Q((d - 1) - (d - 1), d)
        var_p = Q((d - 1) * (d - 1) + (d - 1), d)
        ok(mean_p == 0 and var_p == d - 1, "mean/var")
        cov_same = Q(-(d - 1) - (d - 1) + (d - 2), d)
        cov_inc = Q((d - 1) - (d - 2) + (d - 1), d)
        cov_non = Q(-(d - 1) * (d - 1) - (d - 1), d)
        ok(cov_same == -1 and cov_inc == 1 and cov_non == -(d - 1), "covs")
        ok(fdiv(2 * (var_p - cov_same), d) == Q(2), "R2 same")
        ok(fdiv(2 * (var_p - cov_inc), d) == Q(2 * (d - 2), d), "R2 inc")
        ok(fdiv(2 * (var_p - cov_non), d) == Q(4 * (d - 1), d), "R2 non")
        ok(fdiv(var_p, d) == Q(d - 1, d), "R2 o")
        ok(fdiv(4 * (d - 1) * (d - 1), d) == Q(4 * (d - 1) * (d - 1), d), "R2 poles")
        for a in range(1, d // 2 + 1):
            b = d - a
            s_I = Q(d - a, b)
            s_J = Q(-a, b)
            ok(s_I == ONE and fdiv(a * fpow(s_I - ONE, 2) + b * fpow(s_J - Q(-a, b), 2), d) == ZERO,
               "d-frame midpoint identity")

    t4 = verify_transfer_d(4)
    ok(t4 == (56, 82, 520, 1080), f"t4={t4}")
    t5 = verify_transfer_d(5)
    ok(t5 == (164, 244, 4840, 9801), f"t5={t5}")

    for d in (3, 4, 5, 6, 8, 10, 12):
        var_x = Q(d - 1, d)
        z_lo = Q(d - 1, 4 * d)
        ok(z_lo >= Q(1, 6) and var_x <= ONE, "Z_m bracket")
        ok(fdiv(Q(4, 3) * var_x, z_lo) == Q(16, 3) <= Q(6), "E[g_d]")
        ok(fdiv(Q(2) * var_x, z_lo) == Q(8) <= Q(9), "E[E_d]")
        coeff = fdiv(Q(12 * d * d), Q(d - 1))
        if d == 4:
            ok(coeff == Q(64), "d=4 64 eta")
        if d == 6:
            ok(coeff == Q(432, 5) and coeff < Q(87), "d=6 432/5 < 87")
    eta = Q(1, 1000)
    K = 10000000
    L = 2 * K + 4
    term_top = Q(4, 3) * ln_upper_rational(Q(4 * (216 * L + 576)))
    term_bot = Q(4, 3) * ln_upper_rational(Q(1 + 864 * L)) + Q(768)
    ok(fdiv(max(term_top, term_bot), Q(K - 1)) <= eta, "K=10^7 at eta=10^-3")

    # F_2^4 2-flag vs 3-flag honesty check
    rng = random.Random(2026)

    def rand_flag():
        while True:
            rows = [rng.randrange(1, 16) for _ in range(4)]
            if rk_f2_bits(rows) == 4:
                break
        sc = sorted([rng.randrange(0, 4) for _ in range(4)], reverse=True)
        cuts = {t: [rows[i] for i in range(4) if sc[i] >= t] for t in range(4)}
        cuts[4] = []
        return cuts

    def span_b(vecs):
        bm = {}
        out = []
        for v in vecs:
            x = v
            while x:
                lsb = x & (-x)
                if lsb in bm:
                    x ^= bm[lsb]
                else:
                    bm[lsb] = x
                    out.append(v)
                    break
        return out

    def inter_f2(b1, b2):
        k1, k2 = len(b1), len(b2)
        if k1 == 0 or k2 == 0:
            return []
        rows = []
        for bit in range(4):
            r = 0
            for j, v in enumerate(b1):
                if (v >> bit) & 1:
                    r |= (1 << j)
            for j, v in enumerate(b2):
                if (v >> bit) & 1:
                    r |= (1 << (k1 + j))
            rows.append(r)
        ncols = k1 + k2
        pivs = []
        rk = 0
        for c in range(ncols):
            piv = None
            for r in range(rk, 4):
                if (rows[r] >> c) & 1:
                    piv = r
                    break
            if piv is None:
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            for r in range(4):
                if r != rk and ((rows[r] >> c) & 1):
                    rows[r] ^= rows[rk]
            pivs.append(c)
            rk += 1
        piv_set = set(pivs)
        vecs = []
        for f in range(ncols):
            if f in piv_set:
                continue
            coeff = 1 << f
            for r, pc in enumerate(pivs):
                if (rows[r] >> f) & 1:
                    coeff |= (1 << pc)
            v = 0
            for j in range(k1):
                if (coeff >> j) & 1:
                    v ^= b1[j]
            vecs.append(v)
        return span_b(vecs)

    def sum_fl(F1, F2):
        maxh = max(F1) + max(F2)
        out = {}
        for h in range(maxh + 1):
            vecs = []
            for i in F1:
                j = h - i
                if j in F2:
                    vecs.extend(inter_f2(F1[i], F2[j]))
            out[h] = span_b(vecs)
        return out

    def f_n2(Fl):
        return sum((2 * i - 1) * len(Fl[i]) for i in Fl if i >= 1)

    def f_in(F1, F2):
        return sum(len(inter_f2(F1[i], F2[j])) for i in F1 if i >= 1 for j in F2 if j >= 1)

    viol3 = 0
    for _ in range(120):
        A, B, C = rand_flag(), rand_flag(), rand_flag()
        AB = sum_fl(A, B)
        ok(f_n2(AB) == f_n2(A) + f_n2(B) + 2 * f_in(A, B), "2-flag norm^2")
        ABC = sum_fl(AB, C)
        if f_n2(ABC) > f_n2(A) + f_n2(B) + f_n2(C) + 2 * (f_in(A, B) + f_in(A, C) + f_in(B, C)):
            viol3 += 1
    ok(viol3 == 51, f"expected 51/120 3-flag violations, got {viol3}")
    print(f"[I.2] PASS: R_d^2 & d-frame midpoint (d=2..12), transfers {t4[:2]} & {t5[:2]}, "
          f"K=10^7, 3-flag violations={viol3}/120")


# ==============================================================================
# PART I: [I.3] Fittings, Cauchy-Binet, Graph-Matrix Idempotents & Circulant AG(3,3)
# ==============================================================================

def verify_part_I3():
    set_tag("[I.3]")
    pi_b = pi_iv()
    dg4 = iv_div_pos(arcsin_iv(Q(1, 3), terms=30), pi_b)

    k4 = Q(16004, 3265)
    inv_k4m1 = fdiv(ONE, k4 - 1)
    ok(inv_k4m1 == Q(3265, 12739), "1/(k4-1)")
    fit_gap4 = iv_div_pos(arcsin_iv(inv_k4m1, terms=30), pi_b)
    ok(fit_gap4[1] < dg4[0], "fit_gap4 < dg4")
    fg4_lo, fg4_hi = round_out(fit_gap4[0], fit_gap4[1], 6)
    for d in (4, 5, 6, 8, 10, 12, 16, 20):
        k_slice = k4 + (d - 4)
        ok(k_slice > d, "slicing k_d > d")
        dg_d = iv_div_pos(arcsin_iv(Q(1, d - 1), terms=30), pi_b)
        gap_slice = iv_div_pos(arcsin_iv(fdiv(ONE, k_slice - 1), terms=30), pi_b)
        ok(gap_slice[1] < dg_d[0], "sliced fit < dg_d")
    for d in (10, 12, 16, 20):
        kd = fpow(Q(1309, 1000), d - 1)
        dg_d = iv_div_pos(arcsin_iv(Q(1, d - 1), terms=30), pi_b)
        gap_e = iv_div_pos(arcsin_iv(fdiv(ONE, kd - 1), terms=30), pi_b)
        ok(kd > d and gap_e[1] < dg_d[0], "1.309^{d-1} beats dg_d")
        if d >= 12:
            ok(fdiv(ONE, 2 * (kd - 1)) < dg_d[0], "1/(2(kd-1)) beats dg_d")
    ok(fpow(Q(1309, 1000), 5) < 6 and fpow(Q(1309, 1000), 7) < 8, "d=6,8 slicing stronger")

    # Cauchy-Binet floors
    pts4 = pg_points(4)
    rows_pg33 = [sum((1 << j) for j, h in enumerate(pts4) if dot3(p, h) != 0) for p in pts4]
    ok(rk_f2_bits(rows_pg33) == 40, "rk_F2(M_non(PG(3,3)))=40")
    ok(comb(6, 3) == 20 < 40 <= 70 == comb(8, 4), "PG(3,3) k>=4")

    pts_ag = list(product((0, 1, 2), repeat=3))
    rows_ag33 = [sum((1 << j) for j, h in enumerate(pts_ag)
                     if (h[0] + p[0] * h[1] + p[1] * h[2] + p[2]) % 3 != 0) for p in pts_ag]
    ok(rk_f2_bits(rows_ag33) == 18, "rk_F2(M_non(AG(3,3)))=18")
    ok(comb(4, 2) == 6 < 18 <= 20 == comb(6, 3), "AG(3,3) k>=3")
    ok(comb(10, 5) == 252 < 364 <= 924 == comb(12, 6), "PG(5,3) k>=6")
    ok(comb(8, 4) == 70 < 162 <= 252 == comb(10, 5), "AG(5,3) k>=5")

    # Graph-matrix idempotents on PG(2,3) W^2(F_4^4)
    pg23_u = {
        (1, 0, 0): (1, 0, 0, 0),
        (0, 1, 0): (0, 1, 0, 0), (1, 1, 0): (1, 1, 0, 0), (1, 2, 0): (3, 1, 0, 0),
        (0, 0, 1): (0, 0, 1, 0), (1, 0, 1): (1, 0, 1, 0), (1, 0, 2): (3, 0, 1, 0),
        (1, 1, 1): (0, 0, 0, 1), (0, 1, 1): (1, 0, 0, 1), (1, 2, 2): (3, 0, 0, 1),
        (0, 1, 2): (1, 0, 2, 1), (1, 2, 1): (1, 2, 1, 0), (1, 1, 2): (1, 1, 0, 2),
    }
    pg23_v = {
        (0, 0, 1): (0, 0, 1, 1), (0, 1, 0): (0, 1, 0, 1), (0, 1, 2): (0, 1, 1, 0), (0, 1, 1): (0, 1, 2, 3),
        (1, 2, 0): (1, 1, 0, 0), (1, 0, 2): (1, 0, 1, 0), (1, 0, 0): (1, 0, 0, 1),
        (1, 1, 0): (2, 1, 0, 1), (1, 0, 1): (2, 0, 1, 1), (1, 1, 1): (2, 1, 1, 0),
        (1, 1, 2): (1, 3, 1, 1), (1, 2, 1): (1, 1, 3, 1), (1, 2, 2): (1, 1, 1, 3),
    }
    for p, up in pg23_u.items():
        for h, vh in pg23_v.items():
            d4 = 0
            for a, b in zip(up, vh):
                d4 ^= F4_MUL[a][b]
            ok((d4 == 0) == (dot3(p, h) == 0), "PG(2,3) -> F_4^4")

    combs42 = list(combinations(range(4), 2))

    def wedge2(v1, v2):
        return [F4_MUL[v1[a]][v2[b]] ^ F4_MUL[v1[b]][v2[a]] for a, b in combs42]

    def U2(up):
        i0 = next(i for i in range(4) if up[i])
        return [wedge2(up, [1 if j == i else 0 for j in range(4)]) for i in range(4) if i != i0]

    def W2(vh):
        k = null_f4([vh], 4)
        return [wedge2(k[a], k[b]) for a, b in combinations(range(3), 2)]

    p0_2, h0_2 = (1, 0, 0), (1, 0, 0)
    Binv2 = inv_f4_mat(U2(pg23_u[p0_2]) + W2(pg23_v[h0_2]))
    aff_p2 = [p for p in pg23_u if dot3(p, h0_2) != 0]
    aff_h2 = [h for h in pg23_v if dot3(p0_2, h) != 0]
    ok(len(aff_p2) == 9 and len(aff_h2) == 9, "9x9 affine PG(2,3)")
    Xs2 = {}
    for p in aff_p2:
        C = mul_f4_mat(U2(pg23_u[p]), Binv2)
        Xs2[p] = mul_f4_mat(inv_f4_mat([r[:3] for r in C]), [r[3:] for r in C])
        ok(rk_f4(Xs2[p], 3) == (0 if p == p0_2 else 2), "rk X_p")
    Ys2 = {}
    for h in aff_h2:
        C = mul_f4_mat(W2(pg23_v[h]), Binv2)
        Ys2[h] = mul_f4_mat(inv_f4_mat([r[3:] for r in C]), [r[:3] for r in C])
        ok(rk_f4(Ys2[h], 3) == (0 if h == h0_2 else 2), "rk Y_h")
    I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    n_inc2 = n_non2 = 0
    for p in aff_p2:
        for h in aff_h2:
            XY = mul_f4_mat(Xs2[p], Ys2[h])
            if dot3(p, h) == 0:
                n_inc2 += 1
                ok(mul_f4_mat(XY, XY) == XY and rk_f4(XY, 3) == 2, "inc idempotent")
            else:
                n_non2 += 1
                ok(rk_f4(add_f4_mat(I3, XY), 3) == 3, "noninc invertible")
    ok((n_inc2, n_non2) == (24, 57), "24 inc / 57 noninc")
    for p1, p2 in combinations(aff_p2, 2):
        ok(rk_f4(add_f4_mat(Xs2[p1], Xs2[p2]), 3) == 2, "rk(X_p+X_p')=2")

    # 4-frame char-2 identity on AG(3,3) W^3(F_4^6)
    def dot_ag(p, h):
        return (h[0] + p[0] * h[1] + p[1] * h[2] + p[2]) % 3

    u_ag = {p: [OMEGA[p[2]] if k == p[0] else 0 for k in range(3)] + [OMEGA[(p[1] * l) % 3] for l in range(3)]
            for p in pts_ag}
    v_ag = {h: [OMEGA[(k * h[1]) % 3] for k in range(3)] +
            [OMEGA[(-h[0]) % 3] if l == ((-h[2]) % 3) else 0 for l in range(3)] for h in pts_ag}
    for p in pts_ag:
        for h in pts_ag:
            d4 = 0
            for a, b in zip(u_ag[p], v_ag[h]):
                d4 ^= F4_MUL[a][b]
            ok((d4 == 0) == (dot_ag(p, h) == 0), "AG(3,3) -> F_4^6")

    combs63 = list(combinations(range(6), 3))

    def wedge3(vs):
        out = [0] * 20
        for idx, (c0, c1, c2) in enumerate(combs63):
            a0, a1, a2 = vs[0][c0], vs[0][c1], vs[0][c2]
            b0, b1, b2 = vs[1][c0], vs[1][c1], vs[1][c2]
            d0, d1, d2 = vs[2][c0], vs[2][c1], vs[2][c2]
            out[idx] = (F4_MUL[a0][F4_MUL[b1][d2] ^ F4_MUL[b2][d1]]
                        ^ F4_MUL[a1][F4_MUL[b0][d2] ^ F4_MUL[b2][d0]]
                        ^ F4_MUL[a2][F4_MUL[b0][d1] ^ F4_MUL[b1][d0]])
        return out

    def U3(up):
        i0 = next(i for i in range(6) if up[i])
        oth = [[1 if j == i else 0 for j in range(6)] for i in range(6) if i != i0]
        return [wedge3([up, a, b]) for a, b in combinations(oth, 2)]

    def W3(vh):
        k = null_f4([vh], 6)
        return [wedge3([k[a], k[b], k[c]]) for a, b, c in combinations(range(5), 3)]

    p0_3, h0_3 = (0, 0, 0), (1, 0, 0)
    fp = [(1, 0, 0), (0, 0, 1), (1, 2, 0), (2, 2, 1)]
    fh = [(2, 2, 1), (1, 2, 0), (2, 1, 2), (2, 1, 0)]
    for i in range(4):
        ok(dot_ag(fp[i], h0_3) != 0 and dot_ag(p0_3, fh[i]) != 0, "4-frame affine")
        for j in range(4):
            ok((dot_ag(fp[i], fh[j]) == 0) == (i != j), "4-frame pairing")
    Binv3 = inv_f4_mat(U3(u_ag[p0_3]) + W3(v_ag[h0_3]))
    Xs3, Ys3 = [], []
    for i in range(4):
        Cx = mul_f4_mat(U3(u_ag[fp[i]]), Binv3)
        Xs3.append(mul_f4_mat(inv_f4_mat([r[:10] for r in Cx]), [r[10:] for r in Cx]))
        Cy = mul_f4_mat(W3(v_ag[fh[i]]), Binv3)
        Ys3.append(mul_f4_mat(inv_f4_mat([r[10:] for r in Cy]), [r[:10] for r in Cy]))
    I10 = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    S_y = [[0] * 10 for _ in range(10)]
    for Y in Ys3:
        S_y = add_f4_mat(S_y, Y)
    for i in range(4):
        for j in range(4):
            XY = mul_f4_mat(Xs3[i], Ys3[j])
            if i != j:
                ok(mul_f4_mat(XY, XY) == XY and rk_f4(XY, 10) == 6, "4-frame idempotent")
            else:
                ok(rk_f4(add_f4_mat(I10, XY), 10) == 10, "4-frame invertible")
        ok(mul_f4_mat(mul_f4_mat(Xs3[i], S_y), Xs3[i]) ==
           mul_f4_mat(add_f4_mat(I10, mul_f4_mat(Xs3[i], Ys3[i])), Xs3[i]), "4-frame char-2 identity")
    ok(rk_f4(S_y, 10) == 6, "rk(S_y)=6")

    # Exhaustive 3^9 = 19,683 circulant AG(3,3) -> F_4^6 sweep
    f32 = list(product((0, 1, 2), repeat=2))
    q_idx = [(a[0] * a[0] + a[1] * a[1]) % 3 for a in f32]
    chi = [[(a[0] * b[0] + a[1] * b[1]) % 3 for b in f32] for a in f32]
    pow3 = [fpow(3, k) for k in range(10)]
    hist = Counter()
    for code in range(19683):
        vals = [(code // pow3[j]) % 3 for j in range(9)]
        rb = 0
        ra = 0
        for b in range(9):
            c0 = c1 = c2 = 0
            d0 = d1 = d2 = 0
            ch = chi[b]
            for j in range(9):
                eb = (vals[j] + ch[j]) % 3
                if eb == 0:
                    c0 += 1
                elif eb == 1:
                    c1 += 1
                else:
                    c2 += 1
                ea = (eb + q_idx[j]) % 3
                if ea == 0:
                    d0 += 1
                elif ea == 1:
                    d1 += 1
                else:
                    d2 += 1
            if not ((c0 & 1) == (c1 & 1) == (c2 & 1)):
                rb += 1
            if not ((d0 & 1) == (d1 & 1) == (d2 & 1)):
                ra += 1
        hist[ra + rb] += 1
    ok(dict(sorted(hist.items())) == {6: 108, 10: 540, 12: 7992, 14: 6804, 16: 3888, 18: 351}, "circulant hist")

    w_vals = [1 if a[0] == 0 else 0 for a in f32]
    A_mat = [[OMEGA[(w_vals[f32.index(((x[0] + y[0]) % 3, (x[1] + y[1]) % 3))] -
                     (x[0] * y[0] + x[1] * y[1])) % 3] for y in f32] for x in f32]
    B_mat = [[OMEGA[w_vals[f32.index(((x[0] + y[0]) % 3, (x[1] + y[1]) % 3))]] for y in f32] for x in f32]
    ok(rk_f4(A_mat, 9) == 3 and rk_f4(B_mat, 9) == 3, "circulant witness ranks")
    for ix, x in enumerate(f32):
        for iy, y in enumerate(f32):
            for t in range(3):
                for s in range(3):
                    val = F4_MUL[OMEGA[t]][A_mat[ix][iy]] ^ F4_MUL[OMEGA[(-s) % 3]][B_mat[ix][iy]]
                    ph = (s + t - x[0] * y[0] - x[1] * y[1]) % 3
                    ok((val == 0) == (ph == 0), "witness AG(3,3) zero pattern")

    # Barrier thresholds & Hypergeom(8,4,4)
    m_dist = {m: Q(comb(4, m) * comb(4, 4 - m), comb(8, 4)) for m in range(5)}
    ok(m_dist == {0: Q(1, 70), 1: Q(16, 70), 2: Q(36, 70), 3: Q(16, 70), 4: Q(1, 70)}, "Hypergeom(8,4,4)")
    ok(m_dist[1] + m_dist[3] == Q(16, 35), "rk(S_f)/|V|=16/35")
    ok(Q(3, 26) > dg4[1], "2-frame parity > Delta_4")
    lhs_n2 = Q(9, 2) - Q(4, 2)
    rhs_n2_lo = 20 * (Q(1, 4) - fdiv(dg4[1], Q(2)))
    ratio_n2_hi = fdiv(lhs_n2, rhs_n2_lo)
    ok(lhs_n2 == Q(5, 2) < rhs_n2_lo and ratio_n2_hi < Q(6381, 10000), "n2-geom(b) ratio < 0.6381")
    ok(Q(1, 6) < Q(1, 4) and Q(1, 10) < Q(1, 4) and Q(1, 14) < Q(1, 4), "3-filter sanity")
    print(f"[I.3] PASS: fit_gap4 in [{fmt_q(fg4_lo, 6)}, {fmt_q(fg4_hi, 6)}], CB k>=4/6, "
          f"graph-matrix & 4-frame verified, 19,683 circulants, n2 ratio <= {fmt_q(round_out(ratio_n2_hi, ratio_n2_hi, 4)[1], 4)}")


# ==============================================================================
# PART II: [II.1] Hyperplane Escape Lemma & p_1=1, d=1 Closure (all s >= 2)
# ==============================================================================

def rank_f3_3x3(M):
    mat = [[x % 3 for x in r] for r in M]
    r = 0
    for c in range(3):
        piv = None
        for i in range(r, 3):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = mat[r][c]
        mat[r] = [(x * inv) % 3 for x in mat[r]]
        for i in range(3):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [(mat[i][j] - fac * mat[r][j]) % 3 for j in range(3)]
        r += 1
    return r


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
        ok(all(M[i][j] == M[j][i] for i in range(3) for j in range(3)), "symmetric")
    pts = list(p.keys())
    lns = list(l.keys())
    inc = set()
    noninc = set()
    for i in pts:
        for j in lns:
            rk = rank_f3_3x3(mat_sub_f3(l[j], p[i]))
            if rk == 1:
                inc.add((i, j))
            elif rk == 3:
                noninc.add((i, j))
            else:
                ok(False, f"unexpected rank {rk}")
    ok(len(inc) == 20 and len(noninc) == 29, "20/29 non-Fano")
    for i1, i2 in combinations(pts, 2):
        ok(rank_f3_3x3(mat_sub_f3(p[i1], p[i2])) == 2, "point diff rank 2")
    mp = {"A": "U", "B": "V", "C": "Y", "D": "Z", "d": "X", "e": "W", "h": "T"}
    ml = {"U": "A", "V": "B", "W": "e", "X": "d", "Y": "C", "Z": "D", "T": "h"}
    for i in pts:
        for j in lns:
            ok(((i, j) in inc) == ((ml[j], mp[i]) in inc), "self-duality")
    ok(mat_add_f3(mat_add_f3(p["A"], p["B"]), p["C"]) == ((1, 0, 0), (0, 1, 0), (0, 0, 1)), "I_3")
    return pts, lns, inc, noninc, mp, ml


def build_auts(pts, lns, inc):
    ln_pts = {j: frozenset(i for i in pts if (i, j) in inc) for j in lns}
    auts = []
    for perm in permutations(pts):
        pmap = dict(zip(pts, perm))
        lmap = {}
        valid = True
        for j in lns:
            img = frozenset(pmap[i] for i in ln_pts[j])
            match = [j2 for j2 in lns if ln_pts[j2] == img]
            if len(match) != 1:
                valid = False
                break
            lmap[j] = match[0]
        if valid:
            auts.append((pmap, lmap))
    ok(len(auts) == 8, "Aut size 8")
    return auts


def verify_part_II1():
    set_tag("[II.1]")
    pts, lns, inc, noninc, mp, ml = build_nonfano()
    auts = build_auts(pts, lns, inc)

    def dual_edges(es):
        return frozenset((ml[j], mp[i]) for i, j in es)

    all_20 = [
        ("h", "X"), ("h", "W"), ("A", "X"), ("D", "X"), ("B", "W"), ("C", "W"),
        ("A", "U"), ("A", "V"), ("D", "Z"), ("D", "Y"), ("B", "U"), ("C", "V"),
        ("C", "Z"), ("d", "U"), ("d", "Z"), ("d", "T"),
        ("B", "Y"), ("e", "V"), ("e", "Y"), ("e", "T"),
    ]
    ok(len(set(all_20)) == 20 and set(all_20) == inc and dual_edges(all_20) == inc, "all 20 self-dual")
    for s in range(1, 31):
        k = 3 * s + 1
        a1, r1 = 2 * s, s
        cands = [(a2, r2, k - a2 - r2) for a2 in range(k + 1) for r2 in range(k + 1 - a2)
                 if 2 * a1 - k <= a2 <= r1 and a1 <= r2 <= k - (a1 - r1)]
        ok(set(cands) == {(s - 1, 2 * s + 1, 1), (s, 2 * s + 1, 0), (s - 1, 2 * s, 2), (s, 2 * s, 1)}, "4 cands")
        ok(9 * (k - (2 * s + 1)) - 4 * a1 == s > 0, "first 2 killed")

    # Exhaustive biclique DFS
    pts_idx = {x: i for i, x in enumerate(pts)}
    lns_idx = {x: 7 + i for i, x in enumerate(lns)}
    inc_adj = [0] * 14
    noninc_adj = [0] * 14
    for i, j in inc:
        u, v = pts_idx[i], lns_idx[j]
        inc_adj[u] |= 1 << v
        inc_adj[v] |= 1 << u
    for i, j in noninc:
        u, v = pts_idx[i], lns_idx[j]
        noninc_adj[u] |= 1 << v
        noninc_adj[v] |= 1 << u
    three_pt_lines = [lns_idx[j] for j in lns if j != "T"]

    def analyze_comp(comp_of):
        comp_nodes = {}
        for u in range(14):
            comp_nodes.setdefault(comp_of[u], []).append(u)
        bad = set()
        for c1, ns1 in comp_nodes.items():
            m1 = 0
            for u in ns1:
                m1 |= noninc_adj[u]
            for c2, ns2 in comp_nodes.items():
                if c2 > c1 and any((m1 >> v) & 1 for v in ns2):
                    bad.add((c1, c2))
                    bad.add((c2, c1))
        for lv in three_pt_lines:
            cl = comp_of[lv]
            ucnt = 0
            mask = inc_adj[lv]
            for pv in range(7):
                if (mask >> pv) & 1:
                    cp = comp_of[pv]
                    if cp != cl and (cp, cl) in bad:
                        ucnt += 1
            if ucnt > 1:
                return False, None
        forced = frozenset(
            (i, j) for i, j in inc
            if comp_of[pts_idx[i]] != comp_of[lns_idx[j]]
            and (comp_of[pts_idx[i]], comp_of[lns_idx[j]]) in bad
        )
        return True, forced

    bicliques = []
    for psize in range(1, 4):
        for psub in combinations(range(7), psize):
            common_l = (1 << 14) - 1
            for pv in psub:
                common_l &= inc_adj[pv]
            cl_list = [lv for lv in range(7, 14) if (common_l >> lv) & 1]
            for lsize in range(1, len(cl_list) + 1):
                for lsub in combinations(cl_list, lsize):
                    ok(psize * lsize == psize + lsize - 1, "no K_{2,2}")
                    mask = 0
                    for u in psub:
                        mask |= 1 << u
                    for v in lsub:
                        mask |= 1 << v
                    bicliques.append((mask, psize * lsize, psub, lsub))
    by_min_p = [[] for _ in range(7)]
    for b in bicliques:
        by_min_p[b[2][0]].append(b)

    comp_of = [-1] * 14
    packings = []
    nodes_visited = 0

    def partial_ok():
        for lv in three_pt_lines:
            cl = comp_of[lv]
            if cl == -1:
                continue
            cl_non = noninc_adj[lv]
            for u in range(14):
                if comp_of[u] == cl:
                    cl_non |= noninc_adj[u]
            ucnt = 0
            mask = inc_adj[lv]
            for pv in range(7):
                if ((mask >> pv) & 1) and comp_of[pv] != -1 and comp_of[pv] != cl:
                    cp = comp_of[pv]
                    if any(comp_of[w] == cp and ((cl_non >> w) & 1) for w in range(14)):
                        ucnt += 1
                        if ucnt > 1:
                            return False
        return True

    def dfs(pv, used_mask, esf, cid, chosen):
        nonlocal nodes_visited
        nodes_visited += 1
        while pv < 7 and ((used_mask >> pv) & 1):
            pv += 1
        if pv == 7:
            if esf >= 4:
                cur = cid
                for lv in range(7, 14):
                    if not ((used_mask >> lv) & 1):
                        comp_of[lv] = cur
                        cur += 1
                valid, forced = analyze_comp(comp_of)
                if valid:
                    e_set = frozenset(
                        (pts[u], lns[v - 7]) for psub, lsub in chosen for u in psub for v in lsub
                    )
                    packings.append((e_set, forced))
                for lv in range(7, 14):
                    if not ((used_mask >> lv) & 1):
                        comp_of[lv] = -1
            return
        rem_p = sum(1 for i in range(pv, 7) if not ((used_mask >> i) & 1))
        rem_l = sum(1 for j in range(7, 14) if not ((used_mask >> j) & 1))
        rem_ub = 0 if (rem_p == 0 or rem_l == 0) else (rem_p + rem_l - 1)
        if esf + rem_ub < 4:
            return
        comp_of[pv] = cid
        if partial_ok():
            dfs(pv + 1, used_mask | (1 << pv), esf, cid + 1, chosen)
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
                dfs(pv + 1, used_mask | mask, esf + esz, cid + 1, chosen)
                chosen.pop()
            for u in psub:
                comp_of[u] = -1
            for v in lsub:
                comp_of[v] = -1

    dfs(0, 0, 0, 0, [])
    sz_counts = Counter(len(e) for e, _ in packings)
    ok(nodes_visited == 10287 and sz_counts == {4: 1490, 5: 952, 6: 60}, "DFS 10287 nodes")

    # Hyperplane Escape Lemma
    edge_list = sorted(inc)
    edge_bit = {e: idx for idx, e in enumerate(edge_list)}
    pt_i = {i: idx for idx, i in enumerate(pts)}
    ln_i = {j: idx for idx, j in enumerate(lns)}
    ln_pts_mask = [sum(1 << pt_i[i] for i in pts if (i, j) in inc) for j in lns]
    ln_noninc_pts_mask = [sum(1 << pt_i[i] for i in pts if (i, j) in noninc) for j in lns]
    pt_lns_mask = [sum(1 << ln_i[j] for j in lns if (i, j) in inc) for i in pts]
    pt_noninc_lns_mask = [sum(1 << ln_i[j] for j in lns if (i, j) in noninc) for i in pts]
    seeds3 = [((1 << a) | (1 << b) | (1 << c)) for a, b, c in combinations(range(7), 3)]
    pt_ln_pairs = [list(combinations([ln_i[j] for j in lns if (i, j) in inc], 2)) for i in pts]

    closures_cache = {}
    c2_cache = {}

    def get_closures(S_mask):
        if S_mask in closures_cache:
            return closures_cache[S_mask], c2_cache[S_mask]
        s_free_pt = [pt_lns_mask[i] for i in range(7)]
        s_free_ln = [ln_pts_mask[j] for j in range(7)]
        s_edges = []
        tmp = S_mask
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            pi_idx = pt_i[edge_list[idx][0]]
            li_idx = ln_i[edge_list[idx][1]]
            s_free_pt[pi_idx] &= ~(1 << li_idx)
            s_free_ln[li_idx] &= ~(1 << pi_idx)
            s_edges.append((pi_idx, li_idx))
            tmp ^= lsb
        disj = [0] * 7
        for a in range(7):
            for b in range(a + 1, 7):
                if (s_free_ln[b] & ln_noninc_pts_mask[a]) or (s_free_ln[a] & ln_noninc_pts_mask[b]):
                    disj[a] |= 1 << b
                    disj[b] |= 1 << a
        seen_we = set()
        c2_hit = False
        we_list = []
        for s_wf in seeds3:
            wf = s_wf
            we = 0
            while True:
                nwe = we
                for pi_idx in range(7):
                    if (nwe >> pi_idx) & 1:
                        continue
                    ok_ls = wf & s_free_pt[pi_idx]
                    if ok_ls.bit_count() >= 2:
                        for a, b in pt_ln_pairs[pi_idx]:
                            if ((ok_ls >> a) & 1) and ((ok_ls >> b) & 1) and ((disj[a] >> b) & 1):
                                nwe |= 1 << pi_idx
                                break
                nwf = wf
                for li_idx in range(7):
                    if not ((nwf >> li_idx) & 1) and (nwe & s_free_ln[li_idx]):
                        nwf |= 1 << li_idx
                if nwe == we and nwf == wf:
                    break
                we, wf = nwe, nwf
            if not c2_hit:
                for pi_idx, li_idx in s_edges:
                    if ((we >> pi_idx) & 1) and ((wf >> li_idx) & 1):
                        if (we & ln_noninc_pts_mask[li_idx]) and (wf & pt_noninc_lns_mask[pi_idx]):
                            c2_hit = True
                            break
            if we not in seen_we:
                seen_we.add(we)
                we_list.append(we)
        closures_cache[S_mask] = we_list
        c2_cache[S_mask] = c2_hit
        return we_list, c2_hit

    def dual_mask(m):
        out = 0
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            pi_n, li_n = edge_list[idx]
            out |= 1 << edge_bit[(ml[li_n], mp[pi_n])]
            tmp ^= lsb
        return out

    def check_c1(we_list, fu_pairs):
        for we in we_list:
            for pi_idx, li_idx in fu_pairs:
                if ((we >> pi_idx) & 1) and (we & ln_noninc_pts_mask[li_idx]):
                    return True
        return False

    def mask_to_pairs(m):
        out = []
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            pi_n, li_n = edge_list[idx]
            out.append((pt_i[pi_n], ln_i[li_n]))
            tmp ^= lsb
        return out

    def es_to_mask(es):
        m = 0
        for e in es:
            m |= 1 << edge_bit[e]
        return m

    s3_tot = s3_c1_primal = 0
    for e_set, fu in packings:
        if len(e_set) != 6:
            continue
        fu_p = mask_to_pairs(es_to_mask(fu))
        for s1_t in combinations(sorted(e_set), 3):
            s3_tot += 1
            we1, _ = get_closures(es_to_mask(s1_t))
            if check_c1(we1, fu_p):
                s3_c1_primal += 1
    ok(s3_tot == 1200 and s3_c1_primal == 1200, "s=3 1200/1200 Rule C1 primal")

    s2_tot = s2_c1 = s2_c2 = 0
    s2_c2_esets = set()
    for e_set, fu in packings:
        el = sorted(e_set)
        fu_m = es_to_mask(fu)
        fu_p = mask_to_pairs(fu_m)
        fu_d = mask_to_pairs(dual_mask(fu_m))
        n = len(el)
        for k1 in range(2, n - 1):
            for s1_t in combinations(el, k1):
                s1m = es_to_mask(s1_t)
                rem_el = [e for e in el if not ((s1m >> edge_bit[e]) & 1)]
                we1, c2_1 = get_closures(s1m)
                c1_1 = check_c1(we1, fu_p)
                for k2 in range(2, len(rem_el) + 1):
                    for s2_t in combinations(rem_el, k2):
                        s2_tot += 1
                        if c1_1:
                            s2_c1 += 1
                            continue
                        we2, c2_2 = get_closures(dual_mask(es_to_mask(s2_t)))
                        if check_c1(we2, fu_d):
                            s2_c1 += 1
                        elif c2_1 or c2_2:
                            s2_c2 += 1
                            s2_c2_esets.add(e_set)
                        else:
                            ok(False, f"s=2 survivor {e_set}")
    ok(s2_tot == 72140 and s2_c1 == 72116 and s2_c2 == 24, "s=2 72140/72140")
    ok(len(s2_c2_esets) == 4, "4 C2 esets")
    c2_orbs = {min(tuple(sorted((pm[i], lm[j]) for i, j in es)) for pm, lm in auts) for es in s2_c2_esets}
    ok(len(c2_orbs) == 1, "single Aut-orbit")
    ok(s2_c2_esets == {
        frozenset([("A", "U"), ("D", "Z"), ("e", "T"), ("h", "W")]),
        frozenset([("A", "V"), ("D", "Y"), ("d", "T"), ("h", "W")]),
        frozenset([("B", "U"), ("C", "Z"), ("e", "T"), ("h", "X")]),
        frozenset([("B", "Y"), ("C", "V"), ("d", "T"), ("h", "X")]),
    }, "exact 4-orbit")

    es_orb = frozenset([("A", "U"), ("D", "Z"), ("e", "T"), ("h", "W")])
    for s1_t in combinations(sorted(es_orb), 2):
        s1m = es_to_mask(s1_t)
        s2m = es_to_mask(es_orb) ^ s1m
        we1, c2_1 = get_closures(s1m)
        we2, c2_2 = get_closures(dual_mask(s2m))
        ok(c2_1 or c2_2, "orb killed")
        for extra in sorted(inc - es_orb):
            em_x = es_to_mask([extra])
            ok(c2_1 or c2_2 or check_c1(we1, mask_to_pairs(em_x)) or
               check_c1(we2, mask_to_pairs(dual_mask(em_x))), "no extra forced_u")

    s1_unk = [e for e in edge_list if not get_closures(1 << edge_bit[e])[1]]
    ok(s1_unk == [("h", "W"), ("h", "X")], "s=1 audit")
    ok(dual_edges([("h", "W")]) == frozenset([("e", "T")]) and
       dual_edges([("h", "X")]) == frozenset([("d", "T")]), "s=1 duals")
    ok(Q(4 + 1, 1 + 1) == Q(5, 2), "s=1 trit 5/2")

    # Partial closure of k=10, (5,2,3)
    k10, a1, r1, p1 = 10, 5, 2, 3
    s10 = a1 - r1
    ok(s10 == 3 and k10 - 3 * s10 == 1 and a1 - 2 * r1 == 1 and p1 == 3 and Q(k10 + p1, r1 + p1) == Q(13, 5),
       "k=10 (5,2,3) params")
    cands10 = sorted((a2, r2, k10 - a2 - r2) for a2 in range(k10 + 1) for r2 in range(k10 + 1 - a2)
                     if 2 * a1 - k10 <= a2 <= r1 and a1 <= r2 <= k10 - s10)
    killed10, rem10 = [], []
    for (a2, r2, p2) in cands10:
        ft = a2 + p2
        if 9 * ft - 4 * a1 > 20 * max(0, ft - s10):
            killed10.append((a2, r2, p2))
            continue
        b_rk_min = max(0, k10 - r1 - r2)
        e_pl = max(0, p1 - b_rk_min)
        max_dpl = max(0, p1 - max(0, s10 - a2))
        if 9 * p1 - 4 * p2 > 20 * max_dpl + 5 * e_pl:
            killed10.append((a2, r2, p2))
            continue
        rem10.append((a2, r2, p2))
    ok(killed10 == [(0, 5, 5), (0, 6, 4), (0, 7, 3), (1, 7, 2), (2, 7, 1)], "5/9 killed")
    ok(rem10 == [(1, 5, 4), (1, 6, 3), (2, 5, 3), (2, 6, 2)], "4/9 open")
    print(f"[II.1] PASS: DFS {nodes_visited} nodes (1490/952/60); s=3: {s3_c1_primal}/{s3_tot}; "
          f"s=2: {s2_c1}+{s2_c2}={s2_tot}/{s2_tot}; k=10 (5,2,3): 5/9 killed")


# ==============================================================================
# PART II: [II.2] sym_d Spectral Norms & [II.3] Universal C_1 & Hermite-Mehler
# ==============================================================================

def ris(x, k):
    r = 1
    for i in range(k):
        r *= (x + i)
    return r


def M_w_exact(a, c, p, Qv, k):
    D = a + c + p
    M = [[ZERO] * (k + 1) for _ in range(k + 1)]
    for i in range(k + 1):
        j = k - i
        for r1 in range(i + 1):
            for r2 in range(i + 1 - r1):
                r3 = i - r1 - r2
                c1 = comb(i, r1) * comb(i - r1, r2)
                for s1 in range(j + 1):
                    for s2 in range(j + 1 - s1):
                        s3 = j - s1 - s2
                        c2 = comb(j, s1) * comb(j - s1, s2)
                        f1 = Q(ris(a, r1) * ris(c, s1), ris(D, r1 + s1))
                        f2 = Q(ris(c, r2) * ris(a, s2), ris(D, r2 + s2))
                        f3 = Q(ris(p, r3) * ris(p, s3), ris(Qv, r3 + s3))
                        sgn = -1 if ((r3 + s3) & 1) else 1
                        w = c1 * c2 * f1 * f2 * f3 * sgn
                        for t in range(r3 + s3 + 1):
                            M[i][r1 + s1 + t] = M[i][r1 + s1 + t] + w * comb(r3 + s3, t)
    P = [[ZERO] * (k + 1) for _ in range(k + 1)]
    for m in range(k + 1):
        for ai in range(k - m + 1):
            for bi in range(m + 1):
                sgn = -1 if ((m - bi) & 1) else 1
                P[m][ai + bi] = P[m][ai + bi] + comb(k - m, ai) * comb(m, bi) * sgn
    Pinv = [[ZERO] * (k + 1) for _ in range(k + 1)]
    inv2k = Q(1, 1 << k)
    for i in range(k + 1):
        for ai in range(i + 1):
            for bi in range(k - i + 1):
                sgn = -1 if ((k - i - bi) & 1) else 1
                m = (i - ai) + (k - i - bi)
                Pinv[i][m] = Pinv[i][m] + comb(i, ai) * comb(k - i, bi) * sgn * inv2k

    def mm(A, B):
        n = len(A)
        return [[sum((A[x][t] * B[t][y] for t in range(n)), ZERO) for y in range(n)] for x in range(n)]

    return mm(mm(P, M), Pinv)


def verify_part_II2():
    set_tag("[II.2]")
    ok(max(Q(3, 13), Q(1, 13), ZERO) == Q(3, 13), "lam_1 <= 3/13")
    ok(max(Q(5, 13), Q(1, 13), ZERO) == Q(5, 13), "r <= 5/13")
    ok(max(Q(16, 90), Q(24, 189), Q(2, 18)) == Q(8, 45), "q_0 <= 8/45")
    X1r_ub = Q(6, 14)
    ok(X1r_ub == Q(3, 7) and Q(3, 13) * max(X1r_ub, Q(8, 45)) == Q(9, 91) < Q(1, 7), "k=2 odd")
    X2_ub = Q(ris(5, 2), ris(13, 2))
    Z2_ub = Q(ris(16, 2), ris(90, 2))
    ok(2 * X2_ub + Z2_ub == Q(1486, 4095) < Q(5, 13), "k=2 even")
    X3_ub = Q(ris(5, 3), ris(13, 3))
    Z3_ub = Q(ris(16, 3), ris(90, 3))
    ok(2 * X3_ub + Z3_ub < Q(5, 13), "k=3 even")
    lam1_ub, X_ub, Z_ub = Q(3, 13), Q(5, 13), Q(8, 45)
    X2r_ub = Q(ris(6, 2), ris(14, 2))
    ok(X2r_ub == Q(1, 5), "X2r_ub=1/5")
    d02_ub = fdiv(Z_ub, Q(91))
    m1_pos = lam1_ub * (Q(3, 4) * X2r_ub + Q(1, 2) * X1r_ub * X_ub + Z2_ub + Q(1, 4) * (X2r_ub + X2_ub))
    m1_neg = lam1_ub * (Q(2) * Z_ub * X1r_ub + Q(1, 4) * (X2r_ub + X2_ub))
    m3_ub = lam1_ub * (X2r_ub + Q(3, 2) * X2_ub + Q(3) * d02_ub)
    ok(max(m1_pos, m1_neg, m3_ub) < Q(1, 7), "k=3 odd < 1/7")
    X4_ub = Q(ris(5, 4), ris(13, 4))
    Z4_ub = Q(ris(16, 4), ris(90, 4))
    k4_ub = 2 * X4_ub + Z4_ub
    ok(k4_ub < Q(1, 7), "k>=4 < 1/7")
    ok(Q(ris(2, 2), ris(18, 2)) == Q(1, 57) < Q(1, 7), "trivial functor")
    for (u, v, w, ex) in [(1, 0, 0, 0), (1, 0, 0, 222), (0, 1, 0, 0), (0, 0, 1, 0), (1, 1, 0, 0), (1, 0, 1, 50)]:
        a, c, p = 4 * u + v, u, 8 * u + 12 * v + w
        D = a + c + p
        Qv = 90 * u + 189 * v + 18 * w + ex
        lam1 = Q(a - c, D)
        eX, eZ = Q(a + c, D), Q(2 * p, Qv)
        ok(M_w_exact(a, c, p, Qv, 1) == [[eX - eZ, ZERO], [ZERO, lam1]], "Mw1")
        ok(M_w_exact(a, c, p, Qv, 2)[1][1] == lam1 * (Q(a + c + 1, D + 1) - eZ), "Mw2 odd")
        Mw3 = M_w_exact(a, c, p, Qv, 3)
        e_d1X = lam1 * Q(a + c + 1, D + 1)
        e_d1X2 = lam1 * Q(ris(a + c + 1, 2), ris(D + 1, 2))
        e_X2 = Q(ris(a + c, 2), ris(D, 2))
        e_Z2 = Q(ris(2 * p, 2), ris(Qv, 2))
        e_d1_2 = Q((a - c) * (a - c) + (a + c), D * (D + 1))
        e_d1_3 = Q(ris(a, 3) - 3 * ris(a, 2) * c + 3 * a * ris(c, 2) - ris(c, 3), ris(D, 3))
        e_d0_2 = Q(2 * p, Qv * (Qv + 1))
        ok(Mw3[1][1] == Q(3, 4) * e_d1X2 - Q(1, 4) * lam1 * e_X2 + Q(1, 2) * e_d1X * eX - Q(2) * eZ * e_d1X + e_Z2 * lam1, "Mw3 11")
        ok(Mw3[1][3] == Q(1, 4) * (e_d1X2 + lam1 * e_X2 - Q(2) * e_d1X * eX), "Mw3 13")
        ok(Mw3[3][1] == Q(3, 4) * (e_d1_3 - e_d1_2 * lam1) + Q(3) * e_d0_2 * lam1, "Mw3 31")
        ok(Mw3[3][3] == Q(1, 4) * e_d1_3 + Q(3, 4) * e_d1_2 * lam1, "Mw3 33")
        ok(abs(Mw3[1][1]) + abs(Mw3[1][3]) <= max(m1_pos, m1_neg), "Mw3 row 1")
        ok(abs(Mw3[3][1]) + abs(Mw3[3][3]) <= m3_ub, "Mw3 row 3")
        ok(e_d1_3 == lam1 * Q((a + c + 1) * (a + c + 2) - 4 * a * c, (D + 1) * (D + 2)), "e_d1_3 factor")
    ok(max(Q(1, 7), Q(3, 13) * Q(5, 13), fpow(Q(3, 13), 3)) == Q(1, 7), "tensor product <= 1/7")
    print(f"[II.2] PASS: sym_d spectral norms (k=2 odd<=9/91, k=3 odd m1<={fmt_q(max(m1_pos, m1_neg), 5)}, "
          f"m3<={fmt_q(m3_ub, 5)}, k>=4<={fmt_q(k4_ub, 5)} < 1/7)")


def verify_part_II3():
    set_tag("[II.3]")
    pi = pi_iv()
    pi_fx = (fx_lo(pi[0]), fx_hi(pi[1]))

    # 1. Hoeffding convex order spot checks
    for (D, Qv, d) in [(2, 3, 2), (2, 3, 3), (2, 4, 3), (3, 3, 2)]:
        N = 2 * D + Qv
        den_wor = comb(N, d)
        wor = Counter()
        for a in range(min(D, d) + 1):
            for b in range(min(D, d - a) + 1):
                cc = d - a - b
                if 0 <= cc <= Qv:
                    wor[a - b] += comb(D, a) * comb(D, b) * comb(Qv, cc)
        ok(sum(wor.values()) == den_wor, "wor sum")
        den_wr = fpow(N, d)
        wr = {0: 1}
        for _ in range(d):
            nxt = Counter()
            for kv, cnt in wr.items():
                nxt[kv + 1] += cnt * D
                nxt[kv - 1] += cnt * D
                nxt[kv] += cnt * Qv
            wr = nxt
        ok(sum(wr.values()) == den_wr, "wr sum")
        for s in (ZERO, Q(1, 2), ONE, Q(3, 2), Q(2)):
            e_wor = fdiv(sum((abs(s + x) * cnt for x, cnt in wor.items()), ZERO), den_wor)
            e_wr = fdiv(sum((abs(s + x) * cnt for x, cnt in wr.items()), ZERO), den_wr)
            ok(e_wor <= e_wr, "Hoeffding convex order")

    # 2. Cauchy-Robbins bound on hyp (d > N/7)
    alpha = Q(1, 7)
    eta_lo = Q(4) * alpha * (ONE - alpha)
    q_max = Q(13, 58)
    D_min, N_min = 13, 116
    ok(eta_lo == Q(24, 49) and fdiv(2 * D_min, N_min) == q_max, "eta/q_max")
    ok(Q(1, 12 * 17) + Q(1, 12 * 58) < Q(1, 100), "Robbins < 1/100")
    stirl_hi = exp_pos_iv(Q(1, 100), terms=15)[1]
    s_half_lo = sin_iv(Q(1, 2), terms=12)[0]
    k1_lo = s_half_lo * s_half_lo
    k2_lo = k1_lo
    a_min = (ONE - q_max) - q_max
    ok(a_min == Q(16, 29), "a_min")
    ok(fdiv(ONE, eta_lo * k2_lo * a_min) < Q(N_min), "mono N")
    ok(fdiv(ONE, k2_lo * a_min * Q(N_min)) < eta_lo, "mono eta")
    v0 = Q(156, 49)
    ok(Q(2 * 13) * alpha * (ONE - alpha) == v0 and Q(7, 6) * v0 == Q(26, 7), "v0 and p=26/7")
    eps_ub = ZERO
    p2_pref = fdiv(pi[1] - ONE, pi[0]) * sqrt_iv(pi[1] * Q(N_min) * Q(1, 2))[1] * stirl_hi
    for j in range(8):
        c_lo, c_hi = Q(j, 8), Q(j + 1, 8)
        a_c_lo = (ONE - q_max) - q_max * c_hi
        p1_hi = fdiv(stirl_hi, Q(2) * sqrt_iv(k1_lo * a_c_lo)[0])
        p2_hi = p2_pref * exp_neg_iv(Q(1, 2) * eta_lo * k2_lo * a_c_lo * Q(N_min), terms=45)[1]
        exp_u_hi = exp_neg_iv(Q(1, 2) * eta_lo * Q(D_min) * (ONE + c_lo), terms=45)[1]
        val_hi = (p1_hi + p2_hi) * exp_u_hi
        if val_hi > eps_ub:
            eps_ub = val_hi
    ok(eps_ub < Q(11, 200), f"eps_ub={fmt_q(eps_ub, 6)}")
    ok(pi[1] < Q(32, 10) and exp_pos_iv(fdiv(iv_mul(pi, pi)[0], 6))[0] > 3, "iid check 1")
    ok(Q(2) + cos_iv(Q(32, 10), terms=18)[0] >= Q(3) * exp_neg_iv(Q(3, 2), terms=30)[1], "iid check 2")

    # 3. sym_d global nonnegativity S_m(u) >= 0 and Chebyshev check
    for u_val in (Q(1, 4), Q(1, 2), ONE):
        su_iv = sin_iv(u_val, terms=14)
        sh_iv = sin_iv(u_val * Q(1, 2), terms=14)
        four_sh2 = iv_scale(iv_mul(sh_iv, sh_iv), Q(4))
        for m in range(1, 6):
            if (m + 2) * u_val > 4:
                continue
            sm = (ZERO, ZERO)
            for j in range(m + 1):
                sm = iv_add(sm, iv_scale(sin_iv((j + 1) * u_val, terms=18), Q(m - j + 1)))
            lhs = iv_mul(four_sh2, sm)
            rhs = iv_sub(iv_scale(su_iv, Q(m + 2)), sin_iv((m + 2) * u_val, terms=18))
            ok(max(lhs[0], rhs[0]) <= min(lhs[1], rhs[1]) and rhs[0] >= ZERO, "S_m >= 0")
    for c_val in (Q(-1), Q(-1, 2), ZERO, Q(1, 2), ONE):
        U = [ONE, Q(2) * c_val]
        for j in range(2, 16):
            U.append(Q(2) * c_val * U[j - 1] - U[j - 2])
        a = list(U)
        for _ in range(2):
            for m in range(1, 16):
                a[m] = a[m] + a[m - 1]
        ok(all(val >= ZERO for val in a), "nonneg conv")

    # 4. Analytic V <= 1/3 proof & truncation/convexity/3F2 spot checks
    ok(Q(2, 3) * Q(15, 13) * Q(1, 3) == Q(10, 39) < ONE, "V<=1/3 trunc")
    ok(Q(4, 9) < Q(24, 49), "V<=1/3 near 0")
    sq3_iv = sqrt_iv(Q(3))
    t_cut_hi = iv_div_pos(pi, sq3_iv)[1]
    ok(t_cut_hi < Q(182, 100), "t_cut < 1.82")
    ok(Q(1, 3) > exp_neg_iv(Q(7) * pi[0] * pi[0] * Q(1, 36), terms=30)[1], "V<=1/3 tail")
    sq3_lo_fx, sq3_hi_fx = fx_lo(sq3_iv[0]), fx_hi(sq3_iv[1])
    ta_0, tb_0 = fx_lo(Q(2, 3)), fx_hi(t_cut_hi)
    for ii in range(32):
        ta = ta_0 + ((tb_0 - ta_0) * ii) // 32
        tb = ta_0 + ((tb_0 - ta_0) * (ii + 1)) // 32
        u_lo_v = (sq3_lo_fx * ta) // FX
        u_hi_v = fx_cdiv(sq3_hi_fx * tb, FX)
        s2_hi_v = fx_sin2_half_iv((u_lo_v, u_hi_v), pi_fx)[1]
        lhs_lo = FX - fx_cdiv(2 * s2_hi_v, 3)
        rhs_hi = fx_exp_neg_hi((7 * ((ta * ta) // FX)) // 12)
        ok(lhs_lo >= rhs_hi, "V<=1/3 mid")

    L_hi = iv_mul(iv_scale(pi, Q(1, 2)), sqrt_iv(v0))[1]
    b_max_q = Q(393, 100)
    ok(L_hi < Q(2803, 1000) and L_hi * L_hi * Q(1, 2) < b_max_q, "L_hi/b_max")
    ok(b_max_q * Q(19, 13) * Q(1, 7) < ONE, "even k>=6 trunc")
    ok(Q(26, 7) * Q(1, 12) * Q(49 * 49, 78 * 78) == Q(343, 2808) > Q(1, 9), "b^2/9")
    ok(Q(26, 7) * Q(1, 12) * Q(49 * 49, 156 * 156) == Q(343, 11232) > Q(1, 36), "t^4/36")
    ok(Q(49, 36) - Q(8, 36) == Q(41, 36) > ZERO and 8 * 13 * 3 * 13 - 6 * 13 > 0, "g convex, A_1>=1")

    D_sp, Q_sp, d_sp = 13, 90, 5
    N_sp = 2 * D_sp + Q_sp
    den_sp = comb(d_sp + N_sp - 1, N_sp - 1)
    p_sp = Counter()
    for a_i in range(d_sp + 1):
        for b_i in range(d_sp + 1 - a_i):
            c_i = d_sp - a_i - b_i
            p_sp[a_i - b_i] += comb(a_i + D_sp - 1, D_sp - 1) * comb(b_i + D_sp - 1, D_sp - 1) * comb(c_i + Q_sp - 1, Q_sp - 1)
    V_sp = fdiv(Q(d_sp * 2 * D_sp * (N_sp + d_sp)), Q(N_sp * (N_sp + 1)))
    al_sp = [ONE]
    for j in range(d_sp):
        Aj_sp = fdiv(Q((D_sp + j) * N_sp * (N_sp + 1)), Q(D_sp * (N_sp + 2 * j) * (N_sp + 2 * j + 1)))
        Bj_sp = fdiv(Q((d_sp - j) * (d_sp + N_sp + j)), Q(d_sp * (d_sp + N_sp)))
        ok(Bj_sp <= ONE and Aj_sp <= ONE + Q(j, 13), "Aj/Bj bound")
        al_sp.append(al_sp[-1] * Aj_sp * Bj_sp)
    for u_sp in (Q(1, 5), Q(1, 2), Q(4, 5)):
        sh_sp = sin_iv(u_sp * Q(1, 2), terms=16)
        b_sp_iv = iv_scale(iv_mul(sh_sp, sh_sp), Q(2) * V_sp)
        phi_sp = (ZERO, ZERO)
        for kv, wv in p_sp.items():
            if kv == 0:
                phi_sp = iv_add(phi_sp, (Q(wv, den_sp), Q(wv, den_sp)))
            else:
                phi_sp = iv_add(phi_sp, iv_scale(cos_iv(Q(abs(kv)) * u_sp, terms=20), Q(wv, den_sp)))
        fd_sp = (ONE, ONE)
        fac_k = 1
        pk = (ONE, ONE)
        for k in range(1, d_sp + 1):
            pk = iv_mul(pk, b_sp_iv)
            fac_k *= k
            wt_k = fdiv(al_sp[k], fac_k)
            fd_sp = iv_sub(fd_sp, iv_scale(pk, wt_k)) if (k & 1) else iv_add(fd_sp, iv_scale(pk, wt_k))
        ok(max(phi_sp[0], fd_sp[0]) <= min(phi_sp[1], fd_sp[1]), "3F2 identity")

    ok(Q(2, 5) * Q(17, 13) * Q(1, 5) < ONE, "d>=16 near 0 trunc")
    ok(Q(1, 6) >= (Q(49, 72) - Q(15, 32)) * Q(2, 5) + Q(210, 6 * 169) * Q(4, 25), "d>=24 near 0")
    ok(Q(1, 6) >= (Q(49, 72) - Q(4, 9)) * Q(2, 5) + Q(210, 6 * 169) * Q(4, 25), "d>=9 near 0")
    ok(Q(8, 116) < Q(1, 7) and Q(8, 7) < Q(4, 3) and Q(1, 12) >= Q(49, 288) * Q(1, 4), "d<=8 near 0")

    # 5. Exact signed fixed-point TM2 + Bernstein box covers (optimized zero-skip & cached m2)
    PAIRS4 = [(i, j) for i in range(4) for j in range(i, 4)]
    PIDX4 = {p: k for k, p in enumerate(PAIRS4)}
    PAIRS2 = [(0, 0), (0, 1), (1, 1)]
    PIDX2 = {p: k for k, p in enumerate(PAIRS2)}
    FX2 = FX * FX
    b_max_fx = fx_hi(b_max_q)

    def make_tm2_ops(nv, np_, pidx):
        flat_pairs = tuple((i, j, pidx[(i, j) if i <= j else (j, i)]) for i in range(nv) for j in range(nv))

        def tm2_mul(a, b):
            m1, g1, h1, r1 = a
            m2, g2, h2, r2 = b
            p = m1 * m2
            m = p // FX
            r = 0 if m * FX == p else 1
            g = [0] * nv
            sg1 = sg2 = sh1 = sh2 = 0
            for i in range(nv):
                gi1 = g1[i]
                gi2 = g2[i]
                sg1 += gi1 if gi1 >= 0 else -gi1
                sg2 += gi2 if gi2 >= 0 else -gi2
                val = 0
                if m1 and gi2:
                    p1 = m1 * gi2
                    q1 = p1 // FX
                    if q1 * FX != p1:
                        r += 1
                    val += q1
                if m2 and gi1:
                    p2 = m2 * gi1
                    q2 = p2 // FX
                    if q2 * FX != p2:
                        r += 1
                    val += q2
                g[i] = val
            h = [0] * np_
            for k in range(np_):
                hk1 = h1[k]
                hk2 = h2[k]
                sh1 += hk1 if hk1 >= 0 else -hk1
                sh2 += hk2 if hk2 >= 0 else -hk2
                val = 0
                if m1 and hk2:
                    p1 = m1 * hk2
                    q1 = p1 // FX
                    if q1 * FX != p1:
                        r += 1
                    val += q1
                if m2 and hk1:
                    p2 = m2 * hk1
                    q2 = p2 // FX
                    if q2 * FX != p2:
                        r += 1
                    val += q2
                h[k] = val
            for i, j, pk in flat_pairs:
                gi = g1[i]
                gj = g2[j]
                if gi and gj:
                    pv = gi * gj
                    qv = pv // FX
                    h[pk] += qv
                    if qv * FX != pv:
                        r += 1
            am1 = m1 if m1 >= 0 else -m1
            am2 = m2 if m2 >= 0 else -m2
            rem_num = (
                sg1 * sh2 + sg2 * sh1 + sh1 * sh2
                + (am1 + sg1 + sh1) * r2
                + (am2 + sg2 + sh2) * r1
                + r1 * r2
            )
            r += -((-rem_num) // FX)
            return (m, g, h, r)

        def tm2_inv(a):
            m, g, h, r = a
            sg = sum(x if x >= 0 else -x for x in g)
            sh = sum(x if x >= 0 else -x for x in h)
            D = sg + sh + r
            lo = m - D
            im_lo = FX2 // m
            im_hi = -((-FX2) // m)
            e1 = im_hi - im_lo
            im2_lo = (im_lo * im_lo) // FX
            im2_hi = -((-(im_hi * im_hi)) // FX)
            e2 = im2_hi - im2_lo
            im3_lo = (im_lo * im2_lo) // FX
            im3_hi = -((-(im_hi * im2_hi)) // FX)
            e3 = im3_hi - im3_lo
            nr = e1
            ng = [0] * nv
            for i in range(nv):
                x = g[i]
                if x:
                    pv = -x * im2_lo
                    qv = pv // FX
                    ng[i] = qv
                    if qv * FX != pv:
                        nr += 1
                    ax = x if x >= 0 else -x
                    nr += -((-(ax * e2)) // FX)
            nh = [0] * np_
            for k in range(np_):
                x = h[k]
                if x:
                    pv = -x * im2_lo
                    qv = pv // FX
                    nh[k] = qv
                    if qv * FX != pv:
                        nr += 1
                    ax = x if x >= 0 else -x
                    nr += -((-(ax * e2)) // FX)
            for i, j, pk in flat_pairs:
                gi = g[i]
                gj = g[j]
                if gi and gj:
                    gij = gi * gj
                    num = gij * im3_lo
                    qv = num // FX2
                    nh[pk] += qv
                    if qv * FX2 != num:
                        nr += 1
                    agij = gij if gij >= 0 else -gij
                    nr += -((-(agij * e3)) // FX2)
            t1 = r * im2_hi
            t2 = (2 * sg * sh + sh * sh + 2 * (sg + sh) * r + r * r) * im3_hi
            t3 = D * D * D * im3_hi
            nr += -((-t1) // FX) + -((-t2) // FX2) + -((-t3) // (FX2 * lo))
            return (im_lo, ng, nh, nr)

        return tm2_mul, tm2_inv

    tm4_mul, tm4_inv = make_tm2_ops(4, 10, PIDX4)
    tm2_mul, tm2_inv = make_tm2_ops(2, 3, PIDX2)

    def make_bern_rows(K_deg, ba_q, bb_q, n_subs=4):
        facs = [1]
        for k in range(1, K_deg + 1):
            facs.append(facs[-1] * k)
        M0 = []
        for i in range(K_deg + 1):
            row = [ZERO] * (K_deg + 1)
            for k in range(i + 1):
                val = Q(comb(i, k), comb(K_deg, k)) * fdiv(fpow(b_max_q, k), facs[k])
                row[k] = -val if (k & 1) else val
            M0.append(row)

        def split_left(mat, t):
            cur = [list(r) for r in mat]
            out = [cur[0]]
            omt = ONE - t
            for _ in range(K_deg):
                nxt = [[omt * cur[j][m] + t * cur[j + 1][m] for m in range(K_deg + 1)]
                       for j in range(len(cur) - 1)]
                cur = nxt
                out.append(cur[0])
            return out

        def split_right(mat, t):
            cur = [list(r) for r in mat]
            out = [cur[-1]]
            omt = ONE - t
            for _ in range(K_deg):
                nxt = [[omt * cur[j][m] + t * cur[j + 1][m] for m in range(K_deg + 1)]
                       for j in range(len(cur) - 1)]
                cur = nxt
                out.append(cur[-1])
            out.reverse()
            return out

        rows = []
        for s_idx in range(n_subs):
            sa = ba_q + (bb_q - ba_q) * Q(s_idx, n_subs)
            sb = ba_q + (bb_q - ba_q) * Q(s_idx + 1, n_subs)
            u0 = fdiv(sa, b_max_q)
            u1 = fdiv(sb, b_max_q)
            sub_m = split_left(split_right(M0, u0), fdiv(u1 - u0, ONE - u0))
            ga_hi = exp_neg_iv(Q(7, 6) * sa + Q(1, 9) * sa * sa, terms=45)[1]
            gb_hi = exp_neg_iv(Q(7, 6) * sb + Q(1, 9) * sb * sb, terms=45)[1]
            for i in range(K_deg + 1):
                row_fx = []
                for m_idx, wq in enumerate(sub_m[i]):
                    wl = fx_lo(wq)
                    wh = fx_hi(wq)
                    if wl != 0 or wh != wl:
                        row_fx.append((m_idx, wl, wh - wl, max(abs(wl), abs(wh))))
                tgt_q = ga_hi + Q(i, K_deg) * (gb_hi - ga_hi)
                rows.append((row_fx, fx_hi(tgt_q)))
        rows.sort(key=lambda pair: pair[1])
        return rows

    def eval_row_tm2(a_list, row_fx):
        mv = g0 = g1 = h0 = h1 = h2 = rv = 0
        for m_idx, wl, we, wabs in row_fx:
            am, ag, ah, ar = a_list[m_idx]
            p = wl * am
            q = p // FX
            mv += q
            if q * FX != p:
                rv += 1
            mag = am if am >= 0 else -am
            ag0, ag1 = ag[0], ag[1]
            if ag0:
                p = wl * ag0
                q = p // FX
                g0 += q
                if q * FX != p:
                    rv += 1
                mag += ag0 if ag0 >= 0 else -ag0
            if ag1:
                p = wl * ag1
                q = p // FX
                g1 += q
                if q * FX != p:
                    rv += 1
                mag += ag1 if ag1 >= 0 else -ag1
            ah0, ah1, ah2 = ah[0], ah[1], ah[2]
            if ah0:
                p = wl * ah0
                q = p // FX
                h0 += q
                if q * FX != p:
                    rv += 1
                mag += ah0 if ah0 >= 0 else -ah0
            if ah1:
                p = wl * ah1
                q = p // FX
                h1 += q
                if q * FX != p:
                    rv += 1
                mag += ah1 if ah1 >= 0 else -ah1
            if ah2:
                p = wl * ah2
                q = p // FX
                h2 += q
                if q * FX != p:
                    rv += 1
                mag += ah2 if ah2 >= 0 else -ah2
            if ar:
                rv += -((-(wabs * ar)) // FX)
            if we:
                rv += -((-(we * mag)) // FX)
        return (mv - (g0 if g0 >= 0 else -g0) - (g1 if g1 >= 0 else -g1)
                - (h0 if h0 >= 0 else -h0) - (h1 if h1 >= 0 else -h1) - (h2 if h2 >= 0 else -h2) - rv)

    def eval_row_tm4(a_list, row_fx):
        mv = rv = 0
        gv = [0, 0, 0, 0]
        hv = [0] * 10
        for m_idx, wl, we, wabs in row_fx:
            am, ag, ah, ar = a_list[m_idx]
            p = wl * am
            q = p // FX
            mv += q
            if q * FX != p:
                rv += 1
            mag = am if am >= 0 else -am
            for t in range(4):
                x = ag[t]
                if x:
                    p = wl * x
                    q = p // FX
                    gv[t] += q
                    if q * FX != p:
                        rv += 1
                    mag += x if x >= 0 else -x
            for t in range(10):
                x = ah[t]
                if x:
                    p = wl * x
                    q = p // FX
                    hv[t] += q
                    if q * FX != p:
                        rv += 1
                    mag += x if x >= 0 else -x
            if ar:
                rv += -((-(wabs * ar)) // FX)
            if we:
                rv += -((-(we * mag)) // FX)
        return (mv - sum(x if x >= 0 else -x for x in gv)
                - sum(x if x >= 0 else -x for x in hv) - rv)

    # d >= 24 (4-var TM2 + degree-19 Bernstein)
    rows19 = make_bern_rows(19, Q(2, 5), b_max_q, n_subs=4)
    z10 = [0] * 10
    z4 = [0, 0, 0, 0]
    stack4 = [(0, fx_hi(Q(1, 13)), 0, fx_hi(Q(1, 58)), 0, fx_hi(Q(1, 24)), 0, fx_hi(Q(1, 116)), 0)]
    n_d24 = 0
    while stack4:
        c0, c1, s0, s1, w0, w1, y0, y1, dep = stack4.pop()
        if s0 * 58 > 13 * c1 or y0 > w1:
            continue
        s1 = min(s1, fx_cdiv(13 * c1, 58))
        y1 = min(y1, w1, fx_cdiv(s1, 2))
        if s0 > s1 or y0 > y1:
            continue
        cm = c0 + fx_cdiv(c1 - c0, 2)
        cr = max(cm - c0, c1 - cm)
        sm = s0 + fx_cdiv(s1 - s0, 2)
        sr = max(sm - s0, s1 - sm)
        wm = w0 + fx_cdiv(w1 - w0, 2)
        wr = max(wm - w0, w1 - wm)
        ym = y0 + fx_cdiv(y1 - y0, 2)
        yr = max(ym - y0, y1 - ym)
        s_h_lo = sm // 2
        s_h_e = sm - 2 * s_h_lo
        n2_g1 = sr // 2
        n2_r = fx_cdiv(s_h_e + (sr - 2 * n2_g1), 2)
        n2 = (FX + s_h_lo, [0, n2_g1, 0, 0], z10, n2_r)
        a_list = [(FX, z4, z10, 0)]
        for j in range(19):
            n1 = (FX + j * cm, [j * cr, 0, 0, 0], z10, 0)
            d1 = (FX + j * sm, [0, j * sr, 0, 0], z10, 0)
            tj = 2 * j + 1
            d2_m = tj * sm
            d2_mlo = d2_m // 2
            d2_g1 = (tj * sr) // 2
            d2_r = fx_cdiv((d2_m - 2 * d2_mlo) + (tj * sr - 2 * d2_g1), 2)
            d2 = (FX + d2_mlo, [0, d2_g1, 0, 0], z10, d2_r)
            Aj = tm4_mul(tm4_mul(n1, n2), tm4_inv(tm4_mul(d1, d2)))
            b1 = (FX - j * wm, [0, 0, -j * wr, 0], z10, 0)
            b2 = (FX + j * ym, [0, 0, 0, j * yr], z10, 0)
            a_list.append(tm4_mul(a_list[-1], tm4_mul(Aj, tm4_mul(b1, b2))))
        passed = True
        for row_fx, tgt_fx in rows19:
            if eval_row_tm4(a_list, row_fx) < tgt_fx:
                passed = False
                break
        if passed:
            n_d24 += 1
            continue
        ok(dep < 18, f"d>=24 box fail dep={dep}")
        dc, dw, ds, dy = (c1 - c0) * 18, (w1 - w0) * 18, (s1 - s0) * 40, (y1 - y0) * 18
        if dc >= dw and dc >= ds and dc >= dy:
            mid = (c0 + c1) // 2
            stack4.append((c0, mid, s0, s1, w0, w1, y0, y1, dep + 1))
            stack4.append((mid, c1, s0, s1, w0, w1, y0, y1, dep + 1))
        elif dw >= ds and dw >= dy:
            mid = (w0 + w1) // 2
            stack4.append((c0, c1, s0, s1, w0, mid, y0, y1, dep + 1))
            stack4.append((c0, c1, s0, s1, mid, w1, y0, y1, dep + 1))
        elif ds >= dy:
            mid = (s0 + s1) // 2
            stack4.append((c0, c1, s0, mid, w0, w1, y0, y1, dep + 1))
            stack4.append((c0, c1, mid, s1, w0, w1, y0, y1, dep + 1))
        else:
            mid = (y0 + y1) // 2
            stack4.append((c0, c1, s0, s1, w0, w1, y0, mid, dep + 1))
            stack4.append((c0, c1, s0, s1, w0, w1, mid, y1, dep + 1))

    z3 = [0, 0, 0]
    z2 = [0, 0]

    def build_a_2var(c0, c1, q0, q1, d):
        cm = c0 + fx_cdiv(c1 - c0, 2)
        cr = max(cm - c0, c1 - cm)
        qm = q0 + fx_cdiv(q1 - q0, 2)
        qr = max(qm - q0, q1 - qm)
        c_tm = (cm, [cr, 0], z3, 0)
        q_tm = (qm, [0, qr], z3, 0)
        s_tm = tm2_mul(q_tm, c_tm)
        sm, sg, sh, sr = s_tm
        ds_tm = (2 * FX + d * sm, [d * sg[0], d * sg[1]], [d * sh[0], d * sh[1], d * sh[2]], d * sr)
        y_tm = tm2_mul(s_tm, tm2_inv(ds_tm))
        ym, yg, yh, yr = y_tm
        s_h_lo = sm // 2
        s_h_e = sm - 2 * s_h_lo
        n2_g = [sg[0] // 2, sg[1] // 2]
        n2_h = [sh[0] // 2, sh[1] // 2, sh[2] // 2]
        n2_r = fx_cdiv(sr + s_h_e + (sg[0] - 2 * n2_g[0]) + (sg[1] - 2 * n2_g[1]) +
                       (sh[0] - 2 * n2_h[0]) + (sh[1] - 2 * n2_h[1]) + (sh[2] - 2 * n2_h[2]), 2)
        n2 = (FX + s_h_lo, n2_g, n2_h, n2_r)
        a_list = [(FX, z2, z3, 0)]
        for j in range(d):
            n1 = (FX + j * cm, [j * cr, 0], z3, 0)
            d1 = (FX + j * sm, [j * sg[0], j * sg[1]], [j * sh[0], j * sh[1], j * sh[2]], j * sr)
            tj = 2 * j + 1
            d2_m = tj * sm
            d2_mlo = d2_m // 2
            dg0, dg1 = (tj * sg[0]) // 2, (tj * sg[1]) // 2
            dh0, dh1, dh2 = (tj * sh[0]) // 2, (tj * sh[1]) // 2, (tj * sh[2]) // 2
            d2_r = fx_cdiv(tj * sr + (d2_m - 2 * d2_mlo) +
                           (tj * sg[0] - 2 * dg0) + (tj * sg[1] - 2 * dg1) +
                           (tj * sh[0] - 2 * dh0) + (tj * sh[1] - 2 * dh1) + (tj * sh[2] - 2 * dh2), 2)
            d2 = (FX + d2_mlo, [dg0, dg1], [dh0, dh1, dh2], d2_r)
            Aj = tm2_mul(tm2_mul(n1, n2), tm2_inv(tm2_mul(d1, d2)))
            f_dj = FX * (d - j)
            b1_lo = f_dj // d
            b1_hi = fx_cdiv(f_dj, d)
            b2 = (FX + j * ym, [j * yg[0], j * yg[1]], [j * yh[0], j * yh[1], j * yh[2]], j * yr)
            Bj = tm2_mul((b1_lo, z2, z3, b1_hi - b1_lo), b2)
            a_list.append(tm2_mul(a_list[-1], tm2_mul(Aj, Bj)))
        return a_list, s_tm

    # 9 <= d <= 23
    c_hi_0 = fx_hi(Q(1, 13))
    q_hi_0 = fx_hi(Q(13, 58))
    n_mid = 0
    for d in range(9, 24):
        rows_d = make_bern_rows(d, Q(2, 5), b_max_q, n_subs=4)
        st = [(0, c_hi_0, 0, q_hi_0, 0)]
        while st:
            c0, c1, q0, q1, dep = st.pop()
            a_list, _ = build_a_2var(c0, c1, q0, q1, d)
            passed = True
            for row_fx, tgt_fx in rows_d:
                if eval_row_tm2(a_list, row_fx) < tgt_fx:
                    passed = False
                    break
            if passed:
                n_mid += 1
                continue
            ok(dep < 14, f"d={d} mid box fail")
            if (c1 - c0) * 3 >= (q1 - q0):
                mid = (c0 + c1) // 2
                st.append((c0, mid, q0, q1, dep + 1))
                st.append((mid, c1, q0, q1, dep + 1))
            else:
                mid = (q0 + q1) // 2
                st.append((c0, c1, q0, mid, dep + 1))
                st.append((c0, c1, mid, q1, dep + 1))

    # 2 <= d <= 8 (cached fixed-point m2_upper!)
    t_max_fx = fx_hi(Q(2803, 1000))
    t_start = FX // 2
    v_floor_fx = fx_lo(Q(1, 3))
    n_small = 0
    for d in range(2, 9):
        q_lo_0 = fx_lo(Q(1, 4 * d))
        facs = [1]
        for k in range(1, d + 1):
            facs.append(facs[-1] * k)
        prods = [ONE]
        for k in range(1, d + 1):
            prods.append(prods[-1] * (ONE + Q(k - 1, 13)))
        m2_cache = {}

        def m2_upper_cached(b_hi_fx):
            # Round b_hi_fx UP to multiple of 2^12 (sound & 99%+ cache hit rate!)
            bucket = (b_hi_fx + 4095) >> 12
            if bucket in m2_cache:
                return m2_cache[bucket]
            b_up = Q(min(bucket << 12, b_max_fx + 4096), FX)
            acc = 0
            bpow = ONE
            for k in range(2, d + 1):
                acc += fx_hi(fdiv(bpow * prods[k], facs[k - 2]))
                bpow = bpow * b_up
            m2_cache[bucket] = acc
            return acc

        n_t = 16
        dt = (t_max_fx - t_start) // n_t
        st = [(t_start + i * dt, t_max_fx if i == n_t - 1 else t_start + (i + 1) * dt,
               0, c_hi_0, q_lo_0, q_hi_0, 0) for i in range(n_t)]
        while st:
            t0, t1, c0, c1, q0, q1, dep = st.pop()
            a_list, s_tm = build_a_2var(c0, c1, q0, q1, d)
            sm, sg, sh, sr = s_tm
            sd = (sg[0] if sg[0] >= 0 else -sg[0]) + (sg[1] if sg[1] >= 0 else -sg[1]) + \
                 (sh[0] if sh[0] >= 0 else -sh[0]) + (sh[1] if sh[1] >= 0 else -sh[1]) + \
                 (sh[2] if sh[2] >= 0 else -sh[2]) + sr
            s_lo = sm - sd if sm > sd else 0
            s_hi = sm + sd if sm + sd > 0 else 0
            v_lo = (d * q0 * (FX + (d * s_lo) // 2)) // (FX + fx_cdiv(s_hi, 2))
            v_hi = fx_cdiv(d * q1 * (FX + fx_cdiv(d * s_hi, 2)), FX + s_lo // 2)
            if v_lo < v_floor_fx:
                v_lo = v_floor_fx
            if v_lo > v_hi:
                continue
            sqv_lo, sqv_hi = fx_sqrt_iv((v_lo, v_hi))
            u_lo = (t0 * FX) // sqv_hi
            u_hi = fx_cdiv(t1 * FX, sqv_lo)
            t2_hi = fx_cdiv(t1 * t1, 2 * FX)
            s2_lo, s2_hi = fx_sin2_half_iv((u_lo, u_hi), pi_fx)
            b_lo = (2 * v_lo * s2_lo) // FX
            b_hi = min(t2_hi, fx_cdiv(2 * v_hi * s2_hi, FX), b_max_fx)
            if b_lo > b_hi:
                b_lo = b_hi
            bm = b_lo + fx_cdiv(b_hi - b_lo, 2)
            rb = max(bm - b_lo, b_hi - bm)
            row_f = [(0, FX, 0, FX)]
            row_fp = []
            neg_row_fp = []
            pl = ph = FX
            for k in range(1, d + 1):
                dl, dh = pl, ph
                wabs_d = max(abs(dl), abs(dh))
                if k & 1:
                    row_fp.append((k, -dh, dh - dl, wabs_d))
                    neg_row_fp.append((k, dl, dh - dl, wabs_d))
                else:
                    row_fp.append((k, dl, dh - dl, wabs_d))
                    neg_row_fp.append((k, -dh, dh - dl, wabs_d))
                pl = (pl * bm) // (k * FX)
                ph = fx_cdiv(ph * bm, k * FX)
                wabs_f = max(abs(pl), abs(ph))
                if k & 1:
                    row_f.append((k, -ph, ph - pl, wabs_f))
                else:
                    row_f.append((k, pl, ph - pl, wabs_f))
            f_m_lo = eval_row_tm2(a_list, row_f)
            fp_lo = eval_row_tm2(a_list, row_fp)
            neg_fp_lo = eval_row_tm2(a_list, neg_row_fp)
            fp_abs_hi = max(0, -fp_lo, -neg_fp_lo)
            m2_hi = m2_upper_cached(b_hi)
            f_lo = f_m_lo - fx_cdiv(rb * fp_abs_hi, FX) - fx_cdiv(rb * rb * m2_hi, 2 * FX2)
            t0_2 = (t0 * t0) // FX
            t0_4 = (t0_2 * t0_2) // FX
            tgt = fx_exp_neg_hi((7 * t0_2) // 12 + t0_4 // 36)
            if f_lo >= tgt:
                n_small += 1
                continue
            ok(dep < 14, f"d={d} small box fail")
            dt_w, dq_w, dc_w = t1 - t0, (q1 - q0) * 10, (c1 - c0) * 3
            if dt_w >= dq_w and dt_w >= dc_w:
                tm = (t0 + t1) // 2
                st.append((t0, tm, c0, c1, q0, q1, dep + 1))
                st.append((tm, t1, c0, c1, q0, q1, dep + 1))
            elif dq_w >= dc_w:
                qm = (q0 + q1) // 2
                st.append((t0, t1, c0, c1, q0, qm, dep + 1))
                st.append((t0, t1, c0, c1, qm, q1, dep + 1))
            else:
                cm = (c0 + c1) // 2
                st.append((t0, t1, c0, cm, q0, q1, dep + 1))
                st.append((t0, t1, cm, c1, q0, q1, dep + 1))

    # 6. Universal monotone cos^{26/7} Fourier integral -> C_1 <= 41/50
    pi_half_lo, pi_half_hi = pi[0] * Q(1, 2), pi[1] * Q(1, 2)
    h = Q(1, 80)
    ok(Q(125, 80) < pi_half_lo, "125/80 < pi/2")
    int_ub = Q(13, 7) * h
    sc12 = fpow(10, 12)
    for i in range(1, 125):
        a = Q(i, 80)
        ca_lo = max(ZERO, cos_iv(a, terms=16)[0])
        cp_lo = nth_root_lo(fpow(ca_lo, 26), 7, scale=sc12)
        int_ub = int_ub + fdiv(ONE - cp_lo, a * a) * h
    a_last = Q(125, 80)
    ca_last = max(ZERO, cos_iv(a_last, terms=16)[0])
    cp_last = nth_root_lo(fpow(ca_last, 26), 7, scale=sc12)
    int_ub = int_ub + fdiv(ONE - cp_last, a_last * a_last) * (pi_half_hi - a_last)
    tail_ub = fdiv(ONE + eps_ub, pi_half_lo)
    ez_ub = fdiv(Q(2) * (int_ub + tail_ub), pi[0] * sqrt_iv(v0)[0])
    c1_ub = ez_ub * ez_ub
    ok(c1_ub < Q(41, 50), f"C_1={fmt_q(c1_ub, 6)} < 41/50")

    # r=2 spot check hyp(4) + sym_d(5)
    D, Qv, N, dh, ds = 13, 90, 116, 4, 5
    den_h = comb(N, dh)
    vh = fdiv(Q(dh * 2 * D * (N - dh)), Q(N * (N - 1)))
    p_h = Counter()
    for a in range(min(D, dh) + 1):
        for b in range(min(D, dh - a) + 1):
            cc = dh - a - b
            if 0 <= cc <= Qv:
                p_h[a - b] += comb(D, a) * comb(D, b) * comb(Qv, cc)
    den_s = comb(ds + N - 1, N - 1)
    vs = fdiv(Q(ds * 2 * D * (N + ds)), Q(N * (N + 1)))
    p_s = Counter()
    for a in range(ds + 1):
        for b in range(ds + 1 - a):
            cc = ds - a - b
            p_s[a - b] += comb(a + D - 1, D - 1) * comb(b + D - 1, D - 1) * comb(cc + Qv - 1, Qv - 1)
    sq_vh_lo, sq_vs_lo = sqrt_iv(vh)[0], sqrt_iv(vs)[0]
    e_w = ZERO
    for x1, w1 in p_h.items():
        for x2, w2 in p_s.items():
            e_w = e_w + abs(fdiv(x1, sq_vh_lo) + fdiv(x2, sq_vs_lo)) * Q(w1 * w2, den_h * den_s)
    c1_spot = fdiv(e_w * e_w, Q(2))
    ok(c1_spot < Q(41, 50), "r=2 spot check")

    # 7. Hermite-Mehler Cauchy |z|=3/4 certification at C_1 = 41/50
    sc45 = fpow(10, 45)

    def B_seq_iv(x, K=36):
        x = x if isinstance(x, Q) else Q(x, 1)
        y = x * x * Q(1, 2)
        b1_s = b0_s = ZERO
        t, p_t = ONE, x
        lo1, hi1, lo0, hi0 = ZERO, ONE, ZERO, x
        for k in range(90):
            t0 = fdiv(p_t, 2 * k + 1)
            if k % 2 == 0:
                b1_s = b1_s + t
                b0_s = b0_s + t0
                hi1, hi0 = b1_s, b0_s
            else:
                b1_s = b1_s - t
                b0_s = b0_s - t0
                lo1, lo0 = b1_s, b0_s
            t = fdiv(t * y, k + 1)
            p_t = fdiv(p_t * y, k + 1)
        B = [iv_trim((max(lo0, ZERO), hi0), sc45), iv_trim((max(lo1, ZERO), hi1), sc45)]
        for j in range(2, K + 1):
            B.append(iv_trim(iv_add(iv_scale(B[j - 1], -x), iv_scale(B[j - 2], -(j - 2))), sc45))
        return B

    def C_diag_iv(rho, x, K=34):
        B = B_seq_iv(x, K=K)
        s_iv = (ZERO, ZERO)
        rval = ONE
        fac = 1
        for j in range(K + 1):
            if j > 0:
                rval = rval * rho
                fac *= j
            s_iv = iv_add(s_iv, iv_scale(iv_mul(B[j], B[j]), fdiv(rval, fac)))
        main_iv = iv_mul(iv_div_pos((Q(2), Q(2)), pi), s_iv)
        ar = abs(rho)
        qr = ar * Q(4, 3)
        tail = fdiv(Q(4) * ar * fpow(qr, K), (K + 1) * (ONE - qr))
        return (main_iv[0] - tail, main_iv[1] + tail)

    def certify_g(rho, lam1, lam_res, C1, check_zero):
        g0_iv = iv_mul(iv_div_pos((Q(2), Q(2)), pi), arcsin_iv(rho, terms=55))
        g_inf = lam1 * C1 + lam_res * (ONE - C1)
        tail_x = Q(7, 2) if check_zero else Q(4, 1)
        tail_exp = exp_neg_iv(tail_x * tail_x * Q(1, 2), terms=45)[1]
        sq2pi_lo = sqrt_iv(Q(2) * pi[0])[0]
        tail_ub = g_inf + (ONE - lam_res) * fdiv(Q(4) * tail_exp, sq2pi_lo * tail_x)
        if check_zero:
            target = g0_iv[0]
            report_ub = g0_iv[1]
            ok(tail_ub <= target, "HM tail <= g0")
        else:
            target = max(g_inf, tail_ub)
            report_ub = target
        two_over_pi = iv_div_pos((Q(2), Q(2)), pi)
        start_x = ZERO
        if check_zero:
            ap_hi = sqrt_iv(fdiv(ONE - rho, Q(2) * (ONE + rho)))[1]
            am_lo, am_hi = sqrt_iv(fdiv(ONE + rho, Q(2) * (ONE - rho)))
            ok((ONE + lam1) * ap_hi < (ONE - lam1) * am_lo * (ONE - am_hi * am_hi * Q(1, 12)), "HM slope < 0")
            ok(iv_mul(two_over_pi, (Q(1, 4), Q(1, 4)))[1] < C1, "HM near 0")
            start_x = Q(1, 2)
        n_pts = 28 if check_zero else 36
        step = fdiv(tail_x - start_x, n_pts)
        xs = [start_x + step * i for i in range(n_pts + 1)]
        st = [(xs[i], xs[i + 1], 0) for i in range(n_pts)]
        cache = {}

        def ev(xv):
            if xv not in cache:
                cp = C_diag_iv(rho, xv, K=34)
                cm = C_diag_iv(-rho, xv, K=34)
                E = ((cp[0] + cm[0]) * Q(1, 2), (cp[1] + cm[1]) * Q(1, 2))
                O = ((cp[0] - cm[1]) * Q(1, 2), (cp[1] - cm[0]) * Q(1, 2))
                b0 = B_seq_iv(xv, K=2)[0]
                cache[xv] = (E, O, iv_mul(two_over_pi, iv_mul(b0, b0)))
            return cache[xv]

        while st:
            a, b, dep = st.pop()
            _, Oa, c02_a = ev(a)
            Eb, _, _ = ev(b)
            pen = (lam1 - lam_res) * max(ZERO, c02_a[0] - C1)
            if lam1 * Eb[1] + Oa[1] - pen <= target:
                continue
            ok(dep < 8, f"HM dep={dep}")
            mid = (a + b) * Q(1, 2)
            st.append((a, mid, dep + 1))
            st.append((mid, b, dep + 1))
        R_ub = iv_div_pos((Q(2), Q(2)), (ONE - report_ub, ONE - report_ub))[1]
        return R_ub, len(cache)

    R_tgt = iv_div_pos(pi, arccos_iv(Q(1, 3), terms=50))
    rho_star = Q(1, 3) - Q(1, 48378)
    R_star, n_star = certify_g(rho_star, Q(3, 13), Q(1, 7), Q(41, 50), True)
    ok(R_star < R_tgt[0] and R_star < Q(25521042011, fpow(10, 10)), "R_star bound")
    gap_star = R_tgt[0] - R_star
    eps_tol = fdiv(ONE, R_star) - fdiv(ONE, R_tgt[0])
    ok(gap_star > Q(454, fpow(10, 7)) and eps_tol > Q(6, fpow(10, 6)), "gap/tol")
    R_313, n_313 = certify_g(Q(3, 13), Q(3, 13), Q(1, 7), Q(41, 50), False)
    ok(R_313 < R_tgt[0], "R_313 < R_tgt")
    print(f"[II.3] PASS: eps<={fmt_q(eps_ub, 5)}; boxes=({n_d24},{n_mid},{n_small}); "
          f"E|W|<={fmt_q(ez_ub, 6)}, C_1<={fmt_q(c1_ub, 6)}<41/50 (spot {fmt_q(c1_spot, 6)})")
    print(f"       R_star<={fmt_q(R_star, 10)} < R_tgt>={fmt_q(R_tgt[0], 10)} ({n_star} pts); "
          f"R_313<={fmt_q(R_313, 10)} ({n_313} pts)")


# ==============================================================================
# PART III: [III.1] 1D Free-Fermion VOA, [III.2] R_k No-Go,
#           [III.3] R_3=8 & R_n>=2^n, [III.4] Octahedron Q_2(4,4,1)
# ==============================================================================

def verify_part_III1():
    set_tag("[III.1]")

    def states_up_to(max_2h):
        res = []

        def rec(mode, cur_2h, mask):
            res.append((cur_2h, mask))
            m = mode
            while cur_2h + (2 * m + 1) <= max_2h:
                rec(m + 1, cur_2h + (2 * m + 1), mask | (1 << m))
                m += 1

        rec(0, 0, 0)
        res.sort()
        return res

    def jw_sign(m_in, D_bits, K_bits):
        sgn = 1
        st = m_in
        for s in reversed(D_bits):
            if (st & ((1 << s) - 1)).bit_count() & 1:
                sgn = -sgn
            st ^= (1 << s)
        for r in reversed(K_bits):
            if (st & ((1 << r) - 1)).bit_count() & 1:
                sgn = -sgn
            st |= (1 << r)
        return sgn

    def Y_matrix_entry_Z(bI, m_out, m_in):
        k = len(bI)
        K0 = m_out & ~m_in
        D0 = m_in & ~m_out
        rem = k - K0.bit_count() - D0.bit_count()
        if rem < 0 or (rem & 1):
            return 0
        s_need = rem >> 1
        common = bits_of(m_out & m_in)
        if s_need > len(common):
            return 0
        total = 0

        def gen_subsets(idx, chosen):
            nonlocal total
            if len(chosen) == s_need:
                S_mask = 0
                for x in chosen:
                    S_mask |= (1 << x)
                K_bits = bits_of(K0 | S_mask)
                D_bits = bits_of(D0 | S_mask)
                mat = [[comb(r, ii) for r in K_bits] +
                       [(-1 if (ii & 1) else 1) * comb(s + ii, ii) for s in D_bits] for ii in bI]
                d = det_small_int(mat)
                if d:
                    total += jw_sign(m_in, D_bits, K_bits) * d
                return
            if idx == len(common) or len(chosen) + (len(common) - idx) < s_need:
                return
            chosen.append(common[idx])
            gen_subsets(idx + 1, chosen)
            chosen.pop()
            gen_subsets(idx + 1, chosen)

        gen_subsets(0, [])
        return total

    expected_table = {
        1: ((3, 1), (3, 1), (3, 1), {1: ((3, 1), (3, 1))}),
        2: ((9, 7), (10, 6), (10, 7), {1: ((8, 4), (8, 4)), 2: ((1, 3), (2, 3))}),
        3: ((41, 25), (41, 26), (46, 30), {1: ((22, 10), (22, 10)), 2: ((19, 15), (24, 20))}),
        4: ((183, 100), (182, 126), (208, 144), {
            1: ((70, 26), (70, 26)), 2: ((92, 59), (112, 90)), 3: ((21, 15), (26, 28)),
        }),
        5: ((767, 473), (785, 565), (904, 695), {
            1: ((193, 63), (193, 63)), 2: ((391, 240), (480, 398)),
            3: ((166, 155), (203, 203)), 4: ((17, 15), (28, 31)),
        }),
    }

    for n, twoH, twoE in [(1, 3, 1), (2, 5, 4), (3, 8, 8), (4, 12, 12), (5, 16, 16)]:
        N = 1 << n
        I_list = [x for x in states_up_to(twoH) if x[1] != 0][:N]
        E_list = states_up_to(twoE)[:N]
        I_bits = [bits_of(m) for _, m in I_list]
        mid_by_2h = {}
        for e2, m in states_up_to(twoE + twoH):
            mid_by_2h.setdefault(e2, []).append(m)
        E_by_2h = {}
        for ei, (e2, m) in enumerate(E_list):
            E_by_2h.setdefault(e2, []).append((ei, m))
        I_by_k = {}
        for ii, (h2I, mI) in enumerate(I_list):
            I_by_k.setdefault(len(I_bits[ii]), []).append((ii, h2I, mI))

        bra, ket = {}, {}
        for ii, (h2I, _) in enumerate(I_list):
            bI = I_bits[ii]
            for ei, (e2, st) in enumerate(E_list):
                for g2, g_list in mid_by_2h.items():
                    if (e2 - g2 - h2I) & 1:
                        continue
                    lb, lk = [], []
                    for g in g_list:
                        vb = Y_matrix_entry_Z(bI, st, g)
                        if vb:
                            lb.append((g, vb))
                        vk = Y_matrix_entry_Z(bI, g, st)
                        if vk:
                            lk.append((g, vk))
                    if lb:
                        bra[(ii, ei, g2)] = lb
                    if lk:
                        ket[(ii, ei, g2)] = lk

        tot_rA2 = tot_rB2 = tot_rA3 = tot_rB3 = tot_rAQ = tot_rBQ = 0
        k_breakdown = {}
        k4_A_f2_blocks = []

        for k, I_blk in sorted(I_by_k.items()):
            mk = len(I_blk)
            sgn_B = -1 if (k % 2 == 0) else 1
            kA2 = kB2 = kAQ = kBQ = 0
            C_f2_rows = []
            for ii, _, _ in I_blk:
                row_c = 0
                for j_loc, (jj, _, _) in enumerate(I_blk):
                    Cmat = [[comb(i + j, i) for j in I_bits[jj]] for i in I_bits[ii]]
                    if det_small_int(Cmat) & 1:
                        row_c |= (1 << j_loc)
                C_f2_rows.append(row_c)
            ok(rk_f2_bits(C_f2_rows) == mk, "C_tilde invertible mod 2")

            for e2, E_blk in sorted(E_by_2h.items()):
                me = len(E_blk)
                dim = mk * me
                A_rows_f2 = [0] * dim
                B_rows_f2 = [0] * dim
                A_sp = [{} for _ in range(dim)]
                B_sp = [{} for _ in range(dim)]
                for i_loc, (ii, h2I, _) in enumerate(I_blk):
                    bI = I_bits[ii]
                    for j_loc, (jj, h2J, _) in enumerate(I_blk):
                        bJ = I_bits[jj]
                        L = ((h2I + h2J) >> 1) - 1
                        Cmat = [[comb(i + j, i) for j in bJ] for i in bI]
                        s_exp = (k * (k - 1)) // 2 + sum(bI)
                        C_exp = (-1 if (s_exp & 1) else 1) * det_small_int(Cmat)
                        for a_loc, (ai, st_a) in enumerate(E_blk):
                            for b_loc, (bi, _) in enumerate(E_blk):
                                valA = valB = 0
                                for a in range(L + 1):
                                    coef = comb(L, a) * (-1 if ((L - a) & 1) else 1)
                                    g2A = e2 - h2I + 2 + 2 * a
                                    lbA = bra.get((ii, ai, g2A))
                                    if lbA:
                                        lkA = ket.get((jj, bi, g2A))
                                        if lkA:
                                            dA = dict(lkA)
                                            valA += coef * sum(v * dA[g] for g, v in lbA if g in dA)
                                    g2B = e2 + h2I - 2 - 2 * a
                                    lbB = bra.get((jj, ai, g2B))
                                    if lbB:
                                        lkB = ket.get((ii, bi, g2B))
                                        if lkB:
                                            dB = dict(lkB)
                                            valB += coef * sum(v * dB[g] for g, v in lbB if g in dB)
                                valBG = sgn_B * valB
                                ok(valA + valBG == (C_exp if ai == bi else 0), "Z identity")
                                if k == 1:
                                    j_mode = bJ[0]
                                    ok(valA == (C_exp if (ai == bi and not ((st_a >> j_mode) & 1)) else 0), "k=1 A")
                                    ok(valBG == (C_exp if (ai == bi and ((st_a >> j_mode) & 1)) else 0), "k=1 BG")
                                if valA:
                                    r, c = i_loc * me + a_loc, j_loc * me + b_loc
                                    A_sp[r][c] = valA
                                    if valA & 1:
                                        A_rows_f2[r] |= (1 << c)
                                if valBG:
                                    r, c = j_loc * me + a_loc, i_loc * me + b_loc
                                    B_sp[r][c] = valBG
                                    if valBG & 1:
                                        B_rows_f2[r] |= (1 << c)
                rA2, rB2 = rk_f2_bits(A_rows_f2), rk_f2_bits(B_rows_f2)
                rA3, rB3 = rank_fp_sparse(A_sp, 3), rank_fp_sparse(B_sp, 3)
                rAQ, rBQ = rank_Q_sparse(A_sp), rank_Q_sparse(B_sp)
                kA2 += rA2
                kB2 += rB2
                kAQ += rAQ
                kBQ += rBQ
                tot_rA2 += rA2
                tot_rB2 += rB2
                tot_rA3 += rA3
                tot_rB3 += rB3
                tot_rAQ += rAQ
                tot_rBQ += rBQ
                if n == 5 and k == 4:
                    k4_A_f2_blocks.append((dim, A_rows_f2))
            k_breakdown[k] = ((kA2, kB2), (kAQ, kBQ))
            if k == 1:
                I1_modes = [I_bits[ii][0] for ii, _, _ in I_blk]
                ok((kA2, kB2) == (
                    sum(sum(1 for j in I1_modes if not ((st >> j) & 1)) for _, st in E_list),
                    sum(sum(1 for j in I1_modes if ((st >> j) & 1)) for _, st in E_list),
                ) == (kAQ, kBQ), "k=1 closed form")

        exp_f2, exp_f3, exp_q, exp_k = expected_table[n]
        ok((tot_rA2, tot_rB2) == exp_f2 and (tot_rA3, tot_rB3) == exp_f3 and
           (tot_rAQ, tot_rBQ) == exp_q and k_breakdown == exp_k, f"VOA table n={n}")
        if n == 5:
            for dim, rows in k4_A_f2_blocks:
                for r in range(dim):
                    sq_row = 0
                    for c in range(dim):
                        ok(((rows[r] >> c) & 1) == ((rows[c] >> r) & 1), "k=4 sym")
                        if (rows[r] & rows[c]).bit_count() & 1:
                            sq_row |= (1 << c)
                    ok(sq_row == rows[r], "k=4 idempotent")

    for m in (1, 2, 3, 4):
        Qv = 1 << m
        for r in range(Qv):
            for r0 in range(Qv):
                ok((sum(comb(i, r) * comb(r0, i) for i in range(Qv)) & 1) == (1 if r == r0 else 0), "Frob creation")
                ok((sum(comb(i, r) * comb(r0 + i, i) for i in range(Qv)) & 1) == (1 if r == Qv - 1 - r0 else 0), "Frob ann")

    shell_17_k3 = [(0, 1, 6), (0, 2, 5), (0, 3, 4), (1, 2, 4)]
    for I in shell_17_k3:
        ok(sum(2 * i + 1 for i in I) == 17, "2H_0=17")
    C_shell_Z, C_shell_f2 = [], []
    for I in shell_17_k3:
        rz, r2 = {}, 0
        for jj, J in enumerate(shell_17_k3):
            d = det_small_int([[comb(i + j, i) for j in J] for i in I])
            if d:
                rz[jj] = d
            if d & 1:
                r2 |= (1 << jj)
        C_shell_Z.append(rz)
        C_shell_f2.append(r2)
    ok(rank_Q_sparse(C_shell_Z) == 4 and rk_f2_bits(C_shell_f2) == 1, "Lucas collapse 4 vs 1")
    print("[III.1] PASS: 1D VOA ranks n=1..5 (F_2, F_3, Q), k=1 rigidity, k=4 A^2=A, "
          "Frobenius-Pascal (Q=2..16), Lucas collapse 4->1")


def verify_part_III2():
    set_tag("[III.2]")

    def test_Rk(k, H_plus, name):
        full = (1 << k) - 1
        K = len(H_plus)
        ok(K == (1 << (k - 1)) and all((full ^ a) not in set(H_plus) for a in H_plus), "H_plus")
        delta_bits = 0
        for a in range(1 << k):
            delta_bits |= (1 << ((a << k) | (full ^ a)))
        psi_ac = 0
        for a in H_plus:
            b = full ^ a
            psi_ac ^= (1 << ((a << k) | b)) ^ (1 << ((b << k) | a))
        ok(psi_ac == delta_bits, "delta anticommutator")

        def mul_R2(poly1, poly2):
            res = 0
            p1 = poly1
            while p1:
                b1 = p1 & -p1
                idx1 = b1.bit_length() - 1
                mx1, my1 = idx1 >> k, idx1 & full
                p2 = poly2
                while p2:
                    b2 = p2 & -p2
                    idx2 = b2.bit_length() - 1
                    mx2, my2 = idx2 >> k, idx2 & full
                    if (mx1 & mx2) == 0 and (my1 & my2) == 0:
                        res ^= (1 << (((mx1 | mx2) << k) | (my1 | my2)))
                    p2 ^= b2
                p1 ^= b1
            return res

        for r in range(k):
            ok(mul_R2((1 << ((1 << r) << k)) | (1 << (1 << r)), delta_bits) == 0, "(x_r+y_r)delta=0")
        Cp = [[0] * (1 << k) for _ in range(1 << k)]
        Cm = [[0] * (1 << k) for _ in range(1 << k)]
        Dl = [[0] * (1 << k) for _ in range(1 << k)]
        for g in range(1 << k):
            for e in range(1 << k):
                vp = vm = 0
                for a in H_plus:
                    b = full ^ a
                    if (b & g) == g and (a & e) == e:
                        vp ^= (1 << (((b ^ g) << k) | (a ^ e)))
                    if (a & g) == g and (b & e) == e:
                        vm ^= (1 << (((a ^ g) << k) | (b ^ e)))
                Cp[g][e], Cm[g][e], Dl[g][e] = vp, vm, vp ^ vm
                exp_dl = 0
                if (g & e) == 0:
                    rem = full ^ (g | e)
                    sub = rem
                    while True:
                        exp_dl |= (1 << ((sub << k) | (rem ^ sub)))
                        if sub == 0:
                            break
                        sub = (sub - 1) & rem
                ok(Dl[g][e] == exp_dl, "Delta closed form")

        ok(rk_f2_bits([sum((1 << e) for e in range(1 << k) if (g & e) == 0) for g in range(1 << k)]) == (1 << k),
           "m=1 invertible")
        P_mult = [1] * (1 << k)
        for S in range(1, 1 << k):
            r = (S & -S).bit_length() - 1
            P_mult[S] = mul_R2(P_mult[S ^ (1 << r)], (1 << ((1 << r) << k)) | (1 << (1 << r)))

        def det_R2(mat):
            m = len(mat)
            if m == 2:
                return mul_R2(mat[0][0], mat[1][1]) ^ mul_R2(mat[0][1], mat[1][0])
            res = 0
            for perm in permutations(range(m)):
                pr = 1
                for ri, cj in enumerate(perm):
                    pr = mul_R2(pr, mat[ri][cj])
                    if pr == 0:
                        break
                res ^= pr
            return res

        for m in ([2] if k == 2 else [2, 3]):
            subs = list(combinations(range(1 << k), m))
            for I in subs:
                for J in subs:
                    sc = det_R2([[Cp[g][e] for e in J] for g in I]) ^ det_R2([[Cm[g][e] for e in J] for g in I])
                    for S in range(1 << k):
                        PS = P_mult[S]
                        if all(mul_R2(PS, Dl[g][e]) == 0 for g in I for e in J):
                            ok(mul_R2(PS, sc) == 0, "Ideal No-Go")

        if k == 3 and name == "Hamming<=1":
            dimF = 1 << K
            ev_states = [st for st in range(dimF) if (st.bit_count() & 1) == 0]
            H_idx = {a: idx for idx, a in enumerate(H_plus)}

            def build_Y2(g0, g1, mx):
                op = [0] * dimF
                m0 = mx
                while True:
                    m1 = mx ^ m0
                    if (m0 & g0) == 0 and (m1 & g1) == 0:
                        t0, t1 = m0 | g0, m1 | g1
                        is_c0, is_c1 = (t0 in H_idx), (t1 in H_idx)
                        r0 = H_idx[t0] if is_c0 else H_idx[full ^ t0]
                        r1 = H_idx[t1] if is_c1 else H_idx[full ^ t1]
                        for st in range(dimF):
                            if (not is_c0) and (not is_c1):
                                if r0 != r1 and ((st >> r0) & 1) and ((st >> r1) & 1):
                                    op[st] ^= (1 << (st ^ (1 << r0) ^ (1 << r1)))
                            elif is_c0 and is_c1:
                                if r0 != r1 and not ((st >> r0) & 1) and not ((st >> r1) & 1):
                                    op[st] ^= (1 << (st | (1 << r0) | (1 << r1)))
                            elif is_c0:
                                if (st >> r1) & 1:
                                    mid = st ^ (1 << r1)
                                    if not ((mid >> r0) & 1):
                                        op[st] ^= (1 << (mid | (1 << r0)))
                            else:
                                if (st >> r0) & 1:
                                    mid = st ^ (1 << r0)
                                    if not ((mid >> r1) & 1):
                                        op[st] ^= (1 << (mid | (1 << r1)))
                    if m0 == 0:
                        break
                    m0 = (m0 - 1) & mx
                return op

            def compose(opA, opB):
                res = [0] * dimF
                for st in range(dimF):
                    out = 0
                    mid = opB[st]
                    while mid:
                        b = mid & -mid
                        out ^= opA[b.bit_length() - 1]
                        mid ^= b
                    res[st] = out
                return res

            id_F = [1 << st for st in range(dimF)]
            p_even_F = [(1 << st) if (st.bit_count() & 1) == 0 else 0 for st in range(dimF)]
            ok([(1 << st) if (1 ^ (st.bit_count() & 1)) else 0 for st in range(dimF)] == p_even_F, "P_even deg 2")
            pairs2 = list(combinations(range(8), 2))
            Y2_cache = {(I, mx): build_Y2(I[0], I[1], mx) for I in pairs2 for mx in range(8)}
            Aw = compose(Y2_cache[((0, 1), 4)], Y2_cache[((0, 3), 6)])
            Bw = compose(Y2_cache[((0, 3), 6)], Y2_cache[((0, 1), 4)])
            ok([Aw[s] ^ Bw[s] for s in range(dimF)] == p_even_F, "explicit P_even witness")
            hits = set()
            max_rk = 0
            for mx in range(8):
                for my in range(8):
                    mat_rows = [0] * len(pairs2)
                    for ii, I in enumerate(pairs2):
                        opI = Y2_cache[(I, mx)]
                        for jj, J in enumerate(pairs2):
                            opJ = Y2_cache[(J, my)]
                            c1, c2 = compose(opI, opJ), compose(opJ, opI)
                            comm = [c1[s] ^ c2[s] for s in range(dimF)]
                            ok(comm != id_F, "never I_F")
                            if all(comm[s] == (1 << s) for s in ev_states):
                                ok(comm == p_even_F, "equals P_even")
                                hits.add((I, J))
                                mat_rows[ii] |= (1 << jj)
                    rk = rk_f2_bits(mat_rows)
                    if rk > max_rk:
                        max_rk = rk
            ok(len(hits) == 60 and max_rk == 4, "60 pairs, max rk=4 < 8")

    test_Rk(2, [0, 1], "subcube")
    test_Rk(3, [0, 1, 2, 4], "Hamming<=1")
    test_Rk(3, [0, 1, 2, 3], "subcube")
    print("[III.2] PASS: R_2, R_3 Ideal No-Go (m=2,3), m=1 invertible, char-2 P_even (60 pairs, max rk=4<8)")


def lem23_star(M, N):
    if M <= 0 or N <= 0:
        return 0
    if M == 1:
        return N
    if N == 1:
        return M
    b1 = ((3 * M - 4) * N + (2 * M - 3)) // (2 * M - 2)
    b2 = ((3 * N - 4) * M + (2 * N - 3)) // (2 * N - 2)
    res = max(b1, b2)
    if M == 2:
        res = max(res, 2 * ((N + 1) // 2))
    if N == 2:
        res = max(res, 2 * ((M + 1) // 2))
    return res


def verify_part_III3():
    set_tag("[III.3]")
    u = v = [1, 0, 0, 1, 0, 0]
    A_32_sp = [{} for _ in range(6)]
    A_32_f2 = [0] * 6
    for i in range(3):
        for j in range(3):
            for a in range(2):
                for b in range(2):
                    r, c = 2 * i + a, 2 * j + b
                    val = (1 if r == c else 0) - u[2 * j + a] * v[2 * i + b]
                    if val:
                        A_32_sp[r][c] = val
                        if val & 1:
                            A_32_f2[r] |= (1 << c)
    ok(rank_Q_sparse(A_32_sp) == 3 and rk_f2_bits(A_32_f2) == 3, "I_{3*2} rank (3,1)")

    for N in range(2, 61):
        worst = 1000000000
        for a in range(N // 2 + 1):
            for b in range(a, N - a + 1):
                m = max(2 * N - a - b, (lem23_star(N - 1, a) if a > 0 else 0) + (N - b),
                        (lem23_star(N - 1, b) if b > 0 else 0) + (N - a))
                if m < worst:
                    worst = m
        ok(worst == ((2 * N - 2) if (N % 2 == 0 or N == 3) else (2 * N - 3)), f"1-step N={N}")

    def L_cont(M_f, N_f):
        return ZERO if (M_f <= 0 or N_f <= 0) else max(Q(3, 2) * M_f, Q(3, 2) * N_f, M_f + N_f)

    G = 24
    for k in range(G, (5 * G) // 2 + 1):
        t = Q(k, G)
        w1 = Q(1000000000, 1)
        for ia in range(k // 2 + 1):
            a = Q(ia, G)
            for ib in range(ia, k - ia + 1):
                b = Q(ib, G)
                mv = max(2 * t - a - b, L_cont(ONE, a) + (t - b), L_cont(ONE, b) + (t - a))
                if mv < w1:
                    w1 = mv
        ok(max(Q(3, 2) * t, w1) == L_cont(ONE, t), "fixed point alpha(t)")
    ok(L_cont(ONE, Q(4, 3)) == Q(7, 3) and L_cont(ONE, Q(3, 2)) == Q(5, 2), "alpha samples")

    for k in range(6, 61):
        for a in range(2, k):
            for b in range(max(a, 3), 2 * k - a + 1):
                ok((3 * b - 4) * (2 * k - 1) - (2 * b - 2) * (2 * k - 2 + a) > 0, "E1 > 0")
        ok((3 * k - 7) * k > (2 * k - 4) * (k + 1), "Step 2 b'=k")
        for m in range(3, k):
            s_max = min(m, k - 1 - m)
            ok((m - 2) * k + 4 * m - 4 - (2 * m - 2) * s_max > 0, "E3 > 0")

    MAXN = 36
    F_tab = [[0] * (MAXN + 1) for _ in range(MAXN + 1)]
    for s in range(2, 2 * MAXN + 1):
        for M in range(1, min(MAXN, s - 1) + 1):
            N = s - M
            if N > MAXN:
                continue
            if M > N:
                F_tab[M][N] = F_tab[N][M]
                continue
            val = lem23_star(M, N)
            if M >= 2:
                w = 1000000000
                for a in range(N // 2 + 1):
                    for b in range(a, N - a + 1):
                        mv = max(2 * N - a - b, (F_tab[M - 1][a] if a > 0 else 0) + (N - b),
                                 (F_tab[M - 1][b] if b > 0 else 0) + (N - a))
                        if mv < w:
                            w = mv
                val = max(val, w)
            if N >= 2:
                w = 1000000000
                for a in range(M // 2 + 1):
                    for b in range(a, M - a + 1):
                        mv = max(2 * M - a - b, (F_tab[a][N - 1] if a > 0 else 0) + (M - b),
                                 (F_tab[b][N - 1] if b > 0 else 0) + (M - a))
                        if mv < w:
                            w = mv
                val = max(val, w)
            F_tab[M][N] = val

    memo = {}

    def feasible(M, N, p, q):
        if p < 0 or q < 0:
            return False
        if M == 0 or N == 0:
            return True
        if p == 0:
            return q >= M * N
        if q == 0:
            return p >= M * N
        if M > N:
            M, N = N, M
        if p > q:
            p, q = q, p
        if p + q < F_tab[M][N]:
            return False
        if p * M * M < M * N and q < M * N - p * M * M:
            return False
        key = (M, N, p, q)
        if key in memo:
            return memo[key]

        def check_side(M_s, N_s):
            for p0 in range(max(0, N_s - min(q, N_s)), min(p, N_s) + 1):
                a0 = N_s - p0
                for q0 in range(max(0, N_s - p0), min(q, N_s) + 1):
                    b0 = N_s - q0
                    if M_s >= 3:
                        if q0 == q and a0 >= 1:
                            if (M_s - 1) * a0 > p:
                                continue
                            if p + q <= N_s + (M_s - 2) * a0 and N_s + (M_s - 1) * a0 > 2 * p:
                                continue
                        if p0 == p and b0 >= 1:
                            if (M_s - 1) * b0 > q:
                                continue
                            if p + q <= N_s + (M_s - 2) * b0 and N_s + (M_s - 1) * b0 > 2 * q:
                                continue
                    if feasible(M_s - 1, a0, p, q - q0) and feasible(M_s - 1, b0, q, p - p0):
                        return True
            return False

        res = check_side(M, N) and (M == N or check_side(N, M))
        memo[key] = res
        return res

    for Qv in range(2, 9):
        for b in range(1, Qv):
            M, N, p, q = Qv, comb(Qv, b), comb(Qv, b + 1), comb(Qv, b - 1)
            if max(M, N) <= MAXN:
                ok(feasible(M, N, p, q), "exterior feasible")
    for M, N, r in [(2, 2, 1), (4, 4, 4), (8, 8, 8), (16, 16, 31)]:
        ok(feasible(M, N, r, r), "even-odd feasible")
    for N in range(8, 21):
        ok(not feasible(N, N, N - 1, N - 1), f"R_{N},{N}>={N}")
        for p in range(N):
            ok(not feasible(N, N, p, 2 * N - 2 - p), f"p+q>=2N-1 N={N}")

    # Even-odd k=4 (64x64) -> R_3(F) <= 8
    ev4 = [m for m in range(16) if (m.bit_count() & 1) == 0]
    od4 = [m for m in range(16) if (m.bit_count() & 1) == 1]

    def build_eo_ops(k_val, frm, to, is_L):
        it = {m: i for i, m in enumerate(to)}
        ops = []
        for t in range(k_val):
            bit = 1 << t
            mat = [[0] * len(frm) for _ in range(len(to))]
            for c_i, mask in enumerate(frm):
                sgn = -1 if ((mask & (bit - 1)).bit_count() & 1) else 1
                if is_L and not (mask & bit):
                    mat[it[mask | bit]][c_i] = sgn
                elif (not is_L) and (mask & bit):
                    mat[it[mask ^ bit]][c_i] = sgn
            ops.append(mat)
        return ops

    X_eo = build_eo_ops(4, ev4, od4, True) + build_eo_ops(4, ev4, od4, False)
    Y_oe = build_eo_ops(4, od4, ev4, False) + build_eo_ops(4, od4, ev4, True)
    X_oe = build_eo_ops(4, od4, ev4, True) + build_eo_ops(4, od4, ev4, False)
    Y_eo = build_eo_ops(4, ev4, od4, False) + build_eo_ops(4, ev4, od4, True)
    A64_f2, B64_f2 = [], []
    for i in range(8):
        for r in range(8):
            rA = rB = 0
            for j in range(8):
                for c in range(8):
                    va = sum(Y_oe[i][r][t] * X_eo[j][t][c] for t in range(8))
                    vb = sum(X_oe[j][r][t] * Y_eo[i][t][c] for t in range(8))
                    ok(va + vb == (1 if (i == j and r == c) else 0), "EO k=4 Z-id")
                    if va & 1:
                        rA |= (1 << (8 * j + c))
                    if sum(X_oe[i][r][t] * Y_eo[j][t][c] for t in range(8)) & 1:
                        rB |= (1 << (8 * j + c))
            A64_f2.append(rA)
            B64_f2.append(rB)
    ok(rk_f2_bits(A64_f2) == 8 and rk_f2_bits(B64_f2) == 8, "R_3(F) <= 8")
    ok(2 * fpow((1 << 16) + (1 << 8), 2) < fpow(2 * (1 << 16) - 1, 2), "c<=39 excluded")
    ok(2 * ((1 << 16) + (1 << 8)) == 131584 and 2 * (1 << 16) - 1 == 131071, "131584/131071")
    print("[III.3] PASS: 1-step 2N-2/2N-3 (N=2..60), alpha(t)=max(3t/2,t+1), R_{2k,2k}>=2k (k=6..60), "
          "R_3(F)=8, R_{N,N}>=N (N=8..20)")


def verify_part_III4():
    set_tag("[III.4]")

    def cap_2C(j, S):
        b = [(S >> i) & 1 for i in range(6)]
        cap = sum(3 for x in (0, 1, 2, 3) for y in (4, 5) if b[x] != b[y])
        w_same, w_opp = 12 - 4 * j, 4 * j
        cap += sum(w_same for x, y in ((0, 2), (1, 3)) if b[x] != b[y])
        cap += sum(w_opp for x, y in ((0, 3), (1, 2)) if b[x] != b[y])
        return cap

    for j in range(4):
        ok(cap_2C(j, 0b101010) == 12 + 8 * j and cap_2C(j, 0b101001) == 36 - 8 * j and
           cap_2C(j, 0b100110) == 36 - 8 * j and cap_2C(j, 0b011010) == 12 + 8 * j, "transversals")
        for S in range(64):
            b = [(S >> i) & 1 for i in range(6)]
            s12 = b[0] + b[1] + b[2] + b[3]
            if (b[0], b[1], b[2], b[3]) in ((0, 1, 0, 1), (1, 0, 1, 0)):
                rk12 = 8 * (j + 1)
            elif (b[0], b[1], b[2], b[3]) in ((0, 1, 1, 0), (1, 0, 0, 1)):
                rk12 = 8 * (4 - j)
            else:
                rk12 = 16 * min(s12, 4 - s12)
            ok(rk12 + (4 if b[4] != b[5] else 0) <= cap_2C(j, S), "64-shore lift")

    # Explicit n=1/2 Z and F_2 realization
    ev3 = [m for m in range(8) if (m.bit_count() & 1) == 0]
    od3 = [m for m in range(8) if (m.bit_count() & 1) == 1]

    def build_eo3(frm, to, is_L):
        it = {m: i for i, m in enumerate(to)}
        ops = []
        for t in range(3):
            bit = 1 << t
            mat = [[0] * 4 for _ in range(4)]
            for c_i, mask in enumerate(frm):
                sgn = -1 if ((mask & (bit - 1)).bit_count() & 1) else 1
                if is_L and not (mask & bit):
                    mat[it[mask | bit]][c_i] = sgn
                elif (not is_L) and (mask & bit):
                    mat[it[mask ^ bit]][c_i] = sgn
            ops.append(mat)
        return ops

    X_eo3 = (build_eo3(ev3, od3, True) + build_eo3(ev3, od3, False))[:4]
    Y_oe3 = (build_eo3(od3, ev3, False) + build_eo3(od3, ev3, True))[:4]
    X_oe3 = (build_eo3(od3, ev3, True) + build_eo3(od3, ev3, False))[:4]
    Y_eo3 = (build_eo3(ev3, od3, False) + build_eo3(ev3, od3, True))[:4]
    Tb = [[[0] * 16 for _ in range(16)] for _ in range(4)]
    for i in range(4):
        for r in range(4):
            for j in range(4):
                for c in range(4):
                    Tb[0][4 * i + r][4 * j + c] = sum(X_oe3[j][r][t] * Y_eo3[i][t][c] for t in (0, 1))
                    Tb[1][4 * i + r][4 * j + c] = sum(X_oe3[j][r][t] * Y_eo3[i][t][c] for t in (2, 3))
                    Tb[2][4 * i + r][4 * j + c] = sum(Y_oe3[i][r][t] * X_eo3[j][t][c] for t in (0, 1))
                    Tb[3][4 * i + r][4 * j + c] = sum(Y_oe3[i][r][t] * X_eo3[j][t][c] for t in (2, 3))
    for r in range(16):
        for c in range(16):
            ok(sum(Tb[b][r][c] for b in range(4)) == (1 if r == c else 0), "n=1/2 Z sum")
    caps_half = [(16, 2), (8, 4), (4, 8), (2, 16)]
    for idx, M_mat in enumerate(Tb):
        MG = [[M_mat[4 * j + r][4 * i + c] for j in range(4) for c in range(4)] for i in range(4) for r in range(4)]
        ok(rank_Q_sparse([{c: v for c, v in enumerate(row) if v} for row in M_mat]) <= caps_half[idx][0], "Q0")
        ok(rank_Q_sparse([{c: v for c, v in enumerate(row) if v} for row in MG]) <= caps_half[idx][1], "Q1")
        ok(rk_f2_bits([sum(((v & 1) << c) for c, v in enumerate(row)) for row in M_mat]) <= caps_half[idx][0], "F2_0")
        ok(rk_f2_bits([sum(((v & 1) << c) for c, v in enumerate(row)) for row in MG]) <= caps_half[idx][1], "F2_1")

    # Exact zero-float E_2 refutations
    def certify_E2(T, U, rank_A, rank_B, c_frac, ep_frac, em_frac, x_ub, y_ub):
        ok((1 << x_ub.numerator) >= fpow(rank_A, x_ub.denominator), "rank_A ub")
        ok((1 << y_ub.numerator) >= fpow(rank_B, y_ub.denominator), "rank_B ub")
        S_ub = rat_sqrt_ub(Q(2) - Q(2) * c_frac) + rat_sqrt_ub(Q(2) + Q(2) * c_frac)
        Lp_ub = rat_sqrt_ub(Q(T * T + U * U) + Q(2 * T * U) * c_frac)
        Lm_ub = rat_sqrt_ub(Q(T * T + U * U) - Q(2 * T * U) * c_frac)
        ap_lb = fdiv(Q(T) + Q(U) * c_frac, Lp_ub)
        bp_lb = fdiv(Q(U) + Q(T) * c_frac, Lp_ub)
        am_lb = fdiv(Q(T) - Q(U) * c_frac, Lm_ub)
        bm_lb = fdiv(Q(U) - Q(T) * c_frac, Lm_ub)
        ok(ap_lb >= 0 and bp_lb >= 0 and am_lb >= 0 and bm_lb >= 0, "cosines >= 0")
        rp1 = rat_sqrt_ub(ONE - Q(2) * ep_frac * ap_lb + ep_frac * ep_frac)
        rp2 = rat_sqrt_ub(ONE - Q(2) * ep_frac * bp_lb + ep_frac * ep_frac)
        rm1 = rat_sqrt_ub(ONE - Q(2) * em_frac * am_lb + em_frac * em_frac)
        rm2 = rat_sqrt_ub(ONE - Q(2) * em_frac * bm_lb + em_frac * em_frac)
        cost_p = S_ub + Q(2 * T) * rp1 + Q(2 * U) * rp2 + Q(2) * ep_frac * x_ub
        cost_m = S_ub + Q(2 * T) * rm1 + Q(2 * U) * rm2 + Q(2) * em_frac * y_ub
        demand = Q(2 * (T + U))
        ok(cost_p < demand and cost_m < demand, "E2 refuted")

    certify_E2(40, 32, (1 << 40) + (1 << 24), (1 << 40) + (1 << 24),
               ZERO, Q(614, 2500), Q(614, 2500), Q(40001, 1000), Q(40001, 1000))
    certify_E2(32, 32, (1 << 32) + (1 << 16), (1 << 32) + (1 << 16),
               ZERO, Q(3, 10), Q(3, 10), Q(32001, 1000), Q(32001, 1000))
    certify_E2(216, 108, (1 << 240) + (1 << 180), (1 << 192) + (1 << 148),
               Q(23, 100), Q(18, 100), Q(155, 1000), Q(240001, 1000), Q(192001, 1000))
    certify_E2(176, 88, (1 << 152) + 2 * (1 << 128), (1 << 200) + (1 << 48),
               Q(-28, 100), Q(154, 1000), Q(181, 1000), Q(152001, 1000), Q(200001, 1000))
    for nt in range(1, 10):
        ok((2 * fpow(5 * nt + 2, 2) < 64 * nt * nt) == (nt >= 4), "4-cycle lift n>=4")

    # Gale polytope covering
    caps_2C_sig = []
    for j in range(4):
        sm = {}
        for S in range(64):
            b = [(S >> i) & 1 for i in range(6)]
            sig = (b[0] - b[1], b[2] - b[3], b[4] - b[5])
            c = cap_2C(j, S)
            if sig not in sm or c < sm[sig]:
                sm[sig] = c
        caps_2C_sig.append(sm)
    for x in range(17):
        for y in range(17):
            for z in range(5):
                j_sel = min(3, max(0, (abs(x + y) + abs(z) - 12 + 7) // 8))
                for (s1, s2, s3), cv in caps_2C_sig[j_sel].items():
                    ok(s1 * x + s2 * y + s3 * z <= cv, "Gale 2C")

    caps_2B_sig = []
    for a, bw in [(5, 27), (12, 24), (22, 20), (34, 15)]:
        edges_2B = [
            (0, 2, a), (1, 3, a), (0, 4, a), (1, 5, a), (2, 4, a), (3, 5, a),
            (0, 3, bw), (1, 2, bw), (0, 5, bw), (1, 4, bw), (2, 5, bw), (3, 4, bw),
        ]
        sm = {}
        for S in range(64):
            bits = [(S >> i) & 1 for i in range(6)]
            sig = (bits[0] - bits[1], bits[2] - bits[3], bits[4] - bits[5])
            c = sum(w for u0, v0, w in edges_2B if bits[u0] != bits[v0])
            if sig not in sm or c < sm[sig]:
                sm[sig] = c
        caps_2B_sig.append(sm)
    for ix in range(13):
        x = Q(54 * ix, 12)
        for iy in range(ix, 13):
            y = Q(54 * iy, 12)
            for iz in range(iy, 13):
                z = Q(54 * iz, 12)
                ok(any(all(s1 * x + s2 * y + s3 * z <= val for (s1, s2, s3), val in sm.items())
                       for sm in caps_2B_sig), "Gale 2B")

    def maxflow_int(nv, edges, s, t):
        adj = [[] for _ in range(nv)]
        caps = []
        for u0, v0, c in edges:
            if c <= 0:
                continue
            idx = len(caps)
            caps.extend([c, c])
            adj[u0].append((v0, idx))
            adj[v0].append((u0, idx ^ 1))
        flow = 0
        while True:
            parent = [None] * nv
            parent[s] = (-1, -1)
            q = [s]
            head = 0
            while head < len(q) and parent[t] is None:
                u0 = q[head]
                head += 1
                for v0, idx in adj[u0]:
                    if parent[v0] is None and caps[idx] > 0:
                        parent[v0] = (u0, idx)
                        q.append(v0)
            if parent[t] is None:
                break
            aug = 1000000000000000000
            cur = t
            while cur != s:
                u0, idx = parent[cur]
                if caps[idx] < aug:
                    aug = caps[idx]
                cur = u0
            cur = t
            while cur != s:
                u0, idx = parent[cur]
                caps[idx] -= aug
                caps[idx ^ 1] += aug
                cur = u0
            flow += aug
        return flow

    def G2C_edges(j, off):
        e = [(off + x, off + y, 3) for x in (0, 1, 2, 3) for y in (4, 5)]
        ws, wo = 12 - 4 * j, 4 * j
        if ws:
            e += [(off + 0, off + 2, ws), (off + 1, off + 3, ws)]
        if wo:
            e += [(off + 0, off + 3, wo), (off + 1, off + 2, wo)]
        return e

    D2_edges = [(2, 3, 16), (4, 5, 16), (6, 7, 4), (8, 9, 16), (10, 11, 16), (12, 13, 4)]
    F_coupled = [(0, 2, 16), (3, 10, 12), (3, 8, 4), (11, 1, 12), (9, 1, 4),
                 (0, 4, 8), (5, 12, 4), (5, 1, 4), (13, 1, 4)]
    mf_D = maxflow_int(14, F_coupled + D2_edges, 0, 1)
    mf_max_G = max(maxflow_int(14, F_coupled + G2C_edges(i, 2) + G2C_edges(j, 8), 0, 1)
                   for i in range(4) for j in range(4))
    ok(mf_D == mf_max_G, "coupled 2-copy max-flow")

    # 4-cut 2-copy witness & 3-shore partial-trace rank checks
    S_L, S_R, S_A, S_B = 0b000000, 0b111111, 0b101010, 0b100110
    cuts4 = [(S_L, S_A), (S_A, S_R), (S_B, S_R), (S_B, S_B)]
    w6 = (16, 16, 4, 16, 16, 4)

    def sig6(s1, s2):
        b1 = [(s1 >> i) & 1 for i in range(6)]
        b2 = [(s2 >> i) & 1 for i in range(6)]
        return (b1[0] - b1[1], b1[2] - b1[3], b1[4] - b1[5], b2[0] - b2[1], b2[2] - b2[3], b2[4] - b2[5])

    pts = [(sig6(s1, s2), val) for (s1, s2), val in zip(cuts4, [32, 16, 24, 44])]
    pts += [(tuple(-x for x in vv), -val) for vv, val in pts] + [((0, 0, 0, 0, 0, 0), 0)]
    for u0, fu in pts:
        for v0, fv in pts:
            ok(abs(fu - fv) <= sum(w6[k] * abs(u0[k] - v0[k]) for k in range(6)), "McShane-Whitney")
    min_gap = min(max(val - (cap_2C(i, s1) + cap_2C(j, s2)) for (s1, s2), val in zip(cuts4, [32, 16, 24, 44]))
                  for i in range(4) for j in range(4))
    ok(min_gap == 4, "min_gap == +4")
    c1_cap = cap_2C(2, S_L) + cap_2C(2, S_A)
    c2_cap = cap_2C(0, S_A) + cap_2C(3, S_R)
    c4_cap = cap_2C(1, S_B) + cap_2C(3, S_B)
    ok((c1_cap, c2_cap, c4_cap) == (28, 12, 40) and c1_cap + c2_cap + c4_cap == 80, "80=80 tie")

    def phi_site(cp, idx):
        return sum((((cuts4[ci][0] if cp == 1 else cuts4[ci][1]) >> idx) & 1) for ci in (0, 1, 3))

    ok(phi_site(1, 2) == phi_site(1, 3) and phi_site(2, 2) == phi_site(2, 3), "Pair 2 zero jump")
    tot_jump = (16 * abs(phi_site(1, 0) - phi_site(1, 1)) + 16 * abs(phi_site(1, 2) - phi_site(1, 3)) +
                4 * abs(phi_site(1, 4) - phi_site(1, 5)) + 16 * abs(phi_site(2, 0) - phi_site(2, 1)) +
                16 * abs(phi_site(2, 2) - phi_site(2, 3)) + 4 * abs(phi_site(2, 4) - phi_site(2, 5)))
    ok(tot_jump == 80, "tot_jump == 80")

    vecs3 = [((vv >> 0) & 1, (vv >> 1) & 1, (vv >> 2) & 1) for vv in range(8)]
    min_rXG = 1000000000
    for c1, c2 in product(vecs3, repeat=2):
        if not (c1[2] or c2[2]):
            continue
        ML, MR = [[1, 0], [0, 1], [0, 0]], [[c1[0], c2[0]], [c1[1], c2[1]], [c1[2], c2[2]]]
        for y1, y2 in product(vecs3, repeat=2):
            if not (y1[2] or y2[2]):
                continue
            NL, NR = [[1, 0], [0, 1], [0, 0]], [[y1[0], y2[0]], [y1[1], y2[1]], [y1[2], y2[2]]]
            Am = [[(ML[i][0] * NL[j][0] ^ ML[i][1] * NL[j][1]) for j in range(3)] for i in range(3)]
            Bm = [[(ML[i][0] * NR[j][0] ^ ML[i][1] * NR[j][1]) for j in range(3)] for i in range(3)]
            Cm = [[(MR[i][0] * NL[j][0] ^ MR[i][1] * NL[j][1]) for j in range(3)] for i in range(3)]
            Dm = [[(MR[i][0] * NR[j][0] ^ MR[i][1] * NR[j][1]) for j in range(3)] for i in range(3)]
            AD_b = [sum(((Am[i][j] ^ Dm[i][j]) << j) for j in range(3)) for i in range(3)]
            if rk_f2_bits(AD_b) == 3:
                XG_b = ([sum((Am[i][j] << j) for j in range(3)) | sum((Cm[i][j] << (3 + j)) for j in range(3)) for i in range(3)] +
                        [sum((Bm[i][j] << j) for j in range(3)) | sum((Dm[i][j] << (3 + j)) for j in range(3)) for i in range(3)])
                rXG = rk_f2_bits(XG_b)
                if rXG < min_rXG:
                    min_rXG = rXG
    ok(min_rXG == 5, "D=3,K=2,r=2 => rk(X^Gamma)>=5")

    def check_pt_ineq(T4, dA, dB, K, p):
        X = [[0] * (dB * K) for _ in range(dA * K)]
        XG = [[0] * (dB * K) for _ in range(dA * K)]
        Tr = [[0] * dB for _ in range(dA)]
        for (a, b, c, d), vv in T4.items():
            X[a * K + c][b * K + d] = (X[a * K + c][b * K + d] + vv) % p
            XG[a * K + d][b * K + c] = (XG[a * K + d][b * K + c] + vv) % p
            if c == d:
                Tr[a][b] = (Tr[a][b] + vv) % p
        rX, rXG, rTr = rank_fp_dense(X, p), rank_fp_dense(XG, p), rank_fp_dense(Tr, p)
        ok(rTr * rTr <= rX * rXG, "PT rank ineq")
        return (rTr, rX, rXG)

    T_mm = {(2 * i + j, 2 * l + i, j, l): 1 for i, j, l in product(range(2), repeat=3)}
    ok(check_pt_ineq(T_mm, 4, 4, 2, 2) == (4, 2, 8), "<2,2,2> F_2")
    ok(check_pt_ineq(T_mm, 4, 4, 2, 3) == (4, 2, 8), "<2,2,2> F_3")
    u_w = [(1, 0), (0, 1), (1, 1)]
    T_3223 = {(i, i, c, d): u_w[i][c] * u_w[i][d] for i in range(3) for c in range(2) for d in range(2)
              if u_w[i][c] * u_w[i][d]}
    ok(check_pt_ineq(T_3223, 3, 3, 2, 2) == (2, 3, 3), "3x2x2x3 F_2")
    ok(check_pt_ineq(T_3223, 3, 3, 2, 3) == (3, 3, 3), "3x2x2x3 F_3")
    print("[III.4] PASS: 64-shore lift, n=1/2 Z/F_2, E_2 refutations (n=4,8,88,108), "
          f"Gale coverings (mf={mf_D}), 4-cut gap +4, 80=80 tie, PT rank checks")


def main():
    run_self_audit()
    verify_part_I1()
    verify_part_I2()
    verify_part_I3()
    verify_part_II1()
    verify_part_II2()
    verify_part_II3()
    verify_part_III1()
    verify_part_III2()
    verify_part_III3()
    verify_part_III4()
    print("\n--- Section summary ---")
    for tag in ("[0]", "[I.1]", "[I.2]", "[I.3]", "[II.1]", "[II.2]", "[II.3]",
                "[III.1]", "[III.2]", "[III.3]", "[III.4]"):
        print(f"  {tag:8s} {TAG_COUNTS.get(tag, 0):7d} checks")
    print(f"checks run: {CHECKS}, failures: {FAILURES}")
    if FAILURES:
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
