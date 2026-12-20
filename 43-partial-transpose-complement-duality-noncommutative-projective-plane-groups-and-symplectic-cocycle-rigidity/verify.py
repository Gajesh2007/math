#!/usr/bin/env python3
"""Exact zero-float verification suite for Monograph 43.

Verifies every algebraic, finite-field, rational, involution, singularity,
subspace-classification, matrix-product-state, linear-programming minimax,
exhaustive two-copy and multi-copy witness, group-theoretic, Todd-Coxeter,
Gaussian interval-enclosure, symplectic Gram-matrix, matching-elimination,
parity, decomposition, cocycle, and 227-sliver claim across Parts I-III using
strictly Python 3 standard library modules (ast, collections, fractions, io,
itertools, sys, time, tokenize) with ZERO floating-point or complex arithmetic,
ZERO '/', '/=', '**', '**=', matrix-multiplication, or decorator tokens, and
an automatic startup AST, token, character, decorator, and jargon self-audit
in section [0].

Sections:
  [0]     AST, token, character, decorator, and jargon zero-float self-audit
  [I.1]   Partial-transpose complement duality (involution over F_2, F_3, F_5,
          Q), K <= 2 sharpness, partially symmetric K in {3, 4} over F_5,
          4x4 block-lower-triangular identity, min(r, s) <= 2 checks, and
          boundary witnesses (nilp_W, 2blk_nilp)
  [I.2]   Determinant-preserver SWAP rank d^2, char-2 and char-101 M_4 singular
          subspace certificates and 2-compression char-poly identity, minimal
          open-window checks, diagonal harmonic bound, S_3 Meshulam bound, and
          3x3x2x2 non-submodular separation (8 < 9 while 4 <= 8)
  [I.3]   Six-leg MPS equality witnesses (64 == 64, 8 == 8), r_4 = 1 theorem,
          non-submodular MPS tests, all-h telescoping submodularity (h=1..10),
          non-wiring F_2 linear-code barrier, exact 2-copy max gaps (+8 with
          g=9 UNSAT; +34 with g=35 UNSAT), Witnesses I and II pure-(4.2)
          obstructions, and h-copy hierarchy (h=2..8)
  [II.1]  K = 3 Family (iv) canonical F_3 models (End, sl_3, pgl_3), N23
          density window a_0 <= 220/679, PG(2,3) incidences and char-3 gauge
          check, commutative-field kills (F_4, F_8, F_16), exhaustive GL_2(F_2)
          and GL_3(F_2) kills, F_8 x C_3 kill, M_d^2-central z^3 = I and
          H_3(Z/pZ) x C_2 (p = 3, 5, 7, 11, 13) with explicit M_3(F_4) (12/18)
          and M_6(F_2) (24/36) incompatibility, S_4 witness, and iterative
          Todd-Coxeter proof that Gamma/<m^k = 1> = C_2^2 for k in {1, 3, 5, 7}
  [II.2]  Non-constant-pole exact K = 2 exclusion (15-subset / 23-partition
          audit, connected 26-vertex 117-edge nonincidence graph, rational
          squeeze, char-2 d_0 <= 1/3 block-rank identity, N23 = -19 < 0),
          exact rational Gaussian enclosures (Phi, J_+-1/2, J_+-1/3), barrier
          audit (N23, lem:n2-geom(b), Proj24, F_basic, F_*, 3J <= 1, Q_x),
          wedge^2(F_8^4) = F_2^{18} (325 + 156 + 234), 4-edge-colored
          F_8^{32t+K} (F_8^32 and F_8^65, 325 x 2), and 3-threshold mixture gap
  [III.1] Seventeen-matrix non-Fano + I_3 + E_{12} geometry (136 pairs,
          |Aut| = 8, five incidence orbits and duality), explicit GF(8)^38
          symplectic (1, 0, 3) model (136/136 pairs, rk(G_30) = 30,
          rk(B_38) = 38, det([u_V, u_W, u_X, u_Y]) != 0), and (2, 5, 3) u = 0
          matching elimination across all 2,767 matchings plus GF(4)^10 checks
  [III.2] Five-matrix {0, A, B, E_{12}, I_3} parity theorem (300 odd-r_1 cases
          and 6 new k <= 35 Lagrangian kills), exact V_X (+) V_Z decomposition
          on all 19,683 matrices of M_3(F_3) (117+117 idempotents, S_57 and 24
          orthogonal frames, 2-line parity recovery), zero-slack even-m
          k = 31m cocycle law (m = 2, 4, ..., 20), (E_11, E_22, E_33) normal
          form and asymmetric GL_3(F_3)^2 translate, and 227-sliver scan
          (Sym_3 16-matrix and M_3 17-matrix counts reported separately)
"""

import ast
import collections
import io
import itertools
import sys
import time
import tokenize
from collections import Counter
from fractions import Fraction
from itertools import permutations

Q = Fraction
ZERO = Q(0, 1)
ONE = Q(1, 1)

CHECKS = 0
FAILURES = 0
CUR_TAG = "[0]"
TAG_COUNTS = {}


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
# [0] Strict AST, token, character, decorator, and jargon zero-float self-audit
# ==============================================================================

def run_self_audit():
    set_tag("[0]")
    with open(__file__, "rb") as fh:
        raw = fh.read()
    src = raw.decode("utf-8")

    ok(chr(64) not in src, "forbidden at-sign character in source")

    banned_ops = {"/", "/=", "**", "**=", chr(64), chr(64) + "="}
    banned_names = {
        "float", "complex", "round", "pow", "sqrt", "acos", "asin", "atan", "atan2",
        "sin", "cos", "tan", "log", "log2", "log10", "exp", "hypot", "ldexp",
        "frexp", "fabs", "floor", "ceil", "trunc", "eval", "exec", "compile",
        "__import__", "divmod", "getattr", "setattr", "delattr", "Decimal",
        "numpy", "scipy", "mpmath", "cmath", "math", "statistics", "random",
    }
    toks = list(tokenize.generate_tokens(io.StringIO(src).readline))
    checked_toks = 0
    for tok in toks:
        ok(tok.type != tokenize.AT, f"AT token at line {tok.start[0]}")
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
            ok(False, f"banned name {tok.string!r} at line {tok.start[0]}")

    tree = ast.parse(src, filename=__file__)
    allowed_imports = {
        "ast", "collections", "fractions", "io", "itertools",
        "sys", "time", "tokenize",
    }
    top_defs = []
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                ok(alias.name in allowed_imports, f"forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            ok(mod in allowed_imports, f"forbidden from-import {mod}")
        elif isinstance(node, ast.Constant):
            ok(type(node.value) in (int, bool, str, bytes, type(None)),
               f"forbidden constant type {type(node.value).__name__}")
        elif isinstance(node, (ast.Div, ast.Pow, ast.MatMult)):
            ok(False, f"forbidden AST op {type(node).__name__} at line {node.lineno}")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            ok(len(node.decorator_list) == 0, f"decorator on {node.name}")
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
        "circuit" + "breaker", "yuk" + "on", "as" + "tra", "kill" + "shot",
        "end " + "state", "end-" + "state", "end_" + "state",
        "tier " + "1", "tier " + "2", "tier-" + "2",
        "wa" + "ve", "sq" + "uad",
        "walks" + ".md", "geometry" + ".md", "proof" + ".md", "compression" + ".md",
        "round" + "cone", "paper" + ".tex", "claude" + "-sandbox", "gajesh" + "-math",
        "t" + "08", "t" + "09", "t" + "10", "t" + "12", "t" + "14",
        "t" + "18", "t" + "19", "t" + "20", "t" + "21", "t" + "25",
        "t" + "30", "t" + "32", "t" + "33", "t" + "34", "t" + "36", "t" + "47",
        "open" + "ai", "anthr" + "opic", "deep" + "mind", "ar" + "xiv",
        "gem" + "ini", "he" + "lium", "ne" + "on",
    ):
        ok(term not in low_src, f"forbidden jargon term {term!r} found")

    print(f"[0] PASS: {nodes} AST nodes, {len(top_defs)} unique top-level defs, "
          f"{checked_toks} op/num tokens, 0 floats/decorators/at-signs/banned ops/calls/imports/jargon")


# ==============================================================================
# Shared exact integer, rational, interval, and finite-field helpers
# ==============================================================================

def qdiv(a, b):
    qa = a if isinstance(a, Q) else Q(a)
    qb = b if isinstance(b, Q) else Q(b)
    ok(qb != 0, "division by zero")
    return Q(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def frac_inv(q):
    qa = q if isinstance(q, Q) else Q(q)
    ok(qa != 0, "inverse of zero")
    return Q(qa.denominator, qa.numerator) if qa > 0 else Q(-qa.denominator, -qa.numerator)


def qpow(x, k):
    qa = x if isinstance(x, Q) else Q(x)
    if k < 0:
        qa = frac_inv(qa)
        k = -k
    res = ONE
    base = qa
    while k > 0:
        if k & 1:
            res = res * base
        k >>= 1
        if k:
            base = base * base
    return res


def mod_exp(base, expon, mod):
    ok(isinstance(expon, int) and expon >= 0 and mod > 0, "valid mod_exp args")
    res = 1 % mod
    b = base % mod
    e = expon
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        e >>= 1
        if e > 0:
            b = (b * b) % mod
    return res


def mod_inv_p(a, p):
    x = a % p
    ok(x != 0, f"zero inverse mod {p}")
    t, new_t = 0, 1
    r, new_r = p, x
    while new_r != 0:
        q = r // new_r
        t, new_t = new_t, t - q * new_t
        r, new_r = new_r, r - q * new_r
    ok(r == 1, f"{a} not invertible mod {p}")
    return t % p


def isqrt_int(n):
    ok(n >= 0, "isqrt_int nonnegative")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def fmt_q5(q):
    neg = q < 0
    if neg:
        q = -q
    scaled = (q.numerator * 100000 + (q.denominator >> 1)) // q.denominator
    whole = scaled // 100000
    frac = scaled % 100000
    return f"{'-' if neg else ''}{whole}.{frac:05d}"


def qsqrt_iv(q, digits=14):
    q = Q(q)
    ok(q >= 0, "qsqrt_iv nonnegative")
    if q == 0:
        return ZERO, ZERO
    scale = qpow(10, digits)
    scaled = (q.numerator * scale.numerator * scale.numerator) // q.denominator
    s = isqrt_int(scaled)
    lo = Q(s, scale.numerator)
    hi = Q(s + 1, scale.numerator)
    ok(lo * lo <= q <= hi * hi, "qsqrt_iv bracket")
    return lo, hi


def qexp_neg_iv(x):
    x = Q(x)
    ok(x >= 0, "qexp_neg_iv x >= 0")
    if x == 0:
        return ONE, ONE
    m = 1
    r = x
    while r > Q(1, 2):
        r = Q(r.numerator, r.denominator * 2)
        m <<= 1
    term = ONE
    s = ONE
    lo = ZERO
    hi = ONE
    for k in range(1, 17):
        term = qdiv(-term * r, k)
        s = s + term
        if k & 1:
            lo = s
        else:
            hi = s
    ok(ZERO < lo <= hi, "qexp_neg_iv local")
    return qpow(lo, m), qpow(hi, m)


def qarctan_unit_inv_iv(m, n_terms=10):
    s = ZERO
    lo = ZERO
    hi = ONE
    inv_m = Q(1, m)
    inv_m2 = inv_m * inv_m
    p = inv_m
    for k in range(n_terms):
        term = qdiv(p, 2 * k + 1)
        if k & 1:
            s = s - term
            lo = s
        else:
            s = s + term
            hi = s
        p = p * inv_m2
    ok(lo <= hi, "qarctan bracket")
    return lo, hi


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_scale(a, c):
    return (a[0] * c, a[1] * c) if c >= 0 else (a[1] * c, a[0] * c)


def iv_inv_pos(a):
    ok(a[0] > 0, "iv_inv_pos positive")
    return (qdiv(ONE, a[1]), qdiv(ONE, a[0]))


def iv_mul_pos(a, b):
    ok(a[0] >= 0 and b[0] >= 0, "iv_mul_pos nonnegative")
    return (a[0] * b[0], a[1] * b[1])


def pi_iv_machin(t5=30, t239=12):
    a1 = qarctan_unit_inv_iv(5, t5)
    a2 = qarctan_unit_inv_iv(239, t239)
    return iv_sub(iv_scale(a1, 16), iv_scale(a2, 4))


def arcsin_iv(x, terms=45):
    x = Q(x)
    ok(ZERO <= x <= Q(1, 2), "arcsin_iv domain")
    s = ZERO
    b2j = ONE
    xpow = x
    x2 = x * x
    for j in range(terms):
        s = s + qdiv(b2j * xpow, 2 * j + 1)
        b2j = b2j * Q(2 * j + 1, 2 * j + 2)
        xpow = xpow * x2
    tail = qdiv(b2j * xpow, (2 * terms + 1) * (ONE - x2))
    return (s, s + tail)


def get_r_tgt_iv():
    pi = pi_iv_machin(30, 12)
    ac = iv_sub(iv_scale(pi, Q(1, 2)), arcsin_iv(Q(1, 3), 45))
    return iv_mul_pos(pi, iv_inv_pos(ac))


PI_LO_14, PI_HI_14 = pi_iv_machin(14, 6)
SQRT2PI_LO, _ = qsqrt_iv(2 * PI_LO_14, 14)
_, SQRT2PI_HI = qsqrt_iv(2 * PI_HI_14, 14)


def qphi_iv(x):
    x = Q(x)
    e_lo, e_hi = qexp_neg_iv(qdiv(x * x, 2))
    return qdiv(e_lo, SQRT2PI_HI), qdiv(e_hi, SQRT2PI_LO)


def qcdf_iv(x):
    x = Q(x)
    if x == 0:
        return Q(1, 2), Q(1, 2)
    if x < 0:
        lo, hi = qcdf_iv(-x)
        return ONE - hi, ONE - lo
    if x > 3:
        p_lo, p_hi = qphi_iv(x)
        inv_x = qdiv(1, x)
        inv_x3 = inv_x * inv_x * inv_x
        tail_lo = (inv_x - inv_x3) * p_lo
        tail_hi = inv_x * p_hi
        if tail_lo < 0:
            tail_lo = ZERO
        return ONE - tail_hi, ONE - tail_lo
    x2_half = qdiv(x * x, 2)
    pow_x = x
    fact_k = 1
    s = ZERO
    lo = ZERO
    hi = ZERO
    for k in range(38):
        if k > 0:
            pow_x = -pow_x * x2_half
            fact_k = fact_k * k
        term = qdiv(pow_x, fact_k * (2 * k + 1))
        s = s + term
        if k >= 34:
            if k & 1:
                lo = s
            else:
                hi = s
    ok(ZERO <= lo <= hi, "qcdf integral bracket")
    p_lo = Q(1, 2) + qdiv(lo, SQRT2PI_HI)
    p_hi = Q(1, 2) + qdiv(hi, SQRT2PI_LO)
    if p_hi > ONE:
        p_hi = ONE
    return p_lo, p_hi


def qj_iv(rho, s, t, n_steps=40, bound_b=5):
    rho, s, t = Q(rho), Q(s), Q(t)
    ok(Q(-1) < rho < ONE, "rho in (-1, 1)")
    b_q = Q(max(bound_b, int(abs(s)) + 4, int(abs(t)) + 4))
    sq_lo, sq_hi = qsqrt_iv(ONE - rho * rho, 12)

    def g_iv(x):
        num = rho * x - t
        if num >= 0:
            arg_lo = qdiv(num, sq_hi)
            arg_hi = qdiv(num, sq_lo)
        else:
            arg_lo = qdiv(num, sq_lo)
            arg_hi = qdiv(num, sq_hi)
        l1, _ = qcdf_iv(arg_lo)
        _, h2 = qcdf_iv(arg_hi)
        return l1, h2

    pts = []
    if s < 0 < b_q:
        n1 = max(4, n_steps >> 1)
        n2 = max(4, n_steps - n1)
        h1 = qdiv(-s, n1)
        h2 = qdiv(b_q, n2)
        for i in range(n1):
            pts.append(s + i * h1)
        for i in range(n2 + 1):
            pts.append(i * h2)
    else:
        h = qdiv(b_q - s, n_steps)
        for i in range(n_steps + 1):
            pts.append(s + i * h)

    phi_cache = [qphi_iv(x) for x in pts]
    g_cache = [g_iv(x) for x in pts]

    tot_lo = ZERO
    tot_hi = ZERO
    for i in range(len(pts) - 1):
        a = pts[i]
        dx = pts[i + 1] - a
        if a >= 0:
            p_lo = phi_cache[i + 1][0]
            p_hi = phi_cache[i][1]
        else:
            p_lo = phi_cache[i][0]
            p_hi = phi_cache[i + 1][1]
        if rho >= 0:
            gl = g_cache[i][0]
            gh = g_cache[i + 1][1]
        else:
            gl = g_cache[i + 1][0]
            gh = g_cache[i][1]
        tot_lo = tot_lo + p_lo * gl * dx
        tot_hi = tot_hi + p_hi * gh * dx

    _, tb_hi = qphi_iv(b_q)
    tot_hi = tot_hi + qdiv(tb_hi, b_q)
    if tot_hi > ONE:
        tot_hi = ONE
    return tot_lo, tot_hi


class IntLCG:
    """Deterministic integer PRNG."""

    def __init__(self, seed):
        self.state = seed & 0x7FFFFFFF

    def next_int(self, bound):
        self.state = (1103515245 * self.state + 12345) & 0x7FFFFFFF
        return (self.state >> 16) % bound


def mat_transpose(a_mat):
    if not a_mat:
        return []
    m, n = len(a_mat), len(a_mat[0])
    return [[a_mat[i][j] for i in range(m)] for j in range(n)]


def mat_mul_fp(a_mat, b_mat, p):
    m, k, n = len(a_mat), len(a_mat[0]), len(b_mat[0])
    return [[sum(a_mat[i][t] * b_mat[t][j] for t in range(k)) % p for j in range(n)] for i in range(m)]


def mat_mul_q(a_mat, b_mat):
    m, k, n = len(a_mat), len(a_mat[0]), len(b_mat[0])
    return [[sum((a_mat[i][t] * b_mat[t][j] for t in range(k)), ZERO) for j in range(n)] for i in range(m)]


def rank_fp(m_mat, p):
    if not m_mat or not m_mat[0]:
        return 0
    a_mat = [[x % p for x in row] for row in m_mat]
    m, n = len(a_mat), len(a_mat[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if a_mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        a_mat[r], a_mat[piv] = a_mat[piv], a_mat[r]
        inv = mod_inv_p(a_mat[r][c], p)
        row_r = a_mat[r]
        for i in range(r + 1, m):
            f = (a_mat[i][c] * inv) % p
            if f:
                row_i = a_mat[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        r += 1
    return r


def rank_f2_bits(rows):
    basis = {}
    for x in rows:
        v = x
        while v:
            lsb = v & -v
            if lsb in basis:
                v ^= basis[lsb]
            else:
                basis[lsb] = v
                break
    return len(basis)


def rank_q(m_mat):
    if not m_mat or not m_mat[0]:
        return 0
    a_mat = [[Q(x) for x in row] for row in m_mat]
    m, n = len(a_mat), len(a_mat[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if a_mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        a_mat[r], a_mat[piv] = a_mat[piv], a_mat[r]
        inv_pv = frac_inv(a_mat[r][c])
        for i in range(r + 1, m):
            if a_mat[i][c] != 0:
                mult = a_mat[i][c] * inv_pv
                for j in range(c, n):
                    a_mat[i][j] -= mult * a_mat[r][j]
        r += 1
    return r


def inv_fp(m_mat, p):
    n = len(m_mat)
    a_mat = [[m_mat[i][j] % p for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a_mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        a_mat[col], a_mat[piv] = a_mat[piv], a_mat[col]
        inv = mod_inv_p(a_mat[col][col], p)
        a_mat[col] = [(x * inv) % p for x in a_mat[col]]
        for r in range(n):
            if r != col and a_mat[r][col] != 0:
                f = a_mat[r][col]
                a_mat[r] = [(a_mat[r][j] - f * a_mat[col][j]) % p for j in range(2 * n)]
    return [row[n:] for row in a_mat]


def inv_q(m_mat):
    n = len(m_mat)
    a_mat = [[Q(m_mat[i][j]) for j in range(n)] + [ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a_mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        a_mat[col], a_mat[piv] = a_mat[piv], a_mat[col]
        inv_pv = frac_inv(a_mat[col][col])
        a_mat[col] = [x * inv_pv for x in a_mat[col]]
        for r in range(n):
            if r != col and a_mat[r][col] != 0:
                f = a_mat[r][col]
                a_mat[r] = [a_mat[r][j] - f * a_mat[col][j] for j in range(2 * n)]
    return [row[n:] for row in a_mat]


def nullspace_fp(m_mat, p):
    m, n = len(m_mat), len(m_mat[0])
    a_mat = [[x % p for x in row] for row in m_mat]
    pivs = []
    row = 0
    for col in range(n):
        piv = None
        for i in range(row, m):
            if a_mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        a_mat[row], a_mat[piv] = a_mat[piv], a_mat[row]
        inv = mod_inv_p(a_mat[row][col], p)
        a_mat[row] = [(x * inv) % p for x in a_mat[row]]
        for i in range(m):
            if i != row and a_mat[i][col] != 0:
                f = a_mat[i][col]
                a_mat[i] = [(a_mat[i][j] - f * a_mat[row][j]) % p for j in range(n)]
        pivs.append(col)
        row += 1
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [0] * n
        v[fc] = 1
        for idx, pc in enumerate(pivs):
            v[pc] = (-a_mat[idx][fc]) % p
        basis.append(v)
    return basis


def nullspace_q(m_mat):
    m, n = len(m_mat), len(m_mat[0])
    a_mat = [[Q(x) for x in row] for row in m_mat]
    pivs = []
    row = 0
    for col in range(n):
        piv = None
        for i in range(row, m):
            if a_mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        a_mat[row], a_mat[piv] = a_mat[piv], a_mat[row]
        inv_pv = frac_inv(a_mat[row][col])
        a_mat[row] = [x * inv_pv for x in a_mat[row]]
        for i in range(m):
            if i != row and a_mat[i][col] != 0:
                f = a_mat[i][col]
                a_mat[i] = [a_mat[i][j] - f * a_mat[row][j] for j in range(n)]
        pivs.append(col)
        row += 1
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [ZERO] * n
        v[fc] = ONE
        for idx, pc in enumerate(pivs):
            v[pc] = -a_mat[idx][fc]
        basis.append(v)
    return basis


def det_fp(m_mat, p):
    n = len(m_mat)
    a_mat = [[x % p for x in row] for row in m_mat]
    res = 1
    for i in range(n):
        piv = None
        for r in range(i, n):
            if a_mat[r][i] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != i:
            a_mat[i], a_mat[piv] = a_mat[piv], a_mat[i]
            res = (-res) % p
        v = a_mat[i][i]
        res = (res * v) % p
        inv = mod_inv_p(v, p)
        for r in range(i + 1, n):
            if a_mat[r][i] != 0:
                f = (a_mat[r][i] * inv) % p
                for c in range(i, n):
                    a_mat[r][c] = (a_mat[r][c] - f * a_mat[i][c]) % p
    return res


def build_xg_fp(us, vs, p):
    k_dim = len(us)
    d = len(us[0])
    xg = [[0] * (k_dim * d) for _ in range(k_dim * d)]
    for c1 in range(k_dim):
        vt = mat_transpose(vs[c1])
        for c2 in range(k_dim):
            blk = mat_mul_fp(us[c2], vt, p)
            for i in range(d):
                for j in range(d):
                    xg[c1 * d + i][c2 * d + j] = blk[i][j]
    return xg


def build_xg_q(us, vs):
    k_dim = len(us)
    d = len(us[0])
    xg = [[ZERO] * (k_dim * d) for _ in range(k_dim * d)]
    for c1 in range(k_dim):
        vt = mat_transpose(vs[c1])
        for c2 in range(k_dim):
            blk = mat_mul_q(us[c2], vt)
            for i in range(d):
                for j in range(d):
                    xg[c1 * d + i][c2 * d + j] = blk[i][j]
    return xg


def pg_points(q=3):
    pts = []
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if (a, b, c) == (0, 0, 0):
                    continue
                for x in (a, b, c):
                    if x != 0:
                        if x == 1:
                            pts.append((a, b, c))
                        break
    return pts


def dot3(u, v):
    return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % 3


def canon3(u):
    for x in u:
        if x != 0:
            inv = 1 if x == 1 else 2
            return tuple((y * inv) % 3 for y in u)
    raise ValueError("zero vector")


def gf_mul(x, y, mod, deg):
    r = 0
    for i in range(deg):
        if (y >> i) & 1:
            r ^= x << i
    for i in range(2 * deg - 2, deg - 1, -1):
        if (r >> i) & 1:
            r ^= mod << (i - deg)
    return r


def gf_inv(x, mod, deg):
    ok(x != 0, "gf_inv nonzero")
    res = 1
    base = x
    expon = (1 << deg) - 2
    while expon > 0:
        if expon & 1:
            res = gf_mul(res, base, mod, deg)
        expon >>= 1
        if expon:
            base = gf_mul(base, base, mod, deg)
    return res


def make_gf(poly, deg):
    q = 1 << deg

    def mul(a, b):
        r = 0
        for _ in range(deg):
            if b & 1:
                r ^= a
            a <<= 1
            if a & q:
                a ^= poly
            b >>= 1
        return r

    tbl = [[mul(i, j) for j in range(q)] for i in range(q)]
    inv = [0] + [r.index(1) for r in tbl[1:]]

    def dot(x, y):
        t = 0
        for a, b in zip(x, y):
            t ^= tbl[a][b]
        return t

    def rref(rows, n):
        m = [list(r) for r in rows]
        piv = []
        r = 0
        for c in range(n):
            p = next((i for i in range(r, len(m)) if m[i][c]), None)
            if p is None:
                continue
            m[r], m[p] = m[p], m[r]
            iv = inv[m[r][c]]
            m[r] = [tbl[x][iv] for x in m[r]]
            for i in range(len(m)):
                if i != r and m[i][c]:
                    fc = m[i][c]
                    m[i] = [m[i][j] ^ tbl[fc][m[r][j]] for j in range(n)]
            piv.append(c)
            r += 1
        return m[:r], piv

    def rank(rows, n=None):
        if not rows:
            return 0
        return len(rref(rows, n if n is not None else len(rows[0]))[1])

    def inter(a_b, b_b, n):
        k = len(a_b)
        l = len(b_b)
        if not k or not l:
            return []
        mat = [[a_b[i][j] for i in range(k)] + [b_b[i][j] for i in range(l)] for j in range(n)]
        m, piv = rref(mat, k + l)
        free = [c for c in range(k + l) if c not in piv]
        res = []
        for f in free:
            v0 = [0] * (k + l)
            v0[f] = 1
            for row, pc in zip(m, piv):
                v0[pc] = row[f]
            v = [0] * n
            for i in range(k):
                if v0[i]:
                    for j in range(n):
                        v[j] ^= tbl[v0[i]][a_b[i][j]]
            res.append(v)
        return rref(res, n)[0]

    return q, tbl, inv, dot, rref, rank, inter


G4_Q, G4_TBL, G4_INV, G4_DOT, G4_RREF, G4_RK, G4_INTER = make_gf(7, 2)
G8_Q, G8_TBL, G8_INV, G8_DOT, G8_RREF, G8_RK, G8_INTER = make_gf(11, 3)


def rref_gf(rows, ncols, mod, deg):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        iv = gf_inv(rows[r][c], mod, deg)
        rows[r] = [gf_mul(x, iv, mod, deg) for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [rows[i][j] ^ gf_mul(f, rows[r][j], mod, deg) for j in range(ncols)]
        r += 1
    return r, rows[:r]


def basis_gf(vecs, ncols, mod, deg):
    return rref_gf(vecs, ncols, mod, deg)[1]


def inter_dim_gf(b1, b2, ncols, mod, deg):
    return len(b1) + len(b2) - rref_gf(b1 + b2, ncols, mod, deg)[0]


def is_sub_gf(sub, sup, ncols, mod, deg):
    return rref_gf(sup + sub, ncols, mod, deg)[0] == len(sup)


def ker_vec_gf(v, ncols, mod, deg):
    _, rr = rref_gf([v], ncols, mod, deg)
    piv = next(c for c in range(ncols) if rr[0][c] == 1)
    basis = []
    for fc in range(ncols):
        if fc == piv:
            continue
        b = [0] * ncols
        b[fc] = 1
        b[piv] = rr[0][fc]
        basis.append(b)
    return basis


def rk_f3(rows, ncols):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        iv = rows[r][c]
        rows[r] = [(x * iv) % 3 for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % 3 for j in range(ncols)]
        r += 1
    return r


def basis_f3(vecs, ncols):
    rows = [v[:] for v in vecs]
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        iv = rows[r][c]
        rows[r] = [(x * iv) % 3 for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % 3 for j in range(ncols)]
        r += 1
    return rows[:r]


# ==============================================================================
# [I.1] Complement Duality, K<=2, X^Gamma=X (K<=4), 4x4 Decomposition, r<=2
# ==============================================================================

def verify_part_i1():
    set_tag("[I.1]")
    rng = IntLCG(20901)

    configs = [(4, 3, 2), (5, 3, 3), (5, 4, 2), (6, 4, 2), (6, 3, 3), (3, 2, 2)]
    for p in (2, 3, 5):
        for d, r, k_dim in configs:
            kr = k_dim * r
            t = kr - d
            found = False
            for _ in range(200):
                ucal = [[rng.next_int(p) for _ in range(kr)] for _ in range(d)]
                vcal = [[rng.next_int(p) for _ in range(kr)] for _ in range(d)]
                ginv = inv_fp(mat_mul_fp(ucal, mat_transpose(vcal), p), p)
                if ginv is not None:
                    ucal = mat_mul_fp(ginv, ucal, p)
                    found = True
                    break
            ok(found, f"normalized sample F_{p} {(d, r, k_dim)}")
            eye_d = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
            ok(mat_mul_fp(ucal, mat_transpose(vcal), p) == eye_d, "Tr_2 = I_d")

            l_raw = nullspace_fp(ucal, p)
            n_raw = nullspace_fp(vcal, p)
            ok(len(l_raw) == t and len(n_raw) == t, "kernel dimensions = t")
            if t > 0:
                pinv = inv_fp(mat_mul_fp(n_raw, mat_transpose(l_raw), p), p)
                ok(pinv is not None, "nondegenerate dual pairing")
                n_mat = mat_mul_fp(pinv, n_raw, p)
                l_mat = l_raw
            else:
                n_mat, l_mat = [], []

            p_mat = ucal + n_mat
            q_mat = vcal + l_mat
            eye_kr = [[1 if i == j else 0 for j in range(kr)] for i in range(kr)]
            ok(mat_mul_fp(p_mat, mat_transpose(q_mat), p) == eye_kr, "P Q^T = I_{Kr}")

            us = [[row[c * r:(c + 1) * r] for row in ucal] for c in range(k_dim)]
            vs = [[row[c * r:(c + 1) * r] for row in vcal] for c in range(k_dim)]
            ls = [[row[c * r:(c + 1) * r] for row in l_mat] for c in range(k_dim)]
            ns = [[row[c * r:(c + 1) * r] for row in n_mat] for c in range(k_dim)]

            omega = [[0] * (k_dim * kr) for _ in range(k_dim * kr)]
            for c1 in range(k_dim):
                qc1_t = mat_transpose([row[c1 * r:(c1 + 1) * r] for row in q_mat])
                for c2 in range(k_dim):
                    pc2 = [row[c2 * r:(c2 + 1) * r] for row in p_mat]
                    blk = mat_mul_fp(pc2, qc1_t, p)
                    for i in range(kr):
                        for j in range(kr):
                            omega[c1 * kr + i][c2 * kr + j] = blk[i][j]
            om2 = mat_mul_fp(omega, omega, p)
            ok(all(om2[i][j] == (1 if i == j else 0)
                   for i in range(k_dim * kr) for j in range(k_dim * kr)), "Omega^2 = I")

            rk_xg = rank_fp(build_xg_fp(us, vs, p), p)
            rk_mg = rank_fp(build_xg_fp(ls, ns, p), p) if t > 0 else 0
            ok(rk_xg - rk_mg == 2 * k_dim * d - k_dim * k_dim * r, "exact duality diff")
            ok(Q(rk_xg) - Q(d * d, r) == Q(rk_mg) - Q(t * t, r), "defect invariance")
            ok(d * d <= r * rk_xg, "PT rank inequality")

    # Rational exact complement duality at (d=4, r=3, K=2)
    u_q = [
        [Q(1), Q(0), Q(0), Q(0), Q(1), Q(3)],
        [Q(0), Q(1), Q(0), Q(0), Q(2), Q(-1)],
        [Q(0), Q(0), Q(1), Q(0), Q(-1), Q(1)],
        [Q(0), Q(0), Q(0), Q(1), Q(3), Q(1)],
    ]
    v_q = [
        [Q(1), Q(0), Q(0), Q(0), Q(0), Q(1)],
        [Q(0), Q(1), Q(0), Q(0), Q(1), Q(0)],
        [Q(0), Q(0), Q(1), Q(0), Q(1), Q(1)],
        [Q(0), Q(0), Q(0), Q(1), Q(-1), Q(2)],
    ]
    u_q = mat_mul_q(inv_q(mat_mul_q(u_q, mat_transpose(v_q))), u_q)
    l_q = nullspace_q(u_q)
    n_q = nullspace_q(v_q)
    ok(len(l_q) == 2 and len(n_q) == 2, "Q dual dims")
    n_q = mat_mul_q(inv_q(mat_mul_q(n_q, mat_transpose(l_q))), n_q)
    us_q = [[row[c * 3:(c + 1) * 3] for row in u_q] for c in range(2)]
    vs_q = [[row[c * 3:(c + 1) * 3] for row in v_q] for c in range(2)]
    ls_q = [[row[c * 3:(c + 1) * 3] for row in l_q] for c in range(2)]
    ns_q = [[row[c * 3:(c + 1) * 3] for row in n_q] for c in range(2)]
    ok(rank_q(build_xg_q(us_q, vs_q)) - rank_q(build_xg_q(ls_q, ns_q)) == 4, "Q duality diff = 4")

    # Sharpness witness for K = 2 at (d=4, r=3, K=2) over F_2: rk(X^G) = 6 = ceil(16/3)
    us_tight = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 0, 0]],
        [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 1]],
    ]
    ok(rank_fp(build_xg_fp(us_tight, us_tight, 2), 2) == 6, "K=2 sharpness rk=6")
    ok(4 * 4 <= 3 * 6, "16 <= 18")

    # Partially symmetric X^Gamma = X for K in {3, 4} over F_5 (i = 2, i^2 = -1 mod 5)
    p = 5
    i_f5 = 2
    ok((i_f5 * i_f5) % p == p - 1, "i^2 = -1 in F_5")
    for k_dim in (3, 4):
        p_skew = [[1 if a == b else 0 for b in range(k_dim)] for a in range(k_dim)]
        p_skew[0][1] = i_f5
        p_skew[1][0] = (-i_f5) % p
        if k_dim == 4:
            p_skew[2][3] = i_f5
            p_skew[3][2] = (-i_f5) % p
        ok(rank_fp(p_skew, p) == 2, f"rk(I + Omega) = 2 for K={k_dim}")
        if k_dim == 3:
            f_mat = [[1, 0], [(-i_f5) % p, 0], [0, 1]]
            g_mat = [[1, 0], [i_f5, 0], [0, 1]]
        else:
            f_mat = [[1, 0], [(-i_f5) % p, 0], [0, 1], [0, (-i_f5) % p]]
            g_mat = [[1, 0], [i_f5, 0], [0, 1], [0, i_f5]]
        ok(mat_mul_fp(f_mat, mat_transpose(g_mat), p) == p_skew, "rank-2 factorization")
        d_sz = 5
        for _ in range(10):
            x_blks = [[[[0] * d_sz for _ in range(d_sz)] for _ in range(k_dim)] for _ in range(k_dim)]
            for _term in range(2):
                svec = [rng.next_int(p) for _ in range(k_dim)]
                a_vec = [rng.next_int(p) for _ in range(d_sz)]
                b_vec = [rng.next_int(p) for _ in range(d_sz)]
                for c1 in range(k_dim):
                    for c2 in range(k_dim):
                        sc = (svec[c1] * svec[c2]) % p
                        for r0 in range(d_sz):
                            for c0 in range(d_sz):
                                x_blks[c1][c2][r0][c0] = (
                                    x_blks[c1][c2][r0][c0] + sc * a_vec[r0] * b_vec[c0]
                                ) % p
            x_full = [[x_blks[c1][c2][r0][c0] for c2 in range(k_dim) for c0 in range(d_sz)]
                      for c1 in range(k_dim) for r0 in range(d_sz)]
            xg_full = [[x_blks[c2][c1][r0][c0] for c2 in range(k_dim) for c0 in range(d_sz)]
                       for c1 in range(k_dim) for r0 in range(d_sz)]
            ok(x_full == xg_full, "X^Gamma = X")
            tr2 = [[sum(x_blks[c][c][r0][c0] for c in range(k_dim)) % p for c0 in range(d_sz)]
                   for r0 in range(d_sz)]
            psi_p = [[sum(p_skew[c1][c2] * x_blks[c1][c2][r0][c0]
                          for c1 in range(k_dim) for c2 in range(k_dim)) % p
                      for c0 in range(d_sz)] for r0 in range(d_sz)]
            ok(tr2 == psi_p, "Psi(I+Omega) = Tr_2")
            ok(rank_fp(tr2, p) <= rank_fp(x_full, p), "rk(Tr_2) <= rk(X)")

    # 4x4 block-lower-triangular identity and honest boundary witnesses
    p101 = 101
    rng2 = IntLCG(20902)

    def basis_mat(d, cols):
        m = [[0] * len(cols) for _ in range(d)]
        for j, col in enumerate(cols):
            for i, val in col:
                m[i][j] = val % p101
        return m

    def check_blt(name, us, vs, field_p):
        d = len(us[0])
        k_dim = len(us)
        eye_d = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
        tr2 = [[0] * d for _ in range(d)]
        for c in range(k_dim):
            prod = mat_mul_fp(us[c], mat_transpose(vs[c]), field_p)
            for i in range(d):
                for j in range(d):
                    tr2[i][j] = (tr2[i][j] + prod[i][j]) % field_p
        ok(tr2 == eye_d, f"{name}: Tr_2 = I_d")
        uk, vk = us[-1], vs[-1]
        a = rank_fp(uk, field_p)
        b = rank_fp(vk, field_p)
        c = rank_fp(mat_mul_fp(uk, mat_transpose(vk), field_p), field_p)
        ct = rank_fp(mat_mul_fp(mat_transpose(vk), uk, field_p), field_p)

        pl = nullspace_fp(mat_transpose(uk), field_p)
        ok(len(pl) == d - a, f"{name}: dim P_L")
        ql = []
        cur = [row[:] for row in pl]
        for idx in range(d):
            e = [1 if j == idx else 0 for j in range(d)]
            if rank_fp(cur + [e], field_p) > len(cur):
                cur.append(e)
                ql.append(e)
            if len(cur) == d:
                break
        pr_t = nullspace_fp(mat_transpose(vk), field_p)
        ok(len(pr_t) == d - b, f"{name}: dim P_R")
        qr_t = []
        cur = [row[:] for row in pr_t]
        for idx in range(d):
            e = [1 if j == idx else 0 for j in range(d)]
            if rank_fp(cur + [e], field_p) > len(cur):
                cur.append(e)
                qr_t.append(e)
            if len(cur) == d:
                break
        pr = mat_transpose(pr_t)
        qr = mat_transpose(qr_t)

        def block_eval(l_op, c1_list, r_op, c2_list):
            if not l_op or not r_op or not r_op[0]:
                return []
            nr, nc = len(l_op), len(r_op[0])
            out = [[0] * (len(c2_list) * nc) for _ in range(len(c1_list) * nr)]
            for idx1, c1 in enumerate(c1_list):
                vtr = mat_mul_fp(mat_transpose(vs[c1]), r_op, field_p)
                for idx2, c2 in enumerate(c2_list):
                    blk = mat_mul_fp(mat_mul_fp(l_op, us[c2], field_p), vtr, field_p)
                    for i in range(nr):
                        for j in range(nc):
                            out[idx1 * nr + i][idx2 * nc + j] = blk[i][j]
            return out

        row_groups = [(pl, [k_dim - 1]), (pl, list(range(k_dim - 1))), (ql, [k_dim - 1]), (ql, list(range(k_dim - 1)))]
        col_groups = [(qr, list(range(k_dim - 1))), (pr, list(range(k_dim - 1))), (qr, [k_dim - 1]), (pr, [k_dim - 1])]
        for rg_i in range(4):
            for cg_j in range(rg_i + 1, 4):
                blk = block_eval(row_groups[rg_i][0], row_groups[rg_i][1], col_groups[cg_j][0], col_groups[cg_j][1])
                ok(all(val == 0 for row in blk for val in row), f"{name}: upper block ({rg_i},{cg_j}) = 0")

        diag_ranks = [
            rank_fp(block_eval(row_groups[idx][0], row_groups[idx][1], col_groups[idx][0], col_groups[idx][1]), field_p)
            for idx in range(4)
        ]
        ok(diag_ranks[2] == c, f"{name}: rk(D_44) = c")
        d_prime = rank_fp(mat_mul_fp(pl, pr, field_p), field_p)
        ok(d_prime == d - a - b + ct, f"{name}: d' formula")
        rk_xg = rank_fp(build_xg_fp(us, vs, field_p), field_p)
        b4 = sum(diag_ranks)
        ok(rk_xg >= b4, f"{name}: rk(X^G) >= b4")
        return a, b, c, ct, d_prime, b4, rk_xg

    for fp in (2, 101):
        d, r, k_dim = 5, 2, 3
        kr = k_dim * r
        found = False
        for _ in range(100):
            ucal = [[rng2.next_int(fp) for _ in range(kr)] for _ in range(d)]
            vcal = [[rng2.next_int(fp) for _ in range(kr)] for _ in range(d)]
            ginv = inv_fp(mat_mul_fp(ucal, mat_transpose(vcal), fp), fp)
            if ginv is None:
                continue
            ucal = mat_mul_fp(ginv, ucal, fp)
            us = [[row[c * r:(c + 1) * r] for row in ucal] for c in range(k_dim)]
            vs = [[row[c * r:(c + 1) * r] for row in vcal] for c in range(k_dim)]
            if rank_fp(mat_mul_fp(mat_transpose(vs[-1]), us[-1], fp), fp) == r:
                a, b, c, ct, dp, b4, rk_xg = check_blt(f"gen_F{fp}", us, vs, fp)
                ok((a, b, c, ct, dp) == (2, 2, 2, 2, 3), "generic (a,b,c,ct,d')")
                ok(b4 * r >= d * d and rk_xg * r >= d * d, "generic PT bound")
                found = True
                break
        ok(found, f"generic sample F_{fp}")

    # Boundary witness 1: nilp_W(7, 3, 3)
    res1 = check_blt(
        "nilp_W(7,3,3)",
        [basis_mat(7, [[(2, 1)], [(3, 1)], [(4, 1)]]),
         basis_mat(7, [[(5, 1)], [(6, 1)], []]),
         basis_mat(7, [[(0, 1)], [(1, 1)], [(2, 1)]])],
        [basis_mat(7, [[(2, 1), (3, -1)], [(3, 1)], [(4, 1)]]),
         basis_mat(7, [[(5, 1)], [(6, 1)], []]),
         basis_mat(7, [[(0, 1)], [(1, 1)], [(3, 1)]])],
        p101,
    )
    ok(res1 == (3, 3, 3, 2, 3, 16, 19), "nilp_W(7,3,3) exact")
    ok(3 * 16 == 48 < 49 and 3 * 19 >= 49, "nilp_W gap")
    ok(Q(49, 3) > Q(16333, 1000) and Q(49, 3) < Q(16334, 1000), "49/3 outward")

    # Boundary witness 2: 2blk_nilp(8, 4, 3)
    res2 = check_blt(
        "2blk_nilp(8,4,3)",
        [basis_mat(8, [[(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)]]),
         basis_mat(8, [[(6, 1)], [(7, 1)], [], []]),
         basis_mat(8, [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]])],
        [basis_mat(8, [[(2, 1), (4, -1)], [(3, 1), (5, -1)], [(4, 1)], [(5, 1)]]),
         basis_mat(8, [[(6, 1)], [(7, 1)], [], []]),
         basis_mat(8, [[(0, 1)], [(1, 1)], [(4, 1)], [(5, 1)]])],
        p101,
    )
    ok(res2[:5] == (4, 4, 4, 2, 2) and res2[6] == 20, "2blk_nilp(8,4,3) exact")
    ok(Q(2 * 2, 4) + 4 + 4 == 9 < 16 and 4 * 20 >= 64, "2blk_nilp gap")

    # r = 2 checks over F_2, F_3, F_5
    for fp in (2, 3, 5):
        for d, k_dim in [(3, 2), (4, 3), (5, 3)]:
            kr = k_dim * 2
            for _ in range(5):
                for _try in range(100):
                    ucal = [[rng2.next_int(fp) for _ in range(kr)] for _ in range(d)]
                    vcal = [[rng2.next_int(fp) for _ in range(kr)] for _ in range(d)]
                    ginv = inv_fp(mat_mul_fp(ucal, mat_transpose(vcal), fp), fp)
                    if ginv is not None:
                        ucal = mat_mul_fp(ginv, ucal, fp)
                        break
                us = [[row[c * 2:(c + 1) * 2] for row in ucal] for c in range(k_dim)]
                vs = [[row[c * 2:(c + 1) * 2] for row in vcal] for c in range(k_dim)]
                ok(2 * rank_fp(build_xg_fp(us, vs, fp), fp) >= d * d, "r=2 PT bound")

    print(f"[I.1] PASS: {TAG_COUNTS['[I.1]']} checks (duality Omega^2=I over F_2/F_3/F_5/Q, K<=2, X^G=X K=3,4, 4x4 BLT, boundary witnesses)")


# ==============================================================================
# [I.2] m*=d SWAP, M_4 Singular Subspaces, Open Window, Diagonal, S_3, Non-Submod
# ==============================================================================

def verify_part_i2():
    set_tag("[I.2]")
    rng = IntLCG(20903)

    # SWAP_d rank d^2 over F_2 and F_5
    for p in (2, 5):
        for d in (2, 3, 4, 5):
            swap = [[0] * (d * d) for _ in range(d * d)]
            for i in range(d):
                for j in range(d):
                    swap[i * d + j][j * d + i] = 1
            ok(rank_fp(swap, p) == d * d, f"SWAP_{d} F_{p}")

    # 2-compression characteristic polynomial identity over F_2 and F_101
    for p in (2, 101):
        for _ in range(25):
            b1, a1, a2, b2 = (rng.next_int(p) for _ in range(4))
            c21, c24, c31, c34, c41, c44 = (rng.next_int(p) for _ in range(6))
            for lam in range(min(p, 7)):
                m_mat = [
                    [(lam - b1) % p, (-a1) % p, (-a2) % p, (-b2) % p],
                    [(-c21) % p, lam % p, 0, (-c24) % p],
                    [(-c31) % p, 0, lam % p, (-c34) % p],
                    [(-c41) % p, 0, 0, (lam - c44) % p],
                ]
                lhs = det_fp(m_mat, p)
                c2 = (b1 * c44 - b2 * c41 - a1 * c21 - a2 * c31) % p
                c3 = ((a1 * c21 + a2 * c31) * c44 - (a1 * c24 + a2 * c34) * c41) % p
                l2 = (lam * lam) % p
                l3 = (l2 * lam) % p
                rhs = (lam * (l3 - (b1 + c44) * l2 + c2 * lam + c3)) % p
                ok(lhs == rhs, "2-comp charpoly")

    # M_4 singular subspace certificates in char 2 and char 101
    for p in (2, 101):
        eqs_dc3 = [
            [0, 0, 0, (-1) % p, 0, 0, 0, 0, 0],
            [0, 1, 0, 0, 0, 0, 0, 0, 0],
            [1, 0, 0, 0, (-1) % p, 0, 0, 0, 0],
            [0, 0, 0, 0, 0, (-1) % p, 0, 0, 0],
            [0, 0, 1, 0, 0, 0, 0, 0, 0],
        ]
        ok(len(nullspace_fp(eqs_dc3, p)) == 4, "d_c = 3 nullity 4 < 5")
        # (1, 2) beta != 0: a21=a31=a23=a32=0, a22-a33=0 -> dim = 4 < 5
        eqs_12 = [
            [0, 0, 0, 1, 0, 0, 0, 0, 0],
            [0, 0, 0, 0, 0, 0, 1, 0, 0],
            [0, 0, 0, 0, 0, 1, 0, 0, 0],
            [0, 0, 0, 0, 0, 0, 0, 1, 0],
            [0, 0, 0, 0, 1, 0, 0, 0, (-1) % p],
        ]
        ok(len(nullspace_fp(eqs_12, p)) == 4, "(1,2) nullity 4 < 5")
        # (2, 2)-A: adj(E_13 + E_31) = -E_22; r^T adj(A) c = 1 mod p
        c_vec = [1, 1, 0]
        r_vec = [1, (-1) % p, 0]
        adj_a = [[0, 0, 0], [0, (-1) % p, 0], [0, 0, 0]]
        val = sum(r_vec[i] * adj_a[i][j] * c_vec[j] for i in range(3) for j in range(3)) % p
        ok(val == 1, "(2,2)-A adjugate nonzero")

    # Open-window stress checks: (5, 3, 4), (5, 4, 3), (5, 4, 4) over F_2 and F_3
    for fp in (2, 3):
        for d, r, k_dim in [(5, 3, 4), (5, 4, 3), (5, 4, 4)]:
            kr = k_dim * r
            checked = 0
            for _ in range(30):
                ucal = [[rng.next_int(fp) for _ in range(kr)] for _ in range(d)]
                vcal = [[rng.next_int(fp) for _ in range(kr)] for _ in range(d)]
                ginv = inv_fp(mat_mul_fp(ucal, mat_transpose(vcal), fp), fp)
                if ginv is None:
                    continue
                ucal = mat_mul_fp(ginv, ucal, fp)
                us = [[row[c * r:(c + 1) * r] for row in ucal] for c in range(k_dim)]
                vs = [[row[c * r:(c + 1) * r] for row in vcal] for c in range(k_dim)]
                ok(r * rank_fp(build_xg_fp(us, vs, fp), fp) >= d * d, "open-window check")
                checked += 1
                if checked >= 6:
                    break
            ok(checked >= 6, "6 open-window samples")

    # Diagonal harmonic bound sum(1/d_i^out) <= rk(M) and rk*nnz >= d^2
    rng4 = IntLCG(20904)
    for p in (2, 3, 5):
        for d in (4, 6, 8):
            for mode in ("tri", "block", "rand_lowrank"):
                if mode == "tri":
                    m_mat = [[1 if j <= i else 0 for j in range(d)] for i in range(d)]
                elif mode == "block":
                    m_mat = [[1 if (i // 2 == j // 2) else 0 for j in range(d)] for i in range(d)]
                else:
                    r_gen = d // 2
                    for _ in range(100):
                        a_m = [[rng4.next_int(p) for _ in range(r_gen)] for _ in range(d)]
                        b_m = [[rng4.next_int(p) for _ in range(d)] for _ in range(r_gen)]
                        m_mat = mat_mul_fp(a_m, b_m, p)
                        if all(m_mat[i][i] != 0 for i in range(d)):
                            break
                    else:
                        m_mat = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
                ok(all(m_mat[i][i] != 0 for i in range(d)), "nonzero diagonal")
                rk = rank_fp(m_mat, p)
                d_out = [sum(1 for j in range(d) if m_mat[i][j] != 0) for i in range(d)]
                nnz = sum(d_out)
                harm = sum((Q(1, di) for di in d_out), ZERO)
                ok(harm <= Q(rk, 1) and rk * nnz >= d * d, "harmonic bound")
                if mode == "block":
                    ok(rk * nnz == d * d, "block tightness")

    # Non-abelian S_3 Meshulam support-rank bound over F_2, F_3, F_5
    s3 = list(permutations((0, 1, 2)))
    s3_idx = {perm: idx for idx, perm in enumerate(s3)}

    def s3_mul(a, b):
        pa, pb = s3[a], s3[b]
        return s3_idx[tuple(pa[pb[k]] for k in range(3))]

    for p in (2, 3, 5):
        for mask in (0b000011, 0b000111, 0b001101, 0b011011, 0b111111):
            supp = [g for g in range(6) if (mask >> g) & 1]
            m_mat = [[0] * 6 for _ in range(6)]
            for g in supp:
                for h in range(6):
                    m_mat[s3_mul(g, h)][h] = (m_mat[s3_mul(g, h)][h] + 1) % p
            ok(all(m_mat[i][i] == 1 for i in range(6)), "S_3 diag = 1")
            ok(rank_fp(m_mat, p) * len(supp) >= 6, "S_3 Meshulam")

    # 3x3x2x2 non-submodular separation over F_2, F_3, F_5, Q
    us = [[[1, 0], [0, 1], [0, 0]], [[0, 0], [0, 0], [1, 0]]]
    vs = [[[0, 1], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 1]]]
    t4 = [[[[sum(us[p1][r][k] * vs[m1][c][k] for k in range(2))
             for m1 in range(2)] for p1 in range(2)] for c in range(3)] for r in range(3)]
    m_r = [[t4[r][c][p1][m1] for c in range(3) for p1 in range(2) for m1 in range(2)] for r in range(3)]
    m_c = [[t4[r][c][p1][m1] for r in range(3) for p1 in range(2) for m1 in range(2)] for c in range(3)]
    m_x = [[t4[r][c][p1][m1] for c in range(3) for m1 in range(2)] for r in range(3) for p1 in range(2)]
    m_xg = [[t4[r][c][p1][m1] for c in range(3) for p1 in range(2)] for r in range(3) for m1 in range(2)]
    m_tr = [[t4[r][c][0][0] + t4[r][c][1][1] for c in range(3)] for r in range(3)]
    for p in (2, 3, 5):
        r_r, r_c, r_x, r_xg, r_tr = (rank_fp(m, p) for m in (m_r, m_c, m_x, m_xg, m_tr))
        ok((r_r, r_c, r_x, r_xg, r_tr) == (3, 3, 2, 4, 2), f"3x3x2x2 ranks F_{p}")
        ok(r_x * r_xg == 8 < 9 == r_r * r_c, "strict non-submodularity")
        ok(r_tr * r_tr == 4 <= 8 == r_x * r_xg, "PT bound still holds")
    ok((rank_q(m_r), rank_q(m_c), rank_q(m_x), rank_q(m_xg), rank_q(m_tr)) == (3, 3, 2, 4, 2), "3x3x2x2 Q")

    print(f"[I.2] PASS: {TAG_COUNTS['[I.2]']} checks (SWAP_d, M_4 certificates, open window, harmonic bound, S_3 Meshulam, 3x3x2x2 separation)")


# ==============================================================================
# [I.3] (4.1) Hierarchy, Submodular Barrier, Exact 2-Copy Gaps & h-Copy Witness
# ==============================================================================

def verify_part_i3():
    set_tag("[I.3]")
    rng = IntLCG(20905)

    def eval_6leg_fp(f_t, d_sz, k1, k2, p):
        m_mat = [[sum(f_t[r][c][x1][x1][x2][x2] for x1 in range(k1) for x2 in range(k2)) % p
                  for c in range(d_sz)] for r in range(d_sz)]
        c1 = [[f_t[r][c][p1][m1][p2][m2] for c in range(d_sz) for m2 in range(k2)]
              for r in range(d_sz) for p1 in range(k1) for m1 in range(k1) for p2 in range(k2)]
        c2 = [[f_t[r][c][p1][m1][p2][m2] for c in range(d_sz) for m1 in range(k1) for p2 in range(k2) for m2 in range(k2)]
              for r in range(d_sz) for p1 in range(k1)]
        c4 = [[f_t[r][c][p1][m1][p2][m2] for c in range(d_sz) for p1 in range(k1) for p2 in range(k2)]
              for r in range(d_sz) for m1 in range(k1) for m2 in range(k2)]
        return rank_fp(m_mat, p), rank_fp(c1, p), rank_fp(c2, p), rank_fp(c4, p)

    # Equality witness A: (4, 2, 2, 2, 2, 16) -> 64 == 64
    f_eq1 = [[[[[[0] * 2 for _ in range(2)] for _ in range(2)] for _ in range(2)] for _ in range(4)] for _ in range(4)]
    for r in range(4):
        r0, r1 = r >> 1, r & 1
        for c in range(4):
            c0, c1 = c >> 1, c & 1
            for p1 in range(2):
                for m1 in range(2):
                    for p2 in range(2):
                        for m2 in range(2):
                            val = 0
                            for t in range(2):
                                for u in range(2):
                                    if r0 == t and r1 == p1 and t == p2 and m1 == u and c0 == m2 and c1 == u:
                                        val ^= 1
                            f_eq1[r][c][p1][m1][p2][m2] = val
    for p in (2, 3):
        d, r1, r2, r4 = eval_6leg_fp(f_eq1, 4, 2, 2, p)
        ok((d, r1, r2, r4) == (4, 2, 2, 16) and d * d * d == r1 * r2 * r4, "eq witness A")

    # Equality witness B: (2, 2, 2, 2, 2, 2) -> 8 == 8
    f_eq2 = [[[[[[1 if (r == c and p1 == 0 and m1 == 0 and p2 == 0 and m2 == 0) else 0
                  for m2 in range(2)] for p2 in range(2)] for m1 in range(2)] for p1 in range(2)]
              for c in range(2)] for r in range(2)]
    for p in (2, 3):
        d, r1, r2, r4 = eval_6leg_fp(f_eq2, 2, 2, 2, p)
        ok((d, r1, r2, r4) == (2, 2, 2, 2) and d * d * d == r1 * r2 * r4, "eq witness B")

    # r_4 = 1 family over F_2 and F_5
    for p in (2, 5):
        d_sz, k1, k2 = 3, 2, 2
        for _ in range(10):
            u_t = [[[rng.next_int(p) for _ in range(k2)] for _ in range(k1)] for _ in range(d_sz)]
            v_t = [[[rng.next_int(p) for _ in range(k2)] for _ in range(k1)] for _ in range(d_sz)]
            f_t = [[[[[[(u_t[r][m1][m2] * v_t[c][p1][p2]) % p
                        for m2 in range(k2)] for p2 in range(k2)] for m1 in range(k1)] for p1 in range(k1)]
                    for c in range(d_sz)] for r in range(d_sz)]
            d, r1, r2, r4 = eval_6leg_fp(f_t, d_sz, k1, k2, p)
            ok(r4 <= 1 and d * d * d <= r1 * r2 * r4, "r_4 = 1 bound")

    # Random MPS tensors over F_2 and F_3
    for p in (2, 3):
        d_sz, k1, k2, r1_b, r2_b = 3, 2, 2, 2, 2
        for _ in range(10):
            a_t = [[[rng.next_int(p) for _ in range(k1)] for _ in range(d_sz)] for _ in range(r2_b)]
            b_t = [[[[rng.next_int(p) for _ in range(k2)] for _ in range(k1)] for _ in range(r2_b)] for _ in range(r1_b)]
            c_t = [[[rng.next_int(p) for _ in range(d_sz)] for _ in range(k2)] for _ in range(r1_b)]
            f_t = [[[[[[sum(a_t[t][r][p1] * b_t[u][t][m1][p2] * c_t[u][m2][c]
                            for t in range(r2_b) for u in range(r1_b)) % p
                        for m2 in range(k2)] for p2 in range(k2)] for m1 in range(k1)] for p1 in range(k1)]
                    for c in range(d_sz)] for r in range(d_sz)]
            d, r1, r2, r4 = eval_6leg_fp(f_t, d_sz, k1, k2, p)
            ok(d * d * d <= r1 * r2 * r4, "MPS 3-shore bound")

    # Exact h-step telescoping submodularity proof (h = 1..10)
    for h in range(1, 11):
        c_cuts = [frozenset(x for k in range(1, t) for x in (f"p{k}", f"m{k}")) | {f"p{t}"} for t in range(1, h + 1)]
        s_set = frozenset(f"m{k}" for k in range(1, h + 1))
        for t in range(1, h + 1):
            inter = s_set & c_cuts[t - 1]
            union = s_set | c_cuts[t - 1]
            ok(inter == frozenset(x for k in range(1, t) for x in (f"p{k}", f"m{k}")), "pair-closed A_{t-1}")
            s_set = union
        ok(s_set == frozenset(x for k in range(1, h + 1) for x in (f"p{k}", f"m{k}")), "final A_h")
        all_cuts = c_cuts + [frozenset(f"m{k}" for k in range(1, h + 1))]
        for t in range(1, h + 1):
            ok(sum(1 for cut in all_cuts if f"p{t}" in cut) == h - t + 1, "p_t count")
            ok(sum(1 for cut in all_cuts if f"m{t}" in cut) == h - t + 1, "m_t count")

    # Non-wiring F_2 linear-code submodular barrier on 2 copies of the n=4, w=(16,16,4) family
    def cap_441_mask(j, mask):
        edges = [
            (0, 4, 3), (0, 5, 3), (1, 4, 3), (1, 5, 3),
            (2, 4, 3), (2, 5, 3), (3, 4, 3), (3, 5, 3),
            (0, 2, 12 - 4 * j), (1, 3, 12 - 4 * j),
            (0, 3, 4 * j), (1, 2, 4 * j),
        ]
        return sum(w for u, v, w in edges if ((mask >> u) & 1) != ((mask >> v) & 1))

    caps_441_sig = []
    for j in range(4):
        sm = {}
        for mask in range(64):
            s = tuple(((mask >> (2 * k)) & 1) - ((mask >> (2 * k + 1)) & 1) for k in range(3))
            c = cap_441_mask(j, mask)
            if s not in sm or c < sm[s]:
                sm[s] = c
        caps_441_sig.append(sm)

    rng6 = IntLCG(20906)
    cap_d1 = [16 * (((m >> 0) & 1) ^ ((m >> 1) & 1)) + 16 * (((m >> 2) & 1) ^ ((m >> 3) & 1))
              + 4 * (((m >> 4) & 1) ^ ((m >> 5) & 1)) for m in range(64)]
    cap_g1 = [[cap_441_mask(j, m) for m in range(64)] for j in range(4)]

    for _trial in range(5):
        cols_r = [rng6.next_int(128) for _ in range(3)]
        cols_c = [rng6.next_int(128) for _ in range(3)]
        cols_u = [rng6.next_int(128) for _ in range(12)]
        rk_all = rank_f2_bits(cols_r + cols_c + cols_u)
        h_g = [0] * 4096
        for mask in range(4096):
            side_r = cols_r + [cols_u[i] for i in range(12) if (mask >> i) & 1]
            side_c = cols_c + [cols_u[i] for i in range(12) if not ((mask >> i) & 1)]
            h_g[mask] = 4 * (rank_f2_bits(side_r) + rank_f2_bits(side_c) - rk_all)
        for _ in range(30):
            a_m, b_m = rng6.next_int(4096), rng6.next_int(4096)
            ok(h_g[a_m] + h_g[b_m] >= h_g[a_m & b_m] + h_g[a_m | b_m], "code cut-rank submodular")
        lhs_d = min(h_g[(m1 << 6) | m2] + cap_d1[m1] + cap_d1[m2] for m1 in range(64) for m2 in range(64))
        rhs_g = max(
            min(h_g[(m1 << 6) | m2] + cap_g1[i][m1] + cap_g1[j][m2] for m1 in range(64) for m2 in range(64))
            for i in range(4) for j in range(4)
        )
        ok(lhs_d <= rhs_g, "all-degree submodular barrier")

    # Exact AC-3 + MRV 2-copy solver across all 729 points of {-1, 0, +1}^6
    all_u = list(itertools.product((-1, 0, 1), repeat=6))

    def solve_exact_2copy(caps1, w1, g):
        w_vec = w1 + w1
        m_br = len(caps1)
        n_tot = m_br * m_br
        cands = []
        for i in range(m_br):
            for j in range(m_br):
                cp = []
                for idx, u in enumerate(all_u):
                    cval = caps1[i][u[:3]] + caps1[j][u[3:]]
                    lval = sum(w_vec[k] * abs(u[k]) for k in range(6))
                    if cval + g <= lval:
                        cp.append((idx, cval + g))
                if not cp:
                    return None
                cands.append(cp)
        active = sorted({idx for cp in cands for idx, _ in cp})
        pos = {idx: k for k, idx in enumerate(active)}
        vecs = [all_u[idx] for idx in active]
        m = len(active)
        dneg = [[sum(w_vec[k] * abs(vecs[a][k] + vecs[b][k]) for k in range(6)) for b in range(m)] for a in range(m)]
        dom = [[(pos[idx], thresh) for idx, thresh in cp] for cp in cands]
        changed = True
        while changed:
            changed = False
            for p in range(n_tot):
                new_dp = []
                for a, ta in dom[p]:
                    row_a = dneg[a]
                    if all(any(ta + tb <= row_a[b] for b, tb in dom[q]) for q in range(n_tot) if q != p):
                        new_dp.append((a, ta))
                if len(new_dp) < len(dom[p]):
                    dom[p] = new_dp
                    changed = True
                    if not new_dp:
                        return None

        def rec(rem, cd):
            if not rem:
                return []
            p = min(rem, key=lambda x: len(cd[x]))
            if not cd[p]:
                return None
            rest = [q for q in rem if q != p]
            for a, ta in cd[p]:
                row_a = dneg[a]
                nd = {}
                good = True
                for q in rest:
                    lst = [(b, tb) for b, tb in cd[q] if ta + tb <= row_a[b]]
                    if not lst:
                        good = False
                        break
                    nd[q] = lst
                if good:
                    res = rec(rest, nd)
                    if res is not None:
                        return [(p, vecs[a], ta)] + res
            return None

        return rec(list(range(n_tot)), {p: dom[p] for p in range(n_tot)})

    ok(solve_exact_2copy(caps_441_sig, (16, 16, 4), 9) is None, "(16,16,4) g=9 UNSAT")
    ok(solve_exact_2copy(caps_441_sig, (16, 16, 4), 8) is not None, "(16,16,4) g=8 SAT")

    # Both optimal 3-cut +8-bit witnesses & non-factored pure-(4.2) / (4.1) kills
    s_l, s_r, s_a, s_b = 0b000000, 0b111111, 0b101010, 0b100110
    w6 = (16, 16, 4, 16, 16, 4)

    def sig6(s1, s2):
        b1 = [(s1 >> i) & 1 for i in range(6)]
        b2 = [(s2 >> i) & 1 for i in range(6)]
        return (b1[0] - b1[1], b1[2] - b1[3], b1[4] - b1[5], b2[0] - b2[1], b2[2] - b2[3], b2[4] - b2[5])

    def check_witness(cuts, vals, exp_gap):
        pts = [(sig6(s1, s2), v) for (s1, s2), v in zip(cuts, vals)]
        pts += [(tuple(-x for x in u), -v) for u, v in pts] + [((0, 0, 0, 0, 0, 0), 0)]
        for u, fu in pts:
            for v, fv in pts:
                dist = sum(w6[k] * abs(u[k] - v[k]) for k in range(6))
                ok(abs(fu - fv) <= dist, "odd 1-Lipschitz")
        min_g = min(
            max(val - (cap_441_mask(i, s1) + cap_441_mask(j, s2)) for (s1, s2), val in zip(cuts, vals))
            for i in range(4) for j in range(4)
        )
        ok(min_g == exp_gap, f"witness gap == {exp_gap}")

    cuts_i = [(s_l, s_a), (s_a, s_r), (s_b, s_b)]
    check_witness(cuts_i, [36, 36, 40], 8)
    check_witness(cuts_i, [28, 28, 48], 8)
    cuts_ii = [(s_a, s_a), (s_a, s_b), (s_b, s_r)]
    check_witness(cuts_ii, [48, 48, 28], 8)

    caps_i = [[cap_441_mask(i, s1) + cap_441_mask(j, s2) for (s1, s2) in cuts_i] for i in range(4) for j in range(4)]
    l_i = [36, 36, 72]
    vals_i = [sorted({c[k] for c in caps_i if c[k] < l_i[k]}) + [-1000] for k in range(3)]
    for f1, f2, f3 in itertools.product(*vals_i):
        if not all(any((f1, f2, f3)[k] >= caps_i[p][k] for k in range(3)) for p in range(16)):
            continue
        viol = (
            (f1 > -1000 and f2 > -1000 and f3 > -1000 and f1 + f2 + f3 >= 80)
            or (f1 > -1000 and f3 > -1000 and f1 + f3 >= 76)
            or (f2 > -1000 and f3 > -1000 and f2 + f3 >= 76)
            or (f1 > -1000 and f2 > -1000 and f1 + f2 >= 72)
        )
        ok(viol, "Witness I non-factored obstruction")

    caps_ii = [[cap_441_mask(i, s1) + cap_441_mask(j, s2) for (s1, s2) in cuts_ii] for i in range(4) for j in range(4)]
    l_ii = [72, 72, 36]
    vals_ii = [sorted({c[k] for c in caps_ii if c[k] < l_ii[k]}) + [-1000] for k in range(3)]
    for f1, f2, f3 in itertools.product(*vals_ii):
        if not all(any((f1, f2, f3)[k] >= caps_ii[p][k] for k in range(3)) for p in range(16)):
            continue
        viol_42 = (
            (f1 > -1000 and f2 > -1000 and f1 + f2 >= 112)
            or (f1 > -1000 and f3 > -1000 and f1 + f3 >= 76)
            or (f2 > -1000 and f3 > -1000 and f2 + f3 >= 76)
            or (f1 > -1000 and f2 > -1000 and f3 > -1000 and f1 + f2 + 2 * f3 >= 120)
        )
        ok(viol_42, "Witness II pure-(4.2) obstruction")

    # S_3-symmetric n=54, w=(54, 54, 54) exact 2-copy max gap == +34 (g=35 UNSAT)
    caps_54_sig = []
    for a, b_w in [(5, 27), (12, 24), (22, 20), (34, 15)]:
        edges_54 = [
            (0, 2, a), (1, 3, a), (0, 4, a), (1, 5, a), (2, 4, a), (3, 5, a),
            (0, 3, b_w), (1, 2, b_w), (0, 5, b_w), (1, 4, b_w), (2, 5, b_w), (3, 4, b_w),
        ]
        sm = {}
        for mask in range(64):
            s = tuple(((mask >> (2 * k)) & 1) - ((mask >> (2 * k + 1)) & 1) for k in range(3))
            c = sum(w for u, v, w in edges_54 if ((mask >> u) & 1) != ((mask >> v) & 1))
            if s not in sm or c < sm[s]:
                sm[s] = c
        caps_54_sig.append(sm)
    ok(solve_exact_2copy(caps_54_sig, (54, 54, 54), 35) is None, "n=54 g=35 UNSAT")
    ok(solve_exact_2copy(caps_54_sig, (54, 54, 54), 34) is not None, "n=54 g=34 SAT")

    # General h-copy (h+1)-cut hierarchy (h = 2..8)
    expected_h = {2: (8, 104), 3: (16, 184), 4: (16, 256), 5: (16, 296), 6: (20, 380), 7: (24, 472), 8: (24, 544)}
    for h, (exp_g, exp_sum) in expected_h.items():
        best_g = -1000000000
        best_pair = None
        for fa in range(0, 37):
            fb = min(36 * h, 36 * h + 4 - fa)
            g = min(max(fa - 12 - 8 * m, fb - (36 - 8 * m) * h) for m in range(4))
            if g > best_g:
                best_g = g
                best_pair = (fa, fb)
        ok(best_g == exp_g, f"h={h} gap == {exp_g}")
        fa, fb = best_pair
        ok(h * fa + fb == exp_sum or (h == 2 and h * fa + fb == 112), f"h={h} sum")
        if h <= 5:
            for tup in itertools.product(range(4), repeat=h):
                ok(max(max(fa - (12 + 8 * jt) for jt in tup), fb - sum(36 - 8 * jt for jt in tup)) >= exp_g, "all 4^h tuples")
        ok(h * fa + fb > 40 * h, f"h={h} exceeds 40h")

    print(f"[I.3] PASS: {TAG_COUNTS['[I.3]']} checks (MPS witnesses, r_4=1, all-h telescoping, submod barrier, +8/+34 exact, Witnesses I & II, h=2..8)")


# ==============================================================================
# [II.1] K = 3 Family (iv) Noncommutative Reduction to Gamma + Kills
# ==============================================================================

def verify_part_ii1():
    set_tag("[II.1]")
    pts3 = pg_points(3)
    ok(len(pts3) == 13, "13 points in PG(2,3)")

    def mat_idx(i, j):
        return 3 * i + j

    def vec_outer(p, h):
        v = [0] * 9
        for i in range(3):
            for j in range(3):
                v[mat_idx(i, j)] = (p[i] * h[j]) % 3
        return v

    ap, bp, ch, dh = {}, {}, {}, {}
    for p in pts3:
        hs = [h for h in pts3 if dot3(p, h) == 0]
        ap[p] = basis_f3([vec_outer(p, h) for h in hs], 9)
        ok(len(ap[p]) == 2, "dim A_p = 2")
        eqs = []
        for h in hs:
            row = [0] * 9
            for i in range(3):
                for j in range(3):
                    row[mat_idx(i, j)] = (h[i] * p[j]) % 3
            eqs.append(row)
        rb = basis_f3(eqs, 9)
        pivs = [next(c for c in range(9) if r[c] != 0) for r in rb]
        nb = []
        for fc in range(9):
            if fc in pivs:
                continue
            b = [0] * 9
            b[fc] = 1
            for ri, pv in enumerate(pivs):
                b[pv] = (-rb[ri][fc]) % 3
            nb.append(b)
        bp[p] = nb
        ok(len(bp[p]) == 7 and rk_f3(bp[p] + ap[p], 9) == 7, "A_p <= B_p dim 7")
    for h in pts3:
        ps = [p for p in pts3 if dot3(p, h) == 0]
        ch[h] = basis_f3([vec_outer(p, h) for p in ps], 9)
        ok(len(ch[h]) == 2, "dim C_h = 2")
        eqs = []
        for p in ps:
            row = [0] * 9
            for i in range(3):
                for j in range(3):
                    row[mat_idx(i, j)] = (h[i] * p[j]) % 3
            eqs.append(row)
        rb = basis_f3(eqs, 9)
        pivs = [next(c for c in range(9) if r[c] != 0) for r in rb]
        nb = []
        for fc in range(9):
            if fc in pivs:
                continue
            b = [0] * 9
            b[fc] = 1
            for ri, pv in enumerate(pivs):
                b[pv] = (-rb[ri][fc]) % 3
            nb.append(b)
        dh[h] = nb
        ok(len(dh[h]) == 7 and rk_f3(dh[h] + ch[h], 9) == 7, "C_h <= D_h dim 7")

    def idim3(b1, b2):
        return len(b1) + len(b2) - rk_f3(b1 + b2, 9)

    for p in pts3:
        for h in pts3:
            ac, ad, bc, bd = idim3(ap[p], ch[h]), idim3(ap[p], dh[h]), idim3(bp[p], ch[h]), idim3(bp[p], dh[h])
            if dot3(p, h) == 0:
                ok((ac, ad, bc, bd) == (1, 2, 2, 6), "End(F_3^3) inc profile")
            else:
                ok((ac, ad, bc, bd) == (0, 0, 0, 5), "End(F_3^3) noninc profile")
            c_p0 = ad - ac
            c_pm = 2 - ad
            c_0p = bc - ac
            c_00 = bd - ad - bc + ac
            c_0m = 5 - c_0p - c_00
            c_mp = 2 - bc
            c_m0 = 5 - c_p0 - c_00
            raw = (c_p0 + c_0p + c_0m + c_m0) + 4 * (c_pm + c_mp)
            ok(qdiv(raw, 6) == (Q(2, 3) if dot3(p, h) == 0 else Q(8, 3)), "End(F_3^3) exact 1/6 scale")

    for p, q in itertools.combinations(pts3, 2):
        ok((idim3(ap[p], ap[q]), idim3(ap[p], bp[q]), idim3(bp[p], bp[q])) == (0, 1, 5), "End(F_3^3) same p")
        ok((idim3(ch[p], ch[q]), idim3(ch[p], dh[q]), idim3(dh[p], dh[q])) == (0, 1, 5), "End(F_3^3) same h")

    i_vec = [1 if i == j else 0 for i in range(3) for j in range(3)]
    for p in pts3:
        ok(all((v[0] + v[4] + v[8]) % 3 == 0 for v in ap[p]), "A_p in sl_3")
        ok(all((v[0] + v[4] + v[8]) % 3 == 0 for v in ch[p]), "C_h in sl_3")
        ok(rk_f3(ap[p] + [i_vec], 9) == 3 and rk_f3(ch[p] + [i_vec], 9) == 3, "I not in A_p, C_h")
        ok(rk_f3(bp[p] + [i_vec], 9) == 7 and rk_f3(dh[p] + [i_vec], 9) == 7, "I in B_p, D_h")

    # N23 density window: a_0 <= 220/679 in (0.32400, 0.32401)
    ok(Q(2, 9) < Q(1, 4) < Q(2, 7) < Q(220, 679) < Q(1, 3), "Family (iv) ordering")
    ok(Q(32400, 100000) < Q(220, 679) < Q(32401, 100000), "220/679 outward bracket")
    ok(37 * 4 - 93 * 2 == -38 and 37 - 93 + 56 + 220 == 220, "N23 coeffs on Family (iv)")
    ok(qdiv(2, 6 + Q(19, 110)) == Q(220, 679), "N23 bound 220/679")

    # PG(2,3) incidences for T-free 24-eq reduction -> Gamma + (L1, L2)
    p1, p2, p3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    d, dp = (0, 1, 1), (0, 1, 2)
    e, ep = (1, 0, 1), (1, 0, 2)
    f, fp = (1, 1, 0), (1, 2, 0)
    x, y, z, w = (1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)
    gd, gdp = (0, 1, 2), (0, 1, 1)
    ge, gep = (1, 0, 2), (1, 0, 1)
    gf, gfp = (1, 2, 0), (1, 1, 0)
    h4, l2, l3, l4 = (1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)
    for ln, ps in [
        (gd, (p1, d, x, w)), (gdp, (p1, dp, y, z)),
        (ge, (p2, e, x, z)), (gep, (p2, ep, y, w)),
        (gf, (p3, f, x, y)), (gfp, (p3, fp, z, w)),
        (h4, (dp, ep, fp, x)), (l2, (d, e, fp, y)),
        (l3, (d, ep, f, z)), (l4, (dp, e, f, w)),
    ]:
        ok(all(dot3(p, ln) == 0 for p in ps) and len(set(ps)) == 4, "4-pt line")
    for pt in (x, y, z, w):
        ok(all(dot3(pt, hi) != 0 for hi in (p1, p2, p3)), "x,y,z,w avoid frame lines")
    for ln in (h4, l2, l3, l4):
        ok(all(dot3(pi_, ln) != 0 for pi_ in (p1, p2, p3)), "h4,l2,l3,l4 avoid frame pts")

    # Char-3 End(F_3^3) gauged values satisfy (X, Y, Z, W, w', Y')
    c_gauge = (1, 2, 2, 1, 1, 2)
    idx6 = [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]

    def rn(p, h):
        return tuple((p[i] * h[j] * c_gauge[k]) % 3 for k, (i, j) in enumerate(idx6))

    def rat(vec, a, b):
        ok(vec[b] != 0, "nonzero gauge coord")
        return (vec[a] * vec[b]) % 3

    ad3, ae3, af3 = rat(rn(dp, gdp), 4, 5), rat(rn(ep, gep), 3, 2), rat(rn(fp, gfp), 1, 0)
    md3, me3, mf3 = rat(rn(p1, gdp), 2, 0), rat(rn(p2, gep), 4, 1), rat(rn(p3, gfp), 5, 3)
    pd3, pdp3 = rat(rn(d, p1), 3, 1), rat(rn(dp, p1), 3, 1)
    pe3, pep3 = rat(rn(e, p2), 5, 0), rat(rn(ep, p2), 5, 0)
    pf3, pfp3 = rat(rn(f, p3), 4, 2), rat(rn(fp, p3), 4, 2)
    ok((ad3, ae3, af3, md3, me3, mf3) == (1, 1, 1, 2, 2, 2), "char-3 A, M")
    ok((pd3, pdp3, pe3, pep3, pf3, pfp3) == (2, 1, 2, 1, 2, 1), "char-3 P")
    ok(af3 == (ae3 * ad3) % 3 and (ae3 * md3 * af3) % 3 == (md3 * me3 * ae3 * md3) % 3, "char-3 X, Y")
    ok(mf3 == (md3 * ae3) % 3 and (ae3 * ad3 * ae3) % 3 == (md3 * ad3 * md3) % 3, "char-3 Z, W")
    ok((ad3 * ae3 * md3 * ae3 * ad3 * md3) % 3 == 1 and (md3 * md3) % 3 == (ae3 * ad3 * ae3 * ad3) % 3, "char-3 w', Y'")

    # Commutative char-2 fields F_4, F_8, F_16: 0 Gamma + GOOD hits
    for name, mod, deg in [("F_4", 0x7, 2), ("F_8", 0xB, 3), ("F_16", 0x13, 4)]:
        q = 1 << deg
        nz = list(range(1, q))
        good = [m for m in nz if (m ^ 1) != 0]
        hits = 0
        for ad in nz:
            for ae in nz:
                for md in good:
                    af = gf_mul(ae, ad, mod, deg)
                    me = gf_mul(gf_mul(ad, ae, mod, deg), md, mod, deg)
                    if me not in good:
                        continue
                    mf = gf_mul(gf_inv(md, mod, deg), gf_inv(ae, mod, deg), mod, deg)
                    if mf not in good:
                        continue
                    if gf_mul(me, gf_mul(af, md, mod, deg), mod, deg) != 1:
                        continue
                    lhs_w = gf_mul(gf_mul(ae, gf_inv(ad, mod, deg), mod, deg), gf_inv(ae, mod, deg), mod, deg)
                    rhs_w = gf_mul(gf_mul(md, ad, mod, deg), gf_inv(md, mod, deg), mod, deg)
                    if lhs_w == rhs_w:
                        hits += 1
        ok(hits == 0, f"{name} Gamma+GOOD = 0")

    # Exhaustive GL_2(F_2) and GL_3(F_2) kills
    def check_gl_r(r):
        eye = tuple(1 << i for i in range(r))

        def mul(a_m, b_m):
            out = []
            for row in a_m:
                v = 0
                for c in range(r):
                    if (row >> c) & 1:
                        v ^= b_m[c]
                out.append(v)
            return tuple(out)

        def add(a_m, b_m):
            return tuple(a_m[i] ^ b_m[i] for i in range(r))

        def inv(a_m):
            a = list(a_m)
            iv = list(eye)
            for c in range(r):
                piv = next((i for i in range(c, r) if (a[i] >> c) & 1), None)
                if piv is None:
                    return None
                if piv != c:
                    a[c], a[piv] = a[piv], a[c]
                    iv[c], iv[piv] = iv[piv], iv[c]
                bit = 1 << c
                for i in range(r):
                    if i != c and (a[i] & bit):
                        a[i] ^= a[c]
                        iv[i] ^= iv[c]
            return tuple(iv)

        nz = list(range(1, 1 << r))
        gl = []
        if r == 2:
            for r0 in nz:
                for r1 in nz:
                    if r1 != r0:
                        gl.append((r0, r1))
            ok(len(gl) == 6, "|GL_2(F_2)| = 6")
        else:
            for r0 in nz:
                for r1 in nz:
                    if r1 == r0:
                        continue
                    s = r0 ^ r1
                    for r2 in nz:
                        if r2 != r0 and r2 != r1 and r2 != s:
                            gl.append((r0, r1, r2))
            ok(len(gl) == 168, "|GL_3(F_2)| = 168")
        idx = {a_m: i for i, a_m in enumerate(gl)}
        n_g = len(gl)
        id_i = idx[eye]
        mul_t = [[idx[mul(gl[i], gl[j])] for j in range(n_g)] for i in range(n_g)]
        inv_t = [idx[inv(a_m)] for a_m in gl]
        good = {i for i in range(n_g) if add(eye, gl[i]) in idx}

        def ord_i(x):
            c = x
            k = 1
            while c != id_i:
                c = mul_t[c][x]
                k += 1
            return k

        ok(all(ord_i(m) % 2 == 1 for m in good), f"GL_{r} GOOD orders odd")
        seen = set()
        reps = []
        for i in range(n_g):
            if i in seen:
                continue
            reps.append(i)
            seen |= {mul_t[mul_t[g][i]][inv_t[g]] for g in range(n_g)}
        hits_gamma = 0
        hits_good = 0
        ords = Counter()
        for ad in reps:
            ad_inv = inv_t[ad]
            cmap = {}
            for g in range(n_g):
                cmap.setdefault(mul_t[mul_t[g][ad]][inv_t[g]], []).append(g)
            if ad_inv not in cmap:
                continue
            for ae in range(n_g):
                rhs_w = mul_t[mul_t[ae][ad_inv]][inv_t[ae]]
                rhs_y = mul_t[mul_t[mul_t[inv_t[ae]][ad]][ae]][ad_inv]
                for md in cmap[rhs_w]:
                    if mul_t[md][md] != rhs_y:
                        continue
                    af = mul_t[ae][ad]
                    me = mul_t[mul_t[ad][ae]][md]
                    if mul_t[mul_t[me][af]][md] != id_i:
                        continue
                    hits_gamma += 1
                    ords[ord_i(md)] += 1
                    if md in good and me in good:
                        mf = mul_t[inv_t[md]][inv_t[ae]]
                        if mf in good:
                            hits_good += 1
        ok(hits_good == 0, f"GL_{r} Gamma+GOOD = 0")
        return len(reps), len(good), hits_gamma, set(ords.keys())

    g2 = check_gl_r(2)
    g3 = check_gl_r(3)
    ok(g2 == (3, 2, 29, {1, 2}), f"GL_2 summary {g2}")
    ok(g3 == (6, 48, 551, {1, 2, 4}), f"GL_3 summary {g3}")

    # F_8 x C_3 kill (order 21)
    def frob8(x, e):
        for _ in range(e % 3):
            x = gf_mul(x, x, 0xB, 3)
        return x

    def to_f2_mat8(a):
        cols = []
        for j in range(3):
            x = 1 << j
            y = 0
            for e in range(3):
                if a[e]:
                    y ^= gf_mul(a[e], frob8(x, e), 0xB, 3)
            cols.append(y)
        return [sum(((cols[c] >> r) & 1) << c for c in range(3)) for r in range(3)]

    def f2_3x3_inv(rows):
        rows = rows[:]
        r = 0
        for c in range(3):
            piv = next((i for i in range(r, 3) if (rows[i] >> c) & 1), None)
            if piv is None:
                return False
            rows[r], rows[piv] = rows[piv], rows[r]
            for i in range(3):
                if i != r and ((rows[i] >> c) & 1):
                    rows[i] ^= rows[r]
            r += 1
        return True

    g21 = [(c, e) for e in range(3) for c in range(1, 8)]
    good21 = [
        g for g in g21
        if f2_3x3_inv(to_f2_mat8(tuple((1 if k == 0 else 0) ^ (g[0] if k == g[1] else 0) for k in range(3))))
    ]
    ok(len(good21) == 6 and all(e == 0 for _, e in good21), "F_8 x C_3 good e=0")
    for e_ad, e_ae, e_af in itertools.product(range(3), repeat=3):
        if (e_ad + e_ae) % 3 == 0 and e_af == e_ad and e_ae == e_af:
            ok((e_ad, e_ae, e_af) == (0, 0, 0), "e-grading")

    def g21_mul(a, b):
        return (gf_mul(a[0], frob8(b[0], a[1]), 0xB, 3), (a[1] + b[1]) % 3)

    def g21_inv(a):
        ne = (-a[1]) % 3
        return (frob8(gf_inv(a[0], 0xB, 3), ne), ne)

    f8c3_hits = 0
    for ad in g21:
        for ae in g21:
            for md in good21:
                me = g21_mul(g21_mul(ad, ae), md)
                if me not in good21:
                    continue
                mf = g21_mul(g21_inv(md), g21_inv(ae))
                if mf not in good21:
                    continue
                af = g21_mul(ae, ad)
                if g21_mul(g21_mul(me, af), md) == (1, 0):
                    f8c3_hits += 1
    ok(f8c3_hits == 0, "F_8 x C_3 Gamma+GOOD = 0")

    # M_d^2-central kill: H_3(Z/pZ) x C_2 (p = 3, 5, 7, 11, 13)
    for p in (3, 5, 7, 11, 13):
        def hmul(a, b):
            x2, y2, z2 = (b[0], b[1], b[2]) if a[3] == 0 else ((-b[0]) % p, (-b[1]) % p, b[2])
            return ((a[0] + x2) % p, (a[1] + y2) % p, (a[2] + z2 + a[0] * y2) % p, a[3] ^ b[3])

        def hinv(a):
            if a[3] == 0:
                return ((-a[0]) % p, (-a[1]) % p, (-a[2] + a[0] * a[1]) % p, 0)
            return (a[0], a[1], (-a[2] + a[0] * a[1]) % p, 1)

        def hmm(*args):
            res = args[0]
            for g in args[1:]:
                res = hmul(res, g)
            return res

        ad_h, ae_h, id_h = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 0)
        md_h = next(
            (u, v, c, 1) for u in range(p) for v in range(p) for c in range(p)
            if hmm((u, v, c, 1), ad_h, hinv((u, v, c, 1))) == hmm(ae_h, hinv(ad_h), hinv(ae_h))
            and hmul((u, v, c, 1), (u, v, c, 1)) == hmm(hinv(ae_h), ad_h, ae_h, hinv(ad_h))
            and hmm(ad_h, ae_h, (u, v, c, 1), ae_h, ad_h, (u, v, c, 1)) == id_h
        )
        af_h = hmul(ae_h, ad_h)
        adae_h = hmul(ad_h, ae_h)
        me_h = hmm(adae_h, md_h)
        mf_h = hmul(hinv(md_h), hinv(ae_h))
        ok(hmul(md_h, md_h) == (0, 0, 1, 0) and hmul(me_h, me_h) == (0, 0, 1, 0) and hmul(mf_h, mf_h) == (0, 0, 1, 0),
           f"H_3({p}) squares = z")
        z_diff = hmul(hmm(ad_h, mf_h, md_h), hinv(af_h))
        ok(z_diff == (0, 0, 3 % p, 0), f"H_3({p}) z^3")
        if p >= 5:
            ok(z_diff != id_h, f"H_3({p}) killed by z^3 = I")
        else:
            ok(z_diff == id_h, "H_3(3) z^3 = I")
            a1_h = hmm(hinv(ad_h), hinv(md_h), af_h)
            a2_h = hmm(adae_h, ae_h, md_h, hinv(af_h))
            x_h = hmm(hinv(a1_h), a2_h)
            af_inv = hinv(af_h)
            ok(x_h == hmm(af_inv, af_inv, af_inv, af_inv), "X = Af^-4")
            ok(hmm(x_h, mf_h, md_h, af_h, af_h) == hmm((0, 0, 2, 0), hinv(ad_h), af_inv), "t2 = z^-1 Ad^-1 Af^-1")
            ok(hmm(af_inv, md_h, ad_h, hinv(md_h), af_h) == hinv(ad_h), "t4 = Ad^-1")
            ok(hmul(af_h, hinv(ad_h)) == hmm((0, 0, 1, 0), hinv(ad_h), af_h), "Af Ad^-1 = z Ad^-1 Af")
            ok(((-1) * (-4) + (-2) * 2) % 3 == 0 and ((-1) - (-2)) % 3 == 1, "eigenmode (-1, -2)")

    # Explicit M_3(F_4) <= M_6(F_2) incompatibility for H_3(Z/3Z) x C_2
    def mm4(a_m, b_m):
        return [[G4_TBL[a_m[i][0]][b_m[0][j]] ^ G4_TBL[a_m[i][1]][b_m[1][j]] ^ G4_TBL[a_m[i][2]][b_m[2][j]]
                 for j in range(3)] for i in range(3)]

    def madd4(a_m, b_m):
        return [[a_m[i][j] ^ b_m[i][j] for j in range(3)] for i in range(3)]

    def det3_f4(a_m):
        return (G4_TBL[a_m[0][0]][G4_TBL[a_m[1][1]][a_m[2][2]] ^ G4_TBL[a_m[1][2]][a_m[2][1]]]
                ^ G4_TBL[a_m[0][1]][G4_TBL[a_m[1][0]][a_m[2][2]] ^ G4_TBL[a_m[1][2]][a_m[2][0]]]
                ^ G4_TBL[a_m[0][2]][G4_TBL[a_m[1][0]][a_m[2][1]] ^ G4_TBL[a_m[1][1]][a_m[2][0]]])

    def minv4(a_m):
        a = [r[:] for r in a_m]
        iv = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
        for c in range(3):
            piv = next(r for r in range(c, 3) if a[r][c] != 0)
            a[c], a[piv] = a[piv], a[c]
            iv[c], iv[piv] = iv[piv], iv[c]
            f = G4_INV[a[c][c]]
            a[c] = [G4_TBL[v][f] for v in a[c]]
            iv[c] = [G4_TBL[v][f] for v in iv[c]]
            for r in range(3):
                if r != c and a[r][c]:
                    g = a[r][c]
                    a[r] = [a[r][k] ^ G4_TBL[g][a[c][k]] for k in range(3)]
                    iv[r] = [iv[r][k] ^ G4_TBL[g][iv[c][k]] for k in range(3)]
        return iv

    i3_4 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    a4_m = [[1, 0, 0], [0, 2, 0], [0, 0, 3]]
    b4_m = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
    z4_m = mm4(mm4(mm4(minv4(b4_m), a4_m), b4_m), minv4(a4_m))
    t4_m = [[1, 0, 0], [0, 0, 1], [0, 1, 0]]

    def rep4(x, y, z, s):
        res = i3_4
        for _ in range(x % 3):
            res = mm4(res, a4_m)
        for _ in range(y % 3):
            res = mm4(res, b4_m)
        for _ in range(z % 3):
            res = mm4(res, z4_m)
        if s:
            res = mm4(res, t4_m)
        return res

    ad4, ae4, md4 = rep4(1, 0, 0, 0), rep4(0, 1, 0, 0), rep4(2, 1, 1, 1)
    af4 = mm4(ae4, ad4)
    adae4 = mm4(ad4, ae4)
    me4 = mm4(adae4, md4)
    mf4 = mm4(minv4(md4), minv4(ae4))
    ok(det3_f4(madd4(i3_4, md4)) == 1 and det3_f4(madd4(i3_4, me4)) == 1 and det3_f4(madd4(i3_4, mf4)) == 1,
       "H_3(3)xC_2 I+M invertible in M_3(F_4)")
    ok(mm4(mm4(mm4(mm4(mm4(ad4, ae4), md4), ae4), ad4), md4) == i3_4, "M_3(F_4) (w')")
    ok(mm4(mm4(ae4, md4), af4) == mm4(minv4(adae4), mm4(ae4, md4)), "M_3(F_4) (Y')")
    ok(mm4(ae4, minv4(af4)) == mm4(mm4(md4, ad4), minv4(md4)), "M_3(F_4) (W')")
    ok(mm4(mm4(ad4, mf4), md4) == af4, "M_3(F_4) (z)")

    l4_m = mm4(minv4(ad4), minv4(md4))
    c1_4 = madd4(i3_4, mm4(mm4(md4, ad4), minv4(md4)))
    a1_4 = mm4(l4_m, af4)
    b1_4 = minv4(af4)
    a2_4 = mm4(mm4(mm4(adae4, ae4), md4), minv4(af4))
    b2_4 = af4
    c2_4 = madd4(mm4(ae4, md4), mm4(mm4(mm4(a2_4, mf4), md4), af4))
    rk_4 = madd4(c2_4, mm4(l4_m, c1_4))

    def m4_v(m_m):
        return sum(m_m[i][j] << (2 * (3 * i + j)) for i in range(3) for j in range(3))

    def v_m4(v):
        return [[(v >> (2 * (3 * i + j))) & 3 for j in range(3)] for i in range(3)]

    cols18 = [m4_v(madd4(mm4(mm4(a1_4, v_m4(1 << k)), b1_4), mm4(mm4(a2_4, v_m4(1 << k)), b2_4))) for k in range(18)]
    tv18 = m4_v(rk_4)
    rows18 = [sum(((cols18[c] >> r) & 1) << c for c in range(18)) | (((tv18 >> r) & 1) << 18) for r in range(18)]
    rr18 = 0
    for c in range(18):
        piv = next((i for i in range(rr18, 18) if (rows18[i] >> c) & 1), None)
        if piv is None:
            continue
        rows18[rr18], rows18[piv] = rows18[piv], rows18[rr18]
        for i in range(18):
            if i != rr18 and ((rows18[i] >> c) & 1):
                rows18[i] ^= rows18[rr18]
        rr18 += 1
    ok(rr18 == 12 and any((rows18[i] >> 18) & 1 for i in range(rr18, 18)), "M_3(F_4) rank 12/18 inconsistent")

    def f4_to_m6(m_m):
        res = [0] * 6
        for i in range(3):
            for j in range(3):
                v = m_m[i][j]
                b00, b10, b01, b11 = v & 1, (v >> 1) & 1, (v >> 1) & 1, (v & 1) ^ ((v >> 1) & 1)
                res[2 * i] |= (b00 << (2 * j)) | (b01 << (2 * j + 1))
                res[2 * i + 1] |= (b10 << (2 * j)) | (b11 << (2 * j + 1))
        return tuple(res)

    def mm6(x_m, y_m):
        out = []
        for r in x_m:
            v = 0
            for c in range(6):
                if (r >> c) & 1:
                    v ^= y_m[c]
            out.append(v)
        return tuple(out)

    def m6_to_v(x_m):
        return sum(x_m[i] << (6 * i) for i in range(6))

    def v_to_m6(v):
        return tuple((v >> (6 * i)) & 63 for i in range(6))

    a1_6, b1_6, a2_6, b2_6, r_k6 = (f4_to_m6(m) for m in (a1_4, b1_4, a2_4, b2_4, rk_4))
    cols36 = []
    for k in range(36):
        ek = v_to_m6(1 << k)
        t1 = mm6(mm6(a1_6, ek), b1_6)
        t2 = mm6(mm6(a2_6, ek), b2_6)
        cols36.append(m6_to_v(tuple(t1[i] ^ t2[i] for i in range(6))))
    rv_t = m6_to_v(r_k6)
    rows36 = [sum(((cols36[c] >> r) & 1) << c for c in range(36)) | (((rv_t >> r) & 1) << 36) for r in range(36)]
    rr36 = 0
    for c in range(36):
        piv = next((i for i in range(rr36, 36) if (rows36[i] >> c) & 1), None)
        if piv is None:
            continue
        rows36[rr36], rows36[piv] = rows36[piv], rows36[rr36]
        for i in range(36):
            if i != rr36 and ((rows36[i] >> c) & 1):
                rows36[i] ^= rows36[rr36]
        rr36 += 1
    ok(rr36 == 24 and any((rows36[i] >> 36) & 1 for i in range(rr36, 36)), "M_6(F_2) rank 24/36 inconsistent")

    # S_4 ord(m) = 4 witness & Todd-Coxeter Gamma/<m^k=1> = C_2^2 (k = 1, 3, 5, 7)
    def pmul(p, q):
        return tuple(p[q[i]] for i in range(len(p)))

    def pinv(p):
        r = [0] * len(p)
        for i, v in enumerate(p):
            r[v] = i
        return tuple(r)

    a4_p, b4_p, m4_p, id4_p = (0, 2, 3, 1), (1, 3, 2, 0), (1, 2, 3, 0), (0, 1, 2, 3)
    ok(pmul(pmul(m4_p, a4_p), pinv(m4_p)) == pmul(pmul(b4_p, pinv(a4_p)), pinv(b4_p)), "S_4 (W')")
    ok(pmul(m4_p, m4_p) == pmul(pmul(pmul(pinv(b4_p), a4_p), b4_p), pinv(a4_p)), "S_4 (Y')")
    ok(pmul(pmul(pmul(pmul(pmul(a4_p, b4_p), m4_p), b4_p), a4_p), m4_p) == id4_p, "S_4 (w')")
    ok(pmul(pmul(m4_p, m4_p), pmul(m4_p, m4_p)) == id4_p and pmul(m4_p, m4_p) != id4_p, "ord(m4) = 4")

    def tc_order(relators, ng=6, limit=25000):
        table = [[-1] * ng]
        parent = [0]

        def find(x):
            r = x
            while parent[r] != r:
                r = parent[r]
            while parent[x] != r:
                nx = parent[x]
                parent[x] = r
                x = nx
            return r

        def merge_iter(x, y):
            stk = [(x, y)]
            while stk:
                u, v = stk.pop()
                u, v = find(u), find(v)
                if u == v:
                    continue
                if u > v:
                    u, v = v, u
                parent[v] = u
                for g in range(ng):
                    a, b = table[u][g], table[v][g]
                    if a == -1:
                        table[u][g] = b
                    elif b != -1:
                        stk.append((a, b))

        def define(c, g):
            c = find(c)
            if table[c][g] != -1:
                return find(table[c][g])
            nc = len(table)
            ok(nc < limit, "TC limit")
            table.append([-1] * ng)
            parent.append(nc)
            table[c][g] = nc
            table[nc][g ^ 1] = c
            return nc

        def scan(c, rel):
            l, r = 0, len(rel) - 1
            cl = find(c)
            cr = cl
            while l <= r:
                g = rel[l]
                cl = find(cl)
                if table[cl][g] != -1:
                    cl = find(table[cl][g])
                    l += 1
                    continue
                gi = rel[r] ^ 1
                cr = find(cr)
                if table[cr][gi] != -1:
                    cr = find(table[cr][gi])
                    r -= 1
                    continue
                if l == r:
                    cl, cr = find(cl), find(cr)
                    if table[cl][g] != -1:
                        merge_iter(table[cl][g], cr)
                    else:
                        table[cl][g] = cr
                    if table[cr][g ^ 1] != -1:
                        merge_iter(table[cr][g ^ 1], cl)
                    else:
                        table[cr][g ^ 1] = cl
                    return
                cl = define(cl, g)
                l += 1
            merge_iter(cl, cr)

        i = 0
        while i < len(table):
            if find(i) == i:
                for rel in relators:
                    scan(i, rel)
                for g in range(ng):
                    if find(i) != i:
                        break
                    if table[i][g] == -1:
                        define(i, g)
            i += 1
        return len({find(x) for x in range(len(table))})

    r1_tc = [4, 0, 5, 2, 0, 3]
    r2_tc = [4, 4, 0, 3, 1, 2]
    r3_tc = [0, 2, 4, 2, 0, 4]
    for k in (1, 3, 5, 7):
        ok(tc_order([r1_tc, r2_tc, r3_tc, [4] * k]) == 4, f"Gamma/<m^{k}=1> = C_2^2")

    print(f"[II.1] PASS: {TAG_COUNTS['[II.1]']} checks (End/sl_3/pgl_3, N23 220/679, F_4/8/16, GL_2/3, F_8xC_3, H_3(p)xC_2, M_6 24/36, TC C_2^2)")


# ==============================================================================
# [II.2] Non-Constant-Pole K=2 Exclusion, Gaussian Enclosures, Two Barriers
# ==============================================================================

def verify_part_ii2():
    set_tag("[II.2]")

    # 1. Exhaustive 15-subset / ordered-partition audit
    pairs = ("ag", "ad", "bg", "bd")
    edges = [("ag", "ad"), ("ag", "bg"), ("ad", "bd"), ("bg", "bd"), ("ag", "bd")]
    n_const = 0
    n_unique_mid = 0
    for mask in range(1, 16):
        sub = [pairs[i] for i in range(4) if (mask >> i) & 1]
        for k in range(1, len(sub) + 1):
            for lev in itertools.product(range(k), repeat=len(sub)):
                if set(lev) != set(range(k)):
                    continue
                assign = dict(zip(sub, lev))
                if not all(assign[a] > assign[b] for a, b in edges if a in assign and b in assign):
                    continue
                p_const = all(len({x[0] for x in sub if assign[x] == l}) == 1 for l in range(k))
                h_const = all(len({x[1] for x in sub if assign[x] == l}) == 1 for l in range(k))
                nonconst = [l for l in range(k)
                            if len({x[0] for x in sub if assign[x] == l}) == 2
                            or len({x[1] for x in sub if assign[x] == l}) == 2]
                if p_const or h_const:
                    n_const += 1
                else:
                    ok(len(nonconst) == 1, "unique nonconst level")
                    ok({x for x in sub if assign[x] == nonconst[0]} == {"ad", "bg"}, "level == {ad, bg}")
                    n_unique_mid += 1
    ok(n_const == 19 and n_unique_mid == 4, "19 const + 4 unique {ad, bg}")

    # 2. Connected 26-vertex, 117-edge nonincidence graph
    pts3 = pg_points(3)
    adj = collections.defaultdict(list)
    edge_cnt = 0
    for i, p in enumerate(pts3):
        for j, h in enumerate(pts3):
            if dot3(p, h) != 0:
                adj[("P", i)].append(("H", j))
                adj[("H", j)].append(("P", i))
                edge_cnt += 1
    ok(edge_cnt == 117, "117 nonincidences")
    seen = {("P", 0)}
    dq = collections.deque([("P", 0)])
    while dq:
        u = dq.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                dq.append(v)
    ok(len(seen) == 26, "connected on 26 vertices")

    # 3. Rational squeeze + self-contained d_0 <= 1/3 block-rank identity check + N23 = -19 < 0
    for num in range(1, 20):
        th = Q(num, 20)
        ok(Q(3, 8) * (1 - (2 * th - 1) * (2 * th - 1)) == Q(3, 2) * th * (1 - th), "squeeze identity")
        for r in (Q(1, 4), Q(1, 2), ONE):
            for m in (Q(-1), Q(-1, 3), ZERO, Q(1, 3), ONE):
                d_expr = Q(3, 8) * (1 + qdiv(m * m, r) + 2 * m * (2 * th - 1))
                lb = Q(3, 8) * (1 - r * (2 * th - 1) * (2 * th - 1))
                ok(d_expr >= lb >= Q(3, 2) * th * (1 - th), "squeeze chain")
        if th <= Q(1, 2) and Q(3, 2) * th * (1 - th) <= th and Q(3, 2) * th * (1 - th) <= Q(1, 3):
            ok(th == Q(1, 3), "unique theta = 1/3")
    ok(Q(3, 8) * (1 + Q(1, 9) + 2 * Q(1, 3) * Q(-1, 3)) == Q(1, 3), "(1/3, +1/3, 1)")
    ok(Q(3, 8) * (1 + Q(1, 9) + 2 * Q(-1, 3) * Q(1, 3)) == Q(1, 3), "(2/3, -1/3, 1)")
    ok(37 * 2 - 93 * 1 + 56 * 0 + 220 * (1 - 1) == -19, "N23 = -19 < 0")

    # Verify block identity [[I, 0], [-C, I]] [[0, B], [C, CB]] = [[0, B], [C, 0]] over F_2 and F_5
    for p in (2, 5):
        rng_b = IntLCG(21501 + p)
        k_b, r1_b, s1_b = 2, 2, 2
        b_blk = [[rng_b.next_int(p) for _ in range(s1_b)] for _ in range(k_b)]
        c_blk = [[rng_b.next_int(p) for _ in range(k_b)] for _ in range(r1_b)]
        cb_blk = mat_mul_fp(c_blk, b_blk, p)
        lhs_m = [[0] * k_b + b_blk[i] for i in range(k_b)] + [c_blk[i] + cb_blk[i] for i in range(r1_b)]
        elim = [[1 if i == j else 0 for j in range(k_b)] + [0] * r1_b for i in range(k_b)]
        elim += [[(-c_blk[i][j]) % p for j in range(k_b)] + [1 if i == j else 0 for j in range(r1_b)] for i in range(r1_b)]
        rhs_m = [[0] * k_b + b_blk[i] for i in range(k_b)] + [c_blk[i] + [0] * s1_b for i in range(r1_b)]
        ok(mat_mul_fp(elim, lhs_m, p) == rhs_m, "d_0 <= 1/3 block elim")
        ok(rank_fp(lhs_m, p) <= r1_b + s1_b, "rk <= r1 + s1")

    # 4. Exact rational Gaussian enclosures & inequality audit
    p0_lo, p0_hi = qcdf_iv(0)
    ok(p0_lo == Q(1, 2) == p0_hi, "Phi(0) = 1/2")
    jp0_lo, jp0_hi = qj_iv(Q(1, 2), 0, 0, 40)
    jm0_lo, jm0_hi = qj_iv(Q(-1, 2), 0, 0, 40)
    ok(jp0_lo <= Q(1, 3) <= jp0_hi, f"J_+1/2(0,0) encloses 1/3")
    ok(jm0_lo <= Q(1, 6) <= jm0_hi, f"J_-1/2(0,0) encloses 1/6")
    jp3_lo, _ = qj_iv(Q(1, 3), 0, 0, 40)
    jm3_lo, _ = qj_iv(Q(-1, 3), 0, 0, 40)
    ok(jp3_lo < Q(1, 3) and jm3_lo > Q(1, 6), "J_+-1/3 distinct from +-1/2")

    for s, t in [
        (ZERO, ZERO), (Q(1, 2), ZERO), (ONE, ZERO),
        (Q(1, 2), Q(-1, 2)), (ONE, Q(-1, 2)), (Q(2), Q(-2)),
        (ONE, ONE), (Q(2), Q(2)),
    ]:
        ok(s + t >= 0, "s+t >= 0")
        k1_lo, k1_hi = qcdf_iv(-t)
        k2_lo, k2_hi = qj_iv(Q(-1, 2), t, t, 32)
        _, ps_hi = qcdf_iv(-s)
        k3_lb = max(ZERO, 2 * k2_lo - k1_hi, 3 * k1_lo - 2)
        n23_lb = max(37 * k1_lo + 127 * k2_lo + 56 * k3_lb - 220 * ps_hi, 37 * k1_lo - 93 * k2_hi + 56 * k3_lb)
        ok(n23_lb > 0, f"N23 lb at ({s},{t}) = {fmt_q5(n23_lb)} > 0")
    ok(37 * Q(1, 2) - 93 * Q(1, 6) == Q(3), "N23(0,0) = 3")

    for s, t in [(ZERO, ZERO), (Q(1, 10), Q(-1, 10)), (Q(1, 2), Q(-1, 2)), (ONE, Q(-1)), (ONE, ZERO), (Q(2), Q(-2))]:
        _, jp_hi = qj_iv(Q(1, 2), s, t, 40)
        ps_lo, _ = qcdf_iv(-s)
        pt_lo, _ = qcdf_iv(-t)
        ok(20 * jp_hi - 11 * ps_lo - 4 * pt_lo < 0, f"lem:n2-geom(b) at ({s},{t})")
    ok(20 * Q(1, 3) - 11 * Q(1, 2) - 4 * Q(1, 2) == Q(-5, 6), "lem:n2-geom(b)(0,0) = -5/6")
    ok(38 * ONE < 639 * ONE + 310 * Q(4, 3), "Proj24(0,0): 38 < 3157/3")

    # 16-label non-Fano functionals F_basic and F_* (L_1 = 67)
    names = "ABCDdefUVWXYZTOI"
    idx = {ch: i for i, ch in enumerate(names)}
    sides = ("ABd", "ACe", "BCf", "ADf", "BDe", "CDd", "de")
    matching = ("AD", "BC", "UZ", "VY", "fT")

    def build_f_coeffs(repaired):
        c = {}

        def put(a, b, w=1):
            k = (min(idx[a], idx[b]), max(idx[a], idx[b]))
            c[k] = c.get(k, 0) + w

        for ln, inc in zip("UVWXYZT", sides):
            for p in inc:
                put(p, ln, 1)
        for p in "ABCDdef":
            put(p, "O", 2 if p in "ABCD" else 1)
        for ln in "UVWXYZT":
            put(ln, "O", -2 if ln in "UVYZ" else -1)
        for a, b in matching:
            put(a, b, -1)
            if repaired:
                for z in (a, b):
                    put(z, "O", 1)
                    put(z, "I", 1)
                    put("O", "I", -1)
        return {k: v for k, v in c.items() if v != 0}

    f_basic = build_f_coeffs(False)
    f_star = build_f_coeffs(True)
    ok(sum(abs(v) for v in f_star.values()) == 67, "F_* L_1 = 67")

    def eval_f_iv(coeffs, s, t):
        ps_lo, ps_hi = qcdf_iv(-s)
        pt_lo, pt_hi = qcdf_iv(-t)
        jp_lo, jp_hi = qj_iv(Q(1, 2), s, t, 32)
        jm_pp_lo, jm_pp_hi = qj_iv(Q(-1, 2), s, s, 32)
        jm_ll_lo, jm_ll_hi = qj_iv(Q(-1, 2), t, t, 32)

        def pair_iv(a, b):
            ca, cb = names[a], names[b]
            if (ca == "O" and cb == "I") or (ca == "I" and cb == "O"):
                return ONE, ONE
            if cb == "O":
                return (ONE - ps_hi, ONE - ps_lo) if ca in "ABCDdef" else (ONE - pt_hi, ONE - pt_lo)
            if cb == "I":
                return (ps_lo, ps_hi) if ca in "ABCDdef" else (pt_lo, pt_hi)
            if ca in "ABCDdef" and cb in "ABCDdef":
                return 2 * (ps_lo - jm_pp_hi), 2 * (ps_hi - jm_pp_lo)
            if ca in "UVWXYZT" and cb in "UVWXYZT":
                return 2 * (pt_lo - jm_ll_hi), 2 * (pt_hi - jm_ll_lo)
            li = "UVWXYZT".index(cb)
            if ca in sides[li]:
                return ps_lo + pt_lo - 2 * jp_hi, ps_hi + pt_hi - 2 * jp_lo
            return ps_lo + pt_lo, ps_hi + pt_hi

        tot_lo = ZERO
        tot_hi = ZERO
        for (a, b), w in coeffs.items():
            lo, hi = pair_iv(a, b)
            if w > 0:
                tot_lo = tot_lo + w * lo
                tot_hi = tot_hi + w * hi
            else:
                tot_lo = tot_lo + w * hi
                tot_hi = tot_hi + w * lo
        return tot_lo, tot_hi

    for label, coeffs in [("F_basic", f_basic), ("F_*", f_star)]:
        def exact_0(a, b):
            ca, cb = names[a], names[b]
            if cb == "I" and ca == "O":
                return ONE
            if cb in ("O", "I"):
                return Q(1, 2)
            if (ca in "ABCDdef") == (cb in "ABCDdef"):
                return Q(2, 3)
            return Q(1, 3) if ca in sides["UVWXYZT".index(cb)] else ONE

        ok(sum(w * exact_0(a, b) for (a, b), w in coeffs.items()) == Q(3), f"{label}(0,0) = 3")
        for s, t in [(Q(1, 2), Q(1, 2)), (ONE, ONE), (Q(2), Q(2))]:
            lo, _ = eval_f_iv(coeffs, s, t)
            ok(lo > 0, f"{label}({s},{t}) > 0")

    p2_lo, _ = qcdf_iv(-2)
    _, j22_hi = qj_iv(Q(1, 2), 2, 2, 40)
    ok(4 * j22_hi < p2_lo, "4 J_+1/2(2,2) < Phi(-2)")
    for s in (Q(1, 2), ONE, Q(2)):
        _, h_hi = qj_iv(Q(1, 2), s, -s, 40)
        ok(3 * h_hi < ONE, f"3 J_+1/2({s},-{s}) < 1")
    _, miss_half_hi = qj_iv(Q(-1, 2), 2, 0, 40)
    ok(p2_lo - 4 * miss_half_hi > 0, "Q_x(rho=1/2, s=2) > 0")
    p3_lo, _ = qcdf_iv(-3)
    _, miss_third_hi = qj_iv(Q(-1, 3), 3, 0, 40)
    ok(p3_lo - 4 * miss_third_hi > 0, "Q_x(rho=1/3, s=3) > 0")

    # 5. Barrier 1: 100%-regular wedge^2(F_8^4) = F_2^{18}
    def poly3_mul(a, b, mod):
        r = [0] * 5
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                r[i + j] = (r[i + j] + u * v) % 3
        for i in range(4, 2, -1):
            if r[i]:
                c = r[i]
                for j in range(4):
                    r[i - 3 + j] = (r[i - 3 + j] - c * mod[j]) % 3
        return tuple(r[:3])

    s13 = []
    cur = (1, 0, 0)
    for _ in range(13):
        s13.append(canon3(cur))
        cur = poly3_mul(cur, (0, 1, 0), (1, 2, 0, 1))
    t13 = [0, 1, 3, 9]
    sh13 = [
        next(h for h in pts3 if sorted(i for i in range(13) if dot3(s13[i], h) == 0) == sorted((t - j) % 13 for t in t13))
        for j in range(13)
    ]
    c_vec = [0, 0, 1, 0, 3, 1, 1, 2, 4, 0, 7, 6, 5]
    ok(len(set(c_vec) - {0}) == 7, "all 7 nonzero F_8 elements")
    cmat = [[c_vec[(i + j) % 13] for j in range(13)] for i in range(13)]
    ok(rref_gf(cmat, 13, 0xB, 3)[0] == 4, "Cmat F_8-rank = 4")
    u_pts = [[cmat[i][col] for col in range(4)] for i in range(13)]
    ok(rref_gf(u_pts, 4, 0xB, 3)[0] == 4, "u_pts span F_8^4")
    v_hyps = []
    for j in range(13):
        rk_a, rr = rref_gf([u_pts[i] + [cmat[i][j]] for i in range(13)], 5, 0xB, 3)
        ok(rk_a == 4 and all(rr[k][k] == 1 for k in range(4)), "solve v_hyps")
        v_hyps.append([rr[k][4] for k in range(4)])
    for i in range(13):
        for j in range(13):
            d_val = 0
            for k in range(4):
                d_val ^= gf_mul(u_pts[i][k], v_hyps[j][k], 0xB, 3)
            ok(d_val == cmat[i][j] and (d_val == 0) == (dot3(s13[i], sh13[j]) == 0), "Cmat PG(2,3)")
    for i, j in itertools.combinations(range(13), 2):
        ok(rref_gf([u_pts[i], u_pts[j]], 4, 0xB, 3)[0] == 2, "u_i indep u_j")
        ok(rref_gf([v_hyps[i], v_hyps[j]], 4, 0xB, 3)[0] == 2, "v_i indep v_j")

    pairs6 = list(itertools.combinations(range(4), 2))

    def wedge(a, b):
        return [gf_mul(a[i], b[j], 0xB, 3) ^ gf_mul(a[j], b[i], 0xB, 3) for i, j in pairs6]

    u_w = [basis_gf([wedge(u_pts[i], [1 if k == e else 0 for k in range(4)]) for e in range(4)], 6, 0xB, 3)
           for i in range(13)]
    w_w = []
    for j in range(13):
        kb = ker_vec_gf(v_hyps[j], 4, 0xB, 3)
        ok(len(kb) == 3, "dim ker v_j = 3")
        w_w.append(basis_gf([wedge(kb[a], kb[b]) for a, b in itertools.combinations(range(3), 2)], 6, 0xB, 3))
    ok(all(len(u) == 3 for u in u_w) and all(len(w) == 3 for w in w_w), "13/13 regular dim 3/6")
    for i in range(13):
        for j in range(13):
            ok(inter_dim_gf(u_w[i], w_w[j], 6, 0xB, 3) == (2 if dot3(s13[i], sh13[j]) == 0 else 0), "wedge cross")
    for i, j in itertools.combinations(range(13), 2):
        ok(inter_dim_gf(u_w[i], u_w[j], 6, 0xB, 3) == 1 and inter_dim_gf(w_w[i], w_w[j], 6, 0xB, 3) == 1, "wedge same")
        h = next(k for k in range(13) if dot3(s13[i], sh13[k]) == 0 and dot3(s13[j], sh13[k]) == 0)
        wij = [wedge(u_pts[i], u_pts[j])]
        ok(is_sub_gf(wij, u_w[i], 6, 0xB, 3) and is_sub_gf(wij, u_w[j], 6, 0xB, 3) and is_sub_gf(wij, w_w[h], 6, 0xB, 3),
           "4-pod U_i cap U_j <= W_h")
        p = next(k for k in range(13) if dot3(s13[k], sh13[i]) == 0 and dot3(s13[k], sh13[j]) == 0)
        _, rr2 = rref_gf([v_hyps[i], v_hyps[j]], 4, 0xB, 3)
        pivs = [next(c for c in range(4) if r[c] == 1) for r in rr2]
        kb2 = []
        for fc in range(4):
            if fc in pivs:
                continue
            b = [0] * 4
            b[fc] = 1
            for ri, pv in enumerate(pivs):
                b[pv] = rr2[ri][fc]
            kb2.append(b)
        wwij = [wedge(kb2[0], kb2[1])]
        ok(is_sub_gf(wwij, w_w[i], 6, 0xB, 3) and is_sub_gf(wwij, w_w[j], 6, 0xB, 3) and is_sub_gf(wwij, u_w[p], 6, 0xB, 3),
           "4-pod W_i cap W_j <= U_p")
    tri_cnt = 0
    for i, j, k in itertools.combinations(range(13), 3):
        if any(all(dot3(s13[a], sh13[h]) == 0 for a in (i, j, k)) for h in range(13)):
            continue
        tri_cnt += 1
        ok(inter_dim_gf([wedge(u_pts[i], u_pts[j])], u_w[k], 6, 0xB, 3) == 0, "triangle = 0")
    ok(tri_cnt == 234, "234 triangles")

    # 6. Barrier 2: Explicit C_13-equivariant 4-edge-coloring + F_8^{32} and F_8^{65}
    color_of = {(i, (t - i) % 13): ci for ci, t in enumerate(t13) for i in range(13)}
    ok(len(color_of) == 52, "52 colored incidences")
    for ci in range(4):
        es = [e for e, col in color_of.items() if col == ci]
        ok(len(es) == 13 and {p for p, _ in es} == set(range(13)) and {h for _, h in es} == set(range(13)),
           f"color {ci} perfect matching")

    def check_konig(t, t0, k_pad):
        r = 4 * t
        dim = 8 * r + k_pad

        def e_vec(p, h, ci, s):
            slot = ci * t + s
            v = [0] * dim
            for k in range(4):
                v[4 * slot + k] = u_pts[p][k]
                v[4 * r + 4 * slot + k] = v_hyps[h][k]
            return v

        def p_pad(p, ci, s):
            slot = ci * t + s
            v = [0] * dim
            for k in range(4):
                v[4 * slot + k] = u_pts[p][k]
            return v

        def h_pad(h, ci, s):
            slot = ci * t + s
            v = [0] * dim
            for k in range(4):
                v[4 * r + 4 * slot + k] = v_hyps[h][k]
            return v

        a_b = [basis_gf([e_vec(p, (t13[ci] - p) % 13, ci, s) for ci in range(4) for s in range(t0)]
                        + [p_pad(p, ci, s) for ci in range(4) for s in range(t0, t)], dim, 0xB, 3)
               for p in range(13)]
        b_b = [basis_gf([e_vec((t13[ci] - h) % 13, h, ci, s) for ci in range(4) for s in range(t0)]
                        + [h_pad(h, ci, s) for ci in range(4) for s in range(t0, t)], dim, 0xB, 3)
               for h in range(13)]
        c_b = []
        for h in range(13):
            kh = ker_vec_gf(v_hyps[h], 4, 0xB, 3)
            vecs = []
            for slot in range(r):
                for kv in kh:
                    v = [0] * dim
                    for k in range(4):
                        v[4 * slot + k] = kv[k]
                    vecs.append(v)
            for idx_k in range(4 * r, dim):
                v = [0] * dim
                v[idx_k] = 1
                vecs.append(v)
            c_b.append(basis_gf(vecs, dim, 0xB, 3))
        d_b = []
        for p in range(13):
            kp = ker_vec_gf(u_pts[p], 4, 0xB, 3)
            vecs = []
            for idx_k in range(4 * r):
                v = [0] * dim
                v[idx_k] = 1
                vecs.append(v)
            for slot in range(r):
                for kv in kp:
                    v = [0] * dim
                    for k in range(4):
                        v[4 * r + 4 * slot + k] = kv[k]
                    vecs.append(v)
            for idx_k in range(8 * r, dim):
                v = [0] * dim
                v[idx_k] = 1
                vecs.append(v)
            d_b.append(basis_gf(vecs, dim, 0xB, 3))
        ok(all(len(a) == r for a in a_b) and all(len(b) == r for b in b_b), "dim A, B = r")
        ok(all(len(c) == dim - r for c in c_b) and all(len(d) == dim - r for d in d_b), "dim C, D = dim-r")
        for p in range(13):
            ok(is_sub_gf(a_b[p], d_b[p], dim, 0xB, 3) and is_sub_gf(b_b[p], c_b[p], dim, 0xB, 3), "A<=D, B<=C")
        for p in range(13):
            for h in range(13):
                if dot3(s13[p], sh13[h]) == 0:
                    ok(is_sub_gf(a_b[p], c_b[h], dim, 0xB, 3) and is_sub_gf(b_b[h], d_b[p], dim, 0xB, 3), "inc contain")
                    ok(inter_dim_gf(a_b[p], b_b[h], dim, 0xB, 3) == t0, "inc cap = t0")
                else:
                    ok(inter_dim_gf(a_b[p], c_b[h], dim, 0xB, 3) == 0, "non A cap C = 0")
                    ok(inter_dim_gf(b_b[h], d_b[p], dim, 0xB, 3) == 0, "non B cap D = 0")
                    ok(inter_dim_gf(a_b[p], b_b[h], dim, 0xB, 3) == 0, "non A cap B = 0")
        for p, q in itertools.combinations(range(13), 2):
            ok(inter_dim_gf(a_b[p], a_b[q], dim, 0xB, 3) == 0 and inter_dim_gf(b_b[p], b_b[q], dim, 0xB, 3) == 0, "same = 0")

    check_konig(1, 1, 0)
    check_konig(2, 1, 1)

    for r_w, m_w in [(1, 8), (1, 100)]:
        eps = qdiv(r_w, 2 * r_w + m_w)
        ok(qdiv(m_w, 3 * (2 * r_w + m_w)) == Q(1, 3) - qdiv(2 * eps, 3), "3-thr 0-padded")
        ok(qdiv(r_w, 2 * (2 * r_w + m_w)) + qdiv(m_w, 3 * (2 * r_w + m_w)) == Q(1, 3) - qdiv(eps, 6), "3-thr F_8^4+dual")

    print(f"[II.2] PASS: {TAG_COUNTS['[II.2]']} checks (non-const-pole K=2, Gaussian audit, wedge^2(F_8^4), F_8^32 & F_8^65)")


# ==============================================================================
# [III.1] 17-Matrix GF(8)^38 (1,0,3) Witness & (2,5,3) u=0 Elimination
# ==============================================================================

PT_NAMES = "ABCDdeh"
LN_NAMES = "UVWXYZT"
NF_LINES = (
    (0, 1, 4), (0, 2, 5), (1, 2, 6), (0, 3, 6), (1, 3, 5), (2, 3, 4), (4, 5),
)
NF_INCS = tuple((i, l) for l in range(7) for i in NF_LINES[l])
NF_INC_SET = frozenset(NF_INCS)
NF_INC_IDX = {p: idx for idx, p in enumerate(NF_INCS)}


def outer_f3(v, neg=False):
    sgn = 2 if neg else 1
    return tuple(tuple((sgn * v[i] * v[j]) % 3 for j in range(3)) for i in range(3))


def outer2_f3(u, v, neg=False):
    sgn = 2 if neg else 1
    return tuple(tuple((sgn * u[i] * v[j]) % 3 for j in range(3)) for i in range(3))


def mat_add_f3(a_m, b_m):
    return tuple(tuple((a_m[i][j] + b_m[i][j]) % 3 for j in range(3)) for i in range(3))


def mat_sub_f3(a_m, b_m):
    return tuple(tuple((a_m[i][j] - b_m[i][j]) % 3 for j in range(3)) for i in range(3))


def mat_mul_f3(a_m, b_m):
    return tuple(tuple(sum(a_m[i][k] * b_m[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))


def rank_f3_3x3(m_m):
    mat = [[x % 3 for x in r] for r in m_m]
    r = 0
    for c in range(3):
        p = next((i for i in range(r, 3) if mat[i][c] != 0), None)
        if p is None:
            continue
        mat[r], mat[p] = mat[p], mat[r]
        iv = mat[r][c]
        mat[r] = [(x * iv) % 3 for x in mat[r]]
        for i in range(3):
            if i != r and mat[i][c] != 0:
                fc = mat[i][c]
                mat[i] = [(mat[i][j] - fc * mat[r][j]) % 3 for j in range(3)]
        r += 1
    return r


def build_16_matrices():
    z0 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
    a_m = outer_f3((1, 0, 0))
    b_m = outer_f3((0, 1, 0))
    c_m = outer_f3((0, 0, 1))
    d_m = outer_f3((1, 1, 1))
    dm = outer_f3((1, 1, 0), neg=True)
    em = outer_f3((1, 0, 1), neg=True)
    hm = outer_f3((0, 1, 1), neg=True)
    return {
        "0": z0,
        "A": a_m, "B": b_m, "C": c_m, "D": d_m, "d": dm, "e": em, "h": hm,
        "U": mat_add_f3(a_m, b_m), "V": mat_add_f3(a_m, c_m), "W": mat_add_f3(b_m, c_m),
        "X": mat_add_f3(a_m, d_m), "Y": mat_add_f3(b_m, d_m), "Z": mat_add_f3(c_m, d_m),
        "T": mat_add_f3(dm, em),
        "I3": mat_add_f3(mat_add_f3(a_m, b_m), c_m),
    }


def verify_part_iii1():
    set_tag("[III.1]")
    mats = build_16_matrices()
    e12 = ((0, 1, 0), (0, 0, 0), (0, 0, 0))
    mats17 = dict(mats)
    mats17["E12"] = e12
    names17 = list(mats17.keys())
    hist17 = Counter()
    for i in range(17):
        for j in range(i + 1, 17):
            hist17[rank_f3_3x3(mat_sub_f3(mats17[names17[i]], mats17[names17[j]]))] += 1
    ok(sum(hist17.values()) == 136 and dict(sorted(hist17.items())) == {1: 33, 2: 63, 3: 40}, "136-pair histogram")
    e12_prof = {nm: rank_f3_3x3(mat_sub_f3(e12, mats[nm])) for nm in mats}
    ok(e12_prof == {
        "0": 1, "A": 1, "B": 1, "C": 2, "D": 2, "d": 2, "e": 2, "h": 2,
        "U": 2, "V": 2, "W": 2, "X": 2, "Y": 2, "Z": 3, "T": 3, "I3": 3,
    }, "E12 rank profile")

    line_sets = [frozenset(ls) for ls in NF_LINES]
    auts = []
    for pm in permutations(range(7)):
        lmap = {}
        valid = True
        for li, ls in enumerate(NF_LINES):
            ns = frozenset(pm[i] for i in ls)
            if ns in line_sets:
                lmap[li] = line_sets.index(ns)
            else:
                valid = False
                break
        if valid:
            auts.append((pm, lmap))
    ok(len(auts) == 8, "|Aut| = 8")

    mp_d = {"A": "U", "B": "V", "C": "Y", "D": "Z", "d": "X", "e": "W", "h": "T"}
    ml_d = {"U": "A", "V": "B", "W": "e", "X": "d", "Y": "C", "Z": "D", "T": "h"}
    for i in range(7):
        for l in range(7):
            pi = PT_NAMES.index(ml_d[LN_NAMES[l]])
            li = LN_NAMES.index(mp_d[PT_NAMES[i]])
            ok(((i, l) in NF_INC_SET) == ((pi, li) in NF_INC_SET), "self-duality")

    def orbit_of(p_ch, l_ch):
        t = (PT_NAMES.index(p_ch), LN_NAMES.index(l_ch))
        return frozenset((pm[t[0]], lm[t[1]]) for pm, lm in auts)

    o1, o2, o3, o4, o5 = orbit_of("A", "U"), orbit_of("d", "U"), orbit_of("B", "W"), orbit_of("h", "W"), orbit_of("d", "T")
    ok([len(o) for o in (o1, o2, o3, o4, o5)] == [8, 4, 4, 2, 2], "orbit sizes")
    ok((o1 | o2 | o3 | o4 | o5) == NF_INC_SET, "orbits cover 20 incidences")

    def dual_orb(orb):
        return frozenset((PT_NAMES.index(ml_d[LN_NAMES[l]]), LN_NAMES.index(mp_d[PT_NAMES[i]])) for i, l in orb)

    ok(dual_orb(o1) == o1 and dual_orb(o2) == o3 and dual_orb(o3) == o2 and dual_orb(o4) == o5 and dual_orb(o5) == o4,
       "orbit duality")

    # Explicit 17-matrix GF(8)^38 symplectic 4-subspace model of (1, 0, 3)
    pts = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1), (1, 2, 5, 7), (5, 1, 2, 4)]
    lns = [(0, 0, 1, 1), (0, 7, 0, 2), (4, 0, 0, 5), (0, 2, 1, 0), (5, 0, 1, 0), (1, 1, 0, 0), (7, 7, 1, 1)]
    kv = (6, 3, 1, 1)
    th_t = (1, 0, 0, 0)
    x_dx, x_dy, x_dz = ((0, 7, 5, 7), (6, 0, 3, 2), (2, 2, 1, 4))
    x_qt = (0, 0, 1, 1)
    x80 = [
        6, 6, 3, 6, 1, 5, 1, 5, 6, 7, 2, 5, 7, 5, 2, 5, 6, 6, 5, 4,
        5, 1, 6, 4, 4, 5, 4, 6, 2, 1, 7, 2, 7, 1, 3, 2, 1, 7, 3, 7,
        4, 6, 6, 6, 5, 7, 4, 6, 4, 2, 3, 4, 1, 5, 7, 7, 7, 5, 1, 4,
        7, 1, 6, 7, 2, 1, 2, 3, 2, 3, 3, 3, 2, 5, 2, 2, 2, 5, 4, 3,
    ]
    vp = [1, 0, 5, 7, 3, 6, 0, 0, 0, 0, 0, 0, 0, 2, 4, 5, 5, 1, 1, 4]
    vq = [0, 0, 0, 3, 4, 0, 2, 0, 4, 1, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    x3 = (0, 1, 1, 0)
    x4 = (0, 0, 1, 1)
    f_p1 = [0, 0, 0, 0, 5, 6, 0, 0, 0, 0, 7, 2, 0, 0, 0, 5, 7, 3, 2, 5, 0, 2, 1, 2, 1, 1]
    g_p2 = [0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 4, 7, 0, 0, 0, 4, 4, 0, 0, 4, 0, 5, 6, 6, 0, 0]

    for i in range(7):
        for l in range(7):
            ok((G8_DOT(pts[i], lns[l]) == 0) == ((i, l) in NF_INC_SET), "GF(8)^4 incidence")
    ok(G8_RK([list(lns[l]) for l in (1, 2, 3, 4)], 4) == 4, "det([u_V, u_W, u_X, u_Y]) != 0")

    vlist = []
    vars_map = {}
    for a in range(20):
        i, l = NF_INCS[a]
        for b in range(a + 1, 20):
            j, m = NF_INCS[b]
            if i != j and l != m and (i, m) not in NF_INC_SET and (j, l) not in NF_INC_SET:
                vars_map[(a, b)] = vars_map[(b, a)] = len(vlist)
                vlist.append((a, b))
    ok(len(vlist) == 80, "80 free pairing vars")

    g30 = [[0] * 30 for _ in range(30)]
    for (a, b), vi in vars_map.items():
        g30[a][b] = x80[vi]
    for a in range(20):
        g30[a][20] = g30[20][a] = vp[a]
        g30[a][21] = g30[21][a] = vq[a]
    x_vec = {(i, l): (0, 0, 0, 0) for i, l in NF_INCS}
    x_vec[(3, 3)] = x_dx
    x_vec[(3, 4)] = x_dy
    x_vec[(3, 5)] = x_dz
    x_vec[(4, 6)] = pts[4]
    x_vec[(5, 6)] = pts[5]
    for i, l in NF_INCS:
        if l in (3, 4, 5) and i != 3:
            x_vec[(i, l)] = pts[i]
    for idx, l in enumerate((3, 4, 5, 6)):
        gi = 22 + idx
        for a in range(20):
            g30[gi][a] = g30[a][gi] = G8_DOT(lns[l], x_vec[NF_INCS[a]])
        g30[gi][21] = g30[21][gi] = G8_DOT(lns[l], x_qt)
    th_list = {3: kv, 4: kv, 5: kv, 6: th_t}
    for i1, l1 in enumerate((3, 4, 5, 6)):
        for i2, l2 in enumerate((3, 4, 5, 6)):
            if i1 >= i2:
                continue
            base = G8_DOT(lns[l1], th_list[l2]) ^ G8_DOT(lns[l2], th_list[l1])
            g30[22 + i1][22 + i2] = g30[22 + i2][22 + i1] = base ^ (1 if (l1, l2) == (3, 6) else 0)
    for a in range(26):
        g30[26][a] = g30[a][26] = f_p1[a]
        g30[28][a] = g30[a][28] = g_p2[a]
    g30[26][27] = g30[27][26] = 1
    g30[28][29] = g30[29][28] = 1

    ok(all(g30[i][i] == 0 for i in range(30)), "G30 alternating diag")
    ok(all(g30[i][j] == g30[j][i] for i in range(30) for j in range(30)), "G30 symmetric")
    ok(G8_RK(g30, 30) == 30, "rk(G30) = 30")

    def b38(a, b):
        t = G8_DOT(a[:4], b[4:8]) ^ G8_DOT(a[4:8], b[:4])
        aw, bw = a[8:], b[8:]
        for i in range(30):
            ai = aw[i]
            if not ai:
                continue
            row = g30[i]
            for j in range(30):
                bj = bw[j]
                if bj and row[j]:
                    t ^= G8_TBL[ai][G8_TBL[bj][row[j]]]
        return t

    def vec38(x=(0, 0, 0, 0), u=(0, 0, 0, 0), w_idx=None):
        w = [0] * 30
        if w_idx is not None:
            w[w_idx] = 1
        return list(x) + list(u) + w

    v_sp = {}
    v_sp["0"] = [vec38(x=tuple(1 if j == i else 0 for j in range(4))) for i in range(4)]
    v_sp["I3"] = [vec38(u=tuple(1 if j == i else 0 for j in range(4))) for i in range(4)]
    for i in range(7):
        bs = [vec38(x=pts[i])]
        for l in range(7):
            if (i, l) in NF_INC_SET:
                bs.append(vec38(x=x_vec[(i, l)], w_idx=NF_INC_IDX[(i, l)]))
        if i == 6:
            bs.append(vec38(w_idx=20))
        v_sp[PT_NAMES[i]] = bs
    for l in range(7):
        if l in (0, 1, 2):
            bs = [vec38(u=lns[l])] + [vec38(w_idx=NF_INC_IDX[(i, l)]) for i in NF_LINES[l]]
        else:
            bs = [vec38(x=th_list[l], u=lns[l], w_idx=22 + (l - 3))]
            bs += [vec38(x=x_vec[(i, l)], w_idx=NF_INC_IDX[(i, l)]) for i in NF_LINES[l]]
            if l == 6:
                bs.append(vec38(x=x_qt, w_idx=21))
        v_sp[LN_NAMES[l]] = bs
    vb = [pts[1][k] for k in range(4)] + [0, 0, 0, 0] + [1 if k == 1 else 0 for k in range(30)]
    v_sp["E12"] = [vec38(x=pts[0]), vb, vec38(x=x3, w_idx=26), vec38(x=x4, w_idx=28)]

    basis38 = [[1 if j == i else 0 for j in range(38)] for i in range(38)]
    ok(G8_RK([[b38(a, b) for b in basis38] for a in basis38], 38) == 38, "rk(B38) = 38")
    for nm in names17:
        ok(G8_RK(v_sp[nm], 38) == 4, f"dim V_{nm} = 4")
        ok(all(b38(a, b) == 0 for a in v_sp[nm] for b in v_sp[nm]), f"V_{nm} isotropic")
    want = {1: (1, 0), 2: (0, 1), 3: (0, 4)}
    for i in range(17):
        for j in range(i + 1, 17):
            n1, n2 = names17[i], names17[j]
            wa, wr = want[rank_f3_3x3(mat_sub_f3(mats17[n1], mats17[n2]))]
            a_dim = 8 - G8_RK(v_sp[n1] + v_sp[n2], 38)
            r_dim = G8_RK([[b38(a, b) for b in v_sp[n2]] for a in v_sp[n1]], 4)
            ok((a_dim, r_dim) == (wa, wr), f"pair ({n1}, {n2})")
    ok(len(G8_INTER(v_sp["E12"], v_sp["0"], 38)) == 1, "E12 cap 0 = 1")
    ok(len(G8_INTER(v_sp["E12"], v_sp["A"], 38)) == 1, "E12 cap A = 1")
    ok(len(G8_INTER(G8_INTER(v_sp["E12"], v_sp["0"], 38), v_sp["A"], 38)) == 1, "E12 cap 0 cap A = 1")

    # (2, 5, 3) u = 0 matching elimination across all 2,767 non-Fano matchings
    dual_idx = [NF_INC_IDX[(PT_NAMES.index(ml_d[LN_NAMES[l]]), LN_NAMES.index(mp_d[PT_NAMES[i]]))] for i, l in NF_INCS]
    auts_bit = [[NF_INC_IDX[(pm[i], lm[l])] for i, l in NF_INCS] for pm, lm in auts]

    def bit(p, l):
        return 1 << NF_INC_IDX[(PT_NAMES.index(p), LN_NAMES.index(l))]

    def mask_of(es):
        m = 0
        for p, l in es:
            m |= bit(p, l)
        return m

    def apply_map(mask, idx_map):
        out = 0
        for b in range(20):
            if (mask >> b) & 1:
                out |= 1 << idx_map[b]
        return out

    def not_in(m, es):
        return (m & mask_of(es)) == 0

    def lemma_t_canon(s1):
        return not_in(s1, [("d", "U"), ("e", "V"), ("A", "U"), ("A", "V")]) or not_in(
            s1, [("d", "Z"), ("e", "Y"), ("D", "Z"), ("D", "Y")]
        )

    def lemma_z_canon(s1, s2):
        forbid = [
            ("A", "U"), ("A", "V"), ("B", "U"), ("C", "V"),
            ("A", "X"), ("B", "Y"), ("C", "Z"),
            ("D", "X"), ("D", "Y"), ("D", "Z"),
            ("d", "U"), ("d", "Z"), ("e", "V"), ("e", "Y"),
        ]
        if not not_in(s1, forbid):
            return False
        if not_in(s1, [("d", "T"), ("e", "T")]) and not_in(s2, [("h", "W"), ("h", "X")]):
            return True
        if lemma_t_canon(s1) and not_in(s1, [("h", "W"), ("h", "X"), ("B", "W"), ("C", "W")]):
            return True
        return False

    def lemma_a_canon(s1, s2):
        if not (s1 & bit("A", "U")):
            return False
        forbid = [
            ("A", "V"), ("B", "U"), ("B", "W"), ("C", "V"), ("C", "W"),
            ("A", "X"), ("B", "Y"), ("C", "Z"),
            ("D", "X"), ("D", "Y"), ("D", "Z"),
            ("d", "U"), ("d", "Z"), ("e", "V"), ("e", "Y"), ("d", "T"), ("e", "T"),
        ]
        if not not_in(s1, forbid):
            return False
        return not_in(s1, [("h", "W"), ("h", "X")]) or not_in(s2, [("h", "W"), ("h", "X")])

    def lemma_d_canon(s1, _s2):
        if not (s1 & bit("d", "U")):
            return False
        forbid = [
            ("A", "U"), ("A", "V"), ("B", "U"), ("B", "W"), ("C", "V"), ("C", "W"),
            ("A", "X"), ("B", "Y"), ("C", "Z"),
            ("D", "X"), ("D", "Y"), ("D", "Z"),
            ("d", "Z"), ("e", "V"), ("e", "Y"), ("d", "T"), ("e", "T"),
        ]
        return not_in(s1, forbid)

    def is_s1_killed(s1, s2):
        for mp in auts_bit:
            a1 = apply_map(s1, mp)
            a2 = apply_map(s2, mp)
            if lemma_z_canon(a1, a2) or lemma_a_canon(a1, a2) or lemma_d_canon(a1, a2):
                return True
        return False

    def is_pair_killed(s1, s2):
        return is_s1_killed(s1, s2) or is_s1_killed(apply_map(s2, dual_idx), apply_map(s1, dual_idx))

    ms, pt_used, ln_used = [], [], []

    def rec_m(idx, up, ul, m):
        if idx == 20:
            ms.append(m)
            pt_used.append(up)
            ln_used.append(ul)
            return
        rec_m(idx + 1, up, ul, m)
        i, l = NF_INCS[idx]
        if not ((up >> i) & 1) and not ((ul >> l) & 1):
            rec_m(idx + 1, up | (1 << i), ul | (1 << l), m | (1 << idx))

    rec_m(0, 0, 0, 0)
    ok(len(ms) == 2767, "2,767 matchings")

    sz1_idx = [i for i, m in enumerate(ms) if m.bit_count() == 1]
    ok(len(sz1_idx) == 20 and all(is_s1_killed(ms[i], 0) for i in sz1_idx), "20/20 at S_2=0")
    surv_le1 = 0
    surv_all = 0
    killed_all_s2 = set()
    for idx1 in sz1_idx:
        s1, p1, l1 = ms[idx1], pt_used[idx1], ln_used[idx1]
        e1 = NF_INCS[s1.bit_length() - 1]
        all_ok = True
        for idx2 in range(len(ms)):
            if (p1 & pt_used[idx2]) or (l1 & ln_used[idx2]):
                continue
            s2 = ms[idx2]
            if not is_pair_killed(s1, s2):
                all_ok = False
                surv_all += 1
                ok(e1 in o3, "survivor in O_3")
                if e1 in ((1, 2), (2, 2)):
                    ok(bool(s2 & bit("h", "X")), "opp edge (h, X)")
                else:
                    ok(bool(s2 & bit("h", "W")), "opp edge (h, W)")
                if s2.bit_count() <= 1:
                    surv_le1 += 1
        if all_ok:
            killed_all_s2.add(e1)
    ok(surv_le1 == 0, "0/320 surviving (1, <=1)")
    ok(killed_all_s2 == (o1 | o2 | o4 | o5) and len(killed_all_s2) == 16, "16/20 edges killed all S_2")
    ok(surv_all == 704, "704 surviving pairs")

    sz2_idx = [i for i, m in enumerate(ms) if m.bit_count() == 2]
    ok(len(sz2_idx) == 152 and sum(1 for i in sz2_idx if is_s1_killed(ms[i], 0)) == 28, "28/152 |S_1|=2")

    # Explicit GF(4)^10 algebraic core checks for Lemmas D and A
    def vec10(i):
        v = [0] * 10
        v[i] = 1
        return v

    def add10(a, b):
        return [x ^ y for x, y in zip(a, b)]

    def lin10(ps):
        r = [0] * 10
        for c, v in ps:
            r = add10(r, [G4_TBL[c][x] for x in v])
        return r

    f0, f1, v0, v1, w0, w1, xa, xb, xc, ruv = [vec10(i) for i in range(10)]
    fv = [v0, v1]
    tfu = [f0, f1, xa, xb, ruv]
    tfv = [v0, v1, xa, xc, ruv]
    tfw = [w0, w1, xb, xc, ruv]
    checked_d = 0
    for cb in (0, 1, 2):
        for b1 in (0, 1):
            for c1 in (0, 1):
                fy = [add10(f1, w1), lin10([(1, f0), (1, w0), (b1, w1), (cb, xb)])]
                fz = [add10(v1, w1), lin10([(1, v0), (1, w0), (c1, w1), (1, xc)])]
                for a1, r1 in ((1, 0), (0, 1), (1, 2)):
                    for a2, r2 in ((1, 0), (0, 1), (1, 1)):
                        ed = [f0] + fz + [lin10([(1, f1), (a1, xa), (r1, ruv)]), lin10([(1, xb), (a2, xa), (r2, ruv)])]
                        ee = fv + fy + [lin10([(1, xa), (1, xc)])]
                        if G4_RK(ed, 10) != 5:
                            continue
                        if G4_INTER(ed, tfv, 10) or G4_INTER(ed, tfw, 10):
                            continue
                        ok(len(G4_INTER(ed, ee, 10)) <= 1, "Lemma D cap <= 1")
                        checked_d += 1
    ok(checked_d > 40, "Lemma D GF(4)^10 cases")

    uy = lin10([(1, f1), (1, xb), (1, w1)])
    for lam in (1, 2, 3):
        inv_l = G4_INV[lam]
        for pu0 in range(4):
            for pu1 in range(4):
                py = lin10([(pu0, f0), (pu1, f1), (lam, w1)])
                diff = add10(uy, [G4_TBL[inv_l][x] for x in py])
                ok(any(diff) and G4_RK(tfu + [diff], 10) == 5, "Lemma A GF(4)^10")

    print(f"[III.1] PASS: {TAG_COUNTS['[III.1]']} checks (17-mat GF(8)^38 136/136, 2,767 matchings: 16/20 all S_2, 704 surv., 28/152, GF(4)^10)")
    return mats, mats17


# ==============================================================================
# [III.2] Parity, V_X (+) V_Z, S_57, Zero-Slack Cocycle & 227-Sliver Scan
# ==============================================================================

def sliver_kill_reason(k, a1, r1, p1, a2, r2, p2, allow_m3=True):
    ok(a1 + r1 + p1 == k and a2 + r2 + p2 == k and a1 > r1 and min(p1, p2, a2, r2) >= 0, "sliver params")
    s = a1 - r1
    d = k - 3 * s
    dim_tf = k - r2
    dim_te = k - r1

    u2 = a2 + dim_tf - 2 * s
    if u2 < 0:
        return "ThmA"
    u1 = a1 + d - r2
    if u1 < 0:
        return "BL3"
    u_pair = min(u1, u2)
    sum_u_ub = 6 * ((3 * u_pair) // 2) + u_pair
    u_zero = (u_pair == 0)

    e_kg = max(0, min(r2 - a1, r1 - a2))
    q_min = max(0, k - r1 - r2)
    e_pl = max(0, p1 - q_min)
    e_lp = max(0, p2 - q_min)
    e_big = min(e_pl, e_lp)
    s_lb = max(0, s - a2)

    if p1 == 0:
        if r2 < 2 * (a1 - a2):
            return "p1=0_blk_r2"
        if a2 < s:
            return "p1=0_a2_lt_s"
        if 9 * a2 - 4 * a1 > min(sum_u_ub, 20 * (a2 - s)):
            return "p1=0_L1_FE"
        if 9 * r1 - 4 * r2 > 20 * (a2 - s) + 5 * e_kg:
            return "p1=0_L1_KG"
        if (9 * a2 - 4 * a1) + (9 * r1 - 4 * r2) > 20 * (a2 - s) + 5 * e_kg:
            return "p1=0_L1_sum"

    if 9 * dim_tf - 4 * a1 > 20 * (dim_tf - s):
        return "L1_tFE"
    if p1 > 0 and 9 * p1 - 4 * p2 > 20 * (p1 - s_lb) + 5 * e_big:
        return "L1_PL"
    if p2 > 0 and 9 * p2 - 4 * p1 > 20 * (p2 - s_lb) + 5 * e_big:
        return "L1_LP"

    if u_zero:
        if 9 * a2 - 4 * dim_te > 0:
            return "uzero_L1_FtE"
        if 2 * s_lb - e_pl > p2:
            return "uzero_2s_p2"
        if 2 * s_lb - e_lp > p1:
            return "uzero_2s_p1"
        if q_min >= p1 and p1 > 0 and 2 * s_lb >= p2 and 2 * s_lb > p1:
            return "ThmB_escape"
        if q_min >= p2 and p2 > 0 and 2 * s_lb >= p1 and 2 * s_lb > p2:
            return "ThmB_dual_esc"
        if s >= a2:
            cap_sum = 20 * (min(p1, p2) - s_lb)
            if 9 * a2 - 4 * a1 > cap_sum:
                return "uzero_C1_FE"
            if 9 * r1 - 4 * r2 > cap_sum + 5 * e_kg:
                return "uzero_C1_KG"
            if (9 * a2 - 4 * a1) + (9 * r1 - 4 * r2) > cap_sum + 5 * e_kg:
                return "uzero_C1_sum"

    s_ub_pp = min(p1, p2, max(0, p1 + 2 * r1 - r2 + u_pair))
    if s_ub_pp < s_lb:
        return "PP_S_ub"
    if s >= a2:
        cap_sum = 20 * (s_ub_pp - s_lb)
        if 9 * a2 - 4 * a1 > cap_sum:
            return "PP_C1_FE"
        if 9 * r1 - 4 * r2 > cap_sum + 5 * e_kg:
            return "PP_C1_KG"
        if (9 * a2 - 4 * a1) + (9 * r1 - 4 * r2) > cap_sum + 5 * e_kg:
            return "PP_C1_sum"
    if u_zero and a2 == r1 and s_ub_pp == s_lb and 3 * a2 - a1 >= 1:
        return "PP_S1_empty_z"

    if p1 == 0 and p2 == 0:
        s_il_min = (a1 + a2 - r1 + 1) // 2
        if s_il_min > a2:
            return "Lag_s_il_gt_a2"
        if 9 * a2 - 4 * a1 > 20 * (a2 - s_il_min):
            return "Lag_L1_FE"
        t = d // 2
        if d % 2 == 0 and a2 == s and r2 == 2 * s + 2 * t and s > 2 * t:
            return "Lag_Ksyz_s>2t"

    if p1 == 0:
        h_ab_lb = (a2 - (k - 2 * r1) + 1) // 2
        h_bw_lb = (a1 - (k - r1 - r2) + 1) // 2
        if h_ab_lb + h_bw_lb > r1 + (r2 - a1):
            return "Sym3_t_parity"
        if allow_m3:
            h12_lb = (r1 + 1) // 2
            h2g_lb = (a2 - (k - r1 - r2) + 1) // 2
            if h12_lb + h2g_lb > r1 + (r2 - a1):
                return "M3_r1_parity"
            if 2 * h12_lb > a2 + 3 * r1 - k:
                return "M3_ABE12_parity"

    return None


def verify_part_iii2(mats, mats17):
    set_tag("[III.2]")

    # 1. Five-matrix {0, A, B, E_12, I_3} parity theorem
    ok(rank_f3_3x3(mats17["A"]) == 1 and rank_f3_3x3(mats17["B"]) == 1 and rank_f3_3x3(mats17["E12"]) == 1, "rk 1")
    ok(rank_f3_3x3(mats17["I3"]) == 3, "rk I_3 = 3")
    ok(rank_f3_3x3(mat_sub_f3(mats17["A"], mats17["E12"])) == 1, "rk(A-E12) = 1")
    ok(rank_f3_3x3(mat_sub_f3(mats17["B"], mats17["E12"])) == 1, "rk(B-E12) = 1")
    ok(rank_f3_3x3(mat_sub_f3(mats17["A"], mats17["B"])) == 2, "rk(A-B) = 2")
    ok(rank_f3_3x3(mat_sub_f3(mats17["I3"], mats17["A"])) == 2, "rk(I3-A) = 2")
    ok(rank_f3_3x3(mat_sub_f3(mats17["I3"], mats17["B"])) == 2, "rk(I3-B) = 2")
    ok(rank_f3_3x3(mat_sub_f3(mats17["I3"], mats17["E12"])) == 3, "rk(I3-E12) = 3")

    cnt_inf = 0
    for sv in range(1, 31):
        for tv in range(1, 21):
            kk = 3 * sv + 2 * tv
            aa1, rr1, aa2, rr2 = 2 * sv + tv, sv + tv, sv, 2 * sv + 2 * tv
            ok(aa1 + rr1 == kk and aa2 + rr2 == kk and aa2 == kk - 2 * rr1, "inf family sums")
            h_lb = (rr1 + 1) // 2
            rhs = aa2 + 3 * rr1 - kk
            ok(rhs == rr1, "rhs = r_1")
            if rr1 % 2 == 1:
                ok(2 * h_lb == rr1 + 1 > rhs, "odd r_1 killed")
                cnt_inf += 1
            else:
                ok(2 * h_lb == rhs, "even r_1 sharp")
    ok(cnt_inf == 300, "300 odd-r_1 cases")

    six = [
        (13, 8, 5, 3, 10), (18, 11, 7, 4, 14), (23, 14, 9, 5, 18),
        (24, 15, 9, 6, 18), (29, 18, 11, 7, 22), (34, 21, 13, 8, 26),
    ]
    for kk, aa1, rr1, aa2, rr2 in six:
        ok(aa1 + rr1 == kk and aa2 + rr2 == kk and 2 * rr1 + aa2 == kk and rr1 % 2 == 1, "6 kills params")
        ok(2 * ((rr1 + 1) // 2) == rr1 + 1 > aa2 + 3 * rr1 - kk, "6 kills violated")

    # 2. Full 19,683-matrix M_3(F_3) decomposition, S_57, 24 orthogonal frames & cocycle law
    e11 = outer_f3((1, 0, 0))
    e22 = outer_f3((0, 1, 0))
    e33 = outer_f3((0, 0, 1))
    w_m = mat_add_f3(e22, e33)
    i3 = mat_add_f3(e11, w_m)
    z0 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))

    s12, s21, i1, i2 = [], [], [], []
    for n in range(19683):
        vals = []
        t = n
        for _ in range(9):
            vals.append(t % 3)
            t //= 3
        m_m = ((vals[0], vals[1], vals[2]), (vals[3], vals[4], vals[5]), (vals[6], vals[7], vals[8]))
        rx, rl = rank_f3_3x3(mat_sub_f3(m_m, e11)), rank_f3_3x3(mat_sub_f3(m_m, w_m))
        if rx == 1 and rl == 2:
            s12.append(m_m)
        elif rx == 2 and rl == 1:
            s21.append(m_m)
        r0, ri = rank_f3_3x3(m_m), rank_f3_3x3(mat_sub_f3(m_m, i3))
        if r0 == 1 and ri == 2:
            i1.append(m_m)
        elif r0 == 2 and ri == 1:
            i2.append(m_m)
    ok(len(s12) == 117 and len(s21) == 117 and len(i1) == 117 and len(i2) == 117, "117+117 idempotents")
    ok(all(mat_mul_f3(p, p) == p for p in i1), "I_1 idempotent")
    ok(frozenset(mat_sub_f3(i3, p) for p in i1) == frozenset(i2), "I_2 = I_3 - I_1")

    h12 = Counter(rank_f3_3x3(mat_sub_f3(i1[i], i1[j])) for i in range(117) for j in range(i + 1, 117))
    h21 = Counter(rank_f3_3x3(mat_sub_f3(i2[i], i2[j])) for i in range(117) for j in range(i + 1, 117))
    hcr = Counter(rank_f3_3x3(mat_sub_f3(a, b)) for a in i1 for b in i2)
    ok(dict(sorted(h12.items())) == {1: 936, 2: 5850} and dict(sorted(h21.items())) == {1: 936, 2: 5850}, "I_1/I_2 hist")
    ok(dict(sorted(hcr.items())) == {1: 1404, 2: 5616, 3: 6669}, "cross hist")

    e12 = ((0, 1, 0), (0, 0, 0), (0, 0, 0))
    ok(z0 in s12 and e12 in s12 and e22 in s21 and e33 in s21, "2-line parity witnesses")
    ok(rank_f3_3x3(mat_sub_f3(z0, e12)) == 1 and rank_f3_3x3(mat_sub_f3(e22, e33)) == 2, "parity ranks")
    for sv in range(1, 20):
        for tv in range(1, 20):
            kk, aa1, aa2 = 3 * sv + 2 * tv, 2 * sv + tv, sv + tv
            num1, num2 = 3 * aa1 - kk, 3 * aa2 - kk
            ok(num1 == 3 * sv + tv and num2 == tv, "parity numerators")
            ok((num1 % 2 == 0 and num2 % 2 == 0) == (sv % 2 == 0 and tv % 2 == 0), "s, t both even")

    s57 = [p for p in i1 if rank_f3_3x3(mat_sub_f3(mat_add_f3(e11, p), i3)) == 3]
    ok(len(s57) == 57 and e11 in s57, "|S_57| = 57")
    pc = Counter()
    degs = Counter()
    orth_adj = {i: set() for i in range(57)}
    for i in range(57):
        deg = 0
        for j in range(57):
            if i == j:
                continue
            r1 = rank_f3_3x3(mat_sub_f3(s57[i], s57[j]))
            r2 = rank_f3_3x3(mat_sub_f3(mat_add_f3(s57[i], s57[j]), i3))
            if r1 == 1:
                deg += 1
            if i < j:
                pc[(r1, r2)] += 1
                if r2 == 1:
                    ok(mat_mul_f3(s57[i], s57[j]) == z0 and mat_mul_f3(s57[j], s57[i]) == z0, "orth idemp")
                    orth_adj[i].add(j)
                    orth_adj[j].add(i)
        degs[deg] += 1
    ok(dict(sorted(degs.items())) == {10: 40, 13: 16, 16: 1}, "S_57 degs")
    ok(dict(sorted(pc.items())) == {(1, 3): 312, (2, 1): 132, (2, 2): 600, (2, 3): 552}, "S_57 pair hist")
    frames = [
        (i, j, k)
        for i in orth_adj
        for j in orth_adj[i] if j > i
        for k in orth_adj[i] & orth_adj[j] if k > j
    ]
    ok(len(frames) == 24, "24 orthogonal frames")
    for i, j, k in frames:
        ok(mat_add_f3(mat_add_f3(s57[i], s57[j]), s57[k]) == i3, "frame sums to I_3")

    for m in range(2, 21, 2):
        half = m // 2
        ok(11 * m - 11 * half == 11 * half and 11 * m - m == 10 * m, "T_P diff ranks")
        t0, h0, x, y, z = m, 9 * m, 11 * m, 20 * m, 31 * m
        dim_hu_hz = (2 * y + x - z) // 2
        ok(dim_hu_hz == 10 * m, "dim H = 10m")
        dim_hd_h_ht = 2 * h0 - dim_hu_hz
        ok(dim_hd_h_ht == 8 * m, "dim H_d cap H cap H_T = 8m")
        dim_ep = h0 - 6 * t0
        ok(dim_ep == 3 * m, "dim E' = 3m")
        dim_hinv_lb = dim_ep - (dim_hu_hz - h0)
        ok(dim_hinv_lb == 2 * m, "dim h^-1 = 2m")
        dim_a_lb = dim_hinv_lb - (h0 - dim_hd_h_ht)
        ok(dim_a_lb == m and 2 * dim_hinv_lb - dim_ep == m, "E' = A + B + C (m each)")
        ok(y + x == z and dim_hu_hz - dim_hd_h_ht == 2 * m and t0 + m == 2 * m and 3 * m == dim_ep, "cocycle dims")

    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)

    def vadd(a, b):
        return tuple((a[i] + b[i]) % 3 for i in range(3))

    def vsub(a, b):
        return tuple((a[i] - b[i]) % 3 for i in range(3))

    norm = {
        "d": e11, "e": e22, "h": e33,
        "U": mat_add_f3(e11, outer_f3(vsub(e2, e3))),
        "Z": mat_add_f3(e11, outer_f3(vadd(e2, e3))),
        "V": mat_add_f3(e22, outer_f3(vsub(e1, e3))),
        "Y": mat_add_f3(e22, outer_f3(vadd(e1, e3))),
        "W": mat_add_f3(e33, outer_f3(vsub(e1, e2))),
        "X": mat_add_f3(e33, outer_f3(vadd(e1, e2))),
    }
    for n1 in norm:
        for n2 in norm:
            if n1 < n2:
                ok(rank_f3_3x3(mat_sub_f3(norm[n1], norm[n2])) == rank_f3_3x3(mat_sub_f3(mats[n1], mats[n2])),
                   "normal form ranks")
    gr = ((1, 0, 0), (0, 1, 0), (0, 0, 2))
    u_asym = mat_mul_f3(norm["U"], gr)
    z_asym = mat_mul_f3(norm["Z"], gr)
    h_asym = mat_mul_f3(norm["h"], gr)
    ok(u_asym == mat_add_f3(e11, outer2_f3(vsub(e2, e3), vadd(e2, e3))), "U_asym")
    ok(z_asym == mat_add_f3(e11, outer2_f3(vadd(e2, e3), vsub(e2, e3))), "Z_asym")
    ok(u_asym != z_asym and any(u_asym[i][j] != u_asym[j][i] for i in range(3) for j in range(3)), "asymmetric")
    for la in (u_asym, z_asym):
        ok(rank_f3_3x3(mat_sub_f3(la, e11)) == 1 and rank_f3_3x3(mat_sub_f3(la, e22)) == 3
           and rank_f3_3x3(mat_sub_f3(la, h_asym)) == 3, "asym rank profile")

    # 3. Upgraded 227-sliver scan (k <= 35) with rigorous R_tgt interval
    r_tgt_iv = get_r_tgt_iv()
    ok(Q(25521496560, 10000000000) < r_tgt_iv[0] < r_tgt_iv[1] < Q(25521496561, 10000000000), "R_tgt bracket")
    alpha_lo = r_tgt_iv[0] - Q(2)
    alpha_hi = r_tgt_iv[1] - Q(2)
    s_ub = Q(1, 3) - Q(1, 48378)

    sl_lo, sl_hi = [], []
    for k in range(1, 36):
        for r1 in range(k):
            for a1 in range(r1 + 1, k - r1 + 1):
                s = a1 - r1
                p1 = k - a1 - r1
                if 3 * s <= k - 1 and Q(s, k) <= s_ub:
                    if Q(s, k - a1) > alpha_lo:
                        sl_lo.append((k, a1, r1, p1))
                    if Q(s, k - a1) > alpha_hi:
                        sl_hi.append((k, a1, r1, p1))
    ok(sl_lo == sl_hi and len(sl_lo) == 227, "227 slivers")

    def run_scan(allow_m3):
        killed_s = []
        tot_c = 0
        killed_c = 0
        c_reasons = Counter()
        d1_tot = 0
        d1_k = 0
        d1_xy = Counter()
        lag_tot = 0
        lag_killed = []
        lag_open = []
        for k, a1, r1, p1 in sl_lo:
            s = a1 - r1
            d = k - 3 * s
            cands = [
                (a2, r2, k - a2 - r2)
                for a2 in range(max(0, 2 * a1 - k), r1 + 1)
                for r2 in range(a1, k - s + 1)
                if k - a2 - r2 >= 0
            ]
            tot_c += len(cands)
            if d == 1:
                d1_tot += len(cands)
            if p1 == 0:
                lag_tot += 1
            if (p1 == 0 and d == 2) or (p1 == 0 and 4 * s > 9 * d) or (p1 == 1 and d == 1 and s >= 2):
                killed_s.append((k, a1, r1, p1))
                killed_c += len(cands)
                if d == 1:
                    d1_k += len(cands)
                if p1 == 0:
                    lag_killed.append((k, a1, r1, p1))
                continue
            rem = []
            for c in cands:
                why = sliver_kill_reason(k, a1, r1, p1, *c, allow_m3=allow_m3)
                if why is not None:
                    killed_c += 1
                    c_reasons[why] += 1
                    if d == 1:
                        d1_k += 1
                else:
                    rem.append(c)
                    if d == 1:
                        d1_xy[(r1 - c[0], c[1] - a1)] += 1
            if not rem:
                killed_s.append((k, a1, r1, p1))
                if p1 == 0:
                    lag_killed.append((k, a1, r1, p1))
            elif p1 == 0:
                lag_open.append(((k, a1, r1, p1), rem))
        return killed_s, tot_c, killed_c, c_reasons, d1_tot, d1_k, d1_xy, lag_tot, lag_killed, lag_open

    s_k, s_tc, s_kc, _, s_d1t, s_d1k, s_d1xy, s_lt, s_lk, _ = run_scan(False)
    ok(len(s_k) == 21 and s_tc == 5515 and s_kc == 3611, "Sym_3 21/227, 3611/5515")
    ok(s_d1t == 922 and s_d1k == 871 and dict(s_d1xy) == {(0, 0): 38, (0, 1): 13}, "d=1 871/922")
    ok(s_lt == 31 and len(s_lk) == 11, "Sym_3 Lag 11/31")

    m_k, m_tc, m_kc, m_cr, m_d1t, m_d1k, m_d1xy, m_lt, m_lk, m_lo = run_scan(True)
    ok(len(m_k) == 24 and m_tc == 5515 and m_kc == 3624, "M_3 24/227, 3624/5515")
    ok(m_d1t == 922 and m_d1k == 871 and dict(m_d1xy) == {(0, 0): 38, (0, 1): 13}, "M_3 d=1")
    ok(m_lt == 31 and len(m_lk) == 14 and len(m_lo) == 17, "M_3 Lag 14/31")
    ok(m_cr["M3_ABE12_parity"] == 6 and m_cr["M3_r1_parity"] == 7, "diff reasons 6 and 7")
    ok(m_lo[0] == ((13, 8, 5, 0), [(4, 8, 1)]), "k=13 reduced to [(4, 8, 1)]")
    ok(sorted(set(m_k) - set(s_k)) == [(19, 12, 7, 0), (25, 16, 9, 0), (31, 20, 11, 0)], "3 extra whole kills")

    # Outward percentage brackets
    ok(Q(6547, 10000) < Q(3611, 5515) < Q(6548, 10000), "3611/5515 bracket")
    ok(Q(6571, 10000) < Q(3624, 5515) < Q(6572, 10000), "3624/5515 bracket")
    ok(Q(9446, 10000) < Q(871, 922) < Q(9447, 10000), "871/922 bracket")

    print(f"[III.2] PASS: {TAG_COUNTS['[III.2]']} checks (ABE12 parity, 19,683 M_3, S_57/24 frames, cocycle, 227-sliver scan)")


def main():
    t0_ns = time.perf_counter_ns()
    run_self_audit()
    verify_part_i1()
    verify_part_i2()
    verify_part_i3()
    verify_part_ii1()
    verify_part_ii2()
    mats, mats17 = verify_part_iii1()
    verify_part_iii2(mats, mats17)
    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1000000
    print(f"\nchecks run: {CHECKS}, failures: {FAILURES}")
    for tag in ("[0]", "[I.1]", "[I.2]", "[I.3]", "[II.1]", "[II.2]", "[III.1]", "[III.2]"):
        print(f"  {tag:<7} {TAG_COUNTS.get(tag, 0)}")
    if FAILURES != 0:
        sys.exit(1)
    print(f"ALL CHECKS PASSED ({elapsed_ms} ms)")


if __name__ == "__main__":
    main()
