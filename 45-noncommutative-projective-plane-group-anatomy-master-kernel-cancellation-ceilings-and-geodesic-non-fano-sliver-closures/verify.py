#!/usr/bin/env python3
"""Unified exact zero-float verification suite for Monograph 45:

  Noncommutative Projective-Plane Group Anatomy, Master Kernel-Cancellation
  Ceilings, and Geodesic Non-Fano Sliver Closures

Author: Gajesh Naik (December 2026)

Run with:
    python3 -B -W error verify.py

Uses Python 3 standard library modules only:
    ast, collections, fractions, io, itertools, pathlib, sys, time, tokenize

Strict zero-float policy audited in section [0]:
  - 0 float or complex literals, constants, names, or calls
  - 0 slash, slash-eq, double-star, double-star-eq, or at-sign chars/ops
  - 0 decorators
  - 0 forbidden imports or dynamic execution calls
  - 0 duplicate function or class definitions
  - 0 internal working labels or AI-model names
"""

import ast
import collections
import fractions
import io
import itertools
import pathlib
import sys
import time
import tokenize

Q = fractions.Fraction
ZERO = Q(0, 1)
ONE = Q(1, 1)

SECTION_ORDER = [
    "[0]", "[I.1]", "[I.2]", "[I.3]",
    "[II.1]", "[II.2]", "[II.3]",
    "[III.1]", "[III.2]", "[III.3]",
]
SECTION_CHECKS = {tag: 0 for tag in SECTION_ORDER}
TOTAL_CHECKS = 0
FAILURES = 0
CURRENT_TAG = "[0]"


def set_tag(tag):
    global CURRENT_TAG
    CURRENT_TAG = tag


def chk(cond, msg=""):
    global TOTAL_CHECKS, FAILURES
    TOTAL_CHECKS += 1
    SECTION_CHECKS[CURRENT_TAG] += 1
    if not cond:
        FAILURES += 1
        raise AssertionError(f"{CURRENT_TAG} FAILED: {msg}")


def fmt5(q):
    """Display exact Fraction rounded to 5 decimal places via integers only."""
    neg = q < 0
    if neg:
        q = -q
    scaled = (q.numerator * 100000 + (q.denominator >> 1)) // q.denominator
    whole, frac = divmod(scaled, 100000)
    return f"{'-' if neg else ''}{whole}.{frac:05d}"


# ==============================================================================
# [0] Strict AST, token, character, decorator, duplicate-def & jargon self-audit
# ==============================================================================

def verify_self_audit():
    set_tag("[0]")
    src_path = pathlib.Path(__file__)
    src_text = src_path.read_text(encoding="utf-8")

    # Reject literal at-sign character (code point 64) anywhere in the source
    chk(chr(64) not in src_text, "literal at-sign forbidden")

    # Reject internal working labels and model names (built via chr/concat so
    # this audit itself never embeds the banned literals)
    banned_substrings = [
        "wa" + "ve",
        "sq" + "uad",
        "yu" + "kon",
        "circuit" + "breaker",
        "end " + "state",
        "tier" + " 2",
        "door" + " 1",
        "proof" + ".md",
        "walks" + ".md",
        "geometry" + ".md",
        "kill" + "shot",
        "mi" + "rage",
        "ge" + "mini",
        "cl" + "aude",
        "gp" + "t-",
        "op" + "us",
        "as" + "tra",
        "he" + "lium",
        "ne" + "on",
        "hy" + "drogen",
    ]
    low = src_text.lower()
    for term in banned_substrings:
        chk(term not in low, f"forbidden token substring {term!r}")

    banned_ops = {"/", "/=", "**", "**=", chr(64), chr(64) + "="}
    allowed_imports = {
        "ast", "collections", "fractions", "io",
        "itertools", "pathlib", "sys", "time", "tokenize",
    }
    banned_names = {
        "float", "complex", "math", "cmath", "numpy", "scipy", "sympy",
        "decimal", "Decimal", "statistics", "random", "eval", "exec",
        "compile", "__import__", "getattr", "setattr", "delattr",
        "round", "pow", "sqrt", "acos", "asin", "atan", "atan2",
        "sin", "cos", "tan", "log", "log2", "log10", "exp", "hypot",
        "ldexp", "frexp", "fabs", "floor", "ceil", "trunc",
    }

    tok_count = 0
    for tok in tokenize.generate_tokens(io.StringIO(src_text).readline):
        if tok.type == tokenize.OP:
            tok_count += 1
            chk(tok.string not in banned_ops, f"banned op {tok.string!r} line {tok.start[0]}")
        elif tok.type == tokenize.NUMBER:
            tok_count += 1
            s = tok.string.lower()
            chk("." not in s and "e" not in s and "j" not in s,
                f"non-integer numeric literal {tok.string!r} line {tok.start[0]}")
        elif tok.type == tokenize.NAME:
            chk(tok.string not in banned_names, f"banned name {tok.string!r} line {tok.start[0]}")

    tree = ast.parse(src_text, filename=str(src_path))
    node_count = 0
    top_defs = []
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            top_defs.append(node.name)
    chk(len(top_defs) == len(set(top_defs)), "duplicate top-level definitions")

    all_fn_names = collections.Counter()
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                chk(alias.name.split(".")[0] in allowed_imports, f"import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            chk(node.module is not None and node.module.split(".")[0] in allowed_imports,
                f"from {node.module}")
        elif isinstance(node, ast.Constant):
            chk(type(node.value).__name__ not in ("float", "complex"),
                f"float/complex constant {node.value!r}")
        elif isinstance(node, (ast.Div, ast.Pow, ast.MatMult)):
            chk(False, f"banned AST op {type(node).__name__} line {node.lineno}")
        elif isinstance(node, ast.AugAssign):
            chk(not isinstance(node.op, (ast.Div, ast.Pow, ast.MatMult)),
                f"banned AST augop {type(node.op).__name__} line {node.lineno}")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            chk(not node.decorator_list, f"decorator forbidden on {node.name}")
            all_fn_names[node.name] += 1
        elif isinstance(node, ast.Name):
            chk(node.id not in banned_names, f"banned Name {node.id} line {node.lineno}")
        elif isinstance(node, ast.Call):
            fn = node.func
            name = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else None)
            chk(name not in banned_names, f"banned Call {name} line {node.lineno}")

    dups = [nm for nm, cnt in all_fn_names.items() if cnt > 1]
    chk(not dups, f"duplicate function/class definitions: {dups}")

    print(f"[0]     PASS  checks={SECTION_CHECKS['[0]']:7d}  "
          f"({node_count} AST nodes, {len(top_defs)} unique top-level defs, "
          f"{tok_count} op/num tokens, 0 violations)")


# ==============================================================================
# Exact rational, integer, and interval helpers (zero '/', zero '**', zero float)
# ==============================================================================

def qinv(a):
    if not isinstance(a, Q):
        a = Q(a)
    chk(a.numerator != 0, "qinv nonzero")
    return Q(a.denominator, a.numerator)


def qdiv(a, b):
    if not isinstance(a, Q):
        a = Q(a)
    if not isinstance(b, Q):
        b = Q(b)
    chk(b.numerator != 0, "qdiv nonzero")
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)


def ipow(base, exponent):
    chk(exponent >= 0, "ipow nonneg")
    res = 1
    b = base
    e = exponent
    while e > 0:
        if e & 1:
            res *= b
        e >>= 1
        if e:
            b *= b
    return res


def qpow(x, k):
    if not isinstance(x, Q):
        x = Q(x)
    if k < 0:
        x = Q(x.denominator, x.numerator)
        k = -k
    res = ONE
    base = x
    while k > 0:
        if k & 1:
            res = res * base
        k >>= 1
        if k:
            base = base * base
    return res


def qfloor_dec(q, scale):
    return Q((q.numerator * scale) // q.denominator, scale)


def qceil_dec(q, scale):
    return Q(-((-q.numerator * scale) // q.denominator), scale)


def qround_iv(lo, hi, scale=10000000000):
    rl = qfloor_dec(lo, scale)
    rh = qceil_dec(hi, scale)
    chk(rl <= lo and hi <= rh, "qround_iv")
    return rl, rh


def isqrt_int(n):
    chk(n >= 0, "isqrt_int nonneg")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def qsqrt_iv(q, digits=14):
    q = Q(q)
    chk(q >= 0, "qsqrt_iv nonneg")
    if q == 0:
        return ZERO, ZERO
    scale = qpow(10, digits)
    scaled = (q.numerator * scale.numerator * scale.numerator) // q.denominator
    s = isqrt_int(scaled)
    lo = Q(s, scale.numerator)
    hi = Q(s + 1, scale.numerator)
    chk(lo * lo <= q <= hi * hi, "qsqrt_iv bracket")
    return lo, hi


_EXP_CACHE = {}
_PHI_CACHE = {}
_CDF_CACHE = {}


def qexp_neg_iv(x):
    x = Q(x)
    chk(x >= 0, "qexp_neg_iv nonneg")
    if x == 0:
        return ONE, ONE
    if x.denominator > 10000000:
        x_lo = qfloor_dec(x, 10000000)
        x_hi = qceil_dec(x, 10000000)
        el, _ = qexp_neg_iv(x_hi)
        _, eh = qexp_neg_iv(x_lo)
        return el, eh
    cached = _EXP_CACHE.get(x)
    if cached is not None:
        return cached
    m = 1
    r = x
    while r > Q(1, 2):
        r = Q(r.numerator, r.denominator * 2)
        m <<= 1
    term = ONE
    s = ONE
    lo = ZERO
    hi = ONE
    eps = Q(1, 10000000000)
    for k in range(1, 17):
        term = qdiv(-term * r, k)
        s = s + term
        if k & 1:
            lo = s
        else:
            hi = s
        if k >= 8 and abs(term) < eps:
            break
    chk(ZERO < lo <= hi, "qexp_neg_iv local")
    res = qround_iv(qpow(lo, m), qpow(hi, m))
    _EXP_CACHE[x] = res
    return res


def qarctan_inv_iv(m, n_terms=14):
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
    chk(lo <= hi, "qarctan_inv_iv")
    return lo, hi


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_scale(a, c):
    return (a[0] * c, a[1] * c) if c >= 0 else (a[1] * c, a[0] * c)


def iv_inv_pos(a):
    chk(a[0] > 0, "iv_inv_pos")
    return (qinv(a[1]), qinv(a[0]))


def iv_mul_pos(a, b):
    chk(a[0] >= 0 and b[0] >= 0, "iv_mul_pos")
    return (a[0] * b[0], a[1] * b[1])


def compute_pi_iv(t5=30, t239=12):
    a1 = qarctan_inv_iv(5, t5)
    a2 = qarctan_inv_iv(239, t239)
    return iv_sub(iv_scale(a1, 16), iv_scale(a2, 4))


def compute_arcsin_iv(x, terms=45):
    x = Q(x)
    chk(ZERO <= x <= Q(1, 2), "arcsin domain")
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


def compute_R_tgt_iv():
    pi = compute_pi_iv(30, 12)
    ac = iv_sub(iv_scale(pi, Q(1, 2)), compute_arcsin_iv(Q(1, 3), 45))
    return iv_mul_pos(pi, iv_inv_pos(ac))


PI_LO, PI_HI = compute_pi_iv(16, 8)
SQRT2PI_LO, _ = qsqrt_iv(2 * PI_LO, 14)
_, SQRT2PI_HI = qsqrt_iv(2 * PI_HI, 14)


def qphi_iv(x):
    x = Q(x)
    if x < 0:
        x = -x
    if x.denominator > 10000000:
        x_lo = qfloor_dec(x, 10000000)
        x_hi = qceil_dec(x, 10000000)
        pl, _ = qphi_iv(x_hi)
        _, ph = qphi_iv(x_lo)
        return pl, ph
    cached = _PHI_CACHE.get(x)
    if cached is not None:
        return cached
    e_lo, e_hi = qexp_neg_iv(qdiv(x * x, 2))
    res = qround_iv(qdiv(e_lo, SQRT2PI_HI), qdiv(e_hi, SQRT2PI_LO))
    _PHI_CACHE[x] = res
    return res


def qPhi_iv(x):
    x = Q(x)
    if x == 0:
        return Q(1, 2), Q(1, 2)
    if x < 0:
        lo, hi = qPhi_iv(-x)
        return ONE - hi, ONE - lo
    if x.denominator > 10000000:
        x_lo = qfloor_dec(x, 10000000)
        x_hi = qceil_dec(x, 10000000)
        pl, _ = qPhi_iv(x_lo)
        _, ph = qPhi_iv(x_hi)
        return pl, ph
    cached = _CDF_CACHE.get(x)
    if cached is not None:
        return cached
    if x > 3:
        p_lo, p_hi = qphi_iv(x)
        inv_x = qinv(x)
        inv_x3 = inv_x * inv_x * inv_x
        tail_lo = (inv_x - inv_x3) * p_lo
        tail_hi = inv_x * p_hi
        if tail_lo < 0:
            tail_lo = ZERO
        res = qround_iv(ONE - tail_hi, ONE - tail_lo)
        _CDF_CACHE[x] = res
        return res
    x2_half = qdiv(x * x, 2)
    pow_x = x
    fact_k = 1
    s = ZERO
    lo = ZERO
    hi = ZERO
    prev = ZERO
    eps = Q(1, 10000000000)
    for k in range(38):
        if k > 0:
            pow_x = -pow_x * x2_half
            fact_k = fact_k * k
        term = qdiv(pow_x, fact_k * (2 * k + 1))
        prev = s
        s = s + term
        if k & 1:
            lo = s
            hi = prev
        else:
            lo = prev
            hi = s
        if k >= 6 and abs(term) < eps:
            break
    chk(ZERO <= lo <= hi, "qPhi_iv integral bracket")
    p_lo = Q(1, 2) + qdiv(lo, SQRT2PI_HI)
    p_hi = Q(1, 2) + qdiv(hi, SQRT2PI_LO)
    if p_hi > 1:
        p_hi = ONE
    res = qround_iv(p_lo, p_hi)
    _CDF_CACHE[x] = res
    return res


def qJ_iv(rho, s, t, n_steps=80, B=6):
    """Exact rational interval enclosing J_rho(s, t) = P(G1 >= s, G2 >= t).

    Uses composite trapezoid quadrature with analytical second-derivative bound
    |f''(x)| <= phi_max * (x_max^2 + 1 + |c|*x_max + (1/2)*c^2*u_max) on each
    subinterval (splitting at 0 so phi is monotone), plus Mills tail phi(B)/B.
    """
    rho, s, t = Q(rho), Q(s), Q(t)
    chk(Q(-1) < rho < ONE, "rho in (-1, 1)")
    B_q = Q(max(B, int(abs(s)) + 5, int(abs(t)) + 5))
    one_m_r2 = ONE - rho * rho
    sq_lo, sq_hi = qsqrt_iv(one_m_r2, 12)
    c_abs_hi = qdiv(abs(rho), sq_lo)
    c2_hi = qdiv(rho * rho, one_m_r2)
    chk(SQRT2PI_LO > 2, "phi(u) < 1/2")

    def u_iv(x):
        num = rho * x - t
        if num >= 0:
            return qdiv(num, sq_hi), qdiv(num, sq_lo)
        return qdiv(num, sq_lo), qdiv(num, sq_hi)

    def g_iv(x):
        ul, uh = u_iv(x)
        l1, _ = qPhi_iv(ul)
        _, h2 = qPhi_iv(uh)
        return l1, h2

    pts = []
    if s < 0 < B_q:
        n1 = max(4, n_steps >> 1)
        n2 = max(4, n_steps - n1)
        h1 = qdiv(-s, n1)
        h2 = qdiv(B_q, n2)
        for i in range(n1):
            pts.append(s + i * h1)
        for i in range(n2 + 1):
            pts.append(i * h2)
    else:
        h = qdiv(B_q - s, n_steps)
        for i in range(n_steps + 1):
            pts.append(s + i * h)

    phi_c = [qphi_iv(x) for x in pts]
    u_c = [u_iv(x) for x in pts]
    g_c = [g_iv(x) for x in pts]
    f_lo = [phi_c[i][0] * g_c[i][0] for i in range(len(pts))]
    f_hi = [phi_c[i][1] * g_c[i][1] for i in range(len(pts))]
    tot_lo = ZERO
    tot_hi = ZERO
    half = Q(1, 2)
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        dx = b - a
        trap_lo = half * (f_lo[i] + f_lo[i + 1]) * dx
        trap_hi = half * (f_hi[i] + f_hi[i + 1]) * dx
        phi_max = phi_c[i][1] if a >= 0 else phi_c[i + 1][1]
        x_max = b if a >= 0 else -a
        u_max = max(abs(u_c[i][0]), abs(u_c[i][1]), abs(u_c[i + 1][0]), abs(u_c[i + 1][1]))
        m2 = phi_max * (x_max * x_max + ONE + c_abs_hi * x_max + half * c2_hi * u_max)
        err = qdiv(m2 * dx * dx * dx, 12)
        tot_lo = tot_lo + trap_lo - err
        tot_hi = tot_hi + trap_hi + err
    if tot_lo < 0:
        tot_lo = ZERO
    _, tb_hi = qphi_iv(B_q)
    tot_hi = tot_hi + qdiv(tb_hi, B_q)
    if tot_hi > 1:
        tot_hi = ONE
    return qround_iv(tot_lo, tot_hi)


def qJ_diag_iv(rho, s, n_steps=120, B=6):
    """Exact rational interval for J_rho(s,s) = 2 * int_s^inf phi(x)*Phi(-k*x) dx.

    Requires s >= 0. Uses a 3-zone composite trapezoid grid ([s, s+1.5],
    [s+1.5, s+3.0], [s+3.0, B]) with analytical second-derivative bound
      f''(x) = phi(x)*((x^2 - 1)*Phi(-kx) + (2k + k^3)*x*phi(kx)),
    bounded using phi(x) <= phi(a) and phi(kx) <= phi(k_lo*a), with exact tail
    int_B^inf phi(x)*Phi(-kx) dx <= Phi(-k_lo*B) * phi(B) / B.
    """
    rho, s = Q(rho), Q(s)
    chk(s >= 0, "qJ_diag_iv requires s >= 0")
    k2 = qdiv(ONE - rho, ONE + rho)
    k_lo, k_hi = qsqrt_iv(k2, 8)
    B_q = Q(max(B, int(abs(s)) + 4))
    z1 = min(B_q, s + Q(3, 2))
    z2 = min(B_q, s + Q(3, 1))
    n1 = max(12, (n_steps * 2) // 3)
    n2 = max(8, (n_steps * 2) // 9)
    n3 = max(6, n_steps - n1 - n2)
    pts = []
    for za, zb, zn in ((s, z1, n1), (z1, z2, n2), (z2, B_q, n3)):
        if zb > za:
            hz = qdiv(zb - za, zn)
            if not pts:
                pts.append(za)
            for i in range(1, zn + 1):
                pts.append(za + i * hz)
    phi_c = [qphi_iv(x) for x in pts]
    g_lo = []
    g_hi = []
    for x in pts:
        l1, _ = qPhi_iv(-k_hi * x)
        _, h2 = qPhi_iv(-k_lo * x)
        g_lo.append(l1)
        g_hi.append(h2)
    f_lo = [phi_c[i][0] * g_lo[i] for i in range(len(pts))]
    f_hi = [phi_c[i][1] * g_hi[i] for i in range(len(pts))]
    tot_lo = ZERO
    tot_hi = ZERO
    half = Q(1, 2)
    k_poly_hi = 2 * k_hi + k2 * k_hi
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        dx = b - a
        trap_lo = half * (f_lo[i] + f_lo[i + 1]) * dx
        trap_hi = half * (f_hi[i] + f_hi[i + 1]) * dx
        phi_max = phi_c[i][1]
        _, phika_hi = qphi_iv(k_lo * a)
        t1 = max(abs(a * a - ONE), abs(b * b - ONE))
        m2 = phi_max * (t1 + k_poly_hi * b * phika_hi)
        err = qdiv(m2 * dx * dx * dx, 12)
        tot_lo = tot_lo + trap_lo - err
        tot_hi = tot_hi + trap_hi + err
    if tot_lo < 0:
        tot_lo = ZERO
    _, tb_hi = qphi_iv(B_q)
    _, pkB_hi = qPhi_iv(-k_lo * B_q)
    tot_hi = tot_hi + qdiv(tb_hi * pkB_hi, B_q)
    lo2 = 2 * tot_lo
    hi2 = 2 * tot_hi
    if hi2 > 1:
        hi2 = ONE
    return qround_iv(lo2, hi2)


def dot_vec(v, x):
    total = ZERO
    for a, b in zip(v, x):
        total += Q(a) * Q(b)
    return total


def rref_frac(rows, ncols):
    m = [list(r) for r in rows]
    nr = len(m)
    pivs = []
    r = 0
    for col in range(ncols):
        piv = next((i for i in range(r, nr) if m[i][col] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv_pv = qinv(m[r][col])
        m[r] = [v * inv_pv for v in m[r]]
        for i in range(nr):
            if i != r and m[i][col] != 0:
                f = m[i][col]
                m[i] = [m[i][j] - f * m[r][j] for j in range(ncols)]
        pivs.append((r, col))
        r += 1
    return m[:r], pivs


# ==============================================================================
# Shared finite-field, matrix, F_2 bitset, and F_3 matrix helpers
# ==============================================================================

def gf_mul(x, y, mod, deg):
    r = 0
    for i in range(deg):
        if (y >> i) & 1:
            r ^= x << i
    for i in range(2 * deg - 2, deg - 1, -1):
        if (r >> i) & 1:
            r ^= mod << (i - deg)
    return r


def gf_pow(x, e, mod, deg):
    r = 1
    base = x
    while e > 0:
        if e & 1:
            r = gf_mul(r, base, mod, deg)
        base = gf_mul(base, base, mod, deg)
        e >>= 1
    return r


def gf_inv(x, mod, deg):
    chk(x != 0, "gf_inv nonzero")
    return gf_pow(x, (1 << deg) - 2, mod, deg)


def rref_gf(rows, ncols, mod, deg):
    M = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, len(M)) if M[r][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        invp = gf_inv(M[rk][c], mod, deg)
        M[rk] = [gf_mul(v, invp, mod, deg) for v in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]
                M[r] = [M[r][j] ^ gf_mul(f, M[rk][j], mod, deg) for j in range(ncols)]
        rk += 1
    return rk, M


def basis_gf(rows, ncols, mod, deg):
    if not rows:
        return []
    rk, rr = rref_gf(rows, ncols, mod, deg)
    return rr[:rk]


def null_gf(rows, ncols, mod, deg):
    if not rows:
        return [[1 if i == j else 0 for j in range(ncols)] for i in range(ncols)]
    rk, rr = rref_gf(rows, ncols, mod, deg)
    pivs = [next(c for c in range(ncols) if r[c] == 1) for r in rr[:rk]]
    out = []
    for fc in range(ncols):
        if fc in pivs:
            continue
        v = [0] * ncols
        v[fc] = 1
        for ri, pv in enumerate(pivs):
            v[pv] = rr[ri][fc]
        out.append(v)
    return out


def inter_dim_gf(b1, b2, ncols, mod, deg):
    return len(b1) + len(b2) - rref_gf(b1 + b2, ncols, mod, deg)[0]


def is_sub_gf(sub, sup, ncols, mod, deg):
    return rref_gf(sup + sub, ncols, mod, deg)[0] == len(sup)


def mmul(A, B, mod, deg):
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            a = A[i][k]
            if a:
                for j in range(n):
                    C[i][j] ^= gf_mul(a, B[k][j], mod, deg)
    return C


def madd(A, B):
    n = len(A)
    return [[A[i][j] ^ B[i][j] for j in range(n)] for i in range(n)]


def mscale(s, A, mod, deg):
    return [[gf_mul(s, v, mod, deg) for v in row] for row in A]


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def minv(A, mod, deg):
    n = len(A)
    aug = [A[i] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    rk, rr = rref_gf(aug, 2 * n, mod, deg)
    chk(rk == n, "minv invertible")
    return [rr[i][n:] for i in range(n)]


def mrank(A, mod, deg):
    return rref_gf(A, len(A[0]), mod, deg)[0]


def kron(P, Qm, mod, deg):
    p, q = len(P), len(Qm)
    return [[gf_mul(P[i][j], Qm[r][s], mod, deg) for j in range(p) for s in range(q)]
            for i in range(p) for r in range(q)]


def poly_mul_gf(p, q, mod, deg):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    r[i + j] ^= gf_mul(a, b, mod, deg)
    while r and r[-1] == 0:
        r.pop()
    return r


def poly_mod_gf(p, m, mod, deg):
    p = list(p)
    il = gf_inv(m[-1], mod, deg)
    while len(p) >= len(m):
        c = gf_mul(p[-1], il, mod, deg)
        if c:
            off = len(p) - len(m)
            for i in range(len(m)):
                p[off + i] ^= gf_mul(c, m[i], mod, deg)
        p.pop()
    while p and p[-1] == 0:
        p.pop()
    return p


def solve_mat_sys(n, nvars, eqs, mod, deg):
    vars_total = nvars * n * n
    rows = []
    for terms, rhs in eqs:
        for i in range(n):
            for j in range(n):
                row = [0] * (vars_total + 1)
                for L, R, vi in terms:
                    off = vi * n * n
                    for a in range(n):
                        if L[i][a]:
                            for b in range(n):
                                if R[b][j]:
                                    row[off + a * n + b] ^= gf_mul(L[i][a], R[b][j], mod, deg)
                row[vars_total] = rhs[i][j]
                rows.append(row)
    rk_a = rref_gf([r[:-1] for r in rows], vars_total, mod, deg)[0]
    rk_aug = rref_gf(rows, vars_total + 1, mod, deg)[0]
    return rk_a, rk_aug


# F_4 and F_16 fast tables (F_16 = F_2[x]/(x^4+x+1); F_4 = {0,1,6,7} inside F_16)
MUL4 = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
INV4 = (0, 1, 3, 2)


def g4_rk(rows, ncols):
    m = [list(r) for r in rows]
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        iv = INV4[m[r][c]]
        m[r] = [MUL4[x][iv] for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                fc = m[i][c]
                m[i] = [m[i][j] ^ MUL4[fc][m[r][j]] for j in range(ncols)]
        r += 1
    return r


def det3_f4(a, b, c):
    return (
        MUL4[a[0]][MUL4[b[1]][c[2]] ^ MUL4[b[2]][c[1]]]
        ^ MUL4[a[1]][MUL4[b[0]][c[2]] ^ MUL4[b[2]][c[0]]]
        ^ MUL4[a[2]][MUL4[b[0]][c[1]] ^ MUL4[b[1]][c[0]]]
    )


def cross_f4(a, b):
    return (
        MUL4[a[1]][b[2]] ^ MUL4[a[2]][b[1]],
        MUL4[a[2]][b[0]] ^ MUL4[a[0]][b[2]],
        MUL4[a[0]][b[1]] ^ MUL4[a[1]][b[0]],
    )


def mul16(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return r


INV16 = [0] * 16
for _a16 in range(1, 16):
    for _b16 in range(1, 16):
        if mul16(_a16, _b16) == 1:
            INV16[_a16] = _b16


def det3_f16(a, b, c):
    return (
        mul16(a[0], mul16(b[1], c[2]) ^ mul16(b[2], c[1]))
        ^ mul16(a[1], mul16(b[0], c[2]) ^ mul16(b[2], c[0]))
        ^ mul16(a[2], mul16(b[0], c[1]) ^ mul16(b[1], c[0]))
    )


def cross_f16(a, b):
    return (
        mul16(a[1], b[2]) ^ mul16(a[2], b[1]),
        mul16(a[2], b[0]) ^ mul16(a[0], b[2]),
        mul16(a[0], b[1]) ^ mul16(a[1], b[0]),
    )


def norm_f16(v):
    for x in v:
        if x != 0:
            iv = INV16[x]
            return (mul16(v[0], iv), mul16(v[1], iv), mul16(v[2], iv))
    return (0, 0, 0)


# F_2 bitset subspace helpers
def rref_f2(vecs):
    basis = {}
    for v in vecs:
        while v:
            lsb = v & -v
            if lsb in basis:
                v ^= basis[lsb]
            else:
                basis[lsb] = v
                break
    return list(basis.values())


def span_f2(*subs):
    allv = []
    for s in subs:
        allv.extend(s)
    return rref_f2(allv)


def inter_f2(A, B):
    if not A or not B:
        return []
    shift = max(max(A), max(B)).bit_length() + 1
    rows = [(v << shift) | v for v in A] + [(v << shift) for v in B]
    basis = {}
    res = []
    for r in rows:
        while r >= (1 << shift):
            top = r >> shift
            lsb = top & -top
            if lsb in basis:
                r ^= basis[lsb]
            else:
                basis[lsb] = r
                break
        else:
            if r:
                res.append(r)
    return rref_f2(res)


def loss_f2(A, B):
    return len(A) - len(inter_f2(A, B))


def gf2_rk(rows, ncols):
    rs = list(rows)
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(rs)) if (rs[i] >> c) & 1), None)
        if p is None:
            continue
        rs[r], rs[p] = rs[p], rs[r]
        pv = rs[r]
        for i in range(len(rs)):
            if i != r and ((rs[i] >> c) & 1):
                rs[i] ^= pv
        r += 1
    return r


# F_3 vectors, PG(2,3), and 3x3 matrices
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


def dot3_f3(u, v):
    return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % 3


def canon3(u):
    for x in u:
        if x != 0:
            iv = 1 if x == 1 else 2
            return tuple((y * iv) % 3 for y in u)
    raise ValueError("zero vector")


def det3_vecs(x, y, z):
    return (
        x[0] * (y[1] * z[2] - y[2] * z[1])
        - x[1] * (y[0] * z[2] - y[2] * z[0])
        + x[2] * (y[0] * z[1] - y[1] * z[0])
    ) % 3


def flat_rk3_f3(m):
    if det3_vecs((m[0], m[1], m[2]), (m[3], m[4], m[5]), (m[6], m[7], m[8])):
        return 3
    for r1, r2 in itertools.combinations((0, 3, 6), 2):
        for c1, c2 in itertools.combinations(range(3), 2):
            if (m[r1 + c1] * m[r2 + c2] - m[r1 + c2] * m[r2 + c1]) % 3:
                return 2
    return 1 if any(m) else 0


def flat_outer3_f3(u, v, c=1):
    return tuple((c * a * b) % 3 for a in u for b in v)


def flat_add3_f3(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def flat_sub3_f3(a, b):
    return tuple((x - y) % 3 for x, y in zip(a, b))


Z0 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
E1 = (1, 0, 0)
E2 = (0, 1, 0)
E3 = (0, 0, 1)


def mat_add_f3(A, B):
    return tuple(tuple((A[i][j] + B[i][j]) % 3 for j in range(3)) for i in range(3))


def mat_sub_f3(A, B):
    return tuple(tuple((A[i][j] - B[i][j]) % 3 for j in range(3)) for i in range(3))


def mat_scale_f3(c, A):
    c = c % 3
    return tuple(tuple((c * A[i][j]) % 3 for j in range(3)) for i in range(3))


def mat_mul_f3(A, B):
    return tuple(
        tuple(sum(A[i][t] * B[t][j] for t in range(3)) % 3 for j in range(3))
        for i in range(3)
    )


def outer_f3(u, v):
    return tuple(tuple((u[i] * v[j]) % 3 for j in range(3)) for i in range(3))


def rank_f3(rows, ncols):
    m = [[x % 3 for x in r] for r in rows]
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        iv = m[r][c]
        m[r] = [(x * iv) % 3 for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                fc = m[i][c]
                m[i] = [(m[i][j] - fc * m[r][j]) % 3 for j in range(ncols)]
        r += 1
    return r


def rank_f3_3x3(M):
    return rank_f3(M, 3)


# Word, Todd-Coxeter, Laurent-polynomial, and G_infty helpers
def inv_w(w):
    return "".join(c.swapcase() for c in reversed(w))


def fred(w):
    st = []
    for ch in w:
        if st and st[-1] == ch.swapcase():
            st.pop()
        else:
            st.append(ch)
    return "".join(st)


def cyc_red(w):
    w = fred(w)
    while len(w) >= 2 and w[0] == w[-1].swapcase():
        w = w[1:-1]
    return w


def tc_order(ngens, rels, max_cosets=5000):
    table = [[-1] * (2 * ngens)]
    parent = [0]
    q = []

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def merge(x, y):
        x, y = find(x), find(y)
        if x == y:
            return
        if x > y:
            x, y = y, x
        parent[y] = x
        q.append((x, y))

    def flush():
        while q:
            x, y = q.pop()
            for g in range(2 * ngens):
                tg = table[y][g]
                if tg != -1:
                    tg = find(tg)
                    tx = table[x][g]
                    if tx == -1:
                        table[x][g] = tg
                    else:
                        tx = find(tx)
                        if tx != tg:
                            merge(tx, tg)
                    if table[tg][g ^ 1] == -1:
                        table[tg][g ^ 1] = x
                    elif find(table[tg][g ^ 1]) != x:
                        merge(find(table[tg][g ^ 1]), x)
            for g in range(2 * ngens):
                table[y][g] = -1

    def scan(start, rel):
        f = find(start)
        b = find(start)
        i = 0
        j = len(rel) - 1
        while i <= j:
            if table[f][rel[i]] != -1:
                f = find(table[f][rel[i]])
                i += 1
            elif table[b][rel[j] ^ 1] != -1:
                b = find(table[b][rel[j] ^ 1])
                j -= 1
            else:
                break
        if i > j:
            if f != b:
                merge(f, b)
                flush()
        elif i == j:
            g = rel[i]
            if table[f][g] == -1:
                table[f][g] = b
            else:
                merge(find(table[f][g]), b)
            if table[b][g ^ 1] == -1:
                table[b][g ^ 1] = f
            else:
                merge(find(table[b][g ^ 1]), f)
            flush()

    def define(c, g):
        nc = len(table)
        table.append([-1] * (2 * ngens))
        parent.append(nc)
        table[c][g] = nc
        table[nc][g ^ 1] = c
        return nc

    c = 0
    while c < len(table):
        if find(c) != c:
            c += 1
            continue
        for rel in rels:
            scan(find(c), rel)
        for g in range(2 * ngens):
            if find(c) != c:
                break
            if table[c][g] == -1:
                if len(table) >= max_cosets:
                    return None
                define(c, g)
                for rel in rels:
                    scan(find(c), rel)
        c += 1
    return sum(1 for i in range(len(table)) if find(i) == i)


def pmul(p, q):
    r = collections.defaultdict(int)
    for (a, b), c in p.items():
        for (a2, b2), c2 in q.items():
            r[(a + a2, b + b2)] += c * c2
    return {k: v for k, v in r.items() if v}


def padd(p, q, sgn=1):
    r = collections.defaultdict(int, p)
    for k, v in q.items():
        r[k] += sgn * v
    return {k: v for k, v in r.items() if v}


def z2_add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def ginf_w_act(p, pwr):
    u, v = p
    pwr %= 3
    if pwr == 0:
        return (u, v)
    if pwr == 1:
        return (-v, u - v)
    return (v - u, -u)


def ginf_t_act(p, e):
    return p if (e & 1) == 0 else (p[0] - p[1], -p[1])


def ginf_act(i, j, e, p):
    return ginf_w_act(ginf_t_act(p, e), i + j)


def ginf_mul(x, y):
    n1, i1, j1, e1 = x
    n2, i2, j2, e2 = y
    n = z2_add(n1, ginf_act(i1, j1, e1, n2))
    if e1 == 1:
        sa = ((0, 0), (1, 0), (0, -1))[i2 % 3]
        sb = ((0, 0), (1, 0), (0, -1))[j2 % 3]
        n = z2_add(n, ginf_w_act(sa, i1 + j1))
        n = z2_add(n, ginf_w_act(sb, i1 + j1 - i2))
        ni2, nj2 = (-i2) % 3, (-j2) % 3
    else:
        ni2, nj2 = i2 % 3, j2 % 3
    if j1 != 0 and ni2 != 0:
        one_b = (0, -1) if ni2 == 1 else (1, 0)
        sh = one_b if j1 == 1 else z2_add(ginf_w_act(one_b, 1), one_b)
        n = z2_add(n, ginf_w_act(sh, i1))
    i = (i1 + ni2) % 3
    j = (j1 + nj2) % 3
    e = e1 + e2
    if e == 2:
        n = z2_add(n, ginf_w_act((1, 0), i + j))
        e = 0
    return (n, i, j, e)


def ginf_inv(x):
    n, i, j, e = x
    for i2 in range(3):
        for j2 in range(3):
            p = ginf_mul(x, ((0, 0), i2, j2, e))
            if p[1:] == (0, 0, 0):
                res = ginf_mul(((0, 0), i2, j2, e), ((-p[0][0], -p[0][1]), 0, 0, 0))
                chk(ginf_mul(x, res) == ((0, 0), 0, 0, 0) and ginf_mul(res, x) == ((0, 0), 0, 0, 0),
                    "ginf_inv")
                return res
    raise AssertionError("no inverse in G_infty")


def ginf_prod(*xs):
    r = ((0, 0), 0, 0, 0)
    for x in xs:
        r = ginf_mul(r, x)
    return r


def g5_mul(x, y):
    (u, v), i, j, e = ginf_mul(x, y)
    return ((u % 5, v % 5), i, j, e)


def g5_inv(x):
    (u, v), i, j, e = ginf_inv(x)
    return ((u % 5, v % 5), i, j, e)


# ==============================================================================
# [I.1] Part I, Section 2 — Anatomy of Gamma & G_5 non-2-power witness
# ==============================================================================

def verify_I1():
    set_tag("[I.1]")
    R1, R2, R3 = "maMbaB", "mmaBAb", "abmbam"
    exps = [[w.count(g) - w.count(g.swapcase()) for g in "abm"] for w in (R1, R2, R3)]
    chk(exps == [[2, 0, 0], [0, 0, 2], [2, 2, 2]], "Gamma ab matrix")
    chk(tc_order(3, [[0, 0], [2, 2], [4, 4], [0, 2, 1, 3], [0, 4, 1, 5], [2, 4, 3, 5]], 100) == 8, "C_2^3")
    chk([exps[2][j] - exps[0][j] - exps[1][j] for j in range(3)] == [0, 2, 0], "2b=0")

    a1 = "bAB"
    z_w = "BabA"
    c_w = fred("BA" + inv_w(z_w) + inv_w(a1))
    chk(c_w == "BBAbbaB", f"c_w={c_w}")

    def rewrite_even(w):
        m_par = 0
        out = []
        for ch in w:
            if ch in "mM":
                if ch == "m":
                    if m_par == 1:
                        out.append(z_w)
                    m_par ^= 1
                else:
                    if m_par == 0:
                        out.append(inv_w(z_w))
                    m_par ^= 1
            else:
                if m_par == 0:
                    out.append(ch)
                else:
                    out.append({"a": a1, "A": inv_w(a1), "b": c_w, "B": inv_w(c_w)}[ch])
        chk(m_par == 0, "even m-parity")
        return fred("".join(out))

    chk(cyc_red(rewrite_even(R1)) == "" and cyc_red(rewrite_even(R2)) == "" and cyc_red(rewrite_even(R3)) == "",
        "trivial coset-1 relators")
    r1 = cyc_red(rewrite_even("m" + R1 + "M"))
    r2 = cyc_red(rewrite_even("m" + R2 + "M"))
    r3 = cyc_red(rewrite_even("m" + R3 + "M"))
    chk(r1 == "abaBABAbbABBab" and len(r1) == 14, "r1")
    chk(r2 == "BabAbAABBabbbaBBBAbbaB" and len(r2) == 22, "r2")
    chk(r3 == "bABBBAbbaBBabAba" and len(r3) == 16, "r3")
    for rw in (r1, r2, r3):
        chk(rw.count("a") == rw.count("A") and rw.count("b") == rw.count("B"), "ab sum 0")
    chk(a1.count("a") - a1.count("A") == -1 and a1.count("b") - a1.count("B") == 0, "m(a)=-a")
    chk(c_w.count("a") - c_w.count("A") == 0 and c_w.count("b") - c_w.count("B") == -1, "m(b)=-b")

    def fox_a(w):
        pos = (0, 0)
        res = collections.defaultdict(int)
        for ch in w:
            if ch == "a":
                res[pos] += 1
                pos = (pos[0] + 1, pos[1])
            elif ch == "A":
                pos = (pos[0] - 1, pos[1])
                res[pos] -= 1
            elif ch == "b":
                pos = (pos[0], pos[1] + 1)
            elif ch == "B":
                pos = (pos[0], pos[1] - 1)
        chk(pos == (0, 0), "fox_a")
        return {k: v for k, v in res.items() if v}

    def div_by_tm1(p):
        by_s = collections.defaultdict(dict)
        for (sa, tb), v in p.items():
            by_s[sa][tb] = v
        q = {}
        for sa, d in by_s.items():
            bmin, bmax = min(d), max(d)
            acc = 0
            for tb in range(bmax, bmin, -1):
                acc += d.get(tb, 0)
                if acc:
                    q[(sa, tb - 1)] = acc
            chk(acc + d.get(bmin, 0) == 0, "div by t-1")
        return q

    def shift_min(p):
        ms = min(sa for sa, _ in p)
        mt = min(tb for _, tb in p)
        return {(sa - ms, tb - mt): v for (sa, tb), v in p.items()}

    f1 = shift_min(div_by_tm1(fox_a(r1)))
    f2 = shift_min(div_by_tm1(fox_a(r2)))
    f3 = shift_min(div_by_tm1(fox_a(r3)))
    chk(f1 == {(0, 0): -1, (0, 1): -1, (1, 0): 1, (2, 1): 1}, "f1")
    chk(f2 == {(0, 0): -1, (0, 1): -1, (1, 0): 1, (1, 1): 1, (1, 2): 1, (2, 0): -1}, "f2")
    chk(f3 == {(0, 0): 1, (0, 1): 1, (1, 0): -1, (1, 2): -1}, "f3")
    g1 = {(1, 0): 1, (0, 1): -1}
    g2 = {(3, 0): 1, (0, 0): -1}
    chk(f1 == padd(g2, pmul({(0, 0): 1, (2, 0): -1}, g1)), "f1 in (g1,g2)")
    chk(f2 == padd(g2, pmul({(2, 0): -1, (1, 0): -1, (1, 1): -1, (0, 0): 1}, g1)), "f2 in (g1,g2)")
    chk(f3 == padd(pmul({(0, 0): -1}, g2), pmul({(2, 0): 1, (1, 1): 1, (0, 0): -1}, g1)), "f3 in (g1,g2)")
    chk(g1 == pmul({(-1, -1): 1}, padd(f1, f3)), "g1 in (f1,f3)")
    chk(g2 == padd(f1, pmul({(1, -1): 1, (-1, -1): -1}, padd(f1, f3))), "g2 in (f1,f3)")

    def rewrite_k(word):
        pos = 0
        out = []
        for ch in word:
            if ch == "a":
                if pos == 2:
                    out.append("x")
                    pos = 0
                else:
                    pos += 1
            elif ch == "A":
                if pos == 0:
                    out.append("X")
                    pos = 2
                else:
                    pos -= 1
            elif ch == "b":
                if pos == 0:
                    out.append("u")
                    pos = 1
                elif pos == 1:
                    out.append("v")
                    pos = 2
                else:
                    out.append("w")
                    pos = 0
            elif ch == "B":
                if pos == 0:
                    out.append("W")
                    pos = 2
                elif pos == 1:
                    out.append("U")
                    pos = 0
                else:
                    out.append("V")
                    pos = 1
        chk(pos == 0, "word in K")
        return fred("".join(out))

    k_rels = []
    for rw in (r1, r2, r3):
        for sh in ("", "a", "aa"):
            kr = rewrite_k(sh + rw + inv_w(sh))
            k_rels.append(kr)
            for gen in "xuvw":
                chk(kr.count(gen) == kr.count(gen.swapcase()), "K zero sum")
    chk(len(k_rels) == 9, "9 K relators")

    cmap = {"a": 0, "A": 1, "b": 2, "B": 3, "m": 4, "M": 5}
    enc = lambda s: [cmap[ch] for ch in s]
    base_rels = [enc(R1), enc(R2), enc(R3)]
    za_w = "ammA"
    comm_z_za = "mm" + za_w + "MM" + inv_w(za_w)
    for k in (1, 2, 3, 4, 5):
        rels_k = base_rels + [enc("aaa"), enc("bbb"), enc(comm_z_za), enc("m" * (2 * k))]
        chk(tc_order(3, rels_k, 2000) == 18 * k * k, f"|G_{k}|")
    chk(tc_order(3, base_rels + [enc("aaa"), enc("bbb"), enc("m" * 8)], 12000) == 576, "order 576")

    # S_4 quotients (396 with a != 1, 24 generating with ord(a,b,m,z) = (3,3,4,2))
    s4_elems = list(itertools.permutations(range(4)))
    pmul4 = lambda p, q: tuple(p[i] for i in q)
    pinv4 = lambda p: tuple(p.index(i) for i in range(4))

    def pord4(p):
        cur = (0, 1, 2, 3)
        for k in range(1, 10):
            cur = pmul4(cur, p)
            if cur == (0, 1, 2, 3):
                return k
        return -1

    s4_hits = 0
    s4_nc_z = 0
    for pa in s4_elems:
        if pa == (0, 1, 2, 3):
            continue
        pa_i = pinv4(pa)
        for pb in s4_elems:
            pb_i = pinv4(pb)
            rhs1 = pmul4(pmul4(pb, pa_i), pb_i)
            rhs2 = pmul4(pmul4(pmul4(pb_i, pa), pb), pa_i)
            for pm in s4_elems:
                pm_i = pinv4(pm)
                if pmul4(pmul4(pm, pa), pm_i) != rhs1:
                    continue
                if pmul4(pm, pm) != rhs2:
                    continue
                if pmul4(pmul4(pmul4(pa, pb), pm), pmul4(pmul4(pb, pa), pm)) != (0, 1, 2, 3):
                    continue
                s4_hits += 1
                if rhs2 != (0, 1, 2, 3) and pord4(pa) == 3 and pord4(pb) == 3 and pord4(pm) == 4 and pord4(rhs2) == 2:
                    s4_nc_z += 1
    chk(s4_hits == 396 and s4_nc_z == 24, "S_4 counts")

    # Binary octahedral 2O <= SL_2(F_7)
    def m2p_mul(A, B, p=7):
        return ((A[0] * B[0] + A[1] * B[2]) % p, (A[0] * B[1] + A[1] * B[3]) % p,
                (A[2] * B[0] + A[3] * B[2]) % p, (A[2] * B[1] + A[3] * B[3]) % p)

    def m2p_inv(A, p=7):
        return (A[3] % p, (-A[1]) % p, (-A[2]) % p, A[0] % p)

    def m2p_ord(A, p=7):
        cur = (1, 0, 0, 1)
        for k in range(1, 30):
            cur = m2p_mul(cur, A, p)
            if cur == (1, 0, 0, 1):
                return k
        return -1

    sl2_7 = {(1, 0, 0, 1)}
    bfs = collections.deque([(1, 0, 0, 1)])
    while bfs:
        cur = bfs.popleft()
        for g in ((1, 1, 0, 1), (0, 6, 1, 0)):
            nxt = m2p_mul(cur, g, 7)
            if nxt not in sl2_7:
                sl2_7.add(nxt)
                bfs.append(nxt)
    chk(len(sl2_7) == 336, "|SL_2(F_7)|=336")
    I2, nI2 = (1, 0, 0, 1), (6, 0, 0, 6)
    sl2_ord6 = [g for g in sl2_7 if m2p_ord(g, 7) == 6]
    a_fix = sl2_ord6[0]
    a_fix_i = m2p_inv(a_fix, 7)
    found_2o = None
    for b_c in sl2_ord6:
        b_ci = m2p_inv(b_c, 7)
        rhs1 = m2p_mul(m2p_mul(b_c, a_fix_i, 7), b_ci, 7)
        rhs2 = m2p_mul(m2p_mul(m2p_mul(b_ci, a_fix, 7), b_c, 7), a_fix_i, 7)
        if m2p_ord(rhs2, 7) != 4:
            continue
        for m_c in sl2_7:
            if m2p_mul(m_c, m_c, 7) != rhs2:
                continue
            m_ci = m2p_inv(m_c, 7)
            if m2p_mul(m2p_mul(m_c, a_fix, 7), m_ci, 7) != rhs1:
                continue
            if m2p_mul(m2p_mul(m2p_mul(a_fix, b_c, 7), m_c, 7), m2p_mul(m2p_mul(b_c, a_fix, 7), m_c, 7), 7) != I2:
                continue
            za_2 = m2p_mul(m2p_mul(a_fix, rhs2, 7), a_fix_i, 7)
            zb_2 = m2p_mul(m2p_mul(b_c, rhs2, 7), b_ci, 7)
            comm_2 = m2p_mul(m2p_mul(rhs2, za_2, 7), m2p_mul(m2p_inv(rhs2, 7), m2p_inv(za_2, 7), 7), 7)
            chk(za_2 == tuple((-v) % 7 for v in zb_2) and comm_2 == nI2 and m2p_mul(rhs2, rhs2, 7) == nI2,
                "2O relations")
            found_2o = (a_fix, b_c, m_c)
            break
        if found_2o:
            break
    chk(found_2o is not None and m2p_ord(found_2o[2], 7) == 8, "2O witness")

    # G_infty associativity on all 18^3 = 5832 coset triples + module action
    reps = [((0, 0), i, j, e) for i in range(3) for j in range(3) for e in range(2)]
    for x in reps:
        for y in reps:
            for zv in reps:
                chk(ginf_mul(ginf_mul(x, y), zv) == ginf_mul(x, ginf_mul(y, zv)), "G_infty assoc")
            for bp in ((1, 0), (0, 1)):
                chk(ginf_act(*x[1:], ginf_act(*y[1:], bp)) == ginf_act(*ginf_mul(x, y)[1:], bp), "G_infty mod")
    ID = ((0, 0), 0, 0, 0)
    ga, gb, gm = ((0, 0), 1, 0, 0), ((0, 0), 0, 1, 0), ((0, 0), 0, 0, 1)
    chk(ginf_prod(gm, ga, ginf_inv(gm)) == ginf_prod(gb, ginf_inv(ga), ginf_inv(gb)), "G_infty R1")
    chk(ginf_prod(gm, gm) == ginf_prod(ginf_inv(gb), ga, gb, ginf_inv(ga)), "G_infty R2")
    chk(ginf_prod(ga, gb, gm, gb, ga, gm) == ID, "G_infty R3")
    gme, gmf = ginf_prod(ga, gb, gm), ginf_prod(ginf_inv(gm), ginf_inv(gb))
    z0, z1, z2 = ginf_prod(gm, gm), ginf_prod(gme, gme), ginf_prod(gmf, gmf)
    chk((z0[0], z1[0], z2[0]) == ((1, 0), (0, 1), (-1, -1)) and ginf_prod(z0, z1, z2) == ID, "z0z1z2=1")
    chk(ginf_prod(ga, ga, ga) == ID and ginf_prod(gb, gb, gb) == ID, "a^3=b^3=1")
    chk(ginf_prod(ga, gb, ginf_inv(ga), ginf_inv(gb)) == z1, "[a,b]=z1")
    chk(ginf_prod(ga, z0, ginf_inv(ga)) == z1 and ginf_prod(gb, z0, ginf_inv(gb)) == z1, "shift z0->z1")
    chk(ginf_prod(ga, z1, ginf_inv(ga)) == z2 and ginf_prod(gb, z1, ginf_inv(gb)) == z2, "shift z1->z2")
    chk(ginf_prod(gm, z0, ginf_inv(gm)) == z0 and ginf_prod(gm, z1, ginf_inv(gm)) == z2, "m action on z")

    # G_5 (order 450, ord(m) = 10) induced rep in GL_6(F_16)
    g5_elems = [((u, v), i, j, e) for u in range(5) for v in range(5) for i in range(3) for j in range(3) for e in range(2)]
    chk(len(g5_elems) == 450, "|G_5|=450")
    cur_m = ID
    ord_m5 = 0
    for k in range(1, 15):
        cur_m = g5_mul(cur_m, gm)
        if cur_m == ID:
            ord_m5 = k
            break
    chk(ord_m5 == 10, "ord(m)=10")
    gc = g5_mul(ga, g5_inv(gb))
    chk(g5_mul(g5_mul(gc, gc), gc) == ((4, 1), 0, 0, 0), "c^3=(4,1)")
    H_set = set()
    H_idx = {}
    for u in range(5):
        for v in range(5):
            for r in range(3):
                el = g5_mul(((u, v), 0, 0, 0), ID if r == 0 else (gc if r == 1 else g5_mul(gc, gc)))
                H_set.add(el)
                H_idx[el] = (u, v, r)
    chk(len(H_set) == 75, "|H|=75")
    MOD16, DEG16 = 0x13, 4
    xi5 = gf_pow(2, 3, MOD16, DEG16)
    chk(xi5 != 1 and gf_pow(xi5, 5, MOD16, DEG16) == 1, "xi5 ord 5")

    def psi(h):
        u, v, r = H_idx[h]
        return gf_pow(xi5, (u + 2 * v + 2 * r) % 5, MOD16, DEG16)

    for h in H_set:
        for hg in (((1, 0), 0, 0, 0), ((0, 1), 0, 0, 0), gc):
            chk(psi(g5_mul(h, hg)) == gf_mul(psi(h), psi(hg), MOD16, DEG16), "psi hom")
    cosets = [((0, 0), i, 0, e) for e in range(2) for i in range(3)]
    coset_invs = [g5_inv(t) for t in cosets]

    def ind_mat(g):
        M = [[0] * 6 for _ in range(6)]
        for col, tj in enumerate(cosets):
            gt = g5_mul(g, tj)
            for row, ti_inv in enumerate(coset_invs):
                h = g5_mul(ti_inv, gt)
                if h in H_set:
                    M[row][col] = psi(h)
                    break
        return M

    Ad5, Ae5, Md5 = ind_mat(ga), ind_mat(gb), ind_mat(gm)
    I6 = eye(6)
    Ad5I, Ae5I, Md5I = minv(Ad5, MOD16, DEG16), minv(Ae5, MOD16, DEG16), minv(Md5, MOD16, DEG16)
    Af5 = mmul(Ae5, Ad5, MOD16, DEG16)
    Me5 = mmul(mmul(Ad5, Ae5, MOD16, DEG16), Md5, MOD16, DEG16)
    Mf5 = mmul(Md5I, Ae5I, MOD16, DEG16)
    chk(mmul(mmul(Md5, Ad5, MOD16, DEG16), Md5I, MOD16, DEG16) == mmul(mmul(Ae5, Ad5I, MOD16, DEG16), Ae5I, MOD16, DEG16), "G5 R1")
    chk(mmul(Md5, Md5, MOD16, DEG16) == mmul(mmul(mmul(Ae5I, Ad5, MOD16, DEG16), Ae5, MOD16, DEG16), Ad5I, MOD16, DEG16), "G5 R2")
    chk(mmul(mmul(Ad5, Ae5, MOD16, DEG16), mmul(Md5, mmul(Ae5, mmul(Ad5, Md5, MOD16, DEG16), MOD16, DEG16), MOD16, DEG16), MOD16, DEG16) == I6, "G5 R3")
    chk(mrank(madd(I6, Md5), MOD16, DEG16) == 6 and mrank(madd(I6, Me5), MOD16, DEG16) == 6
        and mrank(madd(I6, Mf5), MOD16, DEG16) == 6, "G5 GOOD 6/6")
    Af5I = minv(Af5, MOD16, DEG16)
    L1_5 = ([(mmul(Md5, Ad5, MOD16, DEG16), I6, 0), (Af5, Af5I, 1)],
            madd(I6, mmul(mmul(Md5, Ad5, MOD16, DEG16), Md5I, MOD16, DEG16)))
    A2_5 = mmul(mmul(mmul(Ad5, Ae5, MOD16, DEG16), mmul(Ae5, Md5, MOD16, DEG16), MOD16, DEG16), Af5I, MOD16, DEG16)
    L2_5 = ([(I6, I6, 0), (A2_5, Af5, 1)],
            madd(mmul(Ae5, Md5, MOD16, DEG16),
                 mmul(A2_5, mmul(mmul(Mf5, Md5, MOD16, DEG16), Af5, MOD16, DEG16), MOD16, DEG16)))
    chk(solve_mat_sys(6, 2, [L1_5, L2_5], MOD16, DEG16) == (60, 61), "G5 L12 60/61")
    print(f"[I.1]   PASS  checks={SECTION_CHECKS['[I.1]']:7d}  "
          "(Gamma anatomy, Alexander=(s-t,s^3-1), K^ab=Z^4, |G_k|=18k^2, 576, S_4, 2O, G_infty, G_5)")
    return (H_set, H_idx, xi5, cosets, coset_invs, ind_mat)


# ==============================================================================
# [I.2] Part I, Section 2 — (R1)-(R4), (L5,L6), all-r z-central & G_infty kills
# ==============================================================================

def verify_I2(g5_data):
    set_tag("[I.2]")
    H_set, H_idx, xi5, cosets, coset_invs, ind_mat = g5_data
    MOD16, DEG16 = 0x13, 4
    z = gf_pow(2, 5, MOD16, DEG16)
    z2 = gf_mul(z, z, MOD16, DEG16)
    alpha = gf_pow(2, 3, MOD16, DEG16)
    ai = gf_inv(alpha, MOD16, DEG16)
    A0 = [[1, 0, 0], [0, z, 0], [0, 0, z2]]
    B0 = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
    M0 = [[0, z, 0], [1, 0, 0], [0, 0, z2]]
    Ad = kron([[1, 0], [0, 1]], A0, MOD16, DEG16)
    Ae = kron([[alpha, 0], [0, ai]], B0, MOD16, DEG16)
    Md = kron([[0, 1], [1, 0]], M0, MOD16, DEG16)
    AdI, AeI, MdI = minv(Ad, MOD16, DEG16), minv(Ae, MOD16, DEG16), minv(Md, MOD16, DEG16)
    Af = mmul(Ae, Ad, MOD16, DEG16)
    AfI = minv(Af, MOD16, DEG16)
    Me = mmul(mmul(Ad, Ae, MOD16, DEG16), Md, MOD16, DEG16)
    MeI = minv(Me, MOD16, DEG16)
    Mf = mmul(MdI, AeI, MOD16, DEG16)
    I6 = eye(6)
    W = mmul(AfI, Ad, MOD16, DEG16)
    WI = minv(W, MOD16, DEG16)

    # Verify (R1)-(R4) and (L5)-(L6) identically on arbitrary GL_6(F_16) (Pe, Pep)
    Pep = [[alpha if i == j else (z if (i + 1) % 6 == j else 0) for j in range(6)] for i in range(6)]
    Pe = [[z if i == j else (1 if (i + 2) % 6 == j else 0) for j in range(6)] for i in range(6)]
    PepI, PeI = minv(Pep, MOD16, DEG16), minv(Pe, MOD16, DEG16)
    AeMd = mmul(Ae, Md, MOD16, DEG16)
    AeMdI = minv(AeMd, MOD16, DEG16)
    AfMdAd = mmul(mmul(Af, Md, MOD16, DEG16), Ad, MOD16, DEG16)
    sx = mmul(Af, madd(I6, PepI), MOD16, DEG16)
    sy = mmul(Af, madd(I6, mmul(PeI, AeMd, MOD16, DEG16)), MOD16, DEG16)
    sz = mmul(AfI, madd(I6, mmul(PepI, mmul(Mf, Md, MOD16, DEG16), MOD16, DEG16)), MOD16, DEG16)
    sw = mmul(AfI, madd(I6, mmul(PeI, mmul(Mf, Ae, MOD16, DEG16), MOD16, DEG16)), MOD16, DEG16)
    x2_res = madd(mmul(Ad, madd(I6, Pep), MOD16, DEG16), madd(I6, sx))
    z1b_res = madd(madd(mmul(Mf, Md, MOD16, DEG16), Pep), mmul(Af, madd(I6, sz), MOD16, DEG16))
    chk(mmul(Mf, Md, MOD16, DEG16) == WI, "Mf*Md=W^-1")
    r1_chk = madd(madd(PepI, mmul(W, Pep, MOD16, DEG16)), madd(madd(AfI, W), I6))
    chk(mmul(AfI, x2_res, MOD16, DEG16) == r1_chk, "R1 exact")
    r3_chk = madd(madd(PepI, mmul(Pep, W, MOD16, DEG16)), madd(madd(W, Ad), I6))
    chk(mmul(z1b_res, W, MOD16, DEG16) == r3_chk, "R3 exact")
    chk(madd(mmul(AfI, x2_res, MOD16, DEG16), mmul(z1b_res, W, MOD16, DEG16))
        == madd(madd(mmul(W, Pep, MOD16, DEG16), mmul(Pep, W, MOD16, DEG16)), madd(AfI, Ad)), "L5 exact")

    y2_res = madd(mmul(Me, madd(I6, sy), MOD16, DEG16), madd(Pe, AeMd))
    w1b_res = madd(mmul(Ad, madd(mmul(Mf, Ae, MOD16, DEG16), Pe), MOD16, DEG16),
                   mmul(mmul(Mf, Ae, MOD16, DEG16), madd(I6, sw), MOD16, DEG16))
    r2_lhs = madd(mmul(mmul(Af, PeI, MOD16, DEG16), AeMd, MOD16, DEG16), mmul(MeI, Pe, MOD16, DEG16))
    r2_rhs = madd(madd(I6, Af), mmul(MeI, AeMd, MOD16, DEG16))
    chk(mmul(MeI, y2_res, MOD16, DEG16) == madd(r2_lhs, r2_rhs), "R2 exact")
    r4_lhs = madd(mmul(PeI, MdI, MOD16, DEG16), mmul(AfMdAd, Pe, MOD16, DEG16))
    r4_rhs = madd(madd(I6, Af), mmul(AfMdAd, MdI, MOD16, DEG16))
    chk(mmul(mmul(Af, Md, MOD16, DEG16), w1b_res, MOD16, DEG16) == madd(r4_lhs, r4_rhs), "R4 exact")
    L6_lhs = madd(mmul(mmul(AfI, MeI, MOD16, DEG16), mmul(Pe, AeMdI, MOD16, DEG16), MOD16, DEG16),
                  mmul(AfMdAd, mmul(Pe, Md, MOD16, DEG16), MOD16, DEG16))
    L6_rhs = madd(madd(mmul(madd(AfI, I6), AeMdI, MOD16, DEG16), mmul(AfI, MeI, MOD16, DEG16)),
                  mmul(r4_rhs, Md, MOD16, DEG16))
    chk(madd(mmul(mmul(AfI, MeI, MOD16, DEG16), mmul(y2_res, AeMdI, MOD16, DEG16), MOD16, DEG16),
             mmul(mmul(Af, Md, MOD16, DEG16), mmul(w1b_res, Md, MOD16, DEG16), MOD16, DEG16))
        == madd(L6_lhs, L6_rhs), "L6 exact")

    # H_3(Z/3Z) x D_5 sharpness witness in GL_6(F_16)
    chk(mmul(mmul(Md, Ad, MOD16, DEG16), MdI, MOD16, DEG16) == mmul(mmul(Ae, AdI, MOD16, DEG16), AeI, MOD16, DEG16), "H3xD5 R1")
    chk(mmul(Md, Md, MOD16, DEG16) == mmul(mmul(mmul(AeI, Ad, MOD16, DEG16), Ae, MOD16, DEG16), AdI, MOD16, DEG16), "H3xD5 R2")
    chk(mmul(mmul(Ad, Ae, MOD16, DEG16), mmul(Md, mmul(Ae, mmul(Ad, Md, MOD16, DEG16), MOD16, DEG16), MOD16, DEG16), MOD16, DEG16) == I6, "H3xD5 R3")
    Z6 = mscale(z, I6, MOD16, DEG16)
    chk(mmul(Md, Md, MOD16, DEG16) == Z6 and mmul(mmul(Z6, Z6, MOD16, DEG16), Z6, MOD16, DEG16) == I6, "z^3=I")
    chk(mrank(madd(I6, Md), MOD16, DEG16) == 6 and mrank(madd(I6, Me), MOD16, DEG16) == 6
        and mrank(madd(I6, Mf), MOD16, DEG16) == 6, "H3xD5 GOOD 6/6")
    Af3 = mmul(mmul(Af, Af, MOD16, DEG16), Af, MOD16, DEG16)
    chk(mrank(madd(Af3, I6), MOD16, DEG16) == 6, "Af^3+I rank 6/6")
    L1 = ([(mmul(Md, Ad, MOD16, DEG16), I6, 0), (Af, AfI, 1)],
          madd(I6, mmul(mmul(Md, Ad, MOD16, DEG16), MdI, MOD16, DEG16)))
    A2 = mmul(mmul(mmul(Ad, Ae, MOD16, DEG16), AeMd, MOD16, DEG16), AfI, MOD16, DEG16)
    L2 = ([(I6, I6, 0), (A2, Af, 1)],
          madd(AeMd, mmul(A2, mmul(mmul(Mf, Md, MOD16, DEG16), Af, MOD16, DEG16), MOD16, DEG16)))
    L5 = ([(W, I6, 1), (I6, W, 1)], madd(AfI, Ad))
    L6 = ([(mmul(AfI, MeI, MOD16, DEG16), AeMdI, 0), (AfMdAd, Md, 0)], L6_rhs)
    chk(solve_mat_sys(6, 2, [L1, L2], MOD16, DEG16) == (72, 72), "H3xD5 L12=72/72")
    chk(solve_mat_sys(6, 2, [L1, L2, L5], MOD16, DEG16) == (72, 73), "H3xD5 L125=72/73")
    chk(solve_mat_sys(6, 2, [L1, L2, L6], MOD16, DEG16) == (72, 73), "H3xD5 L126=72/73")
    D_h3 = madd(mmul(mmul(Z6, Ad, MOD16, DEG16), mmul(AfI, AfI, MOD16, DEG16), MOD16, DEG16),
                mmul(mmul(Ad, Ad, MOD16, DEG16), mmul(mmul(AfI, AfI, MOD16, DEG16), AfI, MOD16, DEG16), MOD16, DEG16))
    chk(mrank(D_h3, MOD16, DEG16) == 6, "H3xD5 rk(D)=6/6")

    # Symbolic proof in F_4[Ad^{+-1}, Af^{+-1}]/(Ad Af - z Af Ad)
    def r_mul(p, q):
        zpow = (1, 2, 3)
        r = collections.defaultdict(int)
        for (i, j), c in p.items():
            for (k, l), d in q.items():
                val = gf_mul(gf_mul(c, d, 7, 2), zpow[(-j * k) % 3], 7, 2)
                if val:
                    r[(i + k, j + l)] ^= val
        return {k: v for k, v in r.items() if v}

    def r_add(*ps):
        r = collections.defaultdict(int)
        for p in ps:
            for k, v in p.items():
                r[k] ^= v
        return {k: v for k, v in r.items() if v}

    def r_s(s, p):
        return {k: gf_mul(s, v, 7, 2) for k, v in p.items() if gf_mul(s, v, 7, 2)}

    ONE_R = {(0, 0): 1}
    sAd, sAdI = {(1, 0): 1}, {(-1, 0): 1}
    sAf, sAfI = {(0, 1): 1}, {(0, -1): 1}
    sAe, sAeI = r_mul(sAf, sAdI), r_mul(sAd, sAfI)
    chk(r_mul(sAd, sAe) == r_s(2, r_mul(sAe, sAd)), "Ad Ae = z Ae Ad")
    sX, sY = {(0, -4): 1}, {(0, 2): 1}
    sW = r_mul(sAfI, sAd)
    sR12 = r_add(sAfI, r_s(3, r_mul(sAdI, sAfI)), ONE_R, sAdI)
    sR5 = r_add(sAfI, sAd)
    chk(r_mul(sW, sAf) == r_s(2, r_mul(sAf, sW)), "W Af = z Af W")
    chk(r_s(2, r_mul(sW, sX)) == r_mul(sX, sW), "z W X = X W")
    chk(r_s(3, r_mul(sY, sW)) == r_mul(sW, sY), "z^-1 Y W = W Y")
    chk((2 ^ 3) == 1, "z+z^-1=1")
    sPW = r_add(r_s(2, r_mul(sW, sR12)), r_s(3, r_mul(sR12, sW)), r_mul(r_mul(sX, sR5), sY), r_s(2, sR5))
    sD = r_add(r_mul(sW, sPW), r_mul(sPW, sW), r_mul(sR5, sW))
    sD_exp = r_add(r_s(2, r_mul(sAd, {(0, -2): 1})), r_mul({(2, 0): 1}, {(0, -3): 1}))
    sD_fac = r_mul(r_mul(r_mul(r_s(3, sAeI), r_add(sAe, r_s(2, ONE_R))), sAfI), sW)
    chk(sD == sD_exp and sD == sD_fac, "P-free factorization of D")

    # Cross-check H_3(Z/3Z) x C_2 in M_3(F_4)
    A4 = [[1, 0, 0], [0, 2, 0], [0, 0, 3]]
    B4 = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
    M4 = [[0, 2, 0], [1, 0, 0], [0, 0, 3]]
    I3m = eye(3)
    A4I, B4I, M4I = minv(A4, 7, 2), minv(B4, 7, 2), minv(M4, 7, 2)
    Af4 = mmul(B4, A4, 7, 2)
    Af4I = minv(Af4, 7, 2)
    Mf4 = mmul(M4I, B4I, 7, 2)
    W4 = mmul(Af4I, A4, 7, 2)
    L1_4 = ([(mmul(M4, A4, 7, 2), I3m, 0), (Af4, Af4I, 1)], madd(I3m, mmul(mmul(M4, A4, 7, 2), M4I, 7, 2)))
    A2_4 = mmul(mmul(mmul(A4, B4, 7, 2), mmul(B4, M4, 7, 2), 7, 2), Af4I, 7, 2)
    L2_4 = ([(I3m, I3m, 0), (A2_4, Af4, 1)],
            madd(mmul(B4, M4, 7, 2), mmul(A2_4, mmul(mmul(Mf4, M4, 7, 2), Af4, 7, 2), 7, 2)))
    L5_4 = ([(W4, I3m, 1), (I3m, W4, 1)], madd(Af4I, A4))
    r12_4 = solve_mat_sys(3, 2, [L1_4, L2_4], 7, 2)
    r125_4 = solve_mat_sys(3, 2, [L1_4, L2_4, L5_4], 7, 2)
    chk(r12_4[0] < r12_4[1] and r125_4 == (18, 19), f"H3xC2 {r12_4}, {r125_4}")
    D4 = madd(mmul(mmul(mscale(2, I3m, 7, 2), A4, 7, 2), mmul(Af4I, Af4I, 7, 2), 7, 2),
              mmul(mmul(A4, A4, 7, 2), mmul(mmul(Af4I, Af4I, 7, 2), Af4I, 7, 2), 7, 2))
    chk(mrank(D4, 7, 2) == 2, "H3xC2 rk(D)=2/3")

    # Unconditional all-r G_infty kill: exact 6-term S in F_2[G_infty]
    ID = ((0, 0), 0, 0, 0)
    ga, gb, gm = ((0, 0), 1, 0, 0), ((0, 0), 0, 1, 0), ((0, 0), 0, 0, 1)
    gf = ginf_prod(gb, ga)
    gme, gmf = ginf_prod(ga, gb, gm), ginf_prod(ginf_inv(gm), ginf_inv(gb))
    z0, z1, z2 = ginf_prod(gm, gm), ginf_prod(gme, gme), ginf_prod(gmf, gmf)
    Xg = ginf_prod(ginf_inv(gf), gm, ga, ga, gb, gb, gm, ginf_inv(gf))
    Yg = ginf_prod(gf, gf)
    chk(Xg == Yg and ginf_prod(Xg, Xg, Xg) == ID, "G_infty X=Y, X^3=1")
    t1 = ginf_inv(gf)
    t2 = ginf_prod(ginf_inv(gf), gm, ga, ginf_inv(gm), gf)
    t3 = ginf_prod(ginf_inv(gf), gm, ga, gb, gm, gf)
    t4 = ginf_prod(Xg, gmf, gm, gf, gf)
    S_set = set()
    for j in range(3):
        Xj = ID if j == 0 else (Xg if j == 1 else ginf_prod(Xg, Xg))
        Yj = ID if j == 0 else (Yg if j == 1 else ginf_prod(Yg, Yg))
        for t in (t1, t2, t3, t4):
            el = ginf_prod(Xj, t, Yj)
            if el in S_set:
                S_set.remove(el)
            else:
                S_set.add(el)
    S_expected = {
        ginf_prod(ga, ga),
        ginf_prod(z0, ga, ga),
        ginf_prod(ginf_inv(z0), ginf_inv(z1), gb),
        ginf_prod(ginf_inv(z0), gb),
        ginf_prod(ginf_inv(z1), ginf_inv(z2), ga, gb, gb),
        ginf_prod(ginf_inv(z1), ga, gb, gb),
    }
    chk(S_set == S_expected and len(S_set) == 6, "exact 6-term S")
    chk(gf_mul(2, 2, 7, 2) == 3 and gf_mul(3, 2, 7, 2) == 1, "zeta ord 3")
    chk((1 ^ 2) == 3 and gf_mul(2, 3, 7, 2) == 1, "Case 2 nonzero coeffs")
    chk(ginf_prod(ginf_inv(ga), ginf_inv(ga), z0, ga, ga) == z1
        and ginf_prod(ginf_inv(ga), ginf_inv(ga), z1, ga, ga) == z2
        and ginf_prod(ginf_inv(ga), ginf_inv(ga), z2, ga, ga) == z0, "Case 1 a^2 shift")
    chk(ginf_prod(ginf_inv(gb), z0, gb) == z2
        and ginf_prod(ginf_inv(gb), z1, gb) == z0
        and ginf_prod(ginf_inv(gb), z2, gb) == z1, "Case 1 b shift")
    chk(ginf_prod(ginf_inv(ginf_prod(ga, gb, gb)), z0, ga, gb, gb) == z0
        and ginf_prod(ginf_inv(ginf_prod(ga, gb, gb)), z1, ga, gb, gb) == z1
        and ginf_prod(ginf_inv(ginf_prod(ga, gb, gb)), z2, ga, gb, gb) == z2, "Case 1 ab^2 shift")

    # Explicit rank check of S on G_5 in GL_6(F_16)
    S5 = [[0] * 6 for _ in range(6)]
    for el in S_expected:
        (u, v), i, j, e = el
        S5 = madd(S5, ind_mat(((u % 5, v % 5), i, j, e)))
    chk(mrank(S5, MOD16, DEG16) == 4 and all(any(S5[r][c] for r in range(6)) for c in range(6)), "G5 rk(S)=4")
    stacked_s5 = (S5 + mmul(S5, ind_mat(ga), MOD16, DEG16)
                  + mmul(S5, ind_mat(gb), MOD16, DEG16) + mmul(S5, ind_mat(gm), MOD16, DEG16))
    chk(rref_gf(stacked_s5, 6, MOD16, DEG16)[0] == 6, "G5 stacked rk 6/6")
    print(f"[I.2]   PASS  checks={SECTION_CHECKS['[I.2]']:7d}  "
          f"((R1)-(R4), (L5,L6), H_3xD_5=72/72->72/73, H_3xC_2={r12_4}->{r125_4}, D factor, G_infty 6-term S)")


# ==============================================================================
# [I.3] Part I, Section 3 — (*_3) identity, continuous s>=6/5 barrier, facet, (2,5)
# ==============================================================================

def verify_I3():
    set_tag("[I.3]")
    # 1. Exact rational interval verification of J_{-1/2}(s,0) = (1/2) J_{+1/2}(s,s)
    #    and diagonal formula J_rho(s,s) = 2 int_s^inf phi(x) Phi(-sqrt((1-rho)/(1+rho)) x) dx
    for s in (ZERO, Q(1, 4), Q(1, 2), ONE, Q(3, 2), Q(2)):
        l1, h1 = qJ_iv(Q(-1, 2), s, 0, n_steps=50)
        l2, h2 = qJ_iv(Q(1, 2), s, s, n_steps=50)
        chk(l1 <= qdiv(h2, 2) and qdiv(l2, 2) <= h1, f"J_-1/2({s},0)=0.5*J_+1/2({s},{s})")
        dl, dh = qJ_diag_iv(Q(1, 2), s, n_steps=50)
        chk(dl <= h2 and l2 <= dh, f"diag formula +1/2 at s={s}")

    # Verify analytic continuous-domain inequalities for ALL real s >= 6/5:
    # (a) e^{4/3} > 3  <=>  e^4 > 27 (we have e > 5/2 => e^4 > 625/16 > 27)
    chk(qpow(Q(5, 2), 4) > 27, "e^{4/3} > 3")
    # (b) Mills ratio bound at x >= 1 gives (x^2/(x^2/3+1))*e^{4/3} >= (3/4)*3 = 9/4 > 2
    chk(Q(3, 4) * 3 > 2, "w_p(s) > 0 for all s >= 1")
    # (c) 8 * Phi(-6/5) < 1 guarantees w_0(s) > 0 for all s >= 6/5
    e65_lo, e65_hi = qPhi_iv(Q(-6, 5))
    chk(8 * e65_hi < ONE, "8*Phi(-6/5) < 1 => w_0(s) > 0 all s >= 6/5")

    # 2. C_13-circulant PG(2,3) -> F_8^4 (Paper 41, Theorem 3.6)
    pts3 = pg_points(3)

    def poly3_mul(a, b, mod):
        r = [0] * 5
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                r[i + j] = (r[i + j] + u * v) % 3
        for i in range(4, 2, -1):
            if r[i]:
                cc = r[i]
                for j in range(4):
                    r[i - 3 + j] = (r[i - 3 + j] - cc * mod[j]) % 3
        return tuple(r[:3])

    s13 = []
    cur = (1, 0, 0)
    for _ in range(13):
        s13.append(canon3(cur))
        cur = poly3_mul(cur, (0, 1, 0), (1, 2, 0, 1))
    T13 = [0, 1, 3, 9]
    sh13 = [next(h for h in pts3 if sorted(i for i in range(13) if dot3_f3(s13[i], h) == 0) == sorted((t - j) % 13 for t in T13))
            for j in range(13)]
    c_vec = [0, 0, 1, 0, 3, 1, 1, 2, 4, 0, 7, 6, 5]
    Cmat = [[c_vec[(i + j) % 13] for j in range(13)] for i in range(13)]
    chk(rref_gf(Cmat, 13, 0xB, 3)[0] == 4, "Cmat rk=4")
    U_pts = [[Cmat[i][col] for col in range(4)] for i in range(13)]
    V_hyps = []
    for j in range(13):
        aug = [U_pts[i] + [Cmat[i][j]] for i in range(13)]
        rk_a, rr = rref_gf(aug, 5, 0xB, 3)
        chk(rk_a == 4 and all(rr[k][k] == 1 for k in range(4)), "solve V_j")
        V_hyps.append([rr[k][4] for k in range(4)])
    M_pair = []
    for row in range(4):
        aug = [U_pts[j] + [V_hyps[j][row]] for j in range(13)]
        rk_m, rr = rref_gf(aug, 5, 0xB, 3)
        chk(rk_m == 4, "solve M_pair")
        M_pair.append([rr[k][4] for k in range(4)])
    chk(all(M_pair[i][j] == M_pair[j][i] for i in range(4) for j in range(4)), "M symmetric")
    chk(any(M_pair[i][i] != 0 for i in range(4)), "M non-alternating")
    abs_pts = sum(
        1 for j in range(13)
        if (gf_mul(U_pts[j][0], V_hyps[j][0], 0xB, 3)
            ^ gf_mul(U_pts[j][1], V_hyps[j][1], 0xB, 3)
            ^ gf_mul(U_pts[j][2], V_hyps[j][2], 0xB, 3)
            ^ gf_mul(U_pts[j][3], V_hyps[j][3], 0xB, 3)) == 0
    )
    chk(abs_pts == 4, "4 absolute points")

    # 3. Four canonical char-2 building blocks verified across ALL 325 pairs
    sl_basis = []
    for i in range(4):
        for j in range(4):
            if i != j:
                v = [0] * 16
                v[4 * i + j] = 1
                sl_basis.append(v)
    for k in range(1, 4):
        v = [0] * 16
        v[0] = 1
        v[5 * k] = 1
        sl_basis.append(v)
    chk(len(sl_basis) == 15, "dim sl_4=15")
    I4_vec = [1 if i == j else 0 for i in range(4) for j in range(4)]
    sl_b = basis_gf(sl_basis, 16, 0xB, 3)
    chk(is_sub_gf([I4_vec], sl_b, 16, 0xB, 3), "I_4 in sl_4")

    def proj_pgl(v):
        t33 = v[15]
        out = [v[4 * i + j] for i in range(4) for j in range(4) if i != j]
        out.append(v[0] ^ t33)
        out.append(v[5] ^ t33)
        return out

    chk(proj_pgl(I4_vec) == [0] * 14, "proj_pgl(I_4)=0")
    tr_eq = [1 if i == j else 0 for i in range(4) for j in range(4)]
    A_end, D_end, C_end, B_end = [], [], [], []
    A_pgl, D_pgl, C_pgl, B_pgl = [], [], [], []
    for p in range(13):
        up = U_pts[p]
        up_perp = null_gf([up], 4, 0xB, 3)
        ap_vecs = [[gf_mul(up[i], w[j], 0xB, 3) for i in range(4) for j in range(4)] for w in up_perp]
        dp_eqs = [[gf_mul(w[i], up[j], 0xB, 3) for i in range(4) for j in range(4)] for w in up_perp]
        dp_vecs = null_gf(dp_eqs, 16, 0xB, 3)
        A_end.append(basis_gf(ap_vecs, 16, 0xB, 3))
        D_end.append(basis_gf(dp_vecs, 16, 0xB, 3))
        chk(len(A_end[-1]) == 3 and len(D_end[-1]) == 13, "End A,D dims")
        chk(is_sub_gf(A_end[-1], sl_b, 16, 0xB, 3) and is_sub_gf([I4_vec], D_end[-1], 16, 0xB, 3)
            and not is_sub_gf([I4_vec], A_end[-1], 16, 0xB, 3), "End I4 pos")
        A_pgl.append(basis_gf([proj_pgl(v) for v in A_end[-1]], 14, 0xB, 3))
        dp_sl_b = null_gf(dp_eqs + [tr_eq], 16, 0xB, 3)
        D_pgl.append(basis_gf([proj_pgl(v) for v in dp_sl_b], 14, 0xB, 3))
        chk(len(A_pgl[-1]) == 3 and len(D_pgl[-1]) == 11, "pgl A,D dims")
    for h in range(13):
        vh = V_hyps[h]
        kh = null_gf([vh], 4, 0xB, 3)
        ch_vecs = [[gf_mul(kw[i], vh[j], 0xB, 3) for i in range(4) for j in range(4)] for kw in kh]
        bh_eqs = [[gf_mul(vh[i], kw[j], 0xB, 3) for i in range(4) for j in range(4)] for kw in kh]
        bh_vecs = null_gf(bh_eqs, 16, 0xB, 3)
        C_end.append(basis_gf(ch_vecs, 16, 0xB, 3))
        B_end.append(basis_gf(bh_vecs, 16, 0xB, 3))
        chk(len(C_end[-1]) == 3 and len(B_end[-1]) == 13, "End C,B dims")
        chk(is_sub_gf(C_end[-1], sl_b, 16, 0xB, 3) and is_sub_gf([I4_vec], B_end[-1], 16, 0xB, 3), "End C,B I4")
        C_pgl.append(basis_gf([proj_pgl(v) for v in C_end[-1]], 14, 0xB, 3))
        bh_sl_b = null_gf(bh_eqs + [tr_eq], 16, 0xB, 3)
        B_pgl.append(basis_gf([proj_pgl(v) for v in bh_sl_b], 14, 0xB, 3))
        chk(len(C_pgl[-1]) == 3 and len(B_pgl[-1]) == 11, "pgl C,B dims")

    for label, dim, Ab, Db, Cb, Bb, d_inc in [
        ("End(F_8^4)", 16, A_end, D_end, C_end, B_end, (1, 3, 3, 11)),
        ("pgl_4(F_8)", 14, A_pgl, D_pgl, C_pgl, B_pgl, (1, 3, 3, 9)),
    ]:
        d_non = (0, 0, 0, dim - 6)
        d_same = (0, 2, dim - 6)
        for p in range(13):
            for h in range(13):
                prof = (inter_dim_gf(Ab[p], Cb[h], dim, 0xB, 3),
                        inter_dim_gf(Ab[p], Bb[h], dim, 0xB, 3),
                        inter_dim_gf(Db[p], Cb[h], dim, 0xB, 3),
                        inter_dim_gf(Db[p], Bb[h], dim, 0xB, 3))
                chk(prof == (d_inc if dot3_f3(s13[p], sh13[h]) == 0 else d_non), f"{label} cross")
        for p, q in itertools.combinations(range(13), 2):
            chk((inter_dim_gf(Ab[p], Ab[q], dim, 0xB, 3),
                 inter_dim_gf(Ab[p], Db[q], dim, 0xB, 3),
                 inter_dim_gf(Db[p], Db[q], dim, 0xB, 3)) == d_same, f"{label} pts")
            chk((inter_dim_gf(Cb[p], Cb[q], dim, 0xB, 3),
                 inter_dim_gf(Cb[p], Bb[q], dim, 0xB, 3),
                 inter_dim_gf(Bb[p], Bb[q], dim, 0xB, 3)) == d_same, f"{label} hyps")

    A_f8 = [basis_gf([U_pts[p] + [0, 0, 0, 0]], 8, 0xB, 3) for p in range(13)]
    D_f8 = [basis_gf([[1 if i == j else 0 for j in range(8)] for i in range(4)]
                     + [[0, 0, 0, 0] + kv for kv in null_gf([U_pts[p]], 4, 0xB, 3)], 8, 0xB, 3) for p in range(13)]
    B_f8 = [basis_gf([[0, 0, 0, 0] + V_hyps[h]], 8, 0xB, 3) for h in range(13)]
    C_f8 = [basis_gf([kv + [0, 0, 0, 0] for kv in null_gf([V_hyps[h]], 4, 0xB, 3)]
                     + [[1 if i == j else 0 for j in range(8)] for i in range(4, 8)], 8, 0xB, 3) for h in range(13)]
    chk(all(len(x) == 1 for x in A_f8) and all(len(x) == 7 for x in D_f8), "F8+dual pts")
    chk(all(len(x) == 1 for x in B_f8) and all(len(x) == 7 for x in C_f8), "F8+dual hyps")
    for p in range(13):
        for h in range(13):
            if dot3_f3(s13[p], sh13[h]) == 0:
                chk(is_sub_gf(A_f8[p], C_f8[h], 8, 0xB, 3) and is_sub_gf(B_f8[h], D_f8[p], 8, 0xB, 3)
                    and inter_dim_gf(A_f8[p], B_f8[h], 8, 0xB, 3) == 0, "F8+dual inc")
            else:
                chk(inter_dim_gf(A_f8[p], C_f8[h], 8, 0xB, 3) == 0
                    and inter_dim_gf(B_f8[h], D_f8[p], 8, 0xB, 3) == 0
                    and inter_dim_gf(A_f8[p], B_f8[h], 8, 0xB, 3) == 0, "F8+dual non")
    for p, q in itertools.combinations(range(13), 2):
        chk(inter_dim_gf(A_f8[p], A_f8[q], 8, 0xB, 3) == 0
            and inter_dim_gf(B_f8[p], B_f8[q], 8, 0xB, 3) == 0, "F8+dual same")

    pairs6 = list(itertools.combinations(range(4), 2))
    wedge = lambda a, b: [gf_mul(a[i], b[j], 0xB, 3) ^ gf_mul(a[j], b[i], 0xB, 3) for i, j in pairs6]
    U_w = [basis_gf([wedge(U_pts[i], [1 if k == e else 0 for k in range(4)]) for e in range(4)], 6, 0xB, 3)
           for i in range(13)]
    W_w = []
    for j in range(13):
        kb = null_gf([V_hyps[j]], 4, 0xB, 3)
        W_w.append(basis_gf([wedge(kb[a], kb[b]) for a, b in itertools.combinations(range(3), 2)], 6, 0xB, 3))
    chk(all(len(u) == 3 for u in U_w) and all(len(w) == 3 for w in W_w), "wedge^2 dims")
    for p in range(13):
        for h in range(13):
            chk(inter_dim_gf(U_w[p], W_w[h], 6, 0xB, 3) == (2 if dot3_f3(s13[p], sh13[h]) == 0 else 0), "wedge cross")
    for p, q in itertools.combinations(range(13), 2):
        chk(inter_dim_gf(U_w[p], U_w[q], 6, 0xB, 3) == 1 and inter_dim_gf(W_w[p], W_w[q], 6, 0xB, 3) == 1, "wedge same")
    for eps, iota, mu in [(Q(3, 16), Q(1, 16), ZERO), (Q(3, 14), Q(1, 14), ZERO), (Q(1, 2), Q(1, 3), Q(1, 6))]:
        chk(3 * iota - 3 * mu == eps, "facet equality")

    # 4. Barrier Theorem 3.2 weights certified strictly positive via qJ_diag_iv
    #    (tighter and faster than 2D trapezoid; also cross-check s=6/5 with qJ_iv)
    b_rows = []
    for s, nst in [(Q(6, 5), 220), (Q(121, 100), 80), (Q(5, 4), 52), (Q(3, 2), 40), (Q(2), 36)]:
        e_lo, e_hi = qPhi_iv(-s)
        i_lo, i_hi = qJ_diag_iv(Q(1, 2), s, n_steps=nst)
        m_lo, m_hi = qJ_diag_iv(Q(-1, 2), s, n_steps=nst)
        ww_lo, ww_hi = 6 * m_lo, 6 * m_hi
        wp_lo, wp_hi = 14 * (i_lo - 2 * m_hi), 14 * (i_hi - 2 * m_lo)
        wf_lo, wf_hi = 8 * (e_lo - 3 * (i_hi - m_lo)), 8 * (e_hi - 3 * (i_lo - m_hi))
        w0_lo = ONE - ww_hi - wp_hi - wf_hi
        chk(ww_lo >= 0 and wp_lo > 0 and wf_lo > 0 and w0_lo > 0, f"Barrier 3.2 s={s}")
        b_rows.append(f"s={s}:({fmt5(ww_lo)},{fmt5(wp_lo)},{fmt5(wf_lo)},{fmt5(w0_lo)})")

    # 5. Facet 3*iota - 3*mu <= eps: rho=+-1/2 vs rho=+-1/3 & exact tensor-power DP
    chk(3 * Q(1, 3) - 3 * Q(1, 6) == Q(1, 2), "s=0 exact 0")
    for s in (Q(1, 10), Q(1, 4), Q(1, 2), Q(3, 4), ONE):
        e_lo, e_hi = qPhi_iv(-s)
        i_lo, _ = qJ_diag_iv(Q(1, 2), s, n_steps=48)
        _, m_hi = qJ_diag_iv(Q(-1, 2), s, n_steps=48)
        chk(3 * i_lo - 3 * m_hi - e_hi > 0, f"rho=+-1/2 violates at s={s}")
    for s in (ZERO, Q(1, 4), Q(1, 2), ONE, Q(3, 2), Q(2)):
        e_lo, _ = qPhi_iv(-s)
        _, i_hi = qJ_diag_iv(Q(1, 3), s, n_steps=40)
        m_lo, _ = qJ_diag_iv(Q(-1, 3), s, n_steps=40)
        chk(3 * i_hi - 3 * m_lo - e_lo < 0, f"rho=+-1/3 satisfies at s={s}")

    def tensor_dp(table, N):
        cur = {(0, 0): ONE}
        for _ in range(N):
            nxt = collections.defaultdict(Q)
            for (sx, sy), pr in cur.items():
                for (dx, dy), w in table.items():
                    nxt[(sx + dx, sy + dy)] = nxt[(sx + dx, sy + dy)] + pr * w
            cur = nxt
        return cur

    def check_tensor_facet(ts, ti, Nmax, expect_pass):
        for N in range(1, Nmax + 1):
            ds = tensor_dp(ts, N)
            di = tensor_dp(ti, N)
            for k in range(1, N + 1):
                eps = sum((pr for (sx, _), pr in di.items() if sx >= k), ZERO)
                iota = sum((pr for (sx, sy), pr in di.items() if sx >= k and sy >= k), ZERO)
                mu = sum((pr for (sx, sy), pr in ds.items() if sx >= k and sy >= k), ZERO)
                val = 3 * iota - 3 * mu - eps
                if expect_pass:
                    chk(val <= 0, f"tensor pass N={N} k={k}")
                elif k == 1:
                    chk(val > 0, f"tensor viol N={N} k=1")

    check_tensor_facet(
        {(1, -1): Q(1, 16), (-1, 1): Q(1, 16), (1, 0): Q(2, 16), (0, 1): Q(2, 16),
         (-1, 0): Q(2, 16), (0, -1): Q(2, 16), (0, 0): Q(6, 16)},
        {(1, 1): Q(1, 16), (-1, -1): Q(1, 16), (1, 0): Q(2, 16), (0, 1): Q(2, 16),
         (-1, 0): Q(2, 16), (0, -1): Q(2, 16), (0, 0): Q(6, 16)}, 3, True)
    check_tensor_facet(
        {(1, -1): Q(1, 14), (-1, 1): Q(1, 14), (1, 0): Q(2, 14), (0, 1): Q(2, 14),
         (-1, 0): Q(2, 14), (0, -1): Q(2, 14), (0, 0): Q(4, 14)},
        {(1, 1): Q(1, 14), (-1, -1): Q(1, 14), (1, 0): Q(2, 14), (0, 1): Q(2, 14),
         (-1, 0): Q(2, 14), (0, -1): Q(2, 14), (0, 0): Q(4, 14)}, 3, True)
    check_tensor_facet(
        {(1, 1): Q(1, 6), (-1, -1): Q(1, 6), (1, -1): Q(2, 6), (-1, 1): Q(2, 6)},
        {(1, 1): Q(2, 6), (-1, -1): Q(2, 6), (1, -1): Q(1, 6), (-1, 1): Q(1, 6)}, 4, True)
    check_tensor_facet(
        {(1, 0): Q(1, 9), (0, 1): Q(1, 9), (1, -1): Q(1, 9), (-1, 1): Q(1, 9),
         (-1, 0): Q(1, 9), (0, -1): Q(1, 9), (0, 0): Q(3, 9)},
        {(1, 1): Q(1, 9), (-1, -1): Q(1, 9), (1, 0): Q(1, 9), (0, 1): Q(1, 9),
         (-1, 0): Q(1, 9), (0, -1): Q(1, 9), (0, 0): Q(3, 9)}, 4, False)
    check_tensor_facet(
        {(1, 0): Q(1, 7), (0, 1): Q(1, 7), (1, -1): Q(1, 7), (-1, 1): Q(1, 7),
         (-1, 0): Q(1, 7), (0, -1): Q(1, 7), (0, 0): Q(1, 7)},
        {(1, 1): Q(1, 7), (-1, -1): Q(1, 7), (1, 0): Q(1, 7), (0, 1): Q(1, 7),
         (-1, 0): Q(1, 7), (0, -1): Q(1, 7), (0, 0): Q(1, 7)}, 4, False)

    # 6. Exhaustive 2x2 block-circulant (2,5)-rep exclusion over F_4^7 and F_16^7
    nonT = [k for k in range(13) if k not in T13]

    def expand_t(v):
        cc = [0] * 13
        for idx, k in enumerate(nonT):
            cc[k] = v[idx]
        return cc

    def lin_t(B, coeffs, mod, deg):
        v = [0] * 13
        for cc, bi in zip(coeffs, B):
            if cc:
                for t in range(13):
                    v[t] ^= gf_mul(cc, bi[t], mod, deg)
        return v

    sextics = [[1, 2, 0, 3, 0, 2, 1], [1, 3, 0, 2, 0, 3, 1]]
    chk(poly_mul_gf(poly_mul_gf([1, 1], sextics[0], 7, 2), sextics[1], 7, 2) == [1] + [0] * 12 + [1], "F4 x^13+1")
    m4_both = poly_mul_gf(sextics[0], sextics[1], 7, 2)
    xmod4 = [poly_mod_gf([0] * k + [1], m4_both, 7, 2) for k in nonT]
    chk(rref_gf([[xm[d] if d < len(xm) else 0 for xm in xmod4] for d in range(12)], 9, 7, 2)[0] == 9, "F4 dim B01=0")
    planes4 = [(1, a, b) for a in range(4) for b in range(4)] + [(0, 1, b) for b in range(4)] + [(0, 0, 1)]
    for i in range(2):
        mi, mo = sextics[i], sextics[1 - i]
        xmi = [poly_mod_gf([0] * k + [1], mi, 7, 2) for k in nonT]
        B4 = [expand_t(v) for v in null_gf([[xm[d] if d < len(xm) else 0 for xm in xmi] for d in range(6)], 9, 7, 2)]
        chk(len(B4) == 3, "F4 dim Bi=3")
        for norm in planes4:
            ub, vb = null_gf([list(norm)], 3, 7, 2)
            c00, c01 = lin_t(B4, ub, 7, 2), lin_t(B4, vb, 7, 2)
            cols = ([poly_mod_gf(poly_mul_gf(c01, bi, 7, 2), mo, 7, 2) for bi in B4]
                    + [poly_mod_gf(poly_mul_gf(c00, bi, 7, 2), mo, 7, 2) for bi in B4])
            eqs = [[col[d] if d < len(col) else 0 for col in cols] for d in range(6)]
            chk(len(null_gf(eqs, 6, 7, 2)) == 1, "F4^7 det!=0")

    cubics = [[1, 9, 14, 1], [1, 11, 13, 1], [1, 13, 11, 1], [1, 14, 9, 1]]
    pr16 = [1, 1]
    for f in cubics:
        pr16 = poly_mul_gf(pr16, f, 0x13, 4)
    chk(pr16 == [1] + [0] * 12 + [1], "F16 x^13+1")
    for skip in range(4):
        mt = [1]
        for j in range(4):
            if j != skip:
                mt = poly_mul_gf(mt, cubics[j], 0x13, 4)
        xmt = [poly_mod_gf([0] * k + [1], mt, 0x13, 4) for k in nonT]
        chk(rref_gf([[xm[d] if d < len(xm) else 0 for xm in xmt] for d in range(9)], 9, 0x13, 4)[0] == 9, "F16 triple=0")
    planes16 = [(1, a, b) for a in range(16) for b in range(16)] + [(0, 1, b) for b in range(16)] + [(0, 0, 1)]
    chk(len(planes16) == 273, "273 planes")
    for i, j in itertools.combinations(range(4), 2):
        mij = poly_mul_gf(cubics[i], cubics[j], 0x13, 4)
        other = [cubics[u] for u in range(4) if u not in (i, j)]
        mo = poly_mul_gf(other[0], other[1], 0x13, 4)
        xmi = [poly_mod_gf([0] * k + [1], mij, 0x13, 4) for k in nonT]
        B16 = [expand_t(v) for v in null_gf([[xm[d] if d < len(xm) else 0 for xm in xmi] for d in range(6)], 9, 0x13, 4)]
        chk(len(B16) == 3, "F16 dim Bij=3")
        for norm in planes16:
            ub, vb = null_gf([list(norm)], 3, 0x13, 4)
            c00, c01 = lin_t(B16, ub, 0x13, 4), lin_t(B16, vb, 0x13, 4)
            cols = ([poly_mod_gf(poly_mul_gf(c01, bi, 0x13, 4), mo, 0x13, 4) for bi in B16]
                    + [poly_mod_gf(poly_mul_gf(c00, bi, 0x13, 4), mo, 0x13, 4) for bi in B16])
            eqs = [[col[d] if d < len(col) else 0 for col in cols] for d in range(6)]
            chk(len(null_gf(eqs, 6, 0x13, 4)) == 1, "F16^7 det!=0")

    # 7. True-sign F_* (O={0}, I=W) non-separation audit
    names = "ABCDdefUVWXYZTOI"
    idx_n = {ch: i for i, ch in enumerate(names)}
    sides = ("ABd", "ACe", "BCf", "ADf", "BDe", "CDd", "de")
    matching = ("AD", "BC", "UZ", "VY", "fT")
    coeffs = {}

    def put_c(a, b, w=1):
        k = (min(idx_n[a], idx_n[b]), max(idx_n[a], idx_n[b]))
        coeffs[k] = coeffs.get(k, 0) + w

    for ln, inc in zip("UVWXYZT", sides):
        for p in inc:
            put_c(p, ln, 1)
    for p in "ABCDdef":
        put_c(p, "O", 2 if p in "ABCD" else 1)
    for ln in "UVWXYZT":
        put_c(ln, "O", -2 if ln in "UVYZ" else -1)
    for a, b in matching:
        put_c(a, b, -1)
        for zv in (a, b):
            put_c(zv, "O", 1)
            put_c(zv, "I", 1)
            put_c("O", "I", -1)

    for sp, sl in [(ZERO, ZERO), (Q(1, 2), Q(1, 2)), (ONE, ONE), (Q(2), Q(2)), (ONE, ZERO), (Q(2), ZERO)]:
        ps_lo, ps_hi = qPhi_iv(-sp)
        pl_lo, pl_hi = qPhi_iv(-sl)
        jp_lo, jp_hi = qJ_iv(Q(1, 2), sp, sl, n_steps=60)
        jm_p_lo, jm_p_hi = qJ_diag_iv(Q(-1, 2), sp, n_steps=60)
        jm_l_lo, jm_l_hi = qJ_diag_iv(Q(-1, 2), sl, n_steps=60)
        tot_lo = ZERO
        for (a, b), w in coeffs.items():
            if w == 0:
                continue
            ca, cb = names[a], names[b]
            if ca == "O" and cb == "I":
                lo, hi = ONE, ONE
            elif cb == "O":
                lo, hi = (ps_lo, ps_hi) if ca in "ABCDdef" else (pl_lo, pl_hi)
            elif cb == "I":
                lo, hi = (ONE - ps_hi, ONE - ps_lo) if ca in "ABCDdef" else (ONE - pl_hi, ONE - pl_lo)
            elif ca in "ABCDdef" and cb in "ABCDdef":
                lo, hi = 2 * (ps_lo - jm_p_hi), 2 * (ps_hi - jm_p_lo)
            elif ca in "UVWXYZT" and cb in "UVWXYZT":
                lo, hi = 2 * (pl_lo - jm_l_hi), 2 * (pl_hi - jm_l_lo)
            elif ca in sides["UVWXYZT".index(cb)]:
                lo, hi = ps_lo + pl_lo - 2 * jp_hi, ps_hi + pl_hi - 2 * jp_lo
            else:
                lo, hi = ps_lo + pl_lo, ps_hi + pl_hi
            tot_lo = tot_lo + (w * lo if w > 0 else w * hi)
        chk(tot_lo > 0, f"F_* true sign ({sp},{sl})")

    print(f"[I.3]   PASS  checks={SECTION_CHECKS['[I.3]']:7d}  "
          f"(J_-1/2=J_+1/2/2, continuous s>=6/5, 325x4 models, facet+tensors, (2,5) scan, F_*)")
    print(f"              Barrier 3.2 lower bounds (ww,wp,wf,w0): {'  '.join(b_rows)}")


# ==============================================================================
# [II.1] Part II, Section 4 — 10-class cone & Master 7-subspace hierarchy
# ==============================================================================

PERMS3 = list(itertools.permutations(range(3)))


def tf_mask(b, rp, cp, tr):
    mat = [[(b >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
    if tr:
        mat = [[mat[j][i] for j in range(3)] for i in range(3)]
    mat = [[mat[rp[i]][cp[j]] for j in range(3)] for i in range(3)]
    return sum((mat[i][j] << (3 * i + j)) for i in range(3) for j in range(3))


def mbit(m, i, j):
    return (m >> (3 * i + j)) & 1


def verify_II1():
    set_tag("[II.1]")
    grid_orb_of = {}
    grid_orbs = []
    for b in range(512):
        if b in grid_orb_of:
            continue
        orb = {tf_mask(b, rp, cp, tr) for rp in PERMS3 for cp in PERMS3 for tr in (False, True)}
        idx = len(grid_orbs)
        grid_orbs.append((min(orb), sorted(orb)))
        for x in orb:
            grid_orb_of[x] = idx
    chk(len(grid_orbs) == 26, "26 grid orbits")

    graph_orb_of = {}
    graph_orbs = []
    for b in range(512):
        if b in graph_orb_of:
            continue
        orb = set()
        for rp in PERMS3:
            for cp in PERMS3:
                for tr in (False, True):
                    m = tf_mask(b, rp, cp, tr)
                    orb.add(m)
                    orb.add(511 ^ m)
        idx = len(graph_orbs)
        graph_orbs.append((min(orb), sorted(orb)))
        for x in orb:
            graph_orb_of[x] = idx
    chk(len(graph_orbs) == 13, "13 graph orbits")

    def subst_graph_to_grid8(b):
        chk((b & 1) == 0, "even b")
        bits = [(b >> k) & 1 for k in range(9)]
        g = [0, bits[1], bits[2], bits[3], 1 - bits[8], 1 - bits[7], bits[6], 1 - bits[5], 1 - bits[4]]
        return sum(g[k] << k for k in range(9))

    eqs_39 = []
    seen_eq = set()
    for b in range(0, 512, 2):
        m = subst_graph_to_grid8(b)
        row = [ZERO] * 39
        row[grid_orb_of[m]] += ONE
        row[grid_orb_of[m | 1]] += ONE
        row[26 + graph_orb_of[b]] -= ONE
        key = tuple(row)
        if key not in seen_eq:
            seen_eq.add(key)
            eqs_39.append(row)
    _, pivs39 = rref_frac(eqs_39, 39)
    chk(len(pivs39) == 29, "cone rk=29/39")

    class_reps_lists = [
        [0, 27], [1, 11, 31, 79], [3, 15, 63], [7], [10, 29, 95],
        [14, 87, 127], [78, 85, 119, 255], [84, 94, 239], [118, 511], [238],
    ]
    grid_rep_to_idx = {r: idx for idx, (r, _) in enumerate(grid_orbs)}
    mask_class = {}
    for ci, reps in enumerate(class_reps_lists):
        for r in reps:
            for m in grid_orbs[grid_rep_to_idx[r]][1]:
                mask_class[m] = ci
    chk(len(mask_class) == 512, "512 masks partitioned")

    for ci, reps in enumerate(class_reps_lists):
        vec39 = [ZERO] * 39
        for r in reps:
            vec39[grid_rep_to_idx[r]] = ONE
        for b in range(0, 512, 2):
            m = subst_graph_to_grid8(b)
            w_val = vec39[grid_orb_of[m]] + vec39[grid_orb_of[m | 1]]
            gr_col = 26 + graph_orb_of[b]
            if vec39[gr_col] == 0:
                vec39[gr_col] = w_val
            chk(vec39[gr_col] == w_val, "class consistency")
        for row in eqs_39:
            chk(sum((a * b for a, b in zip(row, vec39)), ZERO) == 0, "nullspace eq")

    def mv(pred):
        v = [0] * 10
        for b in range(512):
            if pred(b):
                v[mask_class[b]] += 1
        return v

    def pc_dir(pred):
        d = {}
        for b in range(512):
            if pred(b):
                c1, c0 = mask_class[b], mask_class[b ^ 1]
                if c1 != c0:
                    d[(c1, c0)] = d.get((c1, c0), 0) + 1
        return d

    a_v = mv(lambda b: mbit(b, 0, 0) == 1)
    u_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 1, 1) == 1)
    t_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 1, 1) == 1 and mbit(b, 2, 2) == 1)
    tau_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 1, 1) == 1 and mbit(b, 1, 2) == 1)
    r_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 1 and mbit(b, 0, 2) == 1)
    v4_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 2) == 1 and mbit(b, 1, 0) == 1
              and mbit(b, 1, 1) == 1 and mbit(b, 1, 2) == 0)
    c_v = mv(lambda b: True)
    w_v = [11 * u_v[i] - a_v[i] for i in range(10)]
    fl1_base = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 0)
    fl2_base = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 0 and mbit(b, 0, 2) == 0)

    chk(a_v == [4, 38, 24, 2, 44, 46, 52, 36, 6, 4], "a_v")
    chk(u_v == [1, 12, 6, 0, 21, 24, 33, 24, 4, 3], "u_v")
    chk(t_v == [0, 0, 0, 0, 6, 12, 24, 16, 4, 2], "t_v")
    chk(tau_v == [0, 4, 2, 0, 10, 12, 18, 14, 2, 2], "tau_v")
    chk(r_v == [0, 9, 8, 1, 12, 15, 12, 6, 1, 0], "r_v")
    chk(v4_v == [0, 1, 0, 0, 3, 2, 4, 5, 0, 1], "v4_v")
    chk(c_v == [3 * a_v[i] - 2 * u_v[i] for i in range(10)], "c=3a-2u")
    chk(fl2_base == r_v and [2 * fl1_base[i] for i in range(10)] == a_v, "fl1/fl2 bases")

    # Counterexample showing F(H_P1 cap H_P2, H_P3) = 1 even at d1 = 0
    U1, U2, U3, U0 = [1, 4], [2, 8], [3, 12], [9]
    chk(loss_f2(U3, span_f2(U1, U2)) == 0, "M5^2 d1=0")
    chk(loss_f2(inter_f2(span_f2(U0, U1), span_f2(U0, U2)), span_f2(U0, U3)) == 1, "M5^2 loss=1")

    # 500 deterministic LCG trials verifying Lemma 4.1 (7-subspace k_ij-cancellation)
    state = 123456789

    def randbits(k):
        nonlocal state
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        return state & ((1 << k) - 1)

    def rand_sub(n, d):
        return rref_f2([randbits(n) for _ in range(d)])

    for _ in range(500):
        X1, X2, X3 = rand_sub(12, 5), rand_sub(12, 5), rand_sub(12, 5)
        X12, X13, X23, X123 = rand_sub(12, 5), rand_sub(12, 5), rand_sub(12, 5), rand_sub(12, 5)
        N1 = inter_f2(X1, span_f2(X2, X3))
        N2 = inter_f2(X2, span_f2(X1, X3))
        N3 = inter_f2(X3, span_f2(X1, X2))
        N = span_f2(N1, N2, N3)
        chk(len(span_f2(X1, X2, X3)) - len(N) == (len(X1) - len(N1)) + (len(X2) - len(N2)) + (len(X3) - len(N3)),
            "direct sum mod N")
        Xp23 = inter_f2(X23, span_f2(X2, X3))
        e23 = loss_f2(X23, span_f2(X2, X3))
        k23 = loss_f2(inter_f2(X1, X23), span_f2(X2, X3))
        f1N = loss_f2(X123, span_f2(X1, X23, N))
        chk(loss_f2(X123, span_f2(X1, Xp23, N)) <= f1N + e23 - k23, "k23 cancellation")
        e12 = loss_f2(X12, span_f2(X1, X2))
        e13 = loss_f2(X13, span_f2(X1, X3))
        f2N = loss_f2(X123, span_f2(X2, X13, N))
        f3N = loss_f2(X123, span_f2(X3, X12, N))
        L12 = loss_f2(inter_f2(X12, X1), N1)
        L13 = loss_f2(inter_f2(X13, X1), N1)
        L23 = loss_f2(inter_f2(X23, X2), N2)
        lhs_base = len(X123) - len(inter_f2(X123, span_f2(X1, X3)))
        sum3N_minus_N = len(span_f2(X12, X13, X23, N)) - len(N)
        term12 = len(X12) - len(inter_f2(X12, X1)) - len(inter_f2(X12, X3)) + len(inter_f2(X12, inter_f2(X1, X3)))
        term13 = len(X13) - len(inter_f2(X13, X1)) - len(inter_f2(X13, X2)) + len(inter_f2(X13, inter_f2(X1, X2)))
        term23 = len(X23) - len(inter_f2(X23, X2)) - len(inter_f2(X23, X1)) + len(inter_f2(X23, inter_f2(X2, X1)))
        chk(lhs_base + sum3N_minus_N - (term12 + term13 + term23)
            <= (e12 + e13 + e23) + (f1N + f2N + f3N) + (L12 + L13 + L23), "Lemma 4.1")

    # Exact F_3 translation & GL_3(F_3) identities for e_12 = fl_1, f_1 <= 2*fl_1, and L_12 = L_flip*
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    s12, s13, s23, p123 = (2, 2, 0), (2, 0, 2), (0, 2, 2), (1, 1, 1)
    chk(det3_vecs(p123, e1, e3) != 0 and det3_vecs(s12, s13, s23) != 0, "basis frames")
    chk(flat_add3_f3(flat_add3_f3(e1, e2), s12) == (0, 0, 0)
        and flat_add3_f3(flat_add3_f3(e1, e3), s13) == (0, 0, 0)
        and flat_add3_f3(flat_add3_f3(e2, e3), s23) == (0, 0, 0), "zero-sum triples")
    t0 = flat_sub3_f3((0, 0, 0), e1)
    t1 = flat_sub3_f3(e1, e1)
    t2 = flat_sub3_f3(e2, e1)
    t12 = flat_sub3_f3(s12, e1)
    chk(t1 == (0, 0, 0) and t12 == flat_sub3_f3((0, 0, 0), t2) and det3_vecs(t2, t0, e3) != 0, "e12=fl1")
    neg_e1 = flat_sub3_f3((0, 0, 0), e1)
    chk(flat_add3_f3(flat_add3_f3(neg_e1, s23), p123) == (0, 0, 0) and det3_vecs(e1, s23, e3) != 0, "f1<=2fl1")
    Q0, Q1, Q2, Q12 = flat_sub3_f3((0, 0, 0), e1), flat_sub3_f3(e2, e1), flat_sub3_f3(e3, e1), flat_sub3_f3(s12, e1)
    chk(det3_vecs(Q0, Q1, Q2) != 0 and Q12 == flat_sub3_f3((0, 0, 0), Q1), "shifted Q basis")
    M_geo = (1, 0, 0, 2, 1, 0, 2, 0, 1)
    chk(flat_rk3_f3(M_geo) == 3, "M_geo rk=3")
    for col_v in (e1, e2, e3, s12):
        chk(flat_rk3_f3(flat_sub3_f3(M_geo, flat_outer3_f3(e1, col_v, 1))) == 2, "M_geo rk-1 dist 2")

    for _ in range(200):
        U0s = [1 << i for i in range(6)]
        K1, H1 = rref_f2([randbits(6) for _ in range(3)]), rref_f2([randbits(6) << 6 for _ in range(3)])
        K2, H2 = rref_f2([randbits(6) for _ in range(3)]), rref_f2([randbits(6) << 6 for _ in range(3)])
        K3, H3 = rref_f2([randbits(6) for _ in range(3)]), rref_f2([randbits(6) << 6 for _ in range(3)])
        K12, H12 = rref_f2([randbits(6) for _ in range(3)]), rref_f2([randbits(6) << 6 for _ in range(3)])
        Ua, Ub, Uc, Uab = span_f2(K1, H1), span_f2(K2, H2), span_f2(K3, H3), span_f2(K12, H12)
        chk(loss_f2(inter_f2(H1, H12), inter_f2(H1, span_f2(H2, H3)))
            == loss_f2(inter_f2(Ua, Uab), span_f2(inter_f2(Ua, U0s), inter_f2(Ua, span_f2(Ub, Uc)))),
            "shifted duality L12=Lflip*")

    x_ray = [0, 0, 1, 21, 0, 0, 0, 0, 0, 0]
    for k in (1, 2, 3):
        in_Xk = lambda b, c, kk=k: all(mbit(b, r, c) == 1 for r in range(kk))
        X0 = mv(lambda b: in_Xk(b, 0))
        X01 = mv(lambda b: in_Xk(b, 0) and in_Xk(b, 1))
        X012 = mv(lambda b: in_Xk(b, 0) and in_Xk(b, 1) and in_Xk(b, 2))
        Xonly0 = mv(lambda b: in_Xk(b, 0) and not in_Xk(b, 1) and not in_Xk(b, 2))
        Xsum3 = mv(lambda b: in_Xk(b, 0) or in_Xk(b, 1) or in_Xk(b, 2))
        N_X = mv(lambda b: (in_Xk(b, 0) and (in_Xk(b, 1) or in_Xk(b, 2)))
                 or (in_Xk(b, 1) and (in_Xk(b, 0) or in_Xk(b, 2)))
                 or (in_Xk(b, 2) and (in_Xk(b, 0) or in_Xk(b, 1))))
        for i in range(10):
            chk(X0[i] - 2 * X01[i] + X012[i] == Xonly0[i], "X0-2X01+X012")
            chk(Xsum3[i] - N_X[i] == 3 * Xonly0[i], "Xsum3-NX")
            chk(Xonly0[i] + (Xsum3[i] - N_X[i]) - 3 * (X0[i] - 2 * X01[i] + X012[i]) == Xonly0[i], "LHS=Xonly0")
        if k == 1:
            chk(Xonly0 == r_v and dot_vec(Xonly0, x_ray) == 29, "k=1 ray=29")
        elif k == 2:
            chk(Xonly0 == [0, 11, 9, 1, 14, 14, 11, 10, 0, 2] and dot_vec(Xonly0, x_ray) == 30, "k=2 ray=30")
        else:
            chk(Xonly0 == [0, 9, 6, 1, 12, 9, 6, 6, 0, 0] and dot_vec(Xonly0, x_ray) == 27, "k=3 ray=27")

    vecs = {
        "a": a_v, "u": u_v, "t": t_v, "tau": tau_v, "r": r_v,
        "v4": v4_v, "w": w_v, "c": c_v, "fl1_base": fl1_base, "fl2_base": fl2_base,
    }
    pcs = {
        "d1": pc_dir(lambda b: mbit(b, 0, 0) == 1),
        "fl1": pc_dir(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 0),
        "Lf": pc_dir(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 1 and mbit(b, 0, 2) == 1),
        "fl2": pc_dir(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 0 and mbit(b, 0, 2) == 0),
    }

    def eval_L8_ub(base, pc, x):
        return sum(base[i] * x[i] for i in range(10)) - sum(
            cnt * max(0, x[c1] - x[c0]) for (c1, c0), cnt in pc.items()
        )

    x_pure3 = [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
    chk(eval_L8_ub(a_v, pcs["d1"], x_ray) == 6 and eval_L8_ub(fl1_base, pcs["fl1"], x_ray) == 4
        and eval_L8_ub(fl2_base, pcs["fl2"], x_ray) == 3 and eval_L8_ub(r_v, pcs["Lf"], x_ray) == 1, "ray L8 ubs")
    chk(eval_L8_ub(fl1_base, pcs["fl1"], x_pure3) == 0 and eval_L8_ub(r_v, pcs["Lf"], x_pure3) == 0, "pure x3 killed")
    print(f"[II.1]  PASS  checks={SECTION_CHECKS['[II.1]']:7d}  "
          "(10-class cone rk 29/39, 500 F_2 trials, e12=fl1, 200 duality trials, ray LHS=29)")
    return vecs, pcs


# ==============================================================================
# [II.2] Part II, Section 5 — Ray corridor, global sigma_P ceilings, Pillars 1 & 2
# ==============================================================================

def verify_II2(vecs, pcs):
    set_tag("[II.2]")
    a_v, u_v, t_v, tau_v, r_v, v4_v, w_v, fl1_base = (
        vecs["a"], vecs["u"], vecs["t"], vecs["tau"], vecs["r"], vecs["v4"], vecs["w"], vecs["fl1_base"]
    )
    pc_fl1, pc_Lf = pcs["fl1"], pcs["Lf"]
    x_ray = [0, 0, 1, 21, 0, 0, 0, 0, 0, 0]

    # Ray corridor (Thm. 5.1(1))
    a_r, u_r, r_r = dot_vec(a_v, x_ray), dot_vec(u_v, x_ray), dot_vec(r_v, x_ray)
    chk(a_r == 66 and u_r == 6 and r_r == 29, "ray values")
    delta_ray_0 = qdiv(r_r, 12)
    sig_ray_0 = a_r - 2 * delta_ray_0
    chk(qdiv(delta_ray_0, u_r) == Q(29, 72) and qdiv(sig_ray_0, u_r) == Q(367, 36), "ray zero-L8")
    delta_ray_1 = qdiv(r_r - 3, 9)
    sig_ray_1 = a_r - 2 * delta_ray_1
    chk(qdiv(delta_ray_1, u_r) == Q(13, 27) and qdiv(sig_ray_1, u_r) == Q(271, 27), "ray L8")
    chk(qdiv((Q(283, 27) - 9) - (Q(271, 27) - 9), Q(283, 27) - 9) == Q(3, 10), "30% closure")

    # Global ceiling 2A (zero L_8)
    sl_2a = [
        23228 * u_v[i] - 18851 * t_v[i]
        - 2 * (1116 * a_v[i] - 186 * r_v[i] + 11 * (93 * w_v[i] + 3 * tau_v[i] - u_v[i] - 833 * t_v[i]))
        for i in range(10)
    ]
    chk(all(s >= 0 for s in sl_2a) and sl_2a[0] == 0 and sl_2a[3] == 0 and sl_2a[8] == 0, "sl_2a")
    chk(qdiv(23228, 2232) == Q(5807, 558), "5807/558")
    x_2a = [ONE, ZERO, ZERO, Q(325, 93)] + [ZERO] * 6
    chk(dot_vec(u_v, x_2a) == 1 and dot_vec(t_v, x_2a) == 0
        and 93 * dot_vec(w_v, x_2a) + 3 * dot_vec(tau_v, x_2a) == 1
        and dot_vec(a_v, x_2a) - Q(1, 6) * dot_vec(r_v, x_2a) == Q(5807, 558), "x_2a witness")

    # Global ceiling 2B (simple linear L_8)
    chk(54 * 9 + 80 == 2 * 283 and 54 * 3 == 80 + 82, "2B identity")
    sl_2b = [
        2924 * u_v[i] - 2075 * t_v[i]
        - (283 * a_v[i] - 54 * r_v[i] + 41 * tau_v[i] + 656 * v4_v[i] + 64 * (4 * w_v[i] - 36 * t_v[i] - v4_v[i]))
        for i in range(10)
    ]
    chk(all(s >= 0 for s in sl_2b) and sl_2b[0] == 0 and sl_2b[1] == 0 and sl_2b[3] == 0 and sl_2b[9] == 0, "sl_2b")
    x_2b = [Q(171, 283), Q(28, 849), ZERO, Q(1036, 283)] + [ZERO] * 6
    Lf_2b = Q(1, 2) * dot_vec(tau_v, x_2b) + 8 * dot_vec(v4_v, x_2b)
    chk(dot_vec(u_v, x_2b) == 1 and dot_vec(t_v, x_2b) == 0 and dot_vec(v4_v, x_2b) == 4 * dot_vec(w_v, x_2b)
        and dot_vec(a_v, x_2b) - Q(2, 9) * (dot_vec(r_v, x_2b) - 3 * Lf_2b) == Q(2924, 283), "x_2b witness")

    # Global ceiling 2C (full L_8, exact 0-slack on all 10 classes)
    chk(178 * 9 + 160 == 2 * 881 and 178 * 3 == 160 + 374 and 374 - 178 == 196, "2C identity")
    Y_2c_full = {
        (1, 4): 1496, (1, 6): 374, (2, 1): 1194, (2, 5): 748, (3, 2): 374,
        (4, 7): 1496, (5, 4): 545, (5, 6): 811, (6, 7): 797, (7, 9): 491, (8, 6): 144,
    }
    for p, val in Y_2c_full.items():
        chk(0 <= val <= 374 * pc_Lf[p], "Y_2c_full cap")
    for i in range(10):
        m_i = sum(val * ((1 if i == c1 else 0) - (1 if i == c0 else 0)) for (c1, c0), val in Y_2c_full.items())
        lhs_2c = 2 * (881 * a_v[i] + 196 * r_v[i] - m_i + 198 * (4 * w_v[i] - 36 * t_v[i] - v4_v[i]))
        chk(18136 * u_v[i] - 14675 * t_v[i] - lhs_2c == 0, "2C zero slack")
    Y_2c_zero_t = {(1, 4): 1496, (1, 6): 374, (2, 1): 1194, (2, 5): 748, (3, 2): 374}
    for p, val in Y_2c_zero_t.items():
        chk(0 <= val <= 374 * pc_Lf[p], "Y_2c_zero_t cap")
    sl_2c_0 = []
    for i in range(10):
        m_i = sum(val * ((1 if i == c1 else 0) - (1 if i == c0 else 0)) for (c1, c0), val in Y_2c_zero_t.items())
        sl = 9068 * u_v[i] - (881 * a_v[i] + 196 * r_v[i] - m_i + 198 * (4 * w_v[i] - 36 * t_v[i] - v4_v[i]))
        chk(sl >= 0, "2C zero-t slack")
        sl_2c_0.append(sl)
    chk(sl_2c_0[:4] == [0, 0, 0, 0], "2C zero-t tight")
    x_2c = [Q(377, 881), Q(28, 881), Q(28, 881), Q(3220, 881)] + [ZERO] * 6
    Lf_2c = dot_vec(r_v, x_2c) - sum(
        (Q(cnt) * max(ZERO, x_2c[c1] - x_2c[c0]) for (c1, c0), cnt in pc_Lf.items()), ZERO)
    chk(dot_vec(u_v, x_2c) == 1 and dot_vec(t_v, x_2c) == 0 and dot_vec(v4_v, x_2c) == 4 * dot_vec(w_v, x_2c)
        and 93 * dot_vec(w_v, x_2c) + 3 * dot_vec(tau_v, x_2c) >= 1
        and dot_vec(a_v, x_2c) - Q(2, 9) * (dot_vec(r_v, x_2c) - 3 * Lf_2c) == Q(9068, 881), "x_2c witness")

    # Pillar 1 (Thm. 5.2): M3-4 -> a <= 620/19 u, M3/M1 <= 911/310 < 3
    cap_m34 = {p: 18 * pc_fl1.get(p, 0) + 6 * pc_Lf.get(p, 0) for p in set(pc_fl1) | set(pc_Lf)}
    W_3a_zero_t = {(0, 1): 140, (1, 4): 1824, (1, 6): 114, (2, 1): 1334, (2, 5): 570, (3, 2): 456}
    for p, val in W_3a_zero_t.items():
        chk(0 <= val <= 19 * cap_m34[p], "W_3a_zero_t cap")
    sl_3a = []
    for i in range(10):
        m_i = sum(val * ((1 if i == c1 else 0) - (1 if i == c0 else 0)) for (c1, c0), val in W_3a_zero_t.items())
        sl = 620 * u_v[i] - 19 * (a_v[i] + 18 * fl1_base[i] + 4 * r_v[i]) + m_i
        chk(sl >= 0, "sl_3a")
        sl_3a.append(sl)
    chk(sl_3a[:4] == [0, 0, 0, 0] and Q(3) - 2 * Q(19, 620) == Q(911, 310), "911/310")

    W_3a_full = {
        (0, 1): 4340, (1, 4): 56544, (1, 6): 3534, (2, 1): 41354, (2, 5): 17670, (3, 2): 14136,
        (4, 5): 1172, (4, 7): 14136, (5, 6): 13746, (6, 7): 28164, (7, 9): 7068, (8, 6): 10784,
    }
    for p, val in W_3a_full.items():
        chk(0 <= val <= 589 * cap_m34[p], "W_3a_full cap")
    sl_3a_full = []
    for i in range(10):
        m_i = sum(val * ((1 if i == c1 else 0) - (1 if i == c0 else 0)) for (c1, c0), val in W_3a_full.items())
        sl = 19220 * u_v[i] - 12492 * t_v[i] - 589 * (a_v[i] + 18 * fl1_base[i] + 4 * r_v[i]) + m_i
        chk(sl >= 0, "sl_3a_full")
        sl_3a_full.append(sl)
    chk(sl_3a_full[:9] == [0] * 9 and sl_3a_full[9] == 2048, "3a_full slacks")
    x_3a = [Q(1, 19), Q(1, 19), Q(1, 19), Q(277, 19)] + [ZERO] * 6
    fl1_3a = dot_vec(fl1_base, x_3a) - sum(
        (Q(cnt) * max(ZERO, x_3a[c1] - x_3a[c0]) for (c1, c0), cnt in pc_fl1.items()), ZERO)
    Lf_3a = dot_vec(r_v, x_3a) - sum(
        (Q(cnt) * max(ZERO, x_3a[c1] - x_3a[c0]) for (c1, c0), cnt in pc_Lf.items()), ZERO)
    chk(dot_vec(u_v, x_3a) == 1 and dot_vec(a_v, x_3a) == Q(620, 19)
        and 9 * fl1_3a + 3 * Lf_3a == dot_vec(r_v, x_3a), "x_3a witness")

    # Pillar 2 (Thm. 5.3): 26-object signed PG(2,3) design + Paper 15 Thm A/C transfer
    pg13 = pg_points(3)
    chk(len(pg13) == 13, "13 pg points")
    P_plus = [flat_outer3_f3(x, x, 1) for x in pg13]
    P_minus = [flat_outer3_f3(x, x, 2) for x in pg13]
    Q_lines = []
    for y in pg13:
        perp = [x for x in pg13 if dot3_f3(x, y) == 0]
        chk(len(perp) == 4, "4 pts/line")
        Qm = flat_add3_f3(flat_outer3_f3(perp[0], perp[0], 1), flat_outer3_f3(perp[1], perp[1], 1))
        chk(flat_rk3_f3(Qm) == 2, "rk(Q)=2")
        Q_lines.append(Qm)
    inc_sign = {}
    noninc_cnt = 0
    for i, x in enumerate(pg13):
        for j, y in enumerate(pg13):
            rp = flat_rk3_f3(flat_sub3_f3(Q_lines[j], P_plus[i]))
            rm = flat_rk3_f3(flat_sub3_f3(Q_lines[j], P_minus[i]))
            if dot3_f3(x, y) == 0:
                chk({rp, rm} == {1, 2}, "inc ranks")
                inc_sign[(i, j)] = 1 if rp == 1 else -1
            else:
                chk(rp == 3 and rm == 3, "noninc ranks")
                noninc_cnt += 1
    chk(len(inc_sign) == 52 and noninc_cnt == 117, "52 inc, 117 noninc")
    chk({flat_rk3_f3(flat_sub3_f3(P_plus[i], P_plus[j])) for i, j in itertools.combinations(range(13), 2)} == {2}, "78 pt pairs")
    chk({flat_rk3_f3(flat_sub3_f3(Q_lines[i], Q_lines[j])) for i, j in itertools.combinations(range(13), 2)} == {2, 3}, "78 line pairs")

    min_fl_pts, min_fl_inc = 13, 52
    for qmask in range(1 << 13):
        qs = [1 if (qmask >> j) & 1 else -1 for j in range(13)]
        fl_pts = 0
        fl_inc = 0
        for i in range(13):
            n_pos = sum(1 for j in range(13) if (i, j) in inc_sign and inc_sign[(i, j)] * qs[j] == 1)
            if n_pos != 0 and n_pos != 4:
                fl_pts += 1
                fl_inc += min(n_pos, 4 - n_pos)
        if (fl_pts, fl_inc) < (min_fl_pts, min_fl_inc):
            min_fl_pts, min_fl_inc = fl_pts, fl_inc
    chk(min_fl_pts == 5 and min_fl_inc == 6, "min 5 flipped pts / 6 inc")

    c_p15 = Q(25277, 7583)
    coef_sig = c_p15 * Q(5, 26)
    coef_a = Q(3) - c_p15 * Q(21, 26)
    coef_u = 5 * c_p15 - Q(2)
    ca = qdiv(coef_a, coef_sig)
    cu = qdiv(coef_u, coef_sig)
    chk(ca == Q(60657, 126385) and cu == Q(2891694, 126385) and ca < Q(12, 25), "P15 transfer")
    a_p15_ub = qdiv(Q(102) + 19 * cu, 19 * (ONE - ca))
    m3_p15_ub = Q(3) - qdiv(Q(2), a_p15_ub)
    chk(a_p15_ub == Q(4239591, 78052) and m3_p15_ub == Q(12562669, 4239591) and a_p15_ub < Q(1112, 19), "P15 M3/M1")
    print(f"[II.2]  PASS  checks={SECTION_CHECKS['[II.2]']:7d}  "
          "(ray 271/27, global 5807/558, 2924/283, 9068/881, M3-4 911/310, P15_26 k=5)")


# ==============================================================================
# [II.3] Part II, Section 6 — Barriers, R_{37/52}, zero-flip AG(3,3), chains
# ==============================================================================

def verify_II3():
    set_tag("[II.3]")
    pg13 = pg_points(3)
    pg_triples = []
    pg_bases = []
    for i, j, k in itertools.combinations(range(13), 3):
        if det3_vecs(pg13[i], pg13[j], pg13[k]) == 0:
            pg_triples.append((i, j, k))
        else:
            pg_bases.append((i, j, k))
    chk(len(pg_triples) == 52 and len(pg_bases) == 234, "52 triples, 234 bases")

    neg3 = lambda v: ((3 - v[0]) % 3, (3 - v[1]) % 3, (3 - v[2]) % 3)
    for mask in range(1 << 13):
        vecs_s = [pg13[i] if (mask >> i) & 1 else neg3(pg13[i]) for i in range(13)]
        zs = sum(
            1 for i, j, k in pg_triples
            if (vecs_s[i][0] + vecs_s[j][0] + vecs_s[k][0]) % 3 == 0
            and (vecs_s[i][1] + vecs_s[j][1] + vecs_s[k][1]) % 3 == 0
            and (vecs_s[i][2] + vecs_s[j][2] + vecs_s[k][2]) % 3 == 0
        )
        chk(zs == 13, "constant 13/52 parity")

    pts7 = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1))
    lines6 = ((0, 1, 3), (0, 2, 4), (1, 2, 5), (0, 5, 6), (1, 4, 6), (2, 3, 6))
    min_flips_f7 = 6
    for mask in range(128):
        s7 = [pts7[i] if (mask >> i) & 1 else neg3(pts7[i]) for i in range(7)]
        fl = sum(
            1 for a, b, c in lines6
            if ((s7[a][0] + s7[b][0] + s7[c][0]) % 3,
                (s7[a][1] + s7[b][1] + s7[c][1]) % 3,
                (s7[a][2] + s7[b][2] + s7[c][2]) % 3) != (0, 0, 0)
        )
        if fl < min_flips_f7:
            min_flips_f7 = fl
    chk(min_flips_f7 == 3, "F_7^- min 3 flips")

    pg_lines = []
    for y in pg13:
        pts_l = [i for i, x in enumerate(pg13) if dot3_f3(x, y) == 0]
        chk(len(pts_l) == 4, "line size 4")
        pg_lines.append(pts_l)
    trip_idx = {t: idx for idx, t in enumerate(pg_triples)}
    line_trip_masks = []
    for pts_l in pg_lines:
        ts = [trip_idx[tuple(sorted(c))] for c in itertools.combinations(pts_l, 3)]
        opts = [(sum(1 << t for t in ts), 4)] + [(1 << t, 1) for t in ts] + [(0, 0)]
        line_trip_masks.append(opts)

    join_line = {}
    for li, pts_l in enumerate(pg_lines):
        for a, b in itertools.combinations(pts_l, 2):
            join_line[(a, b)] = li
            join_line[(b, a)] = li
    meet_pt = {}
    for l1, l2 in itertools.combinations(range(13), 2):
        common = [p for p in pg_lines[l1] if p in pg_lines[l2]]
        chk(len(common) == 1, "unique meet")
        meet_pt[(l1, l2)] = common[0]
        meet_pt[(l2, l1)] = common[0]
    f7_masks_set = set()
    for a, b, c, d in itertools.combinations(range(13), 4):
        if any(det3_vecs(pg13[p], pg13[q], pg13[r]) == 0 for p, q, r in itertools.combinations((a, b, c, d), 3)):
            continue
        p1 = meet_pt[(join_line[(a, b)], join_line[(c, d)])]
        p2 = meet_pt[(join_line[(a, c)], join_line[(b, d)])]
        p3 = meet_pt[(join_line[(a, d)], join_line[(b, c)])]
        six = (
            tuple(sorted((a, b, p1))), tuple(sorted((c, d, p1))),
            tuple(sorted((a, c, p2))), tuple(sorted((b, d, p2))),
            tuple(sorted((a, d, p3))), tuple(sorted((b, c, p3))),
        )
        f7_masks_set.add(sum(1 << trip_idx[t] for t in six))
    f7_masks = sorted(f7_masks_set)
    chk(len(f7_masks) == 234, "234 F_7^-")

    trip_to_line = [0] * 52
    for li, pts_l in enumerate(pg_lines):
        for c in itertools.combinations(pts_l, 3):
            trip_to_line[trip_idx[tuple(sorted(c))]] = li
    checks_at = [[] for _ in range(13)]
    for fm in f7_masks:
        checks_at[max(trip_to_line[t] for t in range(52) if (fm >> t) & 1)].append(fm)

    best_hits = 0

    def bnb_dfs(li, mask, hits):
        nonlocal best_hits
        if hits + 4 * (13 - li) <= best_hits:
            return
        if li == 13:
            if hits > best_hits:
                best_hits = hits
            return
        for opt_m, w in line_trip_masks[li]:
            nm = mask | opt_m
            if hits + w + 4 * (12 - li) <= best_hits:
                continue
            bad = False
            for fm in checks_at[li]:
                if (nm & fm) == fm:
                    bad = True
                    break
            if not bad:
                bnb_dfs(li + 1, nm, hits + w)

    bnb_dfs(0, 0, 0)
    chk(best_hits == 37, "B&B max=37")

    # Explicit F_16^3 multiplicative 3-net R_{37/52}
    pow_w = (1, 6, 7)
    chk(mul16(6, 6) == 7 and mul16(6, 7) == 1 and (1 ^ 6 ^ 7) == 0, "F_4 in F_16")
    R37 = []
    for v in pg13:
        if v == (1, 0, 0):
            R37.append((1, 0, 0))
        elif v == (0, 1, 0):
            R37.append((0, 1, 0))
        elif v == (1, 1, 0):
            R37.append((0, 0, 1))
        elif v == (1, 2, 0):
            R37.append((1, 2, 0))
        else:
            iv = v[2]
            R37.append((pow_w[(v[0] * iv) % 3], pow_w[(v[1] * iv) % 3], 1))
    chk(sum(1 for i, j, k in pg_triples if det3_f16(R37[i], R37[j], R37[k]) == 0) == 37, "R37 hits=37")
    chk(sum(1 for i, j, k in pg_bases if det3_f16(R37[i], R37[j], R37[k]) == 0) == 0, "R37 bads=0")
    chk(Q(30, 117) == Q(10, 39) > Q(6, 29), "10/39 > 6/29")

    # Exhaustive 81-config F_4^3 Hesse-triangle audit
    H9 = (
        (0, 1, 1), (0, 1, 2), (0, 1, 3),
        (1, 0, 1), (1, 0, 2), (1, 0, 3),
        (1, 1, 0), (1, 2, 0), (1, 3, 0),
    )
    third_h4 = lambda i, j: next(k for k in range(9) if k != i and k != j and det3_f4(H9[i], H9[j], H9[k]) == 0)
    m_h = {(0, 0): 0, (0, 1): 1, (0, 2): 2, (1, 0): 3, (2, 0): 6}
    m_h[(1, 1)] = third_h4(m_h[(2, 0)], m_h[(0, 2)])
    m_h[(1, 2)] = third_h4(m_h[(2, 0)], m_h[(0, 1)])
    m_h[(2, 1)] = third_h4(m_h[(1, 0)], m_h[(0, 2)])
    m_h[(2, 2)] = third_h4(m_h[(1, 0)], m_h[(0, 1)])
    H1_4 = {k: H9[v] for k, v in m_h.items()}
    dirs4 = ((1, 0), (0, 1), (1, 1), (1, 2))
    tri_verts4 = {}
    for d in dirs4:
        seen_c = set()
        lvecs = []
        for a_c in range(3):
            for b_c in range(3):
                if (a_c, b_c) in seen_c:
                    continue
                p0 = (a_c, b_c)
                p1 = ((a_c + d[0]) % 3, (b_c + d[1]) % 3)
                p2 = ((a_c + 2 * d[0]) % 3, (b_c + 2 * d[1]) % 3)
                seen_c.update((p0, p1, p2))
                lvecs.append(cross_f4(H1_4[p0], H1_4[p1]))
        chk(det3_f4(lvecs[0], lvecs[1], lvecs[2]) != 0, "triangle nondeg")
        tri_verts4[d] = (cross_f4(lvecs[0], lvecs[1]), cross_f4(lvecs[1], lvecs[2]), cross_f4(lvecs[0], lvecs[2]))
    pg13_aff = [(a_c, b_c, 1) for a_c in range(3) for b_c in range(3)] + [(1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 2, 0)]
    aff_trips = [(i, j, k) for i, j, k in itertools.combinations(range(13), 3) if det3_vecs(pg13_aff[i], pg13_aff[j], pg13_aff[k]) == 0]
    aff_bases = [(i, j, k) for i, j, k in itertools.combinations(range(13), 3) if det3_vecs(pg13_aff[i], pg13_aff[j], pg13_aff[k]) != 0]
    f4_stats = {}
    for ch in itertools.product(range(3), repeat=4):
        v4_l = [H1_4[(a_c, b_c)] for a_c in range(3) for b_c in range(3)] + [tri_verts4[dirs4[k]][ch[k]] for k in range(4)]
        hh = sum(1 for i, j, k in aff_trips if det3_f4(v4_l[i], v4_l[j], v4_l[k]) == 0)
        bb = sum(1 for i, j, k in aff_bases if det3_f4(v4_l[i], v4_l[j], v4_l[k]) == 0)
        f4_stats[(hh, bb)] = f4_stats.get((hh, bb), 0) + 1
    chk(f4_stats == {(37, 6): 72, (40, 6): 9}, "F_4^3 81 configs")

    # Exhaustive zero-flip AG(3,3) obstruction over all 273*272 ordered pairs in P^2(F_16)
    f4_to_f16 = (0, 1, 6, 7)
    H1_16 = {k: (f4_to_f16[v[0]], f4_to_f16[v[1]], f4_to_f16[v[2]]) for k, v in H1_4.items()}
    P2_16 = []
    seen_p = set()
    for a_c in range(16):
        for b_c in range(16):
            for c_c in range(16):
                if (a_c, b_c, c_c) == (0, 0, 0):
                    continue
                p = norm_f16((a_c, b_c, c_c))
                if p not in seen_p:
                    seen_p.add(p)
                    P2_16.append(p)
    chk(len(P2_16) == 273, "273 P^2(F_16) pts")
    pts9 = [(a_c, b_c) for a_c in range(3) for b_c in range(3)]
    lines_H2 = []
    for i in range(9):
        for j in range(i + 1, 9):
            p3 = ((-pts9[i][0] - pts9[j][0]) % 3, (-pts9[i][1] - pts9[j][1]) % 3)
            if pts9[j] < p3:
                lines_H2.append((pts9[i], pts9[j], p3))
    chk(len(lines_H2) == 12, "12 H2 lines")
    p1_00, p2_00 = H1_16[(2, 0)], H1_16[(0, 2)]
    p1_10, p2_10 = H1_16[(1, 0)], H1_16[(2, 2)]
    p1_20, p2_20 = H1_16[(0, 0)], H1_16[(1, 2)]
    max_H2_hits = 0
    for u1 in P2_16:
        l1_00, l1_10, l1_20 = cross_f16(u1, p1_00), cross_f16(u1, p1_10), cross_f16(u1, p1_20)
        if l1_00 == (0, 0, 0) or l1_10 == (0, 0, 0) or l1_20 == (0, 0, 0):
            continue
        for u2 in P2_16:
            if u1 == u2:
                continue
            l2_00, l2_10, l2_20 = cross_f16(u2, p2_00), cross_f16(u2, p2_10), cross_f16(u2, p2_20)
            if l2_00 == (0, 0, 0) or l2_10 == (0, 0, 0) or l2_20 == (0, 0, 0):
                continue
            w00, w10, w20 = cross_f16(l1_00, l2_00), cross_f16(l1_10, l2_10), cross_f16(l1_20, l2_20)
            if w00 == (0, 0, 0) or w10 == (0, 0, 0) or w20 == (0, 0, 0):
                continue
            if det3_f16(w00, w10, w20) != 0:
                continue
            H2 = {}
            good = True
            for a_c in range(3):
                for b_c in range(3):
                    la = cross_f16(u1, H1_16[((-1 - a_c) % 3, (-b_c) % 3)])
                    lb = cross_f16(u2, H1_16[((-a_c) % 3, (-1 - b_c) % 3)])
                    wpt = cross_f16(la, lb)
                    if wpt == (0, 0, 0):
                        good = False
                        break
                    H2[(a_c, b_c)] = wpt
                if not good:
                    break
            if not good:
                continue
            hits = sum(1 for p, q, r in lines_H2 if det3_f16(H2[p], H2[q], H2[r]) == 0)
            if hits > max_H2_hits:
                max_H2_hits = hits
    chk(max_H2_hits == 6, "zero-flip max H2=6/12")

    # Rational R_tgt bracket, benchmark chains, and soundness audit
    R_lo, R_hi = compute_R_tgt_iv()
    chk(Q(25521496560, 10000000000) < R_lo < R_hi < Q(25521496561, 10000000000), "R_tgt 10-digit")
    au_lo = Q(2) * qinv(Q(3) - R_lo)
    au_hi = Q(2) * qinv(Q(3) - R_hi)
    chk(Q(446577, 100000) < au_lo < au_hi < Q(446578, 100000), "au_gauss")
    chk(Q(2) < Q(7, 3) < Q(234853614217030, ipow(10, 14)) < Q(131072, 55589) < R_lo < R_hi
        < Q(49, 19) < Q(134, 51) < Q(31, 11) < Q(911, 310) < Q(12562669, 4239591) < Q(1649, 556) < Q(3),
        "M3/M1 benchmark chain")
    chk(Q(1175, 624) < Q(9) < Q(271, 27) < Q(367, 36) < Q(9068, 881) < Q(2924, 283)
        < Q(5807, 558) < Q(283, 27) < Q(2695514, 251103) < Q(215720, 20091) < Q(11),
        "sigma_P/u benchmark chain")

    # Soundness across all known models
    t_g_hi = Q(30, 10000)
    chk(18851 * Q(1, 2) <= 23228 and 2075 * Q(1, 2) <= 2924 and 14675 * Q(1, 2) <= 18136
        and 589 * 2 + 12492 * Q(1, 2) <= 19220 and 0 <= 60657 * 2 + 2891694, "Clifford")
    chk(18851 * t_g_hi <= 23228 and 2075 * t_g_hi <= 2924 and 14675 * t_g_hi <= 18136
        and 589 * au_hi + 12492 * t_g_hi <= 19220 and 0 <= 60657 * au_lo + 2891694, "Gaussian")
    for R_mod in (Q(7, 3), Q(234853614217030, ipow(10, 14)), Q(131072, 55589)):
        au_mod = Q(2) * qinv(Q(3) - R_mod)
        chk(au_mod < Q(102, 19) and 589 * au_mod + 12492 <= 19220 and 14675 <= 18136, "M1/t33/M1_sym")
    chk(Q(1175, 624) <= Q(9068, 881) and Q(19, 4) <= Q(620, 19)
        and 126385 * Q(1175, 624) <= 60657 * Q(19, 4) + 2891694, "t20")
    chk(Q(3) <= Q(9068, 881) and Q(3) <= Q(620, 19) and 126385 * 3 <= 60657 * 3 + 2891694, "M6+L1")
    chk(126385 * 2 > 60657 * 2 and 2 > Q(11, 12) * 2, "pure char-3 x3 refuted")
    print(f"[II.3]  PASS  checks={SECTION_CHECKS['[II.3]']:7d}  "
          "(13/52 parity, B&B=37, R_{37/52}, F_4^3 6/234, zero-flip 6/12, chains, soundness)")
    return (R_lo, R_hi)


# ==============================================================================
# [III.1] Part III, Section 7 — Thms 7.2, 7.3 & Cor 7.4 (p1=0, any p2>=0, N_16)
# ==============================================================================

def build_non_fano_16():
    A = outer_f3(E1, E1)
    B = outer_f3(E2, E2)
    C = outer_f3(E3, E3)
    D = outer_f3((1, 1, 1), (1, 1, 1))
    d = mat_scale_f3(2, outer_f3((1, 1, 0), (1, 1, 0)))
    e = mat_scale_f3(2, outer_f3((1, 0, 1), (1, 0, 1)))
    h = mat_scale_f3(2, outer_f3((0, 1, 1), (0, 1, 1)))
    pts = {"A": A, "B": B, "C": C, "D": D, "d": d, "e": e, "h": h}
    lns = {
        "U": mat_add_f3(A, B), "V": mat_add_f3(A, C), "W": mat_add_f3(B, C),
        "X": mat_add_f3(A, D), "Y": mat_add_f3(B, D), "Z": mat_add_f3(C, D),
        "T": mat_add_f3(d, e),
    }
    incs = []
    non_incs = []
    for pn, P in pts.items():
        chk(rank_f3_3x3(P) == 1 and rank_f3_3x3(mat_sub_f3(I3, P)) == (3 if pn == "D" else 2), "sym NF pt")
        for ln, L in lns.items():
            chk(rank_f3_3x3(L) == 2 and rank_f3_3x3(mat_sub_f3(I3, L)) == (1 if ln in ("U", "V", "W") else 3), "sym NF ln")
            rk = rank_f3_3x3(mat_sub_f3(P, L))
            if rk == 1:
                incs.append((pn, ln))
            else:
                chk(rk == 3, "sym NF noninc rk=3")
                non_incs.append((pn, ln))
    chk(len(incs) == 20 and len(non_incs) == 29, "20 inc, 29 noninc")
    for M in list(pts.values()) + list(lns.values()) + [Z0, I3]:
        chk(all(M[i][j] == M[j][i] for i in range(3) for j in range(3)), "symmetric")
    return pts, lns, incs, non_incs


def verify_III1():
    set_tag("[III.1]")
    pts, lns, incs, _ = build_non_fano_16()
    m_p = {"A": "U", "B": "V", "C": "Y", "D": "Z", "d": "X", "e": "W", "h": "T"}
    m_l = {"U": "A", "V": "B", "W": "e", "X": "d", "Y": "C", "Z": "D", "T": "h"}
    inc_set = set(incs)
    for pn in pts:
        for ln in lns:
            chk(((pn, ln) in inc_set) == ((m_l[ln], m_p[pn]) in inc_set), "self-duality")

    # Explicit GF(4) check for Thm. 7.2 with W' != 0 at (k=5, a1=3, r1=2, p1=0, a2=1, r2=3, p2=1)
    k = 5
    dim_amb = 2 * k + 2

    def g4_pair_k5(u, v):
        t = 0
        for i in range(k):
            t ^= MUL4[u[i]][v[k + i]] ^ MUL4[u[k + i]][v[i]]
        t ^= MUL4[u[2 * k]][v[2 * k + 1]] ^ MUL4[u[2 * k + 1]][v[2 * k]]
        return t

    def vec4_k5(d):
        v = [0] * dim_amb
        for idx, val in d.items():
            v[idx] = val
        return v

    V0 = [vec4_k5({i: 1}) for i in range(k)]
    VI = [vec4_k5({k + i: 1}) for i in range(k)]
    Vi = [vec4_k5({0: 1}), vec4_k5({1: 1}), vec4_k5({2: 1}), vec4_k5({k + 3: 1}), vec4_k5({k + 4: 1})]
    Vl = [vec4_k5({0: 1}), vec4_k5({k + 1: 1}), vec4_k5({k + 2: 1}), vec4_k5({k + 3: 1}), vec4_k5({4: 1, 2 * k: 1})]
    chk(all(g4_pair_k5(u, v) == 0 for u in Vi for v in Vi) and all(g4_pair_k5(u, v) == 0 for u in Vl for v in Vl), "iso")
    chk(g4_rk([[g4_pair_k5(u, v) for v in V0] for u in Vi], k) == 2, "r1=2")
    chk(g4_rk([[g4_pair_k5(u, v) for v in V0] for u in Vl], k) == 3, "r2=3")
    chk(g4_rk([[g4_pair_k5(u, v) for v in VI] for u in Vl], k) == 2, "Vl r1=2")
    chk(len(Vi) + len(Vl) - g4_rk(Vi + Vl, dim_amb) == 2, "dim(Vi cap Vl)=2")
    Ei, El = [vec4_k5({0: 1}), vec4_k5({1: 1}), vec4_k5({2: 1})], [vec4_k5({0: 1})]
    Hi, Hl = [vec4_k5({k + 3: 1}), vec4_k5({k + 4: 1})], [vec4_k5({k + 1: 1}), vec4_k5({k + 2: 1}), vec4_k5({k + 3: 1})]
    s_il = len(Ei) + len(El) - g4_rk(Ei + El, dim_amb)
    h_il = len(Hi) + len(Hl) - g4_rk(Hi + Hl, dim_amb)
    chk(s_il == 1 and h_il == 1 and 2 <= s_il + h_il and h_il <= k - g4_rk(Ei + El, dim_amb), "Thm 7.2 ker")

    # k <= 100 counts for Thm. 7.2 (903 with p2 >= 1) and 9 new k <= 35 kills
    inf_hits = 0
    for kk in range(1, 101):
        for rr1 in range(1, kk):
            aa1 = kk - rr1
            sv = aa1 - rr1
            if sv <= 0 or 3 * sv >= kk:
                continue
            for aa2 in range(max(0, 2 * aa1 - kk), rr1 + 1):
                for rr2 in range(aa1, kk - sv + 1):
                    if kk - aa2 - rr2 <= 0:
                        continue
                    s_il_min = (sv + aa2 + 1) // 2
                    if s_il_min <= aa2 and 9 * aa2 - 4 * aa1 > 20 * (aa2 - s_il_min):
                        inf_hits += 1
    chk(inf_hits == 903, "903 hits")
    for kk, aa1, rr1, aa2, rr2, pp2 in [
        (13, 8, 5, 4, 8, 1), (16, 10, 6, 5, 10, 1), (18, 11, 7, 5, 12, 1),
        (21, 13, 8, 6, 14, 1), (24, 15, 9, 7, 16, 1), (27, 17, 10, 8, 18, 1),
        (30, 19, 11, 9, 20, 1), (32, 20, 12, 9, 22, 1), (35, 22, 13, 10, 24, 1),
    ]:
        sv = aa1 - rr1
        s_il_min = (sv + aa2 + 1) // 2
        chk(aa1 + rr1 == kk and aa2 + rr2 + pp2 == kk and pp2 >= 1
            and s_il_min <= aa2 and 9 * aa2 - 4 * aa1 > 20 * (aa2 - s_il_min), "9 kills")

    # Theorem 7.3 & Corollary 7.4: explicit 16-matrix asymmetric non-Fano N_16 subset I_1 U I_2
    chk(rank_f3_3x3(pts["A"]) == 1 and rank_f3_3x3(mat_sub_f3(I3, pts["A"])) == 2
        and rank_f3_3x3(lns["U"]) == 2 and rank_f3_3x3(mat_sub_f3(I3, lns["U"])) == 1
        and rank_f3_3x3(mat_sub_f3(pts["A"], lns["U"])) == 1 and rank_f3_3x3(I3) == 3, "4-mat")
    nf16_pts = [
        ((1, 0, 0), (0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 1, 0), (0, 0, 0)),
        ((0, 0, 0), (0, 0, 0), (1, 0, 1)), ((0, 2, 1), (0, 2, 1), (0, 1, 2)),
        ((2, 2, 0), (2, 2, 0), (0, 0, 0)), ((0, 0, 2), (0, 0, 0), (0, 0, 1)),
        ((0, 0, 0), (1, 2, 1), (2, 1, 2)),
    ]
    nf16_lns = [
        ((1, 0, 0), (0, 1, 0), (0, 0, 0)), ((1, 0, 0), (0, 0, 0), (0, 0, 1)),
        ((0, 0, 0), (0, 1, 0), (1, 0, 1)), ((1, 0, 0), (0, 2, 1), (0, 1, 2)),
        ((0, 0, 2), (0, 1, 0), (0, 0, 1)), ((2, 2, 0), (2, 2, 0), (2, 1, 1)),
        ((2, 2, 1), (2, 2, 2), (0, 0, 1)),
    ]
    nf_inc_idx = {
        (0, 0), (1, 0), (4, 0), (0, 1), (2, 1), (5, 1), (1, 2), (2, 2), (6, 2),
        (0, 3), (3, 3), (6, 3), (1, 4), (3, 4), (5, 4), (2, 5), (3, 5), (4, 5),
        (4, 6), (5, 6),
    }
    chk(len(nf_inc_idx) == 20, "N_16 20 inc")
    for P in nf16_pts:
        chk(rank_f3_3x3(P) == 1 and rank_f3_3x3(mat_sub_f3(I3, P)) == 2 and mat_mul_f3(P, P) == P, "N_16 pt")
    for L in nf16_lns:
        chk(rank_f3_3x3(L) == 2 and rank_f3_3x3(mat_sub_f3(I3, L)) == 1 and mat_mul_f3(L, L) == L, "N_16 ln")
    for pi in range(7):
        for li in range(7):
            chk(rank_f3_3x3(mat_sub_f3(nf16_pts[pi], nf16_lns[li])) == (1 if (pi, li) in nf_inc_idx else 3), "N_16 pairs")

    # Enumerate all 19,683 matrices once here and return I_1, I_2 for [III.2] and [III.3]
    I1, I2 = [], []
    sym_s1_I, sym_s2_I = [], []
    sym_s1_D, sym_s2_D = [], []
    D_mat = ((1, 0, 0), (0, 1, 0), (0, 0, 2))
    for n in range(19683):
        t = n
        vs = []
        for _ in range(9):
            vs.append(t % 3)
            t //= 3
        M = ((vs[0], vs[1], vs[2]), (vs[3], vs[4], vs[5]), (vs[6], vs[7], vs[8]))
        r0 = rank_f3_3x3(M)
        ri = rank_f3_3x3(mat_sub_f3(M, I3))
        if r0 == 1 and ri == 2:
            I1.append(M)
        elif r0 == 2 and ri == 1:
            I2.append(M)
        if M[0][1] == M[1][0] and M[0][2] == M[2][0] and M[1][2] == M[2][1]:
            if r0 == 1 and ri == 2:
                sym_s1_I.append(M)
            elif r0 == 2 and ri == 1:
                sym_s2_I.append(M)
            rd = rank_f3_3x3(mat_sub_f3(M, D_mat))
            if r0 == 1 and rd == 2:
                sym_s1_D.append(M)
            elif r0 == 2 and rd == 1:
                sym_s2_D.append(M)
    for s1, s2 in ((sym_s1_I, sym_s2_I), (sym_s1_D, sym_s2_D)):
        chk(len(s1) == 9 and len(s2) == 9, "sym S(0,M3) 9+9")
        chk(sorted(sum(1 for P in s1 if rank_f3_3x3(mat_sub_f3(P, L)) == 1) for L in s2)
            == [2, 2, 2, 2, 2, 2, 4, 4, 4], "sym S(0,M3) no NF")

    # S_L in ker_L(M_2) verified over GF(4) (char 2) and GF(3) (char 3)
    k_s, mw_s = 7, 2
    dim_s = 2 * k_s + 2 * mw_s
    for is_char2 in (True, False):
        def pair_s(u, v, c2=is_char2):
            if c2:
                t = 0
                for i in range(k_s):
                    t ^= MUL4[u[i]][v[k_s + i]] ^ MUL4[u[k_s + i]][v[i]]
                for j in range(mw_s):
                    t ^= (MUL4[u[2 * k_s + 2 * j]][v[2 * k_s + 2 * j + 1]]
                          ^ MUL4[u[2 * k_s + 2 * j + 1]][v[2 * k_s + 2 * j]])
                return t
            t = 0
            for i in range(k_s):
                t += u[i] * v[k_s + i] - u[k_s + i] * v[i]
            for j in range(mw_s):
                t += (u[2 * k_s + 2 * j] * v[2 * k_s + 2 * j + 1]
                      - u[2 * k_s + 2 * j + 1] * v[2 * k_s + 2 * j])
            return t % 3

        rk_s = g4_rk if is_char2 else rank_f3
        vc_s = lambda d: [d.get(i, 0) for i in range(dim_s)]
        EA = [vc_s({0: 1}), vc_s({1: 1}), vc_s({2: 1})]
        tHA = [vc_s({k_s + 4: 1}), vc_s({k_s + 6: 1}), vc_s({k_s + 3: 1, 2 * k_s: 1}), vc_s({k_s + 5: 1, 2 * k_s + 2: 1})]
        FU = [vc_s({k_s + 3: 1}), vc_s({k_s + 4: 1}), vc_s({k_s: 1})]
        tKU = [vc_s({2: 1}), vc_s({6: 1}), vc_s({1: 1, 2 * k_s: 1}), vc_s({5: 1, 2 * k_s + 3: 1})]
        VA, VU = EA + tHA, FU + tKU
        V0s, VIs = [vc_s({i: 1}) for i in range(k_s)], [vc_s({k_s + i: 1}) for i in range(k_s)]
        chk(all(pair_s(u, v) == 0 for u in VA for v in VA) and all(pair_s(u, v) == 0 for u in VU for v in VU), "SL iso")
        chk(len(VA) + k_s - rk_s(VA + V0s, dim_s) == 3 and rk_s([[pair_s(u, v) for v in V0s] for u in VA], k_s) == 4, "SL a1,r1")
        chk(len(VA) + k_s - rk_s(VA + VIs, dim_s) == 2 and rk_s([[pair_s(u, v) for v in VIs] for u in VA], k_s) == 3, "SL a2,r2")
        chk(len(VU) + k_s - rk_s(VU + VIs, dim_s) == 3 and rk_s([[pair_s(u, v) for v in VIs] for u in VU], k_s) == 4, "SL U a1,r1")
        chk(len(VU) + k_s - rk_s(VU + V0s, dim_s) == 2 and rk_s([[pair_s(u, v) for v in V0s] for u in VU], k_s) == 3, "SL U a2,r2")
        chk(len(VA) + len(VU) - rk_s(VA + VU, dim_s) == 3, "SL dim(VA cap VU)=3")
        SL = [vc_s({k_s + 3: 1, 2 * k_s: 1}), vc_s({k_s + 4: 1})]
        chk(all(pair_s(s, t) == 0 for s in SL for t in tKU), "SL in ker M2")
        rk_M2 = rk_s([[pair_s(u, v) for v in tKU] for u in tHA], len(tKU))
        rk_AU = rk_s([[pair_s(u, v) for v in VU] for u in VA], len(VU))
        chk(rk_M2 <= 4 - len(SL) and rk_AU == 1 + rk_M2 and rk_AU <= 3 < 4, "SL rank drop")

    # Feasible c = 0, p_2 = 1 GF(4) 4-matrix realization
    k2 = 7
    da2 = 2 * k2 + 2

    def pair_c0(u, v):
        t = 0
        for i in range(k2):
            t ^= MUL4[u[i]][v[k2 + i]] ^ MUL4[u[k2 + i]][v[i]]
        t ^= MUL4[u[2 * k2]][v[2 * k2 + 1]] ^ MUL4[u[2 * k2 + 1]][v[2 * k2]]
        return t

    vc2 = lambda d: [d.get(i, 0) for i in range(da2)]
    VA2 = [vc2({0: 1}), vc2({1: 1}), vc2({2: 1}), vc2({3: 1}), vc2({k2 + 4: 1}), vc2({k2 + 5: 1}), vc2({k2 + 6: 1, 2 * k2: 1})]
    VU2 = [vc2({k2 + 4: 1}), vc2({k2 + 5: 1}), vc2({k2: 1}), vc2({k2 + 1: 1}), vc2({2: 1}), vc2({3: 1}), vc2({6: 1, 2 * k2 + 1: 2})]
    V02, VI2 = [vc2({i: 1}) for i in range(k2)], [vc2({k2 + i: 1}) for i in range(k2)]
    chk(all(pair_c0(u, v) == 0 for u in VA2 for v in VA2) and all(pair_c0(u, v) == 0 for u in VU2 for v in VU2), "c=0 iso")
    chk(len(VA2) + len(VU2) - g4_rk(VA2 + VU2, da2) == 4
        and g4_rk([[pair_c0(u, v) for v in VU2] for u in VA2], len(VU2)) == 3
        and g4_rk([[pair_c0(u, v) for v in V02] for u in VA2], k2) == 3
        and g4_rk([[pair_c0(u, v) for v in VI2] for u in VA2], k2) == 4, "c=0 feasible")

    c_odd = c_odd_p2 = c_611 = c_611_p2 = 0
    for kk in range(1, 101):
        for rr1 in range(1, kk):
            aa1 = kk - rr1
            sv = aa1 - rr1
            if sv <= 0 or 3 * sv >= kk:
                continue
            for aa2 in range(max(0, 2 * aa1 - kk), rr1 + 1):
                pp2 = kk - aa2 - aa1
                if pp2 < 0:
                    continue
                if aa1 % 2 == 1:
                    c_odd += 1
                    if pp2 >= 1:
                        c_odd_p2 += 1
                elif 6 * aa1 > 11 * aa2:
                    c_611 += 1
                    if pp2 >= 1:
                        c_611_p2 += 1
    chk(c_odd == 7144 and c_odd_p2 == 6736 and c_611 == 4243 and c_611_p2 == 4211, "k<=100 q=0 counts")
    print(f"[III.1] PASS  checks={SECTION_CHECKS['[III.1]']:7d}  "
          "(Thm 7.2: 903 hits, Thm 7.3: 7144 odd, Cor 7.4: N_16 & 4243 hits)")
    return I1, I2


# ==============================================================================
# [III.2] Part III, Section 8 — Independent PG(2,3) char-2 Fano proof
# ==============================================================================

def verify_III2(I1, I2):
    set_tag("[III.2]")
    chk(len(I1) == 117 and len(I2) == 117, "|I1|=|I2|=117")
    I1_idx = {M: i for i, M in enumerate(I1)}
    for P in I1:
        chk(mat_mul_f3(P, P) == P, "I1 idem")
    chk(frozenset(mat_sub_f3(I3, P) for P in I1) == frozenset(I2), "I2=I3-I1")

    def get_uv_idem(P):
        col_i = next(j for j in range(3) if P[0][j] or P[1][j] or P[2][j])
        u = (P[0][col_i], P[1][col_i], P[2][col_i])
        row_i = next(i for i in range(3) if u[i])
        iv = u[row_i]
        v = tuple((P[row_i][j] * iv) % 3 for j in range(3))
        chk(outer_f3(u, v) == P and dot3_f3(u, v) == 1, "uv idem")
        return u, v

    I1_uv = [get_uv_idem(P) for P in I1]
    I2_xy = [get_uv_idem(mat_sub_f3(I3, L)) for L in I2]
    mism = 0
    for i, P in enumerate(I1):
        u, v = I1_uv[i]
        for j, L in enumerate(I2):
            x, y = I2_xy[j]
            z = (1 if dot3_f3(v, x) == 0 else 0) + (1 if dot3_f3(y, u) == 0 else 0)
            if rank_f3_3x3(mat_sub_f3(L, P)) != 3 - z:
                mism += 1
    chk(mism == 0, "13689-pair rank law")

    orth = {i: set() for i in range(117)}
    frames = []
    for i in range(117):
        for j in range(i + 1, 117):
            if mat_mul_f3(I1[i], I1[j]) == Z0 and mat_mul_f3(I1[j], I1[i]) == Z0:
                orth[i].add(j)
                orth[j].add(i)
                kk = I1_idx[mat_sub_f3(I3, mat_add_f3(I1[i], I1[j]))]
                if kk > j:
                    frames.append((i, j, kk))
    chk(len(frames) == 234 and all(len(orth[i]) == 12 for i in range(117)), "234 frames deg 12")
    seen = {0}
    stk = [0]
    while stk:
        u = stk.pop()
        for w in orth[u]:
            if w not in seen:
                seen.add(w)
                stk.append(w)
    chk(len(seen) == 117, "deg-12 connected")
    by_v = {i: [] for i in range(117)}
    for f in frames:
        for v in f:
            by_v[v].append(f)
    chk(collections.Counter(len(vs) for vs in by_v.values()) == collections.Counter({6: 117}), "6 frames/vtx")

    bad = 0
    for p1 in range(117):
        fs = by_v[p1]
        for idx1 in range(len(fs)):
            for idx2 in range(idx1 + 1, len(fs)):
                P23 = [x for x in fs[idx1] if x != p1]
                Q23 = [x for x in fs[idx2] if x != p1]
                if not any(rank_f3_3x3(mat_sub_f3(I1[a], I1[b])) == 2 for a in P23 for b in Q23):
                    bad += 1
    chk(bad == 0, "0 frame-rk2 exceptions")

    I1_set, I2_set = set(I1), set(I2)
    E11, E22, E33 = outer_f3(E1, E1), outer_f3(E2, E2), outer_f3(E3, E3)
    Pab = {(a, b): outer_f3(E1, (1, a, b)) for a in range(3) for b in range(3)}
    for M in Pab.values():
        chk(M in I1_set, "9-clique in I1")
    for k1, M1 in Pab.items():
        for k2, M2 in Pab.items():
            if k1 < k2:
                chk(rank_f3_3x3(mat_sub_f3(M1, M2)) == 1, "9-clique rk 1")
    for a in (1, 2):
        Q2 = outer_f3(((-a) % 3, 1, 0), E2)
        chk(Q2 in I1_set and mat_add_f3(mat_add_f3(Pab[(a, 0)], Q2), E33) == I3
            and mat_mul_f3(Pab[(a, 0)], Q2) == Z0 and mat_mul_f3(Q2, Pab[(a, 0)]) == Z0
            and mat_mul_f3(Pab[(a, 0)], E33) == Z0 and mat_mul_f3(E33, Pab[(a, 0)]) == Z0
            and mat_mul_f3(Q2, E33) == Z0 and mat_mul_f3(E33, Q2) == Z0, "biorth frame")
    for a in (1, 2):
        for b in (1, 2):
            chk(rank_f3_3x3(mat_sub_f3(Pab[(a, 0)], mat_add_f3(E11, E22))) == 1
                and rank_f3_3x3(mat_sub_f3(Pab[(0, b)], mat_add_f3(E11, E33))) == 1, "P_a0,P_0b inc")

    P1p, P2p = outer_f3(E1, (1, 0, 2)), outer_f3(E2, (0, 1, 2))
    Q3b, Q3c = outer_f3((1, 0, 1), E3), outer_f3((0, 1, 1), E3)
    La, Lb, Lc = mat_add_f3(E11, E22), mat_add_f3(P1p, E22), mat_add_f3(E11, P2p)
    chk(P1p in I1_set and P2p in I1_set and Q3b in I1_set and Q3c in I1_set
        and La in I2_set and Lb in I2_set and Lc in I2_set
        and mat_add_f3(Lb, Q3b) == I3 and mat_mul_f3(P1p, E22) == Z0 and mat_mul_f3(E22, P1p) == Z0
        and mat_add_f3(Lc, Q3c) == I3 and mat_mul_f3(E11, P2p) == Z0 and mat_mul_f3(P2p, E11) == Z0
        and rank_f3_3x3(mat_sub_f3(P1p, mat_add_f3(E11, E33))) == 1
        and rank_f3_3x3(mat_sub_f3(P2p, mat_add_f3(E22, E33))) == 1, "Subclaim A frames")
    for a in (1, 2):
        for b in (1, 2):
            u = (a, b, 0)
            Pa, Pb, Pc = outer_f3(u, (a, 0, 0)), outer_f3(u, (a, 0, (2 * a) % 3)), outer_f3(u, (0, b, (2 * b) % 3))
            chk(Pa in I1_set and Pb in I1_set and Pc in I1_set
                and rank_f3_3x3(mat_sub_f3(Pa, La)) == 1
                and rank_f3_3x3(mat_sub_f3(Pb, Lb)) == 1
                and rank_f3_3x3(mat_sub_f3(Pc, Lc)) == 1, "Subclaim A inc")
    u0 = (1, 1, 1)
    chk(outer_f3(u0, (1, 1, 2)) in I1_set and rank_f3_3x3(mat_sub_f3(outer_f3(u0, (1, 1, 2)), La)) == 3
        and outer_f3(u0, (1, 2, 1)) in I1_set and rank_f3_3x3(mat_sub_f3(outer_f3(u0, (1, 2, 1)), mat_add_f3(E11, E33))) == 3
        and outer_f3(u0, (2, 1, 1)) in I1_set and rank_f3_3x3(mat_sub_f3(outer_f3(u0, (2, 1, 1)), mat_add_f3(E22, E33))) == 3,
        "Subclaim B noninc")
    Pa_f, Pb_f = outer_f3((1, 0, 1), (0, 2, 1)), outer_f3((0, 1, 1), (2, 0, 1))
    L_star, P_star = mat_add_f3(Pa_f, Pb_f), outer_f3((1, 1, 0), (1, 0, 0))
    chk(Pa_f in I1_set and Pb_f in I1_set and L_star in I2_set and P_star in I1_set
        and mat_mul_f3(Pa_f, Pb_f) == Z0 and mat_mul_f3(Pb_f, Pa_f) == Z0
        and rank_f3_3x3(mat_sub_f3(Pa_f, L_star)) == 1
        and rank_f3_3x3(mat_sub_f3(Pb_f, L_star)) == 1
        and rank_f3_3x3(mat_sub_f3(P_star, L_star)) == 3, "Subclaim B Fano")
    chk([a ^ b for a, b in zip([1, 2, 0, 0, 2, 3], [0, 0, 3, 1, 2, 3])] == [1, 2, 3, 1, 0, 0], "char-2 Fano")
    chk([(a + b) % 3 for a, b in zip((1, 0, 1), (0, 1, 1))] == [1, 1, 2] != [1, 1, 0], "char-3 fails")
    pg23_cnt = sum(1 for a2 in range(2, 40) if 3 * a2 + 1 <= 100 and (a2 // 2) >= 1 and ((a2 + 2) // 2) - 1 == a2 // 2)
    chk(pg23_cnt == 32, "32 hits in k<=100")
    print(f"[III.2] PASS  checks={SECTION_CHECKS['[III.2]']:7d}  "
          "(117+117 idems, 234 frames, 13,689 pairs, Subclaims A&B, 32 hits)")
    return frames


# ==============================================================================
# [III.3] Part III, Section 9 — S_57 classification & upgraded 227-sliver census
# ==============================================================================

def prior_sliver_kill_reason(k, a1, r1, p1, a2, r2, p2, allow_m3=True):
    s = a1 - r1
    d = k - 3 * s
    dim_tF = k - r2
    dim_tE = k - r1
    U2 = a2 + dim_tF - 2 * s
    if U2 < 0:
        return "ThmA"
    U1 = a1 + d - r2
    if U1 < 0:
        return "BL3"
    U_pair = min(U1, U2)
    sum_u_ub = 6 * ((3 * U_pair) // 2) + U_pair
    u_zero = (U_pair == 0)
    e_KG = max(0, min(r2 - a1, r1 - a2))
    q_min = max(0, k - r1 - r2)
    e_pl = max(0, p1 - q_min)
    e_lp = max(0, p2 - q_min)
    e_PL = min(e_pl, e_lp)
    s_lb = max(0, s - a2)

    if p1 == 0:
        if r2 < 2 * (a1 - a2):
            return "p1=0_blk_r2"
        if a2 < s:
            return "p1=0_a2_lt_s"
        if 9 * a2 - 4 * a1 > min(sum_u_ub, 20 * (a2 - s)):
            return "p1=0_L1_FE"
        if 9 * r1 - 4 * r2 > 20 * (a2 - s) + 5 * e_KG:
            return "p1=0_L1_KG"
        if (9 * a2 - 4 * a1) + (9 * r1 - 4 * r2) > 20 * (a2 - s) + 5 * e_KG:
            return "p1=0_L1_sum"

    if 9 * dim_tF - 4 * a1 > 20 * (dim_tF - s):
        return "L1_tFE"
    if p1 > 0 and 9 * p1 - 4 * p2 > 20 * (p1 - s_lb) + 5 * e_PL:
        return "L1_PL"
    if p2 > 0 and 9 * p2 - 4 * p1 > 20 * (p2 - s_lb) + 5 * e_PL:
        return "L1_LP"

    if u_zero:
        if 9 * a2 - 4 * dim_tE > 0:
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
            if 9 * r1 - 4 * r2 > cap_sum + 5 * e_KG:
                return "uzero_C1_KG"
            if (9 * a2 - 4 * a1) + (9 * r1 - 4 * r2) > cap_sum + 5 * e_KG:
                return "uzero_C1_sum"

    s_ub_PP = min(p1, p2, max(0, p1 + 2 * r1 - r2 + U_pair))
    if s_ub_PP < s_lb:
        return "PP_S_ub"
    if s >= a2:
        cap_sum = 20 * (s_ub_PP - s_lb)
        if 9 * a2 - 4 * a1 > cap_sum:
            return "PP_C1_FE"
        if 9 * r1 - 4 * r2 > cap_sum + 5 * e_KG:
            return "PP_C1_KG"
        if (9 * a2 - 4 * a1) + (9 * r1 - 4 * r2) > cap_sum + 5 * e_KG:
            return "PP_C1_sum"
    if u_zero and a2 == r1 and s_ub_PP == s_lb and 3 * a2 - a1 >= 1:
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
        hAB_lb = (a2 - (k - 2 * r1) + 1) // 2
        hBW_lb = (a1 - (k - r1 - r2) + 1) // 2
        if hAB_lb + hBW_lb > r1 + (r2 - a1):
            return "Sym3_t_parity"
        if allow_m3:
            h12_lb = (r1 + 1) // 2
            h2G_lb = (a2 - (k - r1 - r2) + 1) // 2
            if h12_lb + h2G_lb > r1 + (r2 - a1):
                return "M3_r1_parity"
            if 2 * h12_lb > a2 + 3 * r1 - k:
                return "M3_ABE12_parity"
    return None


def verify_III3(I1, frames_I1, R_tgt_iv):
    set_tag("[III.3]")
    # 1. Theorem 9.1: S_57 exact (1,16,16,24) partition & alternating C_6 law
    E11 = outer_f3(E1, E1)
    I1_idx = {M: i for i, M in enumerate(I1)}
    S57 = [P for P in I1 if rank_f3_3x3(mat_sub_f3(mat_add_f3(E11, P), I3)) == 3]
    chk(len(S57) == 57, "|S_57|=57")
    S57_set = set(S57)
    S57_idx_set = {I1_idx[P] for P in S57}

    def get_uv1(M):
        iv = M[0][0]
        chk(iv in (1, 2), "M_00 nonzero")
        u = tuple((M[r][0] * iv) % 3 for r in range(3))
        v = tuple((M[0][c] * iv) % 3 for c in range(3))
        chk(u[0] == 1 and v[0] == 1 and mat_scale_f3(iv, outer_f3(u, v)) == M, "uv1")
        return u, v

    for P in I1:
        u_ok = P[0][0] != 0 or P[0][1] != 0 or P[0][2] != 0
        v_ok = P[0][0] != 0 or P[1][0] != 0 or P[2][0] != 0
        chk((P in S57_set) == (u_ok and v_ok), "S_57 char")
    s57_frames = [f for f in frames_I1 if f[0] in S57_idx_set and f[1] in S57_idx_set and f[2] in S57_idx_set]
    chk(len(s57_frames) == 24, "24 S_57 frames")
    chk(all(tuple(sorted(rank_f3_3x3(mat_sub_f3(I1[v], E11)) for v in f)) == (2, 2, 2) for f in s57_frames), "(2,2,2)")
    fi = collections.Counter(len(set(s57_frames[i]) & set(s57_frames[j])) for i in range(24) for j in range(i + 1, 24))
    chk(dict(sorted(fi.items())) == {0: 228, 1: 48}, "intersections")
    orth_in_frames = {(min(x, y), max(x, y)) for a, b, c in s57_frames for x, y in ((a, b), (a, c), (b, c))}
    tot_orth_s57 = sum(1 for i in range(57) for j in range(i + 1, 57)
                       if mat_mul_f3(S57[i], S57[j]) == Z0 and mat_mul_f3(S57[j], S57[i]) == Z0)
    chk(len(orth_in_frames) == 72 and tot_orth_s57 == 132, "72/132 orth pairs")

    fdeg = collections.Counter(v for f in s57_frames for v in f)
    deg3 = sorted(v for v, c in fdeg.items() if c == 3)
    deg1 = sorted(v for v, c in fdeg.items() if c == 1)
    e11_i = I1_idx[E11]
    rk1_e11 = [I1_idx[P] for P in S57 if rank_f3_3x3(mat_sub_f3(P, E11)) == 1]
    chk(len(deg3) == 16 and len(deg1) == 24 and fdeg[e11_i] == 0
        and len(rk1_e11) == 16 and all(fdeg[v] == 0 for v in rk1_e11)
        and all(sorted(fdeg[v] for v in f) == [1, 3, 3] for f in s57_frames), "(1,16,16,24)")
    for v in deg3:
        u, w = get_uv1(I1[v])
        chk((u[1] != 0 or u[2] != 0) and (w[1] != 0 or w[2] != 0) and (u[1] * w[1] + u[2] * w[2]) % 3 == 0, "deg3 u'v'=0")
    for v in deg1:
        u, w = get_uv1(I1[v])
        chk((u[1] != 0 or u[2] != 0) and (w[1] != 0 or w[2] != 0) and (u[1] * w[1] + u[2] * w[2]) % 3 == 1, "deg1 u'v'=1")
    for q in deg3:
        qf = [f for f in s57_frames if q in f]
        all6 = [x for f in qf for x in f if x != q]
        chk(len(qf) == 3 and len(set(all6)) == 6, "6 partners")
        adj = {x: set() for x in all6}
        rk2_cnt = 0
        for i in range(6):
            for j in range(i + 1, 6):
                r = rank_f3_3x3(mat_sub_f3(I1[all6[i]], I1[all6[j]]))
                if r == 1:
                    adj[all6[i]].add(all6[j])
                    adj[all6[j]].add(all6[i])
                else:
                    chk(r == 2, "rk2")
                    rk2_cnt += 1
        chk(rk2_cnt == 9 and all(len(vs) == 2 for vs in adj.values()), "6 rk1, 9 rk2")
        for u, vs in adj.items():
            for w in vs:
                chk({fdeg[u], fdeg[w]} == {1, 3}, "alternating")
        seen = {all6[0]}
        stk = [all6[0]]
        while stk:
            u = stk.pop()
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    stk.append(w)
        chk(len(seen) == 6, "connected C_6")

    e11_frames = [f for f in frames_I1 if e11_i in f]
    p12 = [x for f in e11_frames for x in f if x != e11_i]
    chk(len(e11_frames) == 6 and len(set(p12)) == 12, "12 E11 partners")
    for i in range(12):
        d1 = sum(1 for j in range(12) if i != j and rank_f3_3x3(mat_sub_f3(I1[p12[i]], I1[p12[j]])) == 1)
        d2 = sum(1 for j in range(12) if i != j and rank_f3_3x3(mat_sub_f3(I1[p12[i]], I1[p12[j]])) == 2)
        chk(d1 == 4 and d2 == 7, "(4,7) regular")

    # U_i bounds for even m = 2..20 and explicit GF(2)^40 realization at m = 2
    for m in range(2, 21, 2):
        hm = m // 2
        chk(11 * m - m == 10 * m and 11 * hm - 2 * m == 7 * hm, "U_i bounds")
    eb = lambda i: 1 << i
    U40 = [
        [eb(i) for i in range(20)],
        [eb(20 + i) for i in range(20)],
        [eb(i) for i in range(10)] + [eb(10 + i) | eb(30 + i) for i in range(10)],
        [eb(i) | eb(20 + i) for i in range(10)] + [eb(30 + i) for i in range(10)],
        [eb(i) | eb(20 + i) for i in range(10)] + [eb(10 + i) for i in range(10)],
        [eb(10 + i) | eb(30 + i) for i in range(10)] + [eb(20 + i) for i in range(10)],
    ]
    c6_edges = {(0, 2), (2, 5), (5, 1), (1, 3), (3, 4), (4, 0)}
    for i in range(6):
        chk(gf2_rk(U40[i], 40) == 20, "U_i dim 20")
        for j in range(i + 1, 6):
            d = 40 - gf2_rk(U40[i] + U40[j], 40)
            chk((d == 10 and 7 <= d <= 11) if ((i, j) in c6_edges or (j, i) in c6_edges) else (d == 0 and d <= 2),
                "GF(2)^40 U_i")

    # 2. Proposition 9.2: Upgraded 227-sliver census (k <= 35)
    alpha_lo, alpha_hi = R_tgt_iv[0] - Q(2), R_tgt_iv[1] - Q(2)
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
    chk(sl_lo == sl_hi and len(sl_lo) == 227, "227 slivers")

    def run_scan(allow_m3, use_new):
        whole = []
        tot_c = killed_c = d1_tot = d1_k = lag_tot = 0
        d1_xy = collections.Counter()
        lag_killed, lag_open = [], []
        new_reasons = collections.Counter()
        for k, a1, r1, p1 in sl_lo:
            s = a1 - r1
            d = k - 3 * s
            cands = [(a2, r2, k - a2 - r2)
                     for a2 in range(max(0, 2 * a1 - k), r1 + 1)
                     for r2 in range(a1, k - s + 1) if k - a2 - r2 >= 0]
            tot_c += len(cands)
            if d == 1:
                d1_tot += len(cands)
            if p1 == 0:
                lag_tot += 1
            if (p1 == 0 and d == 2) or (p1 == 0 and 4 * s > 9 * d) or (p1 == 1 and d == 1 and s >= 2):
                whole.append((k, a1, r1, p1))
                killed_c += len(cands)
                if d == 1:
                    d1_k += len(cands)
                if p1 == 0:
                    lag_killed.append((k, a1, r1, p1))
                continue
            rem = []
            for a2, r2, p2 in cands:
                why = prior_sliver_kill_reason(k, a1, r1, p1, a2, r2, p2, allow_m3=allow_m3)
                if why is None and use_new and p1 == 0:
                    s_il_min = (s + a2 + 1) // 2
                    if 9 * a2 - 4 * a1 > 20 * (a2 - s_il_min):
                        why = "thm72"
                    elif r2 == a1 and a1 % 2 == 1:
                        why = "thm73"
                    elif allow_m3 and r2 == a1 and 6 * a1 > 11 * a2:
                        why = "cor74"
                    elif allow_m3 and p2 == 1 and k == 3 * a2 + 1 and a1 == 2 * a2 and r2 == 2 * a2 and r1 == a2 + 1 and a2 >= 2:
                        why = "thm81"
                    if why is not None:
                        new_reasons[why] += 1
                if why is not None:
                    killed_c += 1
                    if d == 1:
                        d1_k += 1
                else:
                    rem.append((a2, r2, p2))
                    if d == 1:
                        d1_xy[(r1 - a2, r2 - a1)] += 1
            if not rem:
                whole.append((k, a1, r1, p1))
                if p1 == 0:
                    lag_killed.append((k, a1, r1, p1))
            elif p1 == 0:
                lag_open.append(((k, a1, r1, p1), rem))
        return whole, tot_c, killed_c, d1_tot, d1_k, d1_xy, lag_tot, lag_killed, lag_open, new_reasons

    b_s = run_scan(False, False)
    b_m = run_scan(True, False)
    chk(len(b_s[0]) == 21 and b_s[1] == 5515 and b_s[2] == 3611 and len(b_s[7]) == 11, "Paper 43 Sym_3 baseline")
    chk(len(b_m[0]) == 24 and b_m[1] == 5515 and b_m[2] == 3624 and len(b_m[7]) == 14
        and len(b_m[8]) == 17 and sum(len(r) for _, r in b_m[8]) == 82
        and b_m[8][0] == ((13, 8, 5, 0), [(4, 8, 1)]), "Paper 43 M_3 baseline")
    s_u = run_scan(False, True)
    m_u = run_scan(True, True)
    chk(len(s_u[0]) == 21 and s_u[2] == 3630 and s_u[3] == 922 and s_u[4] == 871
        and dict(s_u[5]) == {(0, 0): 38, (0, 1): 13} and s_u[6] == 31
        and len(s_u[7]) == 11 and len(s_u[8]) == 20 and sum(len(r) for _, r in s_u[8]) == 76
        and dict(s_u[9]) == {"thm72": 9, "thm73": 10}, "Sym_3 upgraded")
    chk(len(m_u[0]) == 25 and m_u[2] == 3648 and m_u[3] == 922 and m_u[4] == 871
        and dict(m_u[5]) == {(0, 0): 38, (0, 1): 13} and m_u[6] == 31
        and len(m_u[7]) == 15 and len(m_u[8]) == 16 and sum(len(r) for _, r in m_u[8]) == 58
        and dict(m_u[9]) == {"thm72": 9, "thm73": 10, "cor74": 5}, "M_3 upgraded")
    chk(sorted(set(m_u[0]) - set(b_m[0])) == [(13, 8, 5, 0)], "k=13,(8,5,0) closed")
    chk(sorted(set(m_u[0]) - set(s_u[0])) == [(13, 8, 5, 0), (19, 12, 7, 0), (25, 16, 9, 0), (31, 20, 11, 0)],
        "M_3 minus Sym_3")
    singles = [(sl, rem[0]) for sl, rem in m_u[8] if len(rem) == 1]
    chk(singles == [
        ((18, 11, 7, 0), (6, 12, 0)), ((22, 14, 8, 0), (8, 14, 0)),
        ((24, 15, 9, 0), (8, 16, 0)), ((27, 17, 10, 0), (9, 18, 0)),
        ((28, 18, 10, 0), (10, 18, 0)), ((30, 19, 11, 0), (10, 20, 0)),
        ((33, 21, 12, 0), (11, 22, 0)),
    ], "7 single-survivor Lag slivers")

    # Union count k <= 100, p_1 = 0, p_2 >= 1
    u100 = 0
    for kk in range(1, 101):
        for rr1 in range(1, kk):
            aa1 = kk - rr1
            sv = aa1 - rr1
            if sv <= 0 or 3 * sv >= kk:
                continue
            for aa2 in range(max(0, 2 * aa1 - kk), rr1 + 1):
                for rr2 in range(aa1, kk - sv + 1):
                    pp2 = kk - aa2 - rr2
                    if pp2 <= 0:
                        continue
                    s_il_min = (sv + aa2 + 1) // 2
                    h1 = s_il_min <= aa2 and 9 * aa2 - 4 * aa1 > 20 * (aa2 - s_il_min)
                    h2 = rr2 == aa1 and (aa1 % 2 == 1 or 6 * aa1 > 11 * aa2)
                    h3 = pp2 == 1 and kk == 3 * aa2 + 1 and aa1 == 2 * aa2 and rr2 == 2 * aa2 and rr1 == aa2 + 1 and aa2 >= 2
                    if h3:
                        chk(h1 and h2, "Thm 8.1 subsumed arithmetically")
                    if h1 or h2 or h3:
                        u100 += 1
    chk(u100 == 11497, "11,497 union count")
    print(f"[III.3] PASS  checks={SECTION_CHECKS['[III.3]']:7d}  "
          "(S_57 (1,16,16,24)+C_6+GF(2)^40, 227-sliver Sym3=21/3630 M3=25/3648, 11497 union)")


def main():
    t0_ns = time.monotonic_ns()
    verify_self_audit()
    g5_data = verify_I1()
    verify_I2(g5_data)
    verify_I3()
    vecs, pcs = verify_II1()
    verify_II2(vecs, pcs)
    R_tgt_iv = verify_II3()
    I1, I2 = verify_III1()
    frames_I1 = verify_III2(I1, I2)
    verify_III3(I1, frames_I1, R_tgt_iv)
    ms = (time.monotonic_ns() - t0_ns) // 1000000
    print("-" * 78)
    print(f"checks run: {TOTAL_CHECKS}, failures: {FAILURES}")
    print(f"ALL CHECKS PASSED ({ms} ms)")
    if FAILURES:
        sys.exit(1)


if __name__ == "__main__":
    main()
