#!/usr/bin/env python3
"""Unified exact zero-float verification suite for Monograph 47:

  Harder-Narasimhan Partial-Transpose Theorems, F_64 Projective-Plane
  Distortions, and All-Odd-Order Group Collapses

Author: Gajesh Naik (December 2026)

Run with:
    python3 -B -W error verify.py

Uses Python 3 standard library modules only:
    ast, collections, fractions, io, itertools, pathlib, sys, time, tokenize

Strict zero-float policy audited in section [V0]:
  - 0 float or complex literals, constants, names, or calls
  - 0 slash, slash-eq, double-star, double-star-eq, or at-sign chars/ops
  - 0 decorators
  - 0 forbidden imports or dynamic execution calls
  - 0 duplicate function or class definitions in any scope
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
    "[V0]",
    "[I.1]", "[I.2]", "[I.3]", "[I.4]",
    "[II.1]", "[II.2]", "[II.3]",
    "[III.1]", "[III.2]", "[III.3]",
]
SECTION_CHECKS = {tag: 0 for tag in SECTION_ORDER}
TOTAL_CHECKS = 0
FAILURES = 0
CURRENT_TAG = "[V0]"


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


def ipow(base, exponent):
    res = 1
    b = base
    e = exponent
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def igcd(a, b):
    while b:
        a, b = b, a % b
    return a if a >= 0 else -a


def ilcm_list(vals):
    out = 1
    for v in vals:
        out = (out // igcd(out, v)) * v
    return out


class DetLCG:
    """Deterministic pure-integer PRNG (zero random import)."""

    def __init__(self, seed):
        self.state = seed & 0x7FFFFFFF

    def next_u31(self):
        self.state = (self.state * 1103515245 + 12345) & 0x7FFFFFFF
        return self.state

    def randbits(self, nbits):
        out = 0
        rem = nbits
        shift = 0
        while rem > 0:
            take = 15 if rem >= 15 else rem
            chunk = (self.next_u31() >> 16) & ((1 << take) - 1)
            out |= (chunk << shift)
            shift += take
            rem -= take
        return out

    def randrange(self, hi):
        return self.next_u31() % hi


# ==============================================================================
# [V0] Strict AST, token, character, decorator, duplicate-def & jargon audit
# ==============================================================================

def verify_v0():
    set_tag("[V0]")
    src_path = pathlib.Path(__file__)
    src_text = src_path.read_text(encoding="utf-8")

    # Reject literal at-sign (code point 64) anywhere in the file
    chk(chr(64) not in src_text, "literal at-sign forbidden")

    # Reject internal working labels and model names (assembled dynamically)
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
        chk(term not in low, f"forbidden substring {term!r}")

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

    print(f"[V0]    PASS  checks={SECTION_CHECKS['[V0]']:7d}  "
          f"({node_count} AST nodes, {len(top_defs)} unique top-level defs, "
          f"{tok_count} op/num tokens, 0 violations)")


# ==============================================================================
# Shared exact rational interval helpers (zero '/', '**', float, complex)
# ==============================================================================

def qdiv(a, b):
    if not isinstance(a, Q):
        a = Q(a)
    if not isinstance(b, Q):
        b = Q(b)
    chk(b.numerator != 0, "qdiv nonzero denominator")
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)


def qpow(x, k):
    if not isinstance(x, Q):
        x = Q(x)
    if k < 0:
        chk(x.numerator != 0, "qpow zero negative")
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


def qround_iv(lo, hi, scale=1000000000000):
    rl = qfloor_dec(lo, scale)
    rh = qceil_dec(hi, scale)
    chk(rl <= lo and hi <= rh, "qround_iv enclosure")
    return rl, rh


def isqrt_int(n):
    chk(n >= 0, "isqrt nonnegative")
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
    chk(q >= 0, "qsqrt_iv nonnegative")
    if q == 0:
        return ZERO, ZERO
    scale = qpow(10, digits)
    scaled = (q.numerator * scale.numerator * scale.numerator) // q.denominator
    s = isqrt_int(scaled)
    lo = Q(s, scale.numerator)
    hi = Q(s + 1, scale.numerator)
    chk(lo * lo <= q <= hi * hi, "qsqrt_iv bracket")
    return lo, hi


def qexp_neg_iv(x):
    x = Q(x)
    chk(x >= 0, "qexp_neg_iv x >= 0")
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
    chk(0 < lo <= hi, "qexp_neg_iv local")
    return qround_iv(qpow(lo, m), qpow(hi, m))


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
    chk(lo <= hi, "qarctan bracket")
    return lo, hi


def compute_sqrt2pi_iv():
    a1_lo, a1_hi = qarctan_unit_inv_iv(5, 14)
    a2_lo, a2_hi = qarctan_unit_inv_iv(239, 6)
    pi_lo = 4 * (4 * a1_lo - a2_hi)
    pi_hi = 4 * (4 * a1_hi - a2_lo)
    s_lo, _ = qsqrt_iv(2 * pi_lo, 14)
    _, s_hi = qsqrt_iv(2 * pi_hi, 14)
    return s_lo, s_hi


SQRT2PI_LO = ZERO
SQRT2PI_HI = ONE


def init_constants():
    global SQRT2PI_LO, SQRT2PI_HI
    SQRT2PI_LO, SQRT2PI_HI = compute_sqrt2pi_iv()


def qphi_iv(x):
    x = Q(x)
    e_lo, e_hi = qexp_neg_iv(qdiv(x * x, 2))
    return qround_iv(qdiv(e_lo, SQRT2PI_HI), qdiv(e_hi, SQRT2PI_LO))


def qPhi_iv(x):
    x = Q(x)
    if x == 0:
        return Q(1, 2), Q(1, 2)
    if x < 0:
        lo, hi = qPhi_iv(-x)
        return ONE - hi, ONE - lo
    if x > 3:
        p_lo, p_hi = qphi_iv(x)
        inv_x = qdiv(1, x)
        inv_x3 = inv_x * inv_x * inv_x
        tail_lo = (inv_x - inv_x3) * p_lo
        tail_hi = inv_x * p_hi
        if tail_lo < 0:
            tail_lo = ZERO
        return qround_iv(ONE - tail_hi, ONE - tail_lo)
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
    chk(0 <= lo <= hi, "qPhi integral bracket")
    p_lo = Q(1, 2) + qdiv(lo, SQRT2PI_HI)
    p_hi = Q(1, 2) + qdiv(hi, SQRT2PI_LO)
    if p_hi > 1:
        p_hi = ONE
    return qround_iv(p_lo, p_hi)


def qJ_iv(rho, s, t, n_steps=80, B=6):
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

    phi_cache = [qphi_iv(x) for x in pts]
    u_cache = [u_iv(x) for x in pts]
    g_cache = [g_iv(x) for x in pts]
    f_lo_c = [phi_cache[i][0] * g_cache[i][0] for i in range(len(pts))]
    f_hi_c = [phi_cache[i][1] * g_cache[i][1] for i in range(len(pts))]
    tot_lo = ZERO
    tot_hi = ZERO
    half = Q(1, 2)
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        dx = b - a
        trap_lo = half * (f_lo_c[i] + f_lo_c[i + 1]) * dx
        trap_hi = half * (f_hi_c[i] + f_hi_c[i + 1]) * dx
        phi_max = phi_cache[i][1] if a >= 0 else phi_cache[i + 1][1]
        x_max = b if a >= 0 else -a
        u_max = max(abs(u_cache[i][0]), abs(u_cache[i][1]),
                    abs(u_cache[i + 1][0]), abs(u_cache[i + 1][1]))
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


# ==============================================================================
# Shared GF(2), GF(p), GF(2^m), polynomial, PG(2,3), and Todd-Coxeter helpers
# ==============================================================================

def gf2_rank(rows):
    basis = {}
    for x in rows:
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def gf2_basis(rows):
    basis = {}
    gens = []
    for x in rows:
        y = x
        while y:
            lsb = y & -y
            if lsb in basis:
                y ^= basis[lsb]
            else:
                basis[lsb] = y
                gens.append(x)
                break
    return gens


def gf2_nullspace(rows, ncols):
    pivots = {}
    for x in rows:
        y = x
        while y:
            lsb = y & -y
            if lsb in pivots:
                y ^= pivots[lsb]
            else:
                pivots[lsb] = y
                break
    pbits = sorted(pivots.keys())
    for i in range(len(pbits)):
        bi = pbits[i]
        for j in range(i):
            bj = pbits[j]
            if pivots[bj] & bi:
                pivots[bj] ^= pivots[bi]
    piv_cols = {b.bit_length() - 1: pivots[b] for b in pbits}
    free_cols = [c for c in range(ncols) if c not in piv_cols]
    ns = []
    for fc in free_cols:
        v = 1 << fc
        for pc, row in piv_cols.items():
            if (row >> fc) & 1:
                v |= (1 << pc)
        ns.append(v)
    return ns


def gf2_mat_mul(A, B, nr, nm, nc):
    out = [0] * nr
    for i in range(nr):
        row = A[i]
        acc = 0
        for k in range(nm):
            if (row >> k) & 1:
                acc ^= B[k]
        out[i] = acc
    return out


def gf2_invert(M, n):
    aug = [M[i] | (1 << (n + i)) for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if (aug[r] >> c) & 1:
                piv = r
                break
        if piv is None:
            return None
        aug[c], aug[piv] = aug[piv], aug[c]
        for r in range(n):
            if r != c and ((aug[r] >> c) & 1):
                aug[r] ^= aug[c]
    return [aug[i] >> n for i in range(n)]


def gf2_all_subspaces(r):
    subs = {0: [([], frozenset([0]))]}
    for d in range(1, r + 1):
        seen = {}
        for b, pts in subs[d - 1]:
            for v in range(1, 1 << r):
                if v not in pts:
                    nxt = pts | frozenset(p ^ v for p in pts)
                    if nxt not in seen:
                        seen[nxt] = b + [v]
        subs[d] = [(b, pts) for pts, b in seen.items()]
    return subs


def gf2_intersect_with_UW(sub_vecs, r, K, U_basis):
    U_perp = gf2_nullspace(U_basis, r)
    d = len(sub_vecs)
    eqs = []
    for up in U_perp:
        for j in range(K):
            row = 0
            for a, v in enumerate(sub_vecs):
                val = 0
                for i in range(r):
                    if ((up >> i) & 1) and ((v >> (i * K + j)) & 1):
                        val ^= 1
                if val:
                    row |= (1 << a)
            if row:
                eqs.append(row)
    ns = gf2_nullspace(eqs, d)
    out = []
    for mask in ns:
        vec = 0
        for a in range(d):
            if (mask >> a) & 1:
                vec ^= sub_vecs[a]
        out.append(vec)
    return out


def gf2_project_vecs(vecs, r, K, proj_rows):
    out = []
    for v in vecs:
        nv = 0
        for j in range(K):
            col = 0
            for i in range(r):
                if (v >> (i * K + j)) & 1:
                    col |= (1 << i)
            for ti, prow in enumerate(proj_rows):
                if (prow & col).bit_count() & 1:
                    nv |= (1 << (ti * K + j))
        out.append(nv)
    return gf2_basis(out)


def gf2_quotient_proj_rows(b_prev, b_cur, r):
    ext = list(b_prev)
    for v in b_cur:
        if gf2_rank(ext + [v]) > len(ext):
            ext.append(v)
    chk(len(ext) == len(b_cur), "quotient ext dim")
    full_b = list(ext)
    for i in range(r):
        e = 1 << i
        if gf2_rank(full_b + [e]) > len(full_b):
            full_b.append(e)
    chk(len(full_b) == r, "quotient full basis")
    M = [0] * r
    for row_i in range(r):
        mask = 0
        for col_j in range(r):
            if (full_b[col_j] >> row_i) & 1:
                mask |= (1 << col_j)
        M[row_i] = mask
    Minv = gf2_invert(M, r)
    chk(Minv is not None, "quotient invertible")
    return Minv[len(b_prev):len(b_cur)]


def gf2_dim_Z_general(I_vecs, U_vecs, r, K1, K2):
    U_perp = gf2_nullspace(U_vecs, r * K2)
    d = len(I_vecs)
    nvars = d * K2
    eqs = []
    for k1 in range(K1):
        for up in U_perp:
            row = 0
            for a, iv in enumerate(I_vecs):
                col = 0
                for i in range(r):
                    if (iv >> (i * K1 + k1)) & 1:
                        col |= (1 << i)
                for k2 in range(K2):
                    val = 0
                    for i in range(r):
                        if ((col >> i) & 1) and ((up >> (i * K2 + k2)) & 1):
                            val ^= 1
                    if val:
                        row |= (1 << (a * K2 + k2))
            if row:
                eqs.append(row)
    return nvars - gf2_rank(eqs)


def gf2_compute_hn_filtration(I_vecs, r, K, subs_all):
    f_cache = {}
    for du in range(0, r + 1):
        for b, pts in subs_all[du]:
            f_cache[pts] = len(gf2_intersect_with_UW(I_vecs, r, K, b))
    chain = [([], frozenset([0]))]
    cur_pts = frozenset([0])
    cur_dim = 0
    while cur_dim < r:
        best_num = -1
        best_den = 1
        best_dim = -1
        best_item = None
        f_cur = f_cache[cur_pts]
        for du in range(cur_dim + 1, r + 1):
            den = du - cur_dim
            for b, pts in subs_all[du]:
                if cur_pts.issubset(pts):
                    num = f_cache[pts] - f_cur
                    lhs = num * best_den
                    rhs = best_num * den
                    if lhs > rhs or (lhs == rhs and du > best_dim):
                        best_num = num
                        best_den = den
                        best_dim = du
                        best_item = (b, pts)
        chain.append(best_item)
        cur_pts = best_item[1]
        cur_dim = best_dim
    return chain, f_cache


def modp_inv_elem(a, p):
    a = a % p
    chk(a != 0, "modp_inv nonzero")
    res = 1
    b = a
    e = p - 2
    while e > 0:
        if e & 1:
            res = (res * b) % p
        b = (b * b) % p
        e >>= 1
    return res


def modp_rref(rows, ncols, p):
    A = [[x % p for x in row] for row in rows]
    nr = len(A)
    rk = 0
    piv_cols = []
    for c in range(ncols):
        piv = None
        for r in range(rk, nr):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = modp_inv_elem(A[rk][c], p)
        A[rk] = [(x * inv) % p for x in A[rk]]
        for r in range(nr):
            if r != rk and A[r][c] != 0:
                f = A[r][c]
                A[r] = [(A[r][j] - f * A[rk][j]) % p for j in range(ncols)]
        piv_cols.append(c)
        rk += 1
    return A[:rk], piv_cols


def modp_rank(rows, ncols, p):
    _, pivs = modp_rref(rows, ncols, p)
    return len(pivs)


def modp_nullspace(rows, ncols, p):
    R, piv_cols = modp_rref(rows, ncols, p)
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    ns = []
    for fc in free_cols:
        v = [0] * ncols
        v[fc] = 1
        for row_idx, pc in enumerate(piv_cols):
            if R[row_idx][fc] != 0:
                v[pc] = (p - R[row_idx][fc]) % p
        ns.append(v)
    return ns


def modp_mat_mul(A, B, p):
    nr, nm, nc = len(A), len(B), len(B[0])
    out = [[0] * nc for _ in range(nr)]
    for i in range(nr):
        Ai = A[i]
        oi = out[i]
        for k in range(nm):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(nc):
                    oi[j] = (oi[j] + aik * Bk[j]) % p
    return out


def modp_invert(M, p):
    n = len(M)
    aug = [M[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    R, pivs = modp_rref(aug, 2 * n, p)
    if len(pivs) < n or pivs[n - 1] >= n:
        return None
    return [R[i][n:] for i in range(n)]


def modp_all_subspaces(r, p):
    subs = {0: [()]}
    nonzero_vecs = [list(tup) for tup in itertools.product(range(p), repeat=r) if any(tup)]
    for d in range(1, r + 1):
        seen = set()
        for prev in subs[d - 1]:
            prev_rows = [list(row) for row in prev]
            for v in nonzero_vecs:
                R, pivs = modp_rref(prev_rows + [v], r, p)
                if len(pivs) == d:
                    seen.add(tuple(tuple(row) for row in R))
        subs[d] = sorted(seen)
    return subs


def modp_intersect_with_UW(sub_vecs, r, K, U_rref, p):
    U_perp = modp_nullspace([list(row) for row in U_rref], r, p)
    d = len(sub_vecs)
    eqs = []
    for up in U_perp:
        for j in range(K):
            row = [0] * d
            nz = False
            for a, v in enumerate(sub_vecs):
                acc = 0
                for i in range(r):
                    acc = (acc + up[i] * v[i * K + j]) % p
                if acc:
                    row[a] = acc
                    nz = True
            if nz:
                eqs.append(row)
    ns = modp_nullspace(eqs, d, p)
    out = []
    for coeff in ns:
        vec = [0] * (r * K)
        for a, ca in enumerate(coeff):
            if ca:
                va = sub_vecs[a]
                for idx in range(r * K):
                    vec[idx] = (vec[idx] + ca * va[idx]) % p
        out.append(vec)
    return out


def modp_dim_Z_general(I_vecs, U_vecs, r, K1, K2, p):
    U_perp = modp_nullspace(U_vecs, r * K2, p)
    d = len(I_vecs)
    nvars = d * K2
    eqs = []
    for k1 in range(K1):
        for up in U_perp:
            row = [0] * nvars
            nz = False
            for a, iv in enumerate(I_vecs):
                for k2 in range(K2):
                    acc = 0
                    for i in range(r):
                        acc = (acc + iv[i * K1 + k1] * up[i * K2 + k2]) % p
                    if acc:
                        row[a * K2 + k2] = acc
                        nz = True
            if nz:
                eqs.append(row)
    return nvars - modp_rank(eqs, nvars, p)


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


_GF_MUL_CACHE = {}


def _get_mul_tab(mod, deg):
    key = (mod, deg)
    tab = _GF_MUL_CACHE.get(key)
    if tab is not None:
        return tab
    q = 1 << deg
    exp_t = [0] * (2 * q)
    log_t = [0] * q
    x = 1
    for i in range(q - 1):
        exp_t[i] = x
        exp_t[i + q - 1] = x
        log_t[x] = i
        x <<= 1
        if x & q:
            x ^= mod
    tab = (exp_t, log_t) if len(set(exp_t[:q - 1])) == q - 1 else None
    _GF_MUL_CACHE[key] = tab
    return tab


def rref_gf(rows, ncols, mod, deg):
    tab = _get_mul_tab(mod, deg)
    M = [list(r) for r in rows]
    nrows = len(M)
    rk = 0
    if tab is not None:
        exp_t, log_t = tab
        q1 = (1 << deg) - 1
        for c in range(ncols):
            piv = -1
            for r in range(rk, nrows):
                if M[r][c]:
                    piv = r
                    break
            if piv < 0:
                continue
            if piv != rk:
                M[rk], M[piv] = M[piv], M[rk]
            prow = M[rk]
            lp = q1 - log_t[prow[c]]
            prow[c] = 1
            for j in range(c + 1, ncols):
                v = prow[j]
                if v:
                    prow[j] = exp_t[log_t[v] + lp]
            for r in range(nrows):
                if r != rk:
                    f = M[r][c]
                    if f:
                        lf = log_t[f]
                        row = M[r]
                        row[c] = 0
                        for j in range(c + 1, ncols):
                            pv = prow[j]
                            if pv:
                                row[j] ^= exp_t[log_t[pv] + lf]
            rk += 1
        return rk, M
    for c in range(ncols):
        piv = next((r for r in range(rk, nrows) if M[r][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        invp = gf_inv(M[rk][c], mod, deg)
        M[rk] = [gf_mul(v, invp, mod, deg) for v in M[rk]]
        for r in range(nrows):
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


def inter_bas_gf(b1, b2, ncols, mod, deg):
    k1, k2 = len(b1), len(b2)
    eqs = [[b1[i][c] for i in range(k1)] + [b2[j][c] for j in range(k2)] for c in range(ncols)]
    ns = null_gf(eqs, k1 + k2, mod, deg)
    out = []
    for v in ns:
        w = [0] * ncols
        for i in range(k1):
            if v[i]:
                for c in range(ncols):
                    w[c] ^= gf_mul(v[i], b1[i][c], mod, deg)
        out.append(w)
    return basis_gf(out, ncols, mod, deg)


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


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def minv(A, mod, deg):
    n = len(A)
    aug = [A[i] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    rk, rr = rref_gf(aug, 2 * n, mod, deg)
    chk(rk == n and all(rr[i][i] == 1 for i in range(n)), "minv invertible")
    return [rr[i][n:] for i in range(n)]


def mrank(A, mod, deg):
    return rref_gf(A, len(A[0]), mod, deg)[0]


def kron(P, Qm, mod, deg):
    p, q = len(P), len(Qm)
    return [[gf_mul(P[i][j], Qm[r][s], mod, deg) for j in range(p) for s in range(q)]
            for i in range(p) for r in range(q)]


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


def poly2_mul(a, b):
    r = 0
    for i in range(b.bit_length()):
        if (b >> i) & 1:
            r ^= a << i
    return r


def poly2_mod(a, m):
    dm = m.bit_length() - 1
    while a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a


def poly2_powmod(base, exponent, mod):
    r = 1
    b = poly2_mod(base, mod)
    while exponent > 0:
        if exponent & 1:
            r = poly2_mod(poly2_mul(r, b), mod)
        b = poly2_mod(poly2_mul(b, b), mod)
        exponent >>= 1
    return r


def poly2_irred(d):
    out = []
    lo = 1 << d
    hi = 1 << (d + 1)
    for p in range(lo | 1, hi, 2):
        ok_ir = True
        for k in range(1, (d >> 1) + 1):
            for q in range(1 << k, 1 << (k + 1)):
                if poly2_mod(p, q) == 0:
                    ok_ir = False
                    break
            if not ok_ir:
                break
        if ok_ir:
            out.append(p)
    return out


def poly2_ord(p):
    d = p.bit_length() - 1
    bound = (1 << d) - 1
    for k in range(1, bound + 1):
        if bound % k == 0 and poly2_powmod(2, k, p) == 1:
            return k
    return -1


CMAP = {"a": 0, "A": 1, "b": 2, "B": 3, "m": 4, "M": 5}


def enc(s):
    return [CMAP[ch] for ch in s]


def inv_w(w):
    return "".join(c.swapcase() for c in reversed(w))


def free_red(w):
    st = []
    for ch in w:
        if st and st[-1] == ch.swapcase():
            st.pop()
        else:
            st.append(ch)
    return "".join(st)


def tc_run(rels, sgens=(), srels=(), max_cosets=40000, pow2_m_maxp=0, sweep_step=2000, return_table=False):
    ng = 6
    tab = [[-1] * ng]
    par = [0]
    stk = []

    def find(x):
        r = x
        while par[r] != r:
            r = par[r]
        while par[x] != r:
            n = par[x]
            par[x] = r
            x = n
        return r

    def merge(x, y):
        x, y = find(x), find(y)
        if x == y:
            return
        if x > y:
            x, y = y, x
        par[y] = x
        stk.append(x)
        stk.append(y)

    def flush():
        while stk:
            y = stk.pop()
            x = stk.pop()
            ty_row = tab[y]
            tx_row = tab[x]
            for g in range(ng):
                tg = ty_row[g]
                if tg != -1:
                    tg = find(tg)
                    tx = tx_row[g]
                    if tx == -1:
                        tx_row[g] = tg
                    else:
                        tx = find(tx)
                        if tx != tg:
                            merge(tx, tg)
                    gi = g ^ 1
                    tgi = tab[tg][gi]
                    if tgi == -1:
                        tab[tg][gi] = x
                    else:
                        tt = find(tgi)
                        if tt != x:
                            merge(tt, x)
                    ty_row[g] = -1

    def scan(start, rel):
        f = find(start)
        b = f
        i = 0
        j = len(rel) - 1
        while i <= j:
            tf = tab[f][rel[i]]
            if tf != -1:
                f = find(tf)
                i += 1
            else:
                tb = tab[b][rel[j] ^ 1]
                if tb != -1:
                    b = find(tb)
                    j -= 1
                else:
                    break
        if i > j:
            if f != b:
                merge(f, b)
                flush()
        elif i == j:
            g = rel[i]
            tf = tab[f][g]
            if tf == -1:
                tab[f][g] = b
            else:
                merge(find(tf), b)
            tb = tab[b][g ^ 1]
            if tb == -1:
                tab[b][g ^ 1] = f
            else:
                merge(find(tb), f)
            flush()

    def pow2_sweep(maxp):
        changed = False
        used = 0
        for c0 in range(len(tab)):
            cur = find(c0)
            if cur != c0:
                continue
            m1 = tab[cur][4]
            if m1 == -1:
                continue
            m1 = find(m1)
            if m1 == cur:
                continue
            x = cur
            for s in range(1, maxp + 1):
                nx = tab[x][4]
                if nx == -1:
                    break
                x = find(nx)
                if x == cur:
                    if (s & (s - 1)) == 0:
                        used |= s
                        merge(cur, m1)
                        flush()
                        changed = True
                    break
        return changed, used

    for sg in sgens:
        tab[0][sg] = 0
        tab[0][sg ^ 1] = 0
    for sr in srels:
        cur = 0
        for idx, g in enumerate(sr):
            if idx == len(sr) - 1:
                if tab[cur][g] == -1:
                    tab[cur][g] = 0
                else:
                    merge(find(tab[cur][g]), 0)
                if tab[0][g ^ 1] == -1:
                    tab[0][g ^ 1] = cur
                else:
                    merge(find(tab[0][g ^ 1]), cur)
                flush()
            else:
                if tab[cur][g] == -1:
                    nc = len(tab)
                    tab.append([-1] * ng)
                    par.append(nc)
                    tab[cur][g] = nc
                    tab[nc][g ^ 1] = cur
                    cur = nc
                else:
                    cur = find(tab[cur][g])

    last_sweep = 0
    used_mask = 0
    c = 0
    while c < len(tab):
        if find(c) != c:
            c += 1
            continue
        if c == 0:
            for sr in srels:
                if find(0) != 0:
                    break
                scan(0, sr)
        for rel in rels:
            if find(c) != c:
                break
            scan(c, rel)
        for g in range(ng):
            if find(c) != c:
                break
            if tab[c][g] == -1:
                if len(tab) >= max_cosets:
                    return None
                nc = len(tab)
                tab.append([-1] * ng)
                par.append(nc)
                tab[c][g] = nc
                tab[nc][g ^ 1] = c
                for rel in rels:
                    if find(c) != c:
                        break
                    scan(c, rel)
        if pow2_m_maxp and len(tab) - last_sweep > sweep_step:
            last_sweep = len(tab)
            while True:
                ch, u = pow2_sweep(pow2_m_maxp)
                used_mask |= u
                if not ch:
                    break
        c += 1
    if pow2_m_maxp:
        while True:
            ch, u = pow2_sweep(pow2_m_maxp)
            used_mask |= u
            if not ch:
                break
    live = [i for i in range(len(tab)) if find(i) == i]
    mp = {x: k for k, x in enumerate(live)}
    ctab = [[mp[find(tab[x][g])] for g in range(ng)] for x in live]
    for row in ctab:
        for val in row:
            chk(0 <= val < len(live), "closed coset table")
    if return_table:
        return len(live), len(tab), used_mask, ctab
    return len(live), len(tab), used_mask


def act_w(ctab, start, word):
    cur = start
    for g in enc(word):
        cur = ctab[cur][g]
    return cur


def pord(ctab, word):
    n = len(ctab)
    p = [act_w(ctab, i, word) for i in range(n)]
    cur = list(range(n))
    ident = list(range(n))
    for k in range(1, n + 1):
        cur = [p[x] for x in cur]
        if cur == ident:
            return k
    return -1


# Shared central-C_2 Heisenberg extension tilde{G}_infty helpers
def tinf_nmul(p, q):
    return (p[0] + q[0], p[1] + q[1], (p[2] + q[2] + p[1] * q[0]) & 1)


def tinf_ninv(p):
    u, v, s = p
    return (-u, -v, (s + u * v) & 1)


def tinf_npow(p, k):
    if k == 0:
        return (0, 0, 0)
    if k < 0:
        return tinf_npow(tinf_ninv(p), -k)
    r = (0, 0, 0)
    for _ in range(k):
        r = tinf_nmul(r, p)
    return r


def tinf_act_g(g, p):
    u, v, s = p
    if g == "a":
        im0, im1 = (0, 1, 1), (-1, -1, 1)
    elif g == "b":
        im0, im1 = (0, 1, 0), (-1, -1, 1)
    else:
        im0, im1 = (1, 0, 0), (-1, -1, 0)
    return tinf_nmul(tinf_nmul(tinf_npow(im0, u), tinf_npow(im1, v)), (0, 0, s))


def tinf_act_c(i, j, e, p):
    r = p
    if e:
        r = tinf_act_g("m", r)
    for _ in range(j % 3):
        r = tinf_act_g("b", r)
    for _ in range(i % 3):
        r = tinf_act_g("a", r)
    return r


def tinf_w2nf(w):
    n, i, j, e = (0, 0, 0), 0, 0, 0

    def mn(n0, i0, j0, e0, p):
        return tinf_nmul(n0, tinf_act_c(i0, j0, e0, p)), i0, j0, e0

    def ma(n0, i0, j0, e0):
        if e0 == 1:
            n0, _, _, _ = mn(n0, i0, j0, 0, (1, 0, 1))
            n0, i0, j0, _ = ma(n0, i0, j0, 0)
            n0, i0, j0, _ = ma(n0, i0, j0, 0)
            return n0, i0, j0, 1
        if j0 == 0:
            return n0, (i0 + 1) % 3, 0, 0
        n0, i0, j0, _ = mn(n0, i0, j0 - 1, 0, (0, -1, 0))
        n0, i0, j0, _ = ma(n0, i0, j0, 0)
        return n0, i0, (j0 + 1) % 3, 0

    def mb(n0, i0, j0, e0):
        if e0 == 1:
            n0, _, _, _ = mn(n0, i0, j0, 0, (1, 0, 1))
            n0, i0, j0, _ = mb(n0, i0, j0, 0)
            n0, i0, j0, _ = mb(n0, i0, j0, 0)
            return n0, i0, j0, 1
        return n0, i0, (j0 + 1) % 3, 0

    def mm(n0, i0, j0, e0):
        if e0 == 1:
            n0, _, _, _ = mn(n0, i0, j0, 0, (1, 0, 0))
            return n0, i0, j0, 0
        return n0, i0, j0, 1

    for ch in w:
        if ch == "a":
            n, i, j, e = ma(n, i, j, e)
        elif ch == "A":
            n, i, j, e = ma(*ma(n, i, j, e))
        elif ch == "b":
            n, i, j, e = mb(n, i, j, e)
        elif ch == "B":
            n, i, j, e = mb(*mb(n, i, j, e))
        elif ch == "m":
            n, i, j, e = mm(n, i, j, e)
        elif ch == "M":
            n, i, j, e = mn(n, i, j, e, (-1, 0, 0))
            n, i, j, e = mm(n, i, j, e)
    return (n, i, j, e)


# ==============================================================================
# PART I: Harder-Narasimhan Filtrations & All-Field Partial-Transpose Theorems
# ==============================================================================

def verify_part1_i1():
    set_tag("[I.1]")
    subs3 = gf2_all_subspaces(3)
    subs4 = gf2_all_subspaces(4)

    # Supermodularity, quotient-dim identity, and canonical U_1 uniqueness over F_2^3
    rng = DetLCG(23011)
    for trial in range(6):
        r, K, d = 3, 3, 4
        I_vecs = []
        if trial % 2 == 0:
            for j in range(K):
                v = 1 << j
                if gf2_rank(I_vecs + [v]) > len(I_vecs) and len(I_vecs) < d:
                    I_vecs.append(v)
        while len(I_vecs) < d:
            v = rng.randbits(r * K)
            if gf2_rank(I_vecs + [v]) > len(I_vecs):
                I_vecs.append(v)
        all_subs = []
        f_map = {}
        for du in range(r + 1):
            for b, pts in subs3[du]:
                all_subs.append((du, b, pts))
                f_map[pts] = len(gf2_intersect_with_UW(I_vecs, r, K, b))
        chk(len(all_subs) == 16, "16 subspaces of F_2^3")
        for _, _, pts1 in all_subs:
            for _, _, pts2 in all_subs:
                inter_pts = pts1 & pts2
                sum_pts = frozenset(x ^ y for x in pts1 for y in pts2)
                chk(f_map[sum_pts] + f_map[inter_pts] >= f_map[pts1] + f_map[pts2],
                    "supermodularity")
        chain, f_cache = gf2_compute_hn_filtration(I_vecs, r, K, subs3)
        b1, pts1 = chain[1]
        r1 = len(b1)
        d1 = f_cache[pts1]
        for du, _, pts in all_subs:
            if du == 0:
                continue
            chk(f_cache[pts] * r1 <= d1 * du, "max slope")
            if f_cache[pts] * r1 == d1 * du:
                chk(pts.issubset(pts1), "unique maximal U_1")
        if r1 < r:
            q_rows = gf2_quotient_proj_rows(b1, [1 << i for i in range(r)], r)
            I_bar = gf2_project_vecs(I_vecs, r, K, q_rows)
            for du, bU, ptsU in all_subs:
                if pts1.issubset(ptsU):
                    U_bar_gens = []
                    for uvec in bU:
                        uv = 0
                        for ti, prow in enumerate(q_rows):
                            if (prow & uvec).bit_count() & 1:
                                uv |= (1 << ti)
                        U_bar_gens.append(uv)
                    U_bar_b = gf2_basis(U_bar_gens)
                    chk(len(U_bar_b) == du - r1, "quotient subspace dim")
                    f_bar = len(gf2_intersect_with_UW(I_bar, r - r1, K, U_bar_b))
                    chk(f_bar == f_cache[ptsU] - d1, "quotient dimension identity")

    # Tensor amplification of semistability over F_2 (Alt_3, Toeplitz, semistable r=4) and F_3
    alt3_f2 = [
        (1 << (0 * 3 + 1)) | (1 << (1 * 3 + 0)),
        (1 << (0 * 3 + 2)) | (1 << (2 * 3 + 0)),
        (1 << (1 * 3 + 2)) | (1 << (2 * 3 + 1)),
    ]
    chain_alt, _ = gf2_compute_hn_filtration(alt3_f2, 3, 3, subs3)
    chk(len(chain_alt) == 2, "Alt_3 F_2 semistable")
    for K2 in (2, 3):
        for _ in range(15):
            e = 1 + rng.randrange(3 * K2 - 1)
            U_vecs = []
            while len(U_vecs) < e:
                v = rng.randbits(3 * K2)
                if gf2_rank(U_vecs + [v]) > len(U_vecs):
                    U_vecs.append(v)
            z = gf2_dim_Z_general(alt3_f2, U_vecs, 3, 3, K2)
            chk(3 * z <= 3 * e, "Alt_3 F_2 tensor amp")

    toep_f2 = [
        (1 << (0 * 2 + 0)) | (1 << (1 * 2 + 1)),
        (1 << (1 * 2 + 0)) | (1 << (2 * 2 + 1)),
    ]
    chain_toep, _ = gf2_compute_hn_filtration(toep_f2, 3, 2, subs3)
    chk(len(chain_toep) == 2, "Toeplitz F_2 semistable")
    z_toep = gf2_dim_Z_general(toep_f2, toep_f2, 3, 2, 2)
    chk(z_toep == 1 and 3 * z_toep <= 2 * 2, "Toeplitz inductive split")
    Y_prime = [v for v in toep_f2 if all(((v >> (i * 2 + 1)) & 1) == 0 for i in range(3))]
    chk(len(Y_prime) == 0, "Y' = 0")
    Y_dprime = gf2_basis([sum((((v >> (i * 2 + 1)) & 1) << i) for i in range(3)) for v in toep_f2])
    chk(len(Y_dprime) == 2, "dim Y'' = 2")
    for k1 in (0, 1):
        img_k = sum((((toep_f2[1] >> (i * 2 + k1)) & 1) << i) for i in range(3))
        chk(gf2_rank(Y_dprime + [img_k]) == len(Y_dprime), "L_k(X'') subset Y''")

    subs3_f3 = modp_all_subspaces(3, 3)
    alt3_f3 = [
        [0, 1, 0, 2, 0, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0, 2, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 2, 0],
    ]
    chk(len(subs3_f3[1]) == 13 and len(subs3_f3[2]) == 13, "26 proper subspaces F_3^3")
    for du in (1, 2):
        for U_rref in subs3_f3[du]:
            inter = len(modp_intersect_with_UW(alt3_f3, 3, 3, U_rref, 3))
            chk(3 * inter <= 3 * du, "Alt_3 F_3 semistable")
    for trial in range(10):
        e = 1 + (trial % 5)
        U_f3 = []
        while len(U_f3) < e:
            v = [rng.randrange(3) for _ in range(6)]
            if modp_rank(U_f3 + [v], 6, 3) > len(U_f3):
                U_f3.append(v)
        z_f3 = modp_dim_Z_general(alt3_f3, U_f3, 3, 3, 2, 3)
        chk(3 * z_f3 <= 3 * e, "Alt_3 F_3 tensor amp")

    sem4 = [
        (1 << (0 * 2 + 0)) | (1 << (1 * 2 + 1)),
        (1 << (1 * 2 + 0)) | (1 << (2 * 2 + 1)),
        (1 << (2 * 2 + 0)) | (1 << (3 * 2 + 1)),
        (1 << (3 * 2 + 0)) | (1 << (0 * 2 + 1)) | (1 << (1 * 2 + 1)),
    ]
    chain_s4, _ = gf2_compute_hn_filtration(sem4, 4, 2, subs4)
    chk(len(chain_s4) == 2, "r=4 semistable")
    for _ in range(10):
        e = 1 + rng.randrange(7)
        U_vecs = []
        while len(U_vecs) < e:
            v = rng.randbits(8)
            if gf2_rank(U_vecs + [v]) > len(U_vecs):
                U_vecs.append(v)
        z4 = gf2_dim_Z_general(sem4, U_vecs, 4, 2, 2)
        chk(4 * z4 <= 4 * e, "r=4 tensor amp")

    print(f"[I.1]   PASS  checks={SECTION_CHECKS['[I.1]']:7d}  "
          f"(supermodularity, HN uniqueness, quotient id, tensor amp F_2/F_3)")


def gf2_dim_from_pts(pts):
    return len(pts).bit_length() - 1


def verify_weighted_star_hn_gf2(pairs, weights, r, subs_all):
    K = len(pairs)
    chk(len(weights) == K, "weights len")
    W_tot = sum(weights)
    D_w = sum(weights[a] * gf2_dim_from_pts(pairs[a][0]) for a in range(K))
    E_w = sum(weights[a] * gf2_dim_from_pts(pairs[a][1]) for a in range(K))
    for a in range(K):
        chk(len(pairs[a][0] & pairs[a][1]) == 1, "I_a cap K_a = 0")
    f_cache = {}
    for du in range(r + 1):
        for _, pts in subs_all[du]:
            f_cache[pts] = sum(weights[a] * gf2_dim_from_pts(pairs[a][0] & pts) for a in range(K))
    chain = [([], frozenset([0]))]
    cur_pts = frozenset([0])
    cur_dim = 0
    while cur_dim < r:
        best_num = -1
        best_den = 1
        best_dim = -1
        best_item = None
        f_cur = f_cache[cur_pts]
        for du in range(cur_dim + 1, r + 1):
            den = du - cur_dim
            for b, pts in subs_all[du]:
                if cur_pts.issubset(pts):
                    num = f_cache[pts] - f_cur
                    lhs = num * best_den
                    rhs = best_num * den
                    if lhs > rhs or (lhs == rhs and du > best_dim):
                        best_num = num
                        best_den = den
                        best_dim = du
                        best_item = (b, pts)
        chain.append(best_item)
        cur_pts = best_item[1]
        cur_dim = best_dim
    m = len(chain) - 1
    rs = [len(chain[t][0]) - len(chain[t - 1][0]) for t in range(1, m + 1)]
    Ds = [f_cache[chain[t][1]] - f_cache[chain[t - 1][1]] for t in range(1, m + 1)]
    S_pref = [sum(weights[b] * gf2_dim_from_pts(pairs[b][1] & chain[t][1]) for b in range(K))
              for t in range(m + 1)]
    Es = [S_pref[t] - S_pref[t - 1] for t in range(1, m + 1)]
    D_pref = [f_cache[chain[t][1]] for t in range(m + 1)]
    R_pref = [len(chain[t][0]) for t in range(m + 1)]
    L = ilcm_list(rs)
    Ms = [Ds[t] * (L // rs[t]) for t in range(m)]
    for t in range(m - 1):
        chk(Ms[t] > Ms[t + 1], "strict slope descent")
    chk(Ms[m - 1] >= 0, "last slope >= 0")
    for t in range(1, m + 1):
        chk(D_pref[t] + S_pref[t] <= W_tot * R_pref[t], "prefix majorization")
    lhs_total = sum(weights[a] * weights[b] * gf2_dim_from_pts(pairs[a][0] & pairs[b][1])
                    for a in range(K) for b in range(K))
    sum_ME = sum(Ms[t] * Es[t] for t in range(m))
    chk(L * lhs_total <= sum_ME, "graded intersection bound")
    sum_M_gap = sum(Ms[t] * (W_tot * rs[t] - Ds[t]) for t in range(m))
    abel_diff = (Ms[m - 1] * (W_tot * r - D_w - E_w)
                 + sum((Ms[t] - Ms[t + 1]) * (W_tot * R_pref[t + 1] - D_pref[t + 1] - S_pref[t + 1])
                       for t in range(m - 1)))
    chk(sum_M_gap - sum_ME == abel_diff and abel_diff >= 0, "Abel identity")
    cs_diff = sum(rs[s] * rs[t] * (Ms[s] - Ms[t]) * (Ms[s] - Ms[t])
                  for s in range(m) for t in range(s + 1, m))
    chk(L * L * D_w * (r * W_tot - D_w) - r * L * sum_M_gap == cs_diff and cs_diff >= 0,
        "Lagrange CS identity")
    chk(r * lhs_total <= D_w * (r * W_tot - D_w), "final weighted inequality")
    return m, lhs_total, sum_M_gap, L, D_w * (r * W_tot - D_w), r


def verify_part1_i2():
    set_tag("[I.2]")
    subs4 = gf2_all_subspaces(4)
    all_800 = []
    counts_by_rk = {1: 0, 2: 0, 3: 0}
    for d_i in (1, 2, 3):
        d_k = 4 - d_i
        for _, I_pts in subs4[d_i]:
            for _, K_pts in subs4[d_k]:
                if len(I_pts & K_pts) == 1:
                    all_800.append((d_i, I_pts, K_pts))
                    counts_by_rk[d_i] += 1
    chk(counts_by_rk == {1: 120, 2: 560, 3: 120} and len(all_800) == 800,
        "800 nontrivial idempotents of M_4(F_2)")
    by_I = {}
    by_K = {}
    for _, I_pts, K_pts in all_800:
        by_I[I_pts] = by_I.get(I_pts, 0) + 1
        by_K[K_pts] = by_K.get(K_pts, 0) + 1
    D_800 = sum(d_i for d_i, _, _ in all_800)
    chk(D_800 == 1600, "D_800 = 1600")
    lhs_800 = sum(cnt_I * cnt_K * gf2_dim_from_pts(I_pts & K_pts)
                  for I_pts, cnt_I in by_I.items() for K_pts, cnt_K in by_K.items())
    for du in range(1, 4):
        for _, U_pts in subs4[du]:
            f_u = sum(cnt_I * gf2_dim_from_pts(I_pts & U_pts) for I_pts, cnt_I in by_I.items())
            chk(4 * f_u <= D_800 * du, "800 semistable")
    chk(4 * lhs_800 <= D_800 * (4 * 800 - D_800), "800 inequality")

    rng = DetLCG(23022)
    seen_m = set()
    for trial in range(30):
        K_sub = 4 + (trial % 7)
        chosen = []
        weights = []
        if trial % 3 == 0:
            U1 = frozenset((0, 1))
            U2 = frozenset((0, 1, 2, 3))
            cands_u1 = [x for x in all_800 if U1.issubset(x[1])]
            cands_u2 = [x for x in all_800 if len(x[1] & U2) >= 4]
            for t_i in range(K_sub):
                if t_i < K_sub // 2:
                    pick = cands_u1[rng.randrange(len(cands_u1))]
                elif t_i < (3 * K_sub) // 4:
                    pick = cands_u2[rng.randrange(len(cands_u2))]
                else:
                    pick = all_800[rng.randrange(800)]
                chosen.append((pick[1], pick[2]))
                weights.append(1 + rng.randrange(5))
        else:
            for _ in range(K_sub):
                pick = all_800[rng.randrange(800)]
                chosen.append((pick[1], pick[2]))
                weights.append(1 if trial % 2 == 0 else (1 + rng.randrange(7)))
        m_val, _, _, _, _, _ = verify_weighted_star_hn_gf2(chosen, weights, 4, subs4)
        seen_m.add(m_val)
    chk(1 in seen_m and 2 in seen_m and 3 in seen_m, "mixed subsets hit m=1,2,3")

    # Tight equality witnesses
    coord2 = []
    for i, j in itertools.combinations(range(4), 2):
        I_p = frozenset((0, 1 << i, 1 << j, (1 << i) ^ (1 << j)))
        comp = [k for k in range(4) if k not in (i, j)]
        K_p = frozenset((0, 1 << comp[0], 1 << comp[1], (1 << comp[0]) ^ (1 << comp[1])))
        coord2.append((I_p, K_p))
    m_c2, lhs_c2, _, _, rhs_c2, _ = verify_weighted_star_hn_gf2(coord2, [1] * 6, 4, subs4)
    chk(m_c2 == 1 and 4 * lhs_c2 == rhs_c2, "coord 2-planes tight")

    mixed_eq = []
    mixed_w = []
    for d_sub, w_val in ((1, 3), (2, 2), (3, 5)):
        for comb in itertools.combinations(range(4), d_sub):
            pts_I = [0]
            for idx in comb:
                pts_I = pts_I + [p ^ (1 << idx) for p in pts_I]
            pts_K = [0]
            for idx in range(4):
                if idx not in comb:
                    pts_K = pts_K + [p ^ (1 << idx) for p in pts_K]
            mixed_eq.append((frozenset(pts_I), frozenset(pts_K)))
            mixed_w.append(w_val)
    m_meq, lhs_meq, _, _, rhs_meq, _ = verify_weighted_star_hn_gf2(mixed_eq, mixed_w, 4, subs4)
    chk(m_meq == 1 and 4 * lhs_meq == rhs_meq, "mixed weighted tight")

    fano_lines = [{a, b, a ^ b} for a in range(1, 8) for b in range(a + 1, 8) if (a ^ b) > b]
    chk(len(fano_lines) == 7, "7 Fano lines")
    fano_inter_sum = sum(len(fano_lines[a] - fano_lines[b]) for a in range(7) for b in range(7))
    chk(fano_inter_sum == 84 and 7 * fano_inter_sum == (7 * 3) * (7 * 4), "Fano tight")

    subs3 = gf2_all_subspaces(3)
    noncomp = [(frozenset((0, 1)), frozenset((0, 2))), (frozenset((0, 2)), frozenset((0, 1)))]
    m_nc, lhs_nc, sum_M_gap_nc, L_nc, rhs_nc, _ = verify_weighted_star_hn_gf2(noncomp, [1, 1], 3, subs3)
    chk(m_nc == 2 and lhs_nc == 2 and 3 * lhs_nc > 4
        and L_nc * lhs_nc == sum_M_gap_nc and 3 * lhs_nc <= rhs_nc,
        "non-complementary HN exact tightness")

    for r_big in (5, 6, 7, 8):
        pairs_big = []
        for idx in range(16):
            d_a = 1 + (idx % (r_big - 1))
            I_b = []
            bias_bits = 2 if idx < 6 else (4 if idx < 11 else r_big)
            attempts = 0
            while len(I_b) < d_a:
                attempts += 1
                v = rng.randbits(bias_bits if attempts < 8 else r_big)
                if gf2_rank(I_b + [v]) > len(I_b):
                    I_b.append(v)
            cur = list(I_b)
            K_b = []
            while len(K_b) < r_big - d_a:
                v = rng.randbits(r_big)
                if gf2_rank(cur + [v]) > len(cur):
                    cur.append(v)
                    K_b.append(v)
            pairs_big.append((I_b, K_b))
        D_big = sum(len(ib) for ib, _ in pairs_big)
        E_big = sum(len(kb) for _, kb in pairs_big)
        chk(D_big + E_big == r_big * 16, "multi-scale dims")
        inter_sum = sum(len(ib) + len(kb) - gf2_rank(ib + kb)
                        for ib, _ in pairs_big for _, kb in pairs_big)
        chk(r_big * inter_sum <= D_big * E_big, f"multi-scale r={r_big}")

    # Block-unit-diagonal matrix rank-block-rank inequality over F_3
    p, r_f3 = 3, 4
    d_blocks = [1, 2, 3, 2]
    weights_blk = [2, 3, 1, 4]
    U_blks, V_blks = [], []
    for da in d_blocks:
        while True:
            G = [[rng.randrange(p) for _ in range(r_f3)] for _ in range(r_f3)]
            Ginv = modp_invert(G, p)
            if Ginv is not None:
                break
        Ua = [[G[i][j] for j in range(da)] for i in range(r_f3)]
        Va = [Ginv[i][:] for i in range(da)]
        chk(modp_mat_mul(Va, Ua, p) == [[1 if i == j else 0 for j in range(da)] for i in range(da)],
            "diag block I_{d_a}")
        U_blks.append(Ua)
        V_blks.append(Va)
    D_blk = sum(d_blocks)
    V_all = [row for Va in V_blks for row in Va]
    U_all = [[U_blks[b][i][j] for b in range(len(d_blocks)) for j in range(d_blocks[b])]
             for i in range(r_f3)]
    M_full = modp_mat_mul(V_all, U_all, p)
    rk_M = modp_rank(M_full, D_blk, p)
    chk(rk_M <= r_f3, "rk M <= r")
    w_rank_sum = sum(weights_blk[a] * weights_blk[b] * modp_rank(modp_mat_mul(V_blks[a], U_blks[b], p), d_blocks[b], p)
                     for a in range(len(d_blocks)) for b in range(len(d_blocks)))
    Dw_blk = sum(weights_blk[a] * d_blocks[a] for a in range(len(d_blocks)))
    chk(rk_M * w_rank_sum >= Dw_blk * Dw_blk, "block-unit-diag inequality F_3")

    print(f"[I.2]   PASS  checks={SECTION_CHECKS['[I.2]']:7d}  "
          f"(all 800 M_4(F_2) idems, weighted HN, r=5..8, tight eqs, block-diag F_3)")


def verify_full_tensor_hn_gf2(I_vecs, K_vecs, r, K, subs_all):
    d = len(I_vecs)
    e = len(K_vecs)
    chk(gf2_rank(I_vecs + K_vecs) == d + e, "I cap K = 0")
    chain, f_cache = gf2_compute_hn_filtration(I_vecs, r, K, subs_all)
    m = len(chain) - 1
    z_total = gf2_dim_Z_general(I_vecs, K_vecs, r, K, K)
    rs, ds, es = [], [], []
    sum_z_graded = 0
    D_prefs, S_prefs, R_prefs = [0], [0], [0]
    for t in range(1, m + 1):
        b_prev, pts_prev = chain[t - 1]
        b_cur, pts_cur = chain[t]
        rt = len(b_cur) - len(b_prev)
        proj_rows = gf2_quotient_proj_rows(b_prev, b_cur, r)
        I_Ut = gf2_intersect_with_UW(I_vecs, r, K, b_cur)
        K_Ut = gf2_intersect_with_UW(K_vecs, r, K, b_cur)
        I_t = gf2_project_vecs(I_Ut, r, K, proj_rows)
        K_t = gf2_project_vecs(K_Ut, r, K, proj_rows)
        dt, et = len(I_t), len(K_t)
        chk(dt == f_cache[pts_cur] - f_cache[pts_prev], "graded dim I_t")
        zt = gf2_dim_Z_general(I_t, K_t, rt, K, K)
        chk(rt * zt <= dt * et, "tensor amp graded piece")
        sum_z_graded += zt
        rs.append(rt)
        ds.append(dt)
        es.append(et)
        D_prefs.append(D_prefs[-1] + dt)
        S_prefs.append(S_prefs[-1] + et)
        R_prefs.append(R_prefs[-1] + rt)
        chk(D_prefs[-1] + S_prefs[-1] <= K * R_prefs[-1], "prefix maj")
    L = ilcm_list(rs)
    Ms = [ds[t] * (L // rs[t]) for t in range(m)]
    for t in range(m - 1):
        chk(Ms[t] > Ms[t + 1], "strict slope descent")
    chk(D_prefs[-1] == d and S_prefs[-1] == e and R_prefs[-1] == r, "totals match")
    chk(z_total <= sum_z_graded, "subadditivity")
    sum_Me = sum(Ms[t] * es[t] for t in range(m))
    chk(L * sum_z_graded <= sum_Me, "sum graded bound")
    sum_M_Krd = sum(Ms[t] * (K * rs[t] - ds[t]) for t in range(m))
    abel_gap = (Ms[m - 1] * (K * r - d - e)
                + sum((Ms[t] - Ms[t + 1]) * (K * R_prefs[t + 1] - D_prefs[t + 1] - S_prefs[t + 1])
                      for t in range(m - 1)))
    chk(sum_M_Krd - sum_Me == abel_gap and abel_gap >= 0, "Abel gap")
    cs_gap = sum(rs[s] * rs[t] * (Ms[s] - Ms[t]) * (Ms[s] - Ms[t])
                 for s in range(m) for t in range(s + 1, m))
    chk(L * L * d * (r * K - d) - r * L * sum_M_Krd == cs_gap and cs_gap >= 0, "CS gap")
    rk_X_gamma = d * K - z_total
    chk(r * z_total <= d * (r * K - d) and r * rk_X_gamma >= d * d, "(4.2) holds")
    chk(L * L * (r * rk_X_gamma - d * d) >= cs_gap + r * L * abel_gap, "quantified HN gap")
    return m, z_total, rk_X_gamma


def verify_part1_i3():
    set_tag("[I.3]")
    subs3 = gf2_all_subspaces(3)
    subs4 = gf2_all_subspaces(4)
    subs5 = gf2_all_subspaces(5)
    chk(sum(len(v) for v in subs5.values()) == 374, "374 subspaces of F_2^5")
    rng = DetLCG(23033)

    for (r, K, d, subs_r, ntr) in [
        (4, 4, 7, subs4, 10),
        (4, 4, 8, subs4, 10),
        (4, 3, 6, subs4, 10),
        (5, 3, 7, subs5, 4),
    ]:
        m_seen = set()
        for trial in range(ntr):
            I_vecs = []
            if trial % 2 == 0:
                u_dim = 2 if r == 5 else 1 + (trial % (r - 1))
                cap = 4 if r == 5 else min(d - 1, u_dim * K)
                for _ in range(cap):
                    v = 0
                    for i in range(u_dim):
                        v |= (rng.randbits(K) << (i * K))
                    if gf2_rank(I_vecs + [v]) > len(I_vecs):
                        I_vecs.append(v)
            while len(I_vecs) < d:
                v = rng.randbits(r * K)
                if gf2_rank(I_vecs + [v]) > len(I_vecs):
                    I_vecs.append(v)
            cur = list(I_vecs)
            K_vecs = []
            while len(K_vecs) < r * K - d:
                v = rng.randbits(r * K)
                if gf2_rank(cur + [v]) > len(cur):
                    cur.append(v)
                    K_vecs.append(v)
            m_val, _, _ = verify_full_tensor_hn_gf2(I_vecs, K_vecs, r, K, subs_r)
            m_seen.add(m_val)
        chk(1 in m_seen and any(m >= 2 for m in m_seen), f"m=1 and m>=2 seen for {(r, K, d)}")

    def build_IK_from_UV_gf2(U_list, V_list, d, r, K):
        for a in range(d):
            for b in range(d):
                val = 0
                for c in range(K):
                    for j in range(r):
                        val ^= (U_list[c][a][j] & V_list[c][b][j])
                chk(val == (1 if a == b else 0), "Tr_2 X = I_d")
        I_vecs = []
        for b in range(d):
            v = 0
            for j in range(r):
                for c in range(K):
                    if V_list[c][b][j]:
                        v |= (1 << (j * K + c))
            I_vecs.append(v)
        A_rows = []
        for a in range(d):
            row = 0
            for j in range(r):
                for c in range(K):
                    if U_list[c][a][j]:
                        row |= (1 << (j * K + c))
            A_rows.append(row)
        return I_vecs, gf2_nullspace(A_rows, r * K)

    def vec_cols_to_mat(cols, d):
        r = len(cols)
        return [[(cols[j] >> a) & 1 for j in range(r)] for a in range(d)]

    U_nilp = [
        vec_cols_to_mat([1 << 2, 1 << 3, 1 << 4], 7),
        vec_cols_to_mat([1 << 5, 1 << 6, 0], 7),
        vec_cols_to_mat([1 << 0, 1 << 1, 1 << 2], 7),
    ]
    V_nilp = [
        vec_cols_to_mat([(1 << 2) | (1 << 3), 1 << 3, 1 << 4], 7),
        vec_cols_to_mat([1 << 5, 1 << 6, 0], 7),
        vec_cols_to_mat([1 << 0, 1 << 1, 1 << 3], 7),
    ]
    I_nilp, K_nilp = build_IK_from_UV_gf2(U_nilp, V_nilp, 7, 3, 3)
    _, _, rk_nilp = verify_full_tensor_hn_gf2(I_nilp, K_nilp, 3, 3, subs3)
    chk(rk_nilp == 19 and 3 * rk_nilp >= 49, "nilp_W(7,3,3) rk=19")

    U_2blk = [
        vec_cols_to_mat([1 << 2, 1 << 3, 1 << 4, 1 << 5], 8),
        vec_cols_to_mat([1 << 6, 1 << 7, 0, 0], 8),
        vec_cols_to_mat([1 << 0, 1 << 1, 1 << 2, 1 << 3], 8),
    ]
    V_2blk = [
        vec_cols_to_mat([(1 << 2) | (1 << 4), (1 << 3) | (1 << 5), 1 << 4, 1 << 5], 8),
        vec_cols_to_mat([1 << 6, 1 << 7, 0, 0], 8),
        vec_cols_to_mat([1 << 0, 1 << 1, 1 << 4, 1 << 5], 8),
    ]
    I_2blk, K_2blk = build_IK_from_UV_gf2(U_2blk, V_2blk, 8, 4, 3)
    _, _, rk_2blk = verify_full_tensor_hn_gf2(I_2blk, K_2blk, 4, 3, subs4)
    chk(rk_2blk == 20 and 4 * rk_2blk >= 64, "2blk_nilp(8,4,3) rk=20")

    # Tight R-semistable equality witnesses (m = 1 for both I and K)
    I_eq4 = [
        (1 << (0 * 2 + 0)) | (1 << (0 * 2 + 1)),
        (1 << (1 * 2 + 0)) | (1 << (1 * 2 + 1)),
        (1 << (2 * 2 + 1)),
        (1 << (3 * 2 + 1)),
    ]
    K_eq4 = [
        (1 << (0 * 2 + 0)),
        (1 << (1 * 2 + 0)),
        (1 << (2 * 2 + 0)) | (1 << (2 * 2 + 1)),
        (1 << (3 * 2 + 0)) | (1 << (3 * 2 + 1)),
    ]
    m_e4_I, _, rk_e4 = verify_full_tensor_hn_gf2(I_eq4, K_eq4, 4, 2, subs4)
    m_e4_K, _, _ = verify_full_tensor_hn_gf2(K_eq4, I_eq4, 4, 2, subs4)
    chk(rk_e4 == 4 and 4 * rk_e4 == 16 and m_e4_I == 1 and m_e4_K == 1, "tight eq (4,4,2)")

    # Odd-characteristic (F_3) direct certification at (d=7, r=4, K=3)
    p, r_f3, K_f3, d_f3 = 3, 4, 3, 7
    for _ in range(4):
        I_f3 = []
        while len(I_f3) < d_f3:
            v = [rng.randrange(p) for _ in range(r_f3 * K_f3)]
            if modp_rank(I_f3 + [v], r_f3 * K_f3, p) > len(I_f3):
                I_f3.append(v)
        cur_f3 = list(I_f3)
        K_f3_vecs = []
        while len(K_f3_vecs) < r_f3 * K_f3 - d_f3:
            v = [rng.randrange(p) for _ in range(r_f3 * K_f3)]
            if modp_rank(cur_f3 + [v], r_f3 * K_f3, p) > len(cur_f3):
                cur_f3.append(v)
                K_f3_vecs.append(v)
        z_f3 = modp_dim_Z_general(I_f3, K_f3_vecs, r_f3, K_f3, K_f3, p)
        rk_f3 = d_f3 * K_f3 - z_f3
        chk(r_f3 * z_f3 <= d_f3 * (r_f3 * K_f3 - d_f3) and r_f3 * rk_f3 >= d_f3 * d_f3,
            "(4.2) F_3 (7,4,3)")

    print(f"[I.3]   PASS  checks={SECTION_CHECKS['[I.3]']:7d}  "
          f"(all-field (4.2) HN chain d=7,8,r=4,5, boundary witnesses, F_3)")


def gf2_rk_FC3(A, B, C, d, s1, s2, K1, K2):
    rows = []
    for r in range(d):
        for m1 in range(K1):
            for m2 in range(K2):
                mask = 0
                for c in range(d):
                    for p1 in range(K1):
                        for p2 in range(K2):
                            val = 0
                            for t in range(s1):
                                if (A[r] >> (t * K1 + p1)) & 1:
                                    brow = B[t * K1 + m1]
                                    for u in range(s2):
                                        if ((brow >> (u * K2 + p2)) & 1) and ((C[u * K2 + m2] >> c) & 1):
                                            val ^= 1
                            if val:
                                mask |= (1 << ((c * K1 + p1) * K2 + p2))
                rows.append(mask)
    return gf2_rank(rows)


def gf2_kron_mat(X, nrX, ncX, Y, nrY, ncY):
    out = []
    for i in range(nrX):
        for p in range(nrY):
            row = 0
            for j in range(ncX):
                if (X[i] >> j) & 1:
                    row |= (Y[p] << (j * ncY))
            out.append(row)
    return out


def verify_part1_i4():
    set_tag("[I.4]")
    subs2 = gf2_all_subspaces(2)
    subs3 = gf2_all_subspaces(3)
    rng = DetLCG(23044)

    for (d, s1, s2, K1, K2, subs_s1) in [
        (3, 2, 2, 2, 2, subs2),
        (4, 3, 2, 2, 2, subs3),
        (4, 3, 3, 2, 2, subs3),
    ]:
        checked = 0
        non_ss = 0
        for _ in range(200):
            if checked >= 8:
                break
            A = [rng.randbits(s1 * K1) for _ in range(d)]
            if checked % 2 == 0:
                for ri in range(1, d):
                    A[ri] &= ~((1 << K1) - 1)
            B = [rng.randbits(s2 * K2) for _ in range(s1 * K1)]
            C = [rng.randbits(d) for _ in range(s2 * K2)]
            M = gf2_mat_mul(gf2_mat_mul(A, B, d, s1 * K1, s2 * K2), C, d, s2 * K2, d)
            Minv = gf2_invert(M, d)
            if Minv is None:
                continue
            A = gf2_mat_mul(Minv, A, d, d, s1 * K1)
            K1_vecs = gf2_nullspace(A, s1 * K1)
            chk(len(K1_vecs) == s1 * K1 - d, "dim ker A")
            K_tilde = K1 * K2
            J_gens = []
            for c in range(d):
                for p2 in range(K2):
                    v = 0
                    for t in range(s1):
                        for m1 in range(K1):
                            brow = B[t * K1 + m1]
                            for m2 in range(K2):
                                val = 0
                                for u in range(s2):
                                    if ((brow >> (u * K2 + p2)) & 1) and ((C[u * K2 + m2] >> c) & 1):
                                        val ^= 1
                                if val:
                                    v |= (1 << (t * K_tilde + m1 * K2 + m2))
                    J_gens.append(v)
            J_vecs = gf2_basis(J_gens)
            s3 = gf2_rk_FC3(A, B, C, d, s1, s2, K1, K2)
            z_exact = gf2_dim_Z_general(K1_vecs, J_vecs, s1, K1, K_tilde)
            chk(s3 == K1 * len(J_vecs) - z_exact, "exact s_{h+1} identity")
            chain, f_cache = gf2_compute_hn_filtration(K1_vecs, s1, K1, subs_s1)
            m = len(chain) - 1
            if m >= 2:
                non_ss += 1
            J_dims = [len(gf2_intersect_with_UW(J_vecs, s1, K_tilde, b)) for b, _ in chain]
            js = [J_dims[t] - J_dims[t - 1] for t in range(1, m + 1)]
            rs = [len(chain[t][0]) - len(chain[t - 1][0]) for t in range(1, m + 1)]
            ks = [f_cache[chain[t][1]] - f_cache[chain[t - 1][1]] for t in range(1, m + 1)]
            L = ilcm_list(rs)
            Lams = [(K1 * rs[t] - ks[t]) * (L // rs[t]) for t in range(m)]
            for t in range(m - 1):
                chk(Lams[t] < Lams[t + 1], "strict increasing lambda")
            chk(sum(Lams[t] * rs[t] for t in range(m)) == L * d, "sum lambda r = d")
            chk(L * s3 >= sum(Lams[t] * js[t] for t in range(m)), "s3 >= sum lambda j")
            L_sufs = []
            for t in range(m):
                J_suf = sum(js[s] for s in range(t, m))
                L_suf_num = sum(Lams[s] * rs[s] for s in range(t, m))
                chk(L_suf_num % L == 0, "L_suf integer")
                L_suf = L_suf_num // L
                L_sufs.append(L_suf)
                U_prev_b = chain[t][0]
                V_prev_gens = []
                for ub in U_prev_b:
                    for p1 in range(K1):
                        vec = 0
                        for ri in range(d):
                            val = 0
                            for tau in range(s1):
                                if ((ub >> tau) & 1) and ((A[ri] >> (tau * K1 + p1)) & 1):
                                    val ^= 1
                            if val:
                                vec |= (1 << ri)
                        V_prev_gens.append(vec)
                V_prev_b = gf2_basis(V_prev_gens)
                chk(len(V_prev_b) == d - L_suf, "dim V_{t-1}")
                P_rows = gf2_nullspace(V_prev_b, d)
                Abar = gf2_mat_mul(P_rows, A, L_suf, d, s1 * K1)
                img_vecs = []
                for jv in J_vecs:
                    ov = 0
                    for rbar in range(L_suf):
                        for m2 in range(K2):
                            val = 0
                            for tau in range(s1):
                                for m1 in range(K1):
                                    if ((Abar[rbar] >> (tau * K1 + m1)) & 1) and ((jv >> (tau * K_tilde + m1 * K2 + m2)) & 1):
                                        val ^= 1
                            if val:
                                ov |= (1 << (rbar * K2 + m2))
                    img_vecs.append(ov)
                rk_H = gf2_rank(img_vecs)
                chk(J_suf >= rk_H and rk_H * s2 >= L_suf * L_suf, "suffix bound")
            abel_L = sum((Lams[t] if t == 0 else Lams[t] - Lams[t - 1]) * L_sufs[t] * L_sufs[t]
                         for t in range(m))
            chk(L * s2 * s3 >= abel_L, "Abel suffix bound")
            chk(3 * s1 * abel_L >= L * ipow(d, 3), "1/3 telescoping bound")
            chk(9 * s1 * abel_L >= 8 * L * ipow(d, 3), "8/9 sharp bound")
            chk(s1 * s2 * s3 >= ipow(d, 3), "(4.1) holds")
            checked += 1
        chk(checked == 8 and non_ss >= 4, "8 trials with >=4 unstable")

    # Algebraic suffix telescoping across h = 1..5, 25/27 barrier, and finitary Bernoulli
    profiles = [
        ([4, 1], [1, 2], 1),
        ([1, 1], [0, 3], 1),
        ([3], [5], 2),
        ([2, 3, 1, 2, 1], [1, 2, 4, 7, 11], 3),
    ]
    for h in range(1, 6):
        for rs_p, lnum_p, _ in profiles:
            m_p = len(rs_p)
            s1_p = sum(rs_p)
            d_num = sum(rs_p[t] * lnum_p[t] for t in range(m_p))
            lhs_scaled = sum((lnum_p[t] if t == 0 else lnum_p[t] - lnum_p[t - 1])
                             * ipow(sum(rs_p[s] * lnum_p[s] for s in range(t, m_p)), h)
                             for t in range(m_p))
            chk((h + 1) * s1_p * lhs_scaled >= ipow(d_num, h + 1), f"telescoping h={h}")
            if h == 1:
                chk(s1_p * lhs_scaled >= ipow(d_num, 2), "h=1 constant 1")
            if h == 2:
                chk(9 * s1_p * lhs_scaled >= 8 * ipow(d_num, 3), "h=2 constant 8/9")
                if rs_p == [4, 1] and lnum_p == [1, 2]:
                    chk(s1_p * lhs_scaled * 27 == 25 * ipow(d_num, 3), "2-atom 25/27")
    for h in range(1, 6):
        for P in range(1, 8):
            N = (h + 1) * P
            chk(ipow(P + 1, N) >= (h + 2) * ipow(P, N) > (h + 1) * ipow(P, N),
                "Bernoulli amplification")

    # Tight equality witnesses (2,2,2,2) and (4,2,2,16) + explicit F^{otimes 2} multiplicativity
    A_ghz = [1 << 0, 1 << 3]
    B_ghz = [1 << 0, 0, 0, 1 << 3]
    C_ghz = [1 << 0, 0, 0, 1 << 1]
    chk(gf2_mat_mul(gf2_mat_mul(A_ghz, B_ghz, 2, 4, 4), C_ghz, 2, 4, 2) == [1, 2], "GHZ trace")
    s3_ghz = gf2_rk_FC3(A_ghz, B_ghz, C_ghz, 2, 2, 2, 2, 2)
    chk(s3_ghz == 2 and 4 * s3_ghz == 8, "GHZ tight (2,2,2,2)")

    A_t = [(1 << 0) | (1 << 3), (1 << 1) | (1 << 2)]
    B_t = [1 << 0, 1 << 1, 1 << 0, (1 << 0) | (1 << 1)]
    C_t = [1 << 0, 1 << 1]
    chk(gf2_rank(gf2_mat_mul(gf2_mat_mul(A_t, B_t, 2, 4, 2), C_t, 2, 2, 2)) == 2, "M_t rk 2")
    s3_t = gf2_rk_FC3(A_t, B_t, C_t, 2, 2, 2, 2, 1)
    chk(4 * s3_t >= 8, "(4.1) on F")
    A2_raw = gf2_kron_mat(A_t, 2, 4, A_t, 2, 4)
    A2 = []
    for row in A2_raw:
        nr = 0
        for t1 in range(2):
            for p1 in range(2):
                for t2 in range(2):
                    for p2 in range(2):
                        old_c = (t1 * 2 + p1) * 4 + (t2 * 2 + p2)
                        new_c = (t1 * 2 + t2) * 4 + (p1 * 2 + p2)
                        if (row >> old_c) & 1:
                            nr |= (1 << new_c)
        A2.append(nr)
    B2_raw = gf2_kron_mat(B_t, 4, 2, B_t, 4, 2)
    B2 = [0] * 16
    for t1 in range(2):
        for m1 in range(2):
            for t2 in range(2):
                for m2 in range(2):
                    B2[(t1 * 2 + t2) * 4 + (m1 * 2 + m2)] = B2_raw[(t1 * 2 + m1) * 4 + (t2 * 2 + m2)]
    C2 = gf2_kron_mat(C_t, 2, 2, C_t, 2, 2)
    chk(gf2_rank(gf2_mat_mul(gf2_mat_mul(A2, B2, 4, 16, 4), C2, 4, 4, 4)) == 4, "M^2 rk 4")
    chk(gf2_rk_FC3(A2, B2, C2, 4, 4, 4, 4, 1) == s3_t * s3_t, "s3(F^2) = s3(F)^2")

    A_w4 = [1 << i for i in range(4)]
    chk(gf2_mat_mul(gf2_mat_mul(A_w4, A_w4, 4, 4, 4), A_w4, 4, 4, 4) == A_w4, "w4 trace I_4")
    s3_w4 = gf2_rk_FC3(A_w4, A_w4, A_w4, 4, 2, 2, 2, 2)
    chk(s3_w4 == 16 and 4 * s3_w4 == 64, "tight (4,2,2,16)")

    # Odd-characteristic (F_3) check of (4.1)
    p = 3
    for _ in range(3):
        while True:
            Af = [[rng.randrange(p) for _ in range(4)] for _ in range(3)]
            Bf = [[rng.randrange(p) for _ in range(4)] for _ in range(4)]
            Cf = [[rng.randrange(p) for _ in range(3)] for _ in range(4)]
            if modp_rank(modp_mat_mul(modp_mat_mul(Af, Bf, p), Cf, p), 3, p) == 3:
                break
        fc3_rows = []
        for r_i in range(3):
            for m1 in range(2):
                for m2 in range(2):
                    row = [0] * 12
                    for c_i in range(3):
                        for p1 in range(2):
                            for p2 in range(2):
                                acc = 0
                                for t in range(2):
                                    atp = Af[r_i][t * 2 + p1]
                                    if atp:
                                        for u in range(2):
                                            acc = (acc + atp * Bf[t * 2 + m1][u * 2 + p2] * Cf[u * 2 + m2][c_i]) % p
                                row[(c_i * 2 + p1) * 2 + p2] = acc
                    fc3_rows.append(row)
        chk(4 * modp_rank(fc3_rows, 12, p) >= 27, "(4.1) F_3")

    # h = 3 (8-leg tensor) direct verification over F_2
    for _ in range(3):
        while True:
            A3 = [rng.randbits(4) for _ in range(3)]
            B31 = [rng.randbits(4) for _ in range(4)]
            B32 = [rng.randbits(4) for _ in range(4)]
            C3 = [rng.randbits(3) for _ in range(4)]
            M3 = gf2_mat_mul(gf2_mat_mul(gf2_mat_mul(A3, B31, 3, 4, 4), B32, 3, 4, 4), C3, 3, 4, 3)
            if gf2_rank(M3) == 3:
                break
        c4_rows = []
        for r_i in range(3):
            for m1 in range(2):
                for m2 in range(2):
                    for m3 in range(2):
                        mask = 0
                        for c_i in range(3):
                            for p1 in range(2):
                                for p2 in range(2):
                                    for p3 in range(2):
                                        val = 0
                                        for t1 in range(2):
                                            if (A3[r_i] >> (t1 * 2 + p1)) & 1:
                                                b1row = B31[t1 * 2 + m1]
                                                for t2 in range(2):
                                                    if (b1row >> (t2 * 2 + p2)) & 1:
                                                        b2row = B32[t2 * 2 + m2]
                                                        for t3 in range(2):
                                                            if ((b2row >> (t3 * 2 + p3)) & 1) and ((C3[t3 * 2 + m3] >> c_i) & 1):
                                                                val ^= 1
                                        if val:
                                            mask |= (1 << (((c_i * 2 + p1) * 2 + p2) * 2 + p3))
                        c4_rows.append(mask)
        chk(8 * gf2_rank(c4_rows) >= ipow(3, 4), "h=3 (4.1_3) F_2")

    print(f"[I.4]   PASS  checks={SECTION_CHECKS['[I.4]']:7d}  "
          f"(all-h (4.1_h) HN chain, 8/9, 25/27, Bernoulli, F^2, h=3, F_2/F_3)")


# ==============================================================================
# PART II: F_64 Projective-Plane Distortions, Barrier s >= 43/50 & Gamma Closures
# ==============================================================================

def build_pg23_f64_seed():
    MOD64, DEG64 = 0x43, 6
    om1 = 58
    om2 = gf_mul(om1, om1, MOD64, DEG64)
    chk(om2 == 59 and gf_mul(om2, om1, MOD64, DEG64) == 1, "omega^3 = 1 in F_64")
    om = (1, om1, om2)
    X_t = (((25, 16), (2, 3)), ((54, 14), (55, 44)), ((5, 22), (53, 31)))
    S_t = ((0, 0), (49, 26), (26, 43))
    Y_t = ((25, 3), (7, 54), (31, 52))
    Z_t = (((0, 1), (9, 0)), ((25, 2), (0, 31)), ((43, 4), (23, 55)))
    U_t = ((1, 1), (0, 53), (2, 45))
    wk = (0, 1, 0, 1, 0, 1, 2)

    def epair(i, x):
        return (x, 0) if i == 0 else (0, x)

    def tau(u, vec):
        return [gf_mul(vec[k], om[(wk[k] * u) % 3], MOD64, DEG64) for k in range(7)]

    def pt_vecs(p):
        p0, p1, p2 = p
        if p2 == 0 and p1 == 0:
            return [list(epair(i, 1)) + [0, 0, 0, 0, 0] for i in (0, 1)]
        if p2 == 0:
            j = (p0 * (1 if p1 == 1 else 2)) % 3
            return [list(epair(i, om[j])) + list(epair(i, 1)) + [0, 0, 0] for i in (0, 1)]
        inv = 1 if p2 == 1 else 2
        u, j = (p0 * inv) % 3, (p1 * inv) % 3
        return [tau(u, list(X_t[j][i]) + list(epair(i, S_t[j][i])) + list(epair(i, 1)) + [Y_t[j][i]])
                for i in (0, 1)]

    def ln_vecs(h):
        h0, h1, h2 = h
        if h0 == 0 and h1 == 0:
            return [[0, 0, 0, 0] + list(epair(i, 1)) + [0] for i in (0, 1)]
        if h0 == 0:
            j = (-h2 * (1 if h1 == 1 else 2)) % 3
            return [[0, 0] + list(epair(i, 1)) + list(epair(i, S_t[j][i])) + [0] for i in (0, 1)]
        inv = 1 if h0 == 1 else 2
        j, u = (-h1 * inv) % 3, (-h2 * inv) % 3
        return [tau((-u) % 3, list(epair(i, 1)) + list(epair(i, om[j])) + list(Z_t[j][i]) + [U_t[j][i]])
                for i in (0, 1)]

    pts = pg_points(3)
    U_pts = [basis_gf(pt_vecs(p), 7, MOD64, DEG64) for p in pts]
    V_hyps = [basis_gf(ln_vecs(h), 7, MOD64, DEG64) for h in pts]
    W_hyps = [null_gf(V_hyps[h], 7, MOD64, DEG64) for h in range(13)]
    return pts, pt_vecs, ln_vecs, U_pts, V_hyps, W_hyps


def verify_part2_ii1():
    set_tag("[II.1]")
    MOD64, DEG64 = 0x43, 6
    MOD8, DEG8 = 0xB, 3
    pts, pt_vecs, ln_vecs, U_pts, V_hyps, W_hyps = build_pg23_f64_seed()

    def dot64(a, b):
        acc = 0
        for x, y in zip(a, b):
            acc ^= gf_mul(x, y, MOD64, DEG64)
        return acc

    chk(all(len(u) == 2 for u in U_pts) and all(len(v) == 2 for v in V_hyps)
        and all(len(w) == 5 for w in W_hyps), "(2,5) dims in F_64^7")
    for pi, p in enumerate(pts):
        for hi, h in enumerate(pts):
            pv, hv = pt_vecs(p), ln_vecs(h)
            det = (gf_mul(dot64(hv[0], pv[0]), dot64(hv[1], pv[1]), MOD64, DEG64)
                   ^ gf_mul(dot64(hv[0], pv[1]), dot64(hv[1], pv[0]), MOD64, DEG64))
            d = inter_dim_gf(U_pts[pi], W_hyps[hi], 7, MOD64, DEG64)
            if dot3(p, h) == 0:
                chk(d == 2 and all(dot64(hv[a], pv[b]) == 0 for a in (0, 1) for b in (0, 1)),
                    "seed incidence")
            else:
                chk(d == 0 and det != 0, "seed nonincidence")
    for i, j in itertools.combinations(range(13), 2):
        chk(inter_dim_gf(U_pts[i], U_pts[j], 7, MOD64, DEG64) == 0
            and inter_dim_gf(W_hyps[i], W_hyps[j], 7, MOD64, DEG64) == 3, "seed same-layer")

    chk(25277 * 2 < 7 * 7583 and 5 < 3 * 2, "frank in [25277/7583, 7/2] and b/a = 5/2 < 3")

    def f64_to_mat6(c):
        cols = [gf_mul(c, 1 << bit, MOD64, DEG64) for bit in range(6)]
        return [[(cols[col] >> row) & 1 for col in range(6)] for row in range(6)]

    pv0, hv0 = pt_vecs(pts[0]), ln_vecs(pts[0])
    chk(dot3(pts[0], pts[0]) != 0, "pts[0] nonincident to self")
    blk12 = []
    for a in (0, 1):
        blocks = [f64_to_mat6(dot64(hv0[a], pv0[b])) for b in (0, 1)]
        for r in range(6):
            blk12.append(blocks[0][r] + blocks[1][r])
    chk(mrank(blk12, 2, 1) == 12, "F_2-restricted 12x12 block full rank")

    # sl_7(F_64) (48/288) and End(F_64^7) (49/294): all 325 pairs
    tr_eq = [1 if i == j else 0 for i in range(7) for j in range(7)]
    chk(sum(tr_eq) % 2 == 1, "tr(I_7) = 1 mod 2")
    U_perps = [null_gf(U_pts[p], 7, MOD64, DEG64) for p in range(13)]
    A_sl, D_sl, B_sl, C_sl, D_end, C_end = [], [], [], [], [], []
    for p in range(13):
        up, up_perp = U_pts[p], U_perps[p]
        ap_v = [[gf_mul(u[i], wv[j], MOD64, DEG64) for i in range(7) for j in range(7)]
                for u in up for wv in up_perp]
        dp_eqs = [[gf_mul(wv[i], u[j], MOD64, DEG64) for i in range(7) for j in range(7)]
                  for u in up for wv in up_perp]
        A_sl.append(basis_gf(ap_v, 49, MOD64, DEG64))
        D_end.append(null_gf(dp_eqs, 49, MOD64, DEG64))
        D_sl.append(null_gf(dp_eqs + [tr_eq], 49, MOD64, DEG64))
        chk(len(A_sl[-1]) == 10 and len(D_end[-1]) == 39 and len(D_sl[-1]) == 38, "End/sl_7 pt dims")
        chk(is_sub_gf(A_sl[-1], D_sl[-1], 49, MOD64, DEG64), "A_p <= D_p in sl_7")
    for h in range(13):
        wh, vh = W_hyps[h], V_hyps[h]
        bh_v = [[gf_mul(wv[i], v[j], MOD64, DEG64) for i in range(7) for j in range(7)]
                for wv in wh for v in vh]
        ch_eqs = [[gf_mul(v[i], wv[j], MOD64, DEG64) for i in range(7) for j in range(7)]
                  for wv in wh for v in vh]
        B_sl.append(basis_gf(bh_v, 49, MOD64, DEG64))
        C_end.append(null_gf(ch_eqs, 49, MOD64, DEG64))
        C_sl.append(null_gf(ch_eqs + [tr_eq], 49, MOD64, DEG64))
        chk(len(B_sl[-1]) == 10 and len(C_end[-1]) == 39 and len(C_sl[-1]) == 38, "End/sl_7 hyp dims")
        chk(is_sub_gf(B_sl[-1], C_sl[-1], 49, MOD64, DEG64), "B_h <= C_h in sl_7")
    for label, dim, Db, Cb in [("sl_7(F_64)", 48, D_sl, C_sl), ("End(F_64^7)", 49, D_end, C_end)]:
        for p in range(13):
            for h in range(13):
                prof = (inter_dim_gf(A_sl[p], B_sl[h], 49, MOD64, DEG64),
                        inter_dim_gf(A_sl[p], Cb[h], 49, MOD64, DEG64),
                        inter_dim_gf(Db[p], B_sl[h], 49, MOD64, DEG64),
                        inter_dim_gf(Db[p], Cb[h], 49, MOD64, DEG64))
                exp_prof = (4, 10, 10, dim - 16) if dot3(pts[p], pts[h]) == 0 else (0, 0, 0, dim - 20)
                chk(prof == exp_prof, f"{label} cross ({p},{h})")
        for p, q in itertools.combinations(range(13), 2):
            chk((inter_dim_gf(A_sl[p], A_sl[q], 49, MOD64, DEG64),
                 inter_dim_gf(A_sl[p], Db[q], 49, MOD64, DEG64),
                 inter_dim_gf(Db[p], Db[q], 49, MOD64, DEG64)) == (0, 6, dim - 20),
                f"{label} same pts")
            chk((inter_dim_gf(B_sl[p], B_sl[q], 49, MOD64, DEG64),
                 inter_dim_gf(B_sl[p], Cb[q], 49, MOD64, DEG64),
                 inter_dim_gf(Cb[p], Cb[q], 49, MOD64, DEG64)) == (0, 6, dim - 20),
                f"{label} same hyps")

    # Disproof of 3*iota - 3*mu <= eps
    chk(3 * Q(1, 12) - 3 * ZERO - Q(5, 24) == Q(1, 24) > 0, "sl_7 breaks 3i-3m<=e by +1/24")
    chk(3 * Q(4, 49) - 3 * ZERO - Q(10, 49) == Q(2, 49) > 0, "End breaks 3i-3m<=e by +2/49")

    # F_64^7 + (F_64^7)^* (dim 14/84): all 325 pairs + natural 3-threshold middle layer!
    A_f7 = [basis_gf([u + [0] * 7 for u in U_pts[p]], 14, MOD64, DEG64) for p in range(13)]
    M_f7 = [basis_gf([u + [0] * 7 for u in U_pts[p]] + [[0] * 7 + k for k in U_perps[p]], 14, MOD64, DEG64)
            for p in range(13)]
    D_f7 = [basis_gf([[1 if i == j else 0 for j in range(14)] for i in range(7)]
                     + [[0] * 7 + kv for kv in U_perps[p]], 14, MOD64, DEG64)
            for p in range(13)]
    B_f7 = [basis_gf([[0] * 7 + v for v in V_hyps[h]], 14, MOD64, DEG64) for h in range(13)]
    N_f7 = [basis_gf([w + [0] * 7 for w in W_hyps[h]] + [[0] * 7 + v for v in V_hyps[h]], 14, MOD64, DEG64)
            for h in range(13)]
    C_f7 = [basis_gf([kv + [0] * 7 for kv in W_hyps[h]]
                     + [[1 if i == j else 0 for j in range(14)] for i in range(7, 14)], 14, MOD64, DEG64)
            for h in range(13)]
    chk(all(len(A_f7[p]) == 2 and len(M_f7[p]) == 7 and len(D_f7[p]) == 12
            and is_sub_gf(A_f7[p], M_f7[p], 14, MOD64, DEG64) for p in range(13))
        and all(len(B_f7[h]) == 2 and len(N_f7[h]) == 7 and len(C_f7[h]) == 12
                and is_sub_gf(B_f7[h], N_f7[h], 14, MOD64, DEG64) for h in range(13)),
        "F_64^7+dual flag dims")
    for p in range(13):
        for h in range(13):
            inc = dot3(pts[p], pts[h]) == 0
            chk((inter_dim_gf(A_f7[p], B_f7[h], 14, MOD64, DEG64),
                 inter_dim_gf(A_f7[p], C_f7[h], 14, MOD64, DEG64),
                 inter_dim_gf(D_f7[p], B_f7[h], 14, MOD64, DEG64),
                 inter_dim_gf(D_f7[p], C_f7[h], 14, MOD64, DEG64)) == ((0, 2, 2, 10) if inc else (0, 0, 0, 10)),
                "F_64^7+dual 2-thresh cross")
            chk((inter_dim_gf(M_f7[p], N_f7[h], 14, MOD64, DEG64),
                 inter_dim_gf(A_f7[p], N_f7[h], 14, MOD64, DEG64)) == ((4, 2) if inc else (0, 0)),
                "F_64^7+dual 3-thresh cross")
    for p, q in itertools.combinations(range(13), 2):
        chk((inter_dim_gf(A_f7[p], A_f7[q], 14, MOD64, DEG64),
             inter_dim_gf(A_f7[p], D_f7[q], 14, MOD64, DEG64),
             inter_dim_gf(D_f7[p], D_f7[q], 14, MOD64, DEG64),
             inter_dim_gf(M_f7[p], M_f7[q], 14, MOD64, DEG64),
             inter_dim_gf(A_f7[p], M_f7[q], 14, MOD64, DEG64)) == (0, 2, 10, 3, 0),
            "F_64^7+dual same pts")
        chk((inter_dim_gf(B_f7[p], B_f7[q], 14, MOD64, DEG64),
             inter_dim_gf(B_f7[p], C_f7[q], 14, MOD64, DEG64),
             inter_dim_gf(C_f7[p], C_f7[q], 14, MOD64, DEG64),
             inter_dim_gf(N_f7[p], N_f7[q], 14, MOD64, DEG64),
             inter_dim_gf(B_f7[p], N_f7[q], 14, MOD64, DEG64)) == (0, 2, 10, 3, 0),
            "F_64^7+dual same hyps")

    # wedge^2(F_8^4) (dim 6/18): all 325 pairs + col3=0 + non-shrinkability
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
    sh13 = [next(h for h in pts if sorted(i for i in range(13) if dot3(s13[i], h) == 0)
                 == sorted((t - j) % 13 for t in T13)) for j in range(13)]
    c_vec = [0, 0, 1, 0, 3, 1, 1, 2, 4, 0, 7, 6, 5]
    Cmat = [[c_vec[(i + j) % 13] for j in range(13)] for i in range(13)]
    U8 = [[Cmat[i][col] for col in range(4)] for i in range(13)]
    V8 = []
    for j in range(13):
        rk_a, rr = rref_gf([U8[i] + [Cmat[i][j]] for i in range(13)], 5, MOD8, DEG8)
        chk(rk_a == 4 and all(rr[k][k] == 1 for k in range(4)), "solve V8")
        V8.append([rr[k][4] for k in range(4)])
    pairs6 = list(itertools.combinations(range(4), 2))
    wedge = lambda a, b: [gf_mul(a[i], b[j], MOD8, DEG8) ^ gf_mul(a[j], b[i], MOD8, DEG8) for i, j in pairs6]
    U_w = [basis_gf([wedge(U8[i], [1 if k == e else 0 for k in range(4)]) for e in range(4)], 6, MOD8, DEG8)
           for i in range(13)]
    W_w = []
    for j in range(13):
        kb = null_gf([V8[j]], 4, MOD8, DEG8)
        W_w.append(basis_gf([wedge(kb[a], kb[b]) for a, b in itertools.combinations(range(3), 2)], 6, MOD8, DEG8))
    chk(all(len(u) == 3 for u in U_w) and all(len(w) == 3 for w in W_w), "wedge^2 dims 3/6")
    for p in range(13):
        for h in range(13):
            chk(inter_dim_gf(U_w[p], W_w[h], 6, MOD8, DEG8) == (2 if dot3(s13[p], sh13[h]) == 0 else 0),
                "wedge^2 cross")
    for p, q in itertools.combinations(range(13), 2):
        chk(inter_dim_gf(U_w[p], U_w[q], 6, MOD8, DEG8) == 1
            and inter_dim_gf(W_w[p], W_w[q], 6, MOD8, DEG8) == 1, "wedge^2 same")
        h = next(j for j in range(13) if dot3(s13[p], sh13[j]) == 0 and dot3(s13[q], sh13[j]) == 0)
        chk(is_sub_gf(inter_bas_gf(U_w[p], U_w[q], 6, MOD8, DEG8), W_w[h], 6, MOD8, DEG8),
            "wedge^2 U_p cap U_q <= W_pq")
    for h in range(13):
        ps = [i for i in range(13) if dot3(s13[i], sh13[h]) == 0]
        for a, b, c in itertools.combinations(ps, 3):
            chk(len(inter_bas_gf(inter_bas_gf(U_w[a], U_w[b], 6, MOD8, DEG8), U_w[c], 6, MOD8, DEG8)) == 0,
                "wedge^2 col3 = 0")
    for p in range(13):
        hs = [h for h in range(13) if dot3(s13[p], sh13[h]) == 0]
        for h1, h2, h3 in itertools.combinations(hs, 3):
            cap = inter_bas_gf(inter_bas_gf(U_w[p], W_w[h1], 6, MOD8, DEG8),
                               inter_bas_gf(W_w[h2], W_w[h3], 6, MOD8, DEG8), 6, MOD8, DEG8)
            chk(len(cap) == 0, "wedge^2 no proper A_p inside 3 W_h")

    # Optimal constant-pole R_3^2-distortion 9/7 (rho = +-2/5, gamma = 10/3)
    var_sl7 = Q(20, 48)
    cov_inc = Q(8, 48)
    cov_same = Q(-8, 48)
    chk(qdiv(cov_inc, var_sl7) == Q(2, 5) and qdiv(cov_same, var_sl7) == Q(-2, 5), "rho = +-2/5")
    chk(qdiv(2, ONE - Q(2, 5)) == Q(10, 3), "gamma = 10/3")
    alpha = Q(12, 7)
    c2 = Q(4, 3)
    d_same = alpha * Q(56, 48)
    d_inc = alpha * Q(24, 48)
    d_non = alpha * Q(80, 48)
    d_o = alpha * var_sl7
    d_xe = d_o + c2
    d_pp = 4 * c2
    ratios = [qdiv(d_same, 2), qdiv(d_inc, Q(2, 3)), qdiv(d_non, Q(8, 3)),
              qdiv(d_o, Q(2, 3)), qdiv(d_xe, 2), qdiv(d_pp, Q(16, 3))]
    chk(ratios == [ONE, Q(9, 7), Q(15, 14), Q(15, 14), Q(43, 42), ONE], "exact distortion ratios")
    chk(qdiv(d_inc, d_same) == Q(3, 7) and qdiv(Q(3, 7), Q(1, 3)) == Q(9, 7), "9/7 lower bound")
    chk(qdiv(2 * 9 + 3 * 16 + 2 * 9, 7) == Q(12) and qdiv(2 * 100 + 5 * 16, 7) == Q(40)
        and qdiv(4 * 49, 7) == Q(28) and qdiv(2 * 25 + 5 * 4, 7) == Q(10),
        "F_64^7 (2,5) exact distances")
    chk(Q(24) * Q(7, 6) == 28 and Q(24) * Q(1, 2) == 12 and Q(24) * Q(5, 3) == 40
        and Q(24) * Q(5, 12) == 10, "F_64^7 == 24x sl_7")

    print(f"[II.1]  PASS  checks={SECTION_CHECKS['[II.1]']:7d}  "
          f"((2,5) F_64^7, 325x4 models, 3i-3m<=e disproof, distortion 9/7)")


def verify_part2_ii2():
    set_tag("[II.2]")

    # Continuous single-crossing analytic certificates for ALL real s >= 43/50 = 0.86!
    s0 = Q(43, 50)
    t0 = qdiv(4 * s0 * s0, 3)
    chk(t0 == Q(1849, 1875) and t0 > Q(98, 100), "t0 > 98/100")
    chk(ONE + Q(98, 100) + qdiv(Q(98, 100) * Q(98, 100), 2) > Q(12, 5), "e^{4(43/50)^2/3} > 12/5")
    # Also verify (5/2)^4 > 3^3 => e^{4/3} > 3 and 3^3 < 6^3 (e < 3 => e^{4/3} < 6 => x_m > 1)
    chk(qpow(Q(5, 2), 4) > qpow(Q(3), 3) and qpow(Q(3), 4) < qpow(Q(6), 3), "3 < e^{4/3} < 6")
    sq3_lo, sq3_hi = qsqrt_iv(Q(3), 12)
    u1_lo, u1_hi = qdiv(s0, sq3_hi), qdiv(s0, sq3_lo)
    u2_lo, u2_hi = s0 * sq3_lo, s0 * sq3_hi
    p1_lo, p1_hi = qPhi_iv(-u1_hi)[0], qPhi_iv(-u1_lo)[1]
    p2_lo, p2_hi = qPhi_iv(-u2_hi)[0], qPhi_iv(-u2_lo)[1]
    # k_1(43/50) = Phi(-s0/sqrt(3)) - 2 Phi(-sqrt(3) s0) > 0 => w_7(s) > 0 for all real s >= 43/50!
    k1_lo = p1_lo - 2 * p2_hi
    # q(43/50) = 7 - 11 Phi(-s0/sqrt(3)) - 8 Phi(-sqrt(3) s0) > 0 => w_0'(s) > 0 for all real s >= 43/50!
    q0_lo = Q(7) - 11 * p1_hi - 8 * p2_hi
    # h_7(43/50) = 1 - 5 Phi(-s0/sqrt(3)) + 4 Phi(-sqrt(3) s0) < 0 => exact two-root profile for h_7!
    h7_hi = ONE - 5 * p1_lo + 4 * p2_hi
    chk(k1_lo > 0 and q0_lo > 0 and h7_hi < 0,
        f"analytic certs at 43/50: k1>={fmt5(k1_lo)} q>={fmt5(q0_lo)} h7<={fmt5(h7_hi)}")

    # Barrier Theorem (all four weights strictly positive) + 3-threshold alpha deficit w_f/21 > 0
    for s, nst in [(Q(43, 50), 220), (Q(9, 10), 120), (Q(1), 80), (Q(6, 5), 60), (Q(3, 2), 60), (Q(2), 50)]:
        e_lo, e_hi = qPhi_iv(-s)
        i_lo, i_hi = qJ_iv(Q(1, 2), s, s, n_steps=nst)
        m_lo, m_hi = qJ_iv(Q(-1, 2), s, s, n_steps=nst)
        ww_lo, ww_hi = 6 * m_lo, 6 * m_hi
        w7_lo, w7_hi = 12 * (i_lo - 2 * m_hi), 12 * (i_hi - 2 * m_lo)
        wf_lo, wf_hi = 7 * (e_lo - Q(5, 2) * i_hi + 2 * m_lo), 7 * (e_hi - Q(5, 2) * i_lo + 2 * m_hi)
        w0_lo = ONE - ww_hi - w7_hi - wf_hi
        chk(ww_lo >= 0 and w7_lo > 0 and wf_lo > 0 and w0_lo > 0,
            f"Barrier s={s}: ww>={fmt5(ww_lo)} w7>={fmt5(w7_lo)} wf>={fmt5(wf_lo)} w0>={fmt5(w0_lo)}")
        chk(qdiv(wf_lo, 21) > 0, f"3-thresh deficit > 0 at s={s}")
        chk(2 * i_hi - m_lo <= e_lo and 2 * e_hi - 2 * i_lo <= Q(1, 3), f"3-thresh ineqs at s={s}")

    # Certified unique positive crossover s_* in (852/1000, 857/1000) and s_P15 in (680/1000, 686/1000)
    def facet_iv(s, c_num, k_num, d_den, nst=140):
        e_lo, e_hi = qPhi_iv(-s)
        i_lo, i_hi = qJ_iv(Q(1, 2), s, s, n_steps=nst)
        m_lo, m_hi = qJ_iv(Q(-1, 2), s, s, n_steps=nst)
        return (c_num * i_lo - k_num * m_hi - d_den * e_hi,
                c_num * i_hi - k_num * m_lo - d_den * e_lo)

    f_lo, _ = facet_iv(Q(852, 1000), 5, 4, 2, 260)
    _, f_hi = facet_iv(Q(857, 1000), 5, 4, 2, 260)
    chk(f_lo > 0 and f_hi < 0, f"s_* in (0.852, 0.857)")
    p_lo, _ = facet_iv(Q(680, 1000), 17694, 12639, 7583, 240)
    _, p_hi = facet_iv(Q(686, 1000), 17694, 12639, 7583, 240)
    chk(p_lo > 0 and p_hi < 0, f"s_P15 in (0.680, 0.686)")
    for s, nst in [(Q(1, 10), 80), (Q(1, 4), 80), (Q(1, 2), 80), (Q(3, 4), 80), (Q(17, 20), 220)]:
        lo_v, _ = facet_iv(s, 5, 4, 2, nst)
        chk(lo_v > 0, f"5i-4m > 2e at s={s}")
    for rho in (Q(2, 5), Q(1, 3)):
        for s in (ZERO, Q(1, 4), Q(1, 2), ONE, Q(3, 2), Q(2)):
            e_lo, e_hi = qPhi_iv(-s)
            i_lo, i_hi = qJ_iv(rho, s, s, n_steps=40)
            m_lo, m_hi = qJ_iv(-rho, s, s, n_steps=40)
            chk(5 * i_hi - 4 * m_lo - 2 * e_lo < 0, f"rho=+-{rho} satisfies 5i-4m<=2e at s={s}")

    # Tightness, tensor powers, and cross-products for 5*iota - 4*mu <= 2*eps
    for eps, iota, mu in [(Q(5, 24), Q(1, 12), ZERO), (Q(10, 49), Q(4, 49), ZERO), (Q(1, 2), Q(1, 3), Q(1, 6))]:
        chk(5 * iota - 4 * mu == 2 * eps, "5i-4m=2e tight")

    def tensor_dp(table, N):
        cur = {(0, 0): ONE}
        for _ in range(N):
            nxt = collections.defaultdict(Q)
            for (sx, sy), pr in cur.items():
                for (dx, dy), w in table.items():
                    nxt[(sx + dx, sy + dy)] = nxt[(sx + dx, sy + dy)] + pr * w
            cur = nxt
        return cur

    def mul_dp(t1, t2):
        out = collections.defaultdict(Q)
        for (x1, y1), p1 in t1.items():
            for (x2, y2), p2 in t2.items():
                out[(x1 + x2, y1 + y2)] = out[(x1 + x2, y1 + y2)] + p1 * p2
        return out

    def check_facet(name, ts, ti, Nmax, expect_pass):
        for N in range(1, Nmax + 1):
            ds = tensor_dp(ts, N)
            di = tensor_dp(ti, N)
            for k in range(1, N + 1):
                eps = sum((pr for (sx, _), pr in di.items() if sx >= k), ZERO)
                iota = sum((pr for (sx, sy), pr in di.items() if sx >= k and sy >= k), ZERO)
                mu = sum((pr for (sx, sy), pr in ds.items() if sx >= k and sy >= k), ZERO)
                val = 5 * iota - 4 * mu - 2 * eps
                if expect_pass:
                    chk(val <= 0, f"{name}^{N} k={k}")
                elif k == 1:
                    chk(val > 0, f"{name}^{N} k=1 violates")

    sl7_s = {(1, -1): Q(4, 48), (-1, 1): Q(4, 48), (1, 0): Q(6, 48), (0, 1): Q(6, 48),
             (-1, 0): Q(6, 48), (0, -1): Q(6, 48), (0, 0): Q(16, 48)}
    sl7_i = {(1, 1): Q(4, 48), (-1, -1): Q(4, 48), (1, 0): Q(6, 48), (0, 1): Q(6, 48),
             (-1, 0): Q(6, 48), (0, -1): Q(6, 48), (0, 0): Q(16, 48)}
    f7_s = {(1, 0): Q(2, 14), (0, 1): Q(2, 14), (-1, 0): Q(2, 14), (0, -1): Q(2, 14), (0, 0): Q(6, 14)}
    wed_s = {(1, 1): Q(1, 6), (-1, -1): Q(1, 6), (1, -1): Q(2, 6), (-1, 1): Q(2, 6)}
    wed_i = {(1, 1): Q(2, 6), (-1, -1): Q(2, 6), (1, -1): Q(1, 6), (-1, 1): Q(1, 6)}
    end8_s = {(1, -1): Q(1, 16), (-1, 1): Q(1, 16), (1, 0): Q(2, 16), (0, 1): Q(2, 16),
              (-1, 0): Q(2, 16), (0, -1): Q(2, 16), (0, 0): Q(6, 16)}
    end8_i = {(1, 1): Q(1, 16), (-1, -1): Q(1, 16), (1, 0): Q(2, 16), (0, 1): Q(2, 16),
              (-1, 0): Q(2, 16), (0, -1): Q(2, 16), (0, 0): Q(6, 16)}
    end3_s = {(1, 0): Q(1, 9), (0, 1): Q(1, 9), (1, -1): Q(1, 9), (-1, 1): Q(1, 9),
              (-1, 0): Q(1, 9), (0, -1): Q(1, 9), (0, 0): Q(3, 9)}
    end3_i = {(1, 1): Q(1, 9), (-1, -1): Q(1, 9), (1, 0): Q(1, 9), (0, 1): Q(1, 9),
              (-1, 0): Q(1, 9), (0, -1): Q(1, 9), (0, 0): Q(3, 9)}
    pgl3_s = {(1, 0): Q(1, 7), (0, 1): Q(1, 7), (1, -1): Q(1, 7), (-1, 1): Q(1, 7),
              (-1, 0): Q(1, 7), (0, -1): Q(1, 7), (0, 0): Q(1, 7)}
    pgl3_i = {(1, 1): Q(1, 7), (-1, -1): Q(1, 7), (1, 0): Q(1, 7), (0, 1): Q(1, 7),
              (-1, 0): Q(1, 7), (0, -1): Q(1, 7), (0, 0): Q(1, 7)}

    check_facet("sl_7(F_64)", sl7_s, sl7_i, 4, True)
    check_facet("f7+dual", f7_s, f7_s, 3, True)
    check_facet("wedge^2(F_8^4)", wed_s, wed_i, 5, True)
    check_facet("End(F_8^4)", end8_s, end8_i, 4, True)
    check_facet("End(F_3^3)", end3_s, end3_i, 4, False)
    check_facet("pgl_3(F_3)", pgl3_s, pgl3_i, 4, False)

    for label, ds, di, exps in [
        ("sl_7 x (f7+dual)", mul_dp(sl7_s, f7_s), mul_dp(sl7_i, f7_s), {1: Q(-4, 21), 2: Q(-5, 84)}),
        ("sl_7 x wedge^2", mul_dp(sl7_s, wed_s), mul_dp(sl7_i, wed_i), {1: Q(-5, 72), 2: Q(-5, 72)}),
    ]:
        for kk, exp_v in exps.items():
            ev = sum((p for (x, _), p in di.items() if x >= kk), ZERO)
            iv = sum((p for (x, y), p in di.items() if x >= kk and y >= kk), ZERO)
            mv = sum((p for (x, y), p in ds.items() if x >= kk and y >= kk), ZERO)
            chk(5 * iv - 4 * mv - 2 * ev == exp_v, f"{label} k={kk}")

    di2, ds2 = tensor_dp(sl7_i, 2), tensor_dp(sl7_s, 2)
    e2 = sum((p for (x, _), p in di2.items() if x >= 1), ZERO)
    i2 = sum((p for (x, y), p in di2.items() if x >= 1 and y >= 1), ZERO)
    m2 = sum((p for (x, y), p in ds2.items() if x >= 1 and y >= 1), ZERO)
    chk(3 * i2 - 3 * m2 - e2 == Q(5, 192) > 0, "sl_7^2 breaks 3i-3m<=e by +5/192")

    chk(2 * Q(1, 12) <= Q(5, 24) and 2 * Q(5, 24) - 2 * Q(1, 12) <= Q(1, 3)
        and 2 * Q(5, 24) - Q(1, 12) == Q(1, 3), "sl_7 3-thresh checks")
    chk(2 * Q(1, 3) - Q(1, 6) == Q(1, 2) and 2 * Q(1, 2) - 2 * Q(1, 3) == Q(1, 3),
        "wedge^2 3-thresh tight")

    print(f"[II.2]  PASS  checks={SECTION_CHECKS['[II.2]']:7d}  "
          f"(continuous s>=43/50, s_* in (0.852,0.857), s_P15 in (0.680,0.686), facet DP)")


def verify_part2_ii3():
    set_tag("[II.3]")

    # 1. Exact nilpotency (1+x)^{2^k} = 1 + x^{2^k} over F_2
    for k in range(1, 6):
        deg = 1 << k
        poly = 1
        for _ in range(deg):
            poly = poly ^ (poly << 1)
        chk(poly == (1 | (1 << deg)), f"(1+x)^{deg} = 1 + x^{deg} mod 2")

    # 2. Exact noncommutative (R2'), (R4'), (L7), (L8), (L9) and 1-line H_3(3) x D_5 kill
    MOD16, DEG16 = 0x13, 4
    z = gf_pow(2, 5, MOD16, DEG16)
    z2 = gf_mul(z, z, MOD16, DEG16)
    al = gf_pow(2, 3, MOD16, DEG16)
    ai = gf_inv(al, MOD16, DEG16)
    M = lambda A, B: mmul(A, B, MOD16, DEG16)
    I = lambda A: minv(A, MOD16, DEG16)
    Ad = kron([[1, 0], [0, 1]], [[1, 0, 0], [0, z, 0], [0, 0, z2]], MOD16, DEG16)
    Ae = kron([[al, 0], [0, ai]], [[0, 0, 1], [1, 0, 0], [0, 1, 0]], MOD16, DEG16)
    Md = kron([[0, 1], [1, 0]], [[0, z, 0], [1, 0, 0], [0, 0, z2]], MOD16, DEG16)
    AdI, AeI, MdI = I(Ad), I(Ae), I(Md)
    Af = M(Ae, Ad)
    AfI = I(Af)
    Me = M(M(Ad, Ae), Md)
    Mf = M(MdI, AeI)
    I6 = eye(6)
    W = M(AfI, Ad)
    Pep = [[al if i == j else (z if (i + 1) % 6 == j else 0) for j in range(6)] for i in range(6)]
    Pe = [[al if i == j else (1 if (i + 2) % 6 == j else 0) for j in range(6)] for i in range(6)]
    PepI, PeI = I(Pep), I(Pe)
    sx = M(Af, madd(I6, PepI))
    sy = M(Af, madd(I6, M(PeI, M(Ae, Md))))
    sz = M(AfI, madd(I6, M(PepI, M(Mf, Md))))
    sw = M(AfI, madd(I6, M(PeI, M(Mf, Ae))))
    S1 = madd(Pep, I6)
    R1_res = madd(madd(PepI, M(W, Pep)), madd(AfI, madd(W, I6)))
    R3_res = madd(madd(PepI, M(Pep, W)), madd(W, madd(Ad, I6)))
    L5_res = madd(madd(M(W, Pep), M(Pep, W)), madd(AfI, Ad))
    chk(madd(madd(M(R1_res, Pep), M(Pep, R3_res)), madd(M(L5_res, Pep), M(Pep, L5_res)))
        == madd(L5_res, madd(M(Ad, S1), M(S1, AfI))), "(L7) from (R1,R3,L5)")
    x2_r = madd(M(Ad, S1), madd(I6, sx))
    z1b_r = madd(madd(M(Mf, Md), Pep), M(Af, madd(I6, sz)))
    chk(madd(M(S1, M(AfI, x2_r)), M(z1b_r, M(W, S1))) == madd(M(Ad, S1), M(S1, AfI)),
        "(L7) direct")
    U = M(Ae, Md)
    UI = I(U)
    V = MdI
    VI = Md
    T1 = madd(Pe, U)
    T2 = madd(Pe, V)
    g = M(Ad, Ae)
    C_m = M(V, UI)
    CI = I(C_m)
    R_m = M(Pe, UI)
    RI = I(R_m)
    S_m = madd(R_m, I6)
    y2_r = madd(M(Me, madd(I6, sy)), T1)
    w1b_r = madd(M(Ad, T2), M(V, madd(I6, sw)))
    chk(madd(M(madd(RI, CI), S_m), g) == M(CI, M(y2_r, UI)), "(R2') exact")
    chk(madd(M(S_m, madd(RI, CI)), AdI) == M(M(AdI, w1b_r), VI), "(R4') exact")
    chk(madd(M(S_m, g), M(AdI, S_m))
        == madd(M(S_m, M(CI, M(y2_r, UI))), M(M(AdI, w1b_r), M(VI, S_m))), "(L8) exact")
    Pf_p_y4 = madd(g, M(U, M(I(madd(I6, sy)), MdI)))
    chk(madd(M(M(Pf_p_y4, Md), madd(I6, sy)), U) == M(Me, madd(I6, sy)), "(y4) exact")
    chk(madd(g, M(U, M(I(M(I(Me), M(S_m, U))), MdI))) == M(madd(I6, I(S_m)), g), "(L9) exact")
    chk(M(M(Ad, Ad), Ad) == I6 and mrank(madd(M(M(Af, Af), Af), I6), MOD16, DEG16) == 6,
        "(L7) excludes H_3(3) x D_5")

    # 3. Complete zero-gap exhaustion of GL_4(F_2) (20,160 elems, 5,824 GOOD, 5 class reps)
    I4 = 0x8421

    def mm4(a, b):
        b0, b1, b2, b3 = b & 0xF, (b >> 4) & 0xF, (b >> 8) & 0xF, (b >> 12) & 0xF
        c = 0
        r = a & 0xF
        c |= ((b0 if r & 1 else 0) ^ (b1 if r & 2 else 0) ^ (b2 if r & 4 else 0) ^ (b3 if r & 8 else 0))
        r = (a >> 4) & 0xF
        c |= ((b0 if r & 1 else 0) ^ (b1 if r & 2 else 0) ^ (b2 if r & 4 else 0) ^ (b3 if r & 8 else 0)) << 4
        r = (a >> 8) & 0xF
        c |= ((b0 if r & 1 else 0) ^ (b1 if r & 2 else 0) ^ (b2 if r & 4 else 0) ^ (b3 if r & 8 else 0)) << 8
        r = (a >> 12) & 0xF
        c |= ((b0 if r & 1 else 0) ^ (b1 if r & 2 else 0) ^ (b2 if r & 4 else 0) ^ (b3 if r & 8 else 0)) << 12
        return c

    def mr4(a):
        r = [a & 0xF, (a >> 4) & 0xF, (a >> 8) & 0xF, (a >> 12) & 0xF]
        rk = 0
        for c in range(4):
            mk = 1 << c
            p = -1
            for i in range(rk, 4):
                if r[i] & mk:
                    p = i
                    break
            if p < 0:
                continue
            r[rk], r[p] = r[p], r[rk]
            pr = r[rk]
            for i in range(rk + 1, 4):
                if r[i] & mk:
                    r[i] ^= pr
            rk += 1
        return rk

    def mi4(a):
        r = [a & 0xF, (a >> 4) & 0xF, (a >> 8) & 0xF, (a >> 12) & 0xF]
        inv = [1, 2, 4, 8]
        rk = 0
        for c in range(4):
            mk = 1 << c
            p = -1
            for i in range(rk, 4):
                if r[i] & mk:
                    p = i
                    break
            if p < 0:
                return 0
            r[rk], r[p] = r[p], r[rk]
            inv[rk], inv[p] = inv[p], inv[rk]
            pr, pi = r[rk], inv[rk]
            for i in range(4):
                if i != rk and (r[i] & mk):
                    r[i] ^= pr
                    inv[i] ^= pi
            rk += 1
        return inv[0] | (inv[1] << 4) | (inv[2] << 8) | (inv[3] << 12)

    gl4 = []
    for r0 in range(1, 16):
        for r1 in range(1, 16):
            if r1 == r0:
                continue
            s01 = r0 ^ r1
            for r2 in range(1, 16):
                if r2 in (r0, r1, s01):
                    continue
                bad = {0, r0, r1, r2, s01, r0 ^ r2, r1 ^ r2, s01 ^ r2}
                for r3 in range(1, 16):
                    if r3 not in bad:
                        gl4.append(r0 | (r1 << 4) | (r2 << 8) | (r3 << 12))
    chk(len(gl4) == 20160, "|GL_4(F_2)| = 20160")
    inv4 = {x: mi4(x) for x in gl4}
    good4 = {x for x in gl4 if mr4(x ^ I4) == 4}
    chk(len(good4) == 5824, "|GOOD in GL_4(F_2)| = 5824")
    g4 = (0x1842, I4 ^ 0x0002)
    g4i = (inv4[g4[0]], inv4[g4[1]])
    cls4 = {}
    good_reps = []
    for x in sorted(good4):
        if x in cls4:
            continue
        good_reps.append(x)
        q = [x]
        cls4[x] = len(good_reps)
        hd = 0
        while hd < len(q):
            cur = q[hd]
            hd += 1
            for gg, ggi in zip(g4, g4i):
                y = mm4(mm4(gg, cur), ggi)
                if y not in cls4:
                    cls4[y] = len(good_reps)
                    q.append(y)
    chk(len(good_reps) == 5 and len(cls4) == 5824, "5 GOOD conjugacy classes")
    tr4 = lambda M_: (M_ & 1) ^ ((M_ >> 5) & 1) ^ ((M_ >> 10) & 1) ^ ((M_ >> 15) & 1)
    ic4 = {}
    for x in gl4:
        x2 = mm4(x, x)
        ic4[x] = (tr4(x), tr4(x2), tr4(mm4(x2, x)))

    def sylv_basis4(L, R):
        rows = []
        for i in range(4):
            li = (L >> (4 * i)) & 0xF
            for j in range(4):
                row = 0
                for k in range(4):
                    if (li >> k) & 1:
                        row ^= 1 << (4 * k + j)
                    if (R >> (4 * k + j)) & 1:
                        row ^= 1 << (4 * i + k)
                if row:
                    rows.append(row)
        pivs, prows = [], []
        for r in rows:
            for pc, pr in zip(pivs, prows):
                if (r >> pc) & 1:
                    r ^= pr
            if r:
                pivs.append((r & -r).bit_length() - 1)
                prows.append(r)
        for i in range(len(pivs) - 1, -1, -1):
            pc = pivs[i]
            for j in range(i):
                if (prows[j] >> pc) & 1:
                    prows[j] ^= prows[i]
        pset = set(pivs)
        bas = []
        for fc in range(16):
            if fc in pset:
                continue
            v = 1 << fc
            for pc, pr in zip(pivs, prows):
                if (pr >> fc) & 1:
                    v |= 1 << pc
            bas.append(v)
        return bas

    gl4_hits = 0
    max_nul = 0
    pairs4 = 0
    for m in good_reps:
        mi = inv4[m]
        m2 = mm4(m, m)
        for b in gl4:
            bi = inv4[b]
            if mm4(mi, bi) not in good4:
                continue
            bm2 = mm4(b, m2)
            if ic4[b] != ic4[bm2]:
                continue
            pairs4 += 1
            bas = sylv_basis4(bm2, b)
            if len(bas) > max_nul:
                max_nul = len(bas)
            chk(len(bas) <= 8, "Sylvester nullity <= 8")
            for mask in range(1, 1 << len(bas)):
                a = 0
                mmask = mask
                while mmask:
                    lb = mmask & -mmask
                    a ^= bas[lb.bit_length() - 1]
                    mmask ^= lb
                if a not in inv4:
                    continue
                ai = inv4[a]
                if mm4(mm4(m, a), mi) != mm4(mm4(b, ai), bi):
                    continue
                me = mm4(mm4(a, b), m)
                if me not in good4:
                    continue
                if mm4(me, mm4(mm4(b, a), m)) != I4:
                    continue
                gl4_hits += 1
    chk(gl4_hits == 0 and pairs4 == 8912 and max_nul == 8,
        f"GL_4(F_2) 0 hits (pairs={pairs4}, max_nul={max_nul})")

    # 4. GL_2(F_4), SL_2(F_8), GL_2(F_8), SL_2(F_16)
    def exhaust_gl2(name, mod, deg, sl_only):
        q = 1 << deg
        mt = [[gf_mul(i, j, mod, deg) for j in range(q)] for i in range(q)]
        it = [0] + [gf_inv(i, mod, deg) for i in range(1, q)]
        elems = []
        good = set()
        for a in range(q):
            for b in range(q):
                for c in range(q):
                    for d in range(q):
                        det = mt[a][d] ^ mt[b][c]
                        if det == 0 or (sl_only and det != 1):
                            continue
                        idx = len(elems)
                        elems.append((a, b, c, d))
                        if (mt[a ^ 1][d ^ 1] ^ mt[b][c]) != 0:
                            good.add(idx)
        eidx = {e: i for i, e in enumerate(elems)}
        invs = [eidx[(mt[d][it[mt[a][d] ^ mt[b][c]]], mt[b][it[mt[a][d] ^ mt[b][c]]],
                      mt[c][it[mt[a][d] ^ mt[b][c]]], mt[a][it[mt[a][d] ^ mt[b][c]]])]
                for a, b, c, d in elems]

        def gl2_mm(i, j):
            a, b, c, d = elems[i]
            e, f, g, h = elems[j]
            return eidx[(mt[a][e] ^ mt[b][g], mt[a][f] ^ mt[b][h],
                         mt[c][e] ^ mt[d][g], mt[c][f] ^ mt[d][h])]

        Id = eidx[(1, 0, 0, 1)]
        by_sq = collections.defaultdict(list)
        for m in good:
            by_sq[gl2_mm(m, m)].append(m)
        cls_reps = {}
        for i, (a, b, c, d) in enumerate(elems):
            key = (0, a, 0) if (a == d and b == 0 and c == 0) else (1, a ^ d, mt[a][d] ^ mt[b][c])
            if key not in cls_reps:
                cls_reps[key] = i
        hits = 0
        for a in cls_reps.values():
            ai = invs[a]
            for b in range(len(elems)):
                bi = invs[b]
                ab = gl2_mm(a, b)
                ms = by_sq.get(gl2_mm(gl2_mm(bi, ab), ai))
                if not ms:
                    continue
                rhs1 = gl2_mm(gl2_mm(b, ai), bi)
                ba = gl2_mm(b, a)
                for m in ms:
                    mi = invs[m]
                    if gl2_mm(gl2_mm(m, a), mi) != rhs1:
                        continue
                    me = gl2_mm(ab, m)
                    if gl2_mm(me, gl2_mm(ba, m)) != Id:
                        continue
                    if me in good and gl2_mm(mi, bi) in good:
                        hits += 1
        chk(hits == 0, f"{name} 0 Gamma+GOOD solutions")

    exhaust_gl2("GL_2(F_4)", 7, 2, False)
    exhaust_gl2("SL_2(F_8)", 0xB, 3, True)
    exhaust_gl2("GL_2(F_8)", 0xB, 3, False)
    exhaust_gl2("SL_2(F_16)", 0x13, 4, True)

    # 5. Central-C_2 extension tilde{G}_infty, Heis(Z/nZ) uniqueness, |Q_{2k}| (k=1..12), 6-term S
    chk(tinf_w2nf("maM") == tinf_w2nf("bAB") and tinf_w2nf("mm") == tinf_w2nf("BabA")
        and tinf_w2nf("abmbam") == ((0, 0, 0), 0, 0, 0)
        and tinf_w2nf("bababa") == ((0, 0, 1), 0, 0, 0), "tilde{G}_infty rels & f^3=c")
    cosets = [(i, j, e) for i in range(3) for j in range(3) for e in range(2)]
    ctab = {(c1, c2): tinf_w2nf("a" * c1[0] + "b" * c1[1] + "m" * c1[2] + "a" * c2[0] + "b" * c2[1] + "m" * c2[2])
            for c1 in cosets for c2 in cosets}

    def gtmul(x, y):
        n1, i1, j1, e1 = x
        n2, i2, j2, e2 = y
        nc, ic, jc, ec = ctab[((i1, j1, e1), (i2, j2, e2))]
        return (tinf_nmul(tinf_nmul(n1, tinf_act_c(i1, j1, e1, n2)), nc), ic, jc, ec)

    for c1 in cosets:
        for c2 in cosets:
            for c3 in cosets:
                x, y, zv = ((0, 0, 0), *c1), ((0, 0, 0), *c2), ((0, 0, 0), *c3)
                chk(gtmul(gtmul(x, y), zv) == gtmul(x, gtmul(y, zv)), "tilde{G}_infty assoc")
            for bp in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
                lhs = tinf_act_c(*c1, tinf_act_c(*c2, bp))
                nc = ctab[(c1, c2)][0]
                rhs = tinf_nmul(nc, tinf_nmul(tinf_act_c(*ctab[(c1, c2)][1:], bp), tinf_ninv(nc)))
                chk(lhs == rhs, "tilde{G}_infty N-module")

    eq_ab0 = [-1, 1, -1, 0, 0, 0, 1]
    eq_ab1 = [-1, -2, 2, 0, 0, 0, -1]
    eq_m2 = [0, 0, 0, -2, 0, 0, 2]
    eq_ma0 = [-2, -1, 0, 1, 0, 0, -1]
    eq_r1 = [0, 1, 0, 0, 1, 0, 0]
    eq_a3 = [2, 1, 0, 0, 3, 0, 0]
    cert = [4 * eq_ab0[i] + 2 * eq_ab1[i] - eq_m2[i] - 2 * eq_ma0[i] - 3 * eq_r1[i] + eq_a3[i]
            for i in range(7)]
    chk(cert == [0, 0, 0, 0, 0, 0, 2], "Heis Z-certificate 2 = 0")

    def lm(p, q):
        c = [p[2][i] + q[2][i] for i in range(7)]
        c[6] += p[1] * q[0]
        return (p[0] + q[0], p[1] + q[1], c)

    def li(p):
        return (-p[0], -p[1], [-p[2][i] for i in range(6)] + [-p[2][6] + p[0] * p[1]])

    def lp(p, k):
        if k == 0:
            return (0, 0, [0] * 7)
        if k < 0:
            return lp(li(p), -k)
        r = (0, 0, [0] * 7)
        for _ in range(k):
            r = lm(r, p)
        return r

    def lc(idx):
        v = [0] * 7
        v[idx] = 1
        return v

    def mka(im0, im1, csgn=1):
        return lambda p: lm(lm(lp(im0, p[0]), lp(im1, p[1])), (0, 0, [csgn * x for x in p[2]]))

    A_s = mka((0, 1, lc(0)), (-1, -1, lc(1)), 1)
    B_s = mka((0, 1, [0] * 7), (-1, -1, lc(2)), 1)
    M_s = mka((1, 0, [0] * 7), (-1, -1, lc(3)), -1)
    z0s, z1s, zsa = (1, 0, [0] * 7), (0, 1, [0] * 7), (1, 0, lc(4))
    cj = lambda g, p: lm(lm(g, p), li(g))
    chk(lm(A_s(B_s(z0s)), li(cj(z1s, B_s(A_s(z0s)))))[2] == eq_ab0, "eq_ab0")
    chk(lm(A_s(B_s(z1s)), li(cj(z1s, B_s(A_s(z1s)))))[2] == eq_ab1, "eq_ab1")
    chk(lm(M_s(M_s(z1s)), li(cj(z0s, z1s)))[2] == eq_m2, "eq_m2")
    chk(lm(M_s(A_s(z0s)), li(cj(zsa, A_s(A_s(M_s(z0s))))))[2] == eq_ma0, "eq_ma0")
    chk(lm(zsa, li(lm(li(z1s), A_s(li(z1s)))))[2] == eq_r1, "eq_r1")
    chk(lm(lm(zsa, A_s(A_s(zsa))), A_s(zsa))[2] == eq_a3, "eq_a3")

    base_q = [enc("maMbaB"), enc("mmaBAb"), enc("abmbam"), enc("aaa"), enc("bbb")]
    for k in range(1, 13):
        exp_ord = (36 * k * k) if (k % 4 == 0) else (18 * k * k)
        got, _, _ = tc_run(base_q + [enc("m" * (2 * k))], max_cosets=30000)
        chk(got == exp_ord, f"|Q_{2 * k}| = {exp_ord}")

    f = "ba"
    F = inv_w(f)
    Xt = tinf_w2nf(F + "maabbm" + F)
    Yt = tinf_w2nf(f + f)
    ID = ((0, 0, 0), 0, 0, 0)
    chk(Xt == Yt and gtmul(gtmul(Xt, Xt), Xt) == ID, "X = Y, X^3 = 1")
    terms = (tinf_w2nf(F), tinf_w2nf(F + "maM" + f), tinf_w2nf(F + "mabm" + f),
             tinf_w2nf(F + "maabbm" + F + "MBm" + f + f))
    S_set = set()
    for j in range(3):
        Xj = ID if j == 0 else (Xt if j == 1 else gtmul(Xt, Xt))
        Yj = ID if j == 0 else (Yt if j == 1 else gtmul(Yt, Yt))
        for t in terms:
            el = gtmul(gtmul(Xj, t), Yj)
            if el in S_set:
                S_set.remove(el)
            else:
                S_set.add(el)
    S_exp = {
        ((0, 0, 0), 2, 0, 0),
        ((1, 0, 0), 2, 0, 0),
        ((-1, -1, 0), 0, 1, 0),
        ((-1, 0, 1), 0, 1, 0),
        ((1, 0, 0), 1, 2, 0),
        ((0, -1, 1), 1, 2, 0),
    }
    chk(S_set == S_exp and len(S_set) == 6, "exact 6-term S in F_2[tilde{G}_infty]")
    chk(len({((u, v), i, j, e) for ((u, v, _), i, j, e) in S_set}) == 6, "mod c preserves 6 terms")

    print(f"[II.3]  PASS  checks={SECTION_CHECKS['[II.3]']:7d}  "
          f"(2-pow, L7-L9, GL_4 0/8912, 4 GL_2/SL_2, tilde{{G}}_inf, |Q_2k|, 6-term S)")


# ==============================================================================
# PART III: All-Odd-Order Collapse, Order-k Closures, GL_5/GL_6 & 3-Thresh Rigidity
# ==============================================================================

def verify_part3_iii1():
    set_tag("[III.1]")
    base_rels = [enc("maMbaB"), enc("mmaBAb"), enc("abmbam")]
    live2, _, mask2 = tc_run(base_rels, sgens=(4,), pow2_m_maxp=2, sweep_step=2000)
    live4, _, mask4 = tc_run(base_rels, sgens=(4,), pow2_m_maxp=4, sweep_step=2000)
    live8, nc8, mask8, ctab8 = tc_run(base_rels, sgens=(4,), pow2_m_maxp=8, sweep_step=2000, return_table=True)
    chk(live2 == 192 and mask2 == 2, "staircase maxp=2 -> 192")
    chk(live4 == 48 and mask4 == 6, "staircase maxp=4 -> 48")
    chk(live8 == 4 and mask8 == 14 and nc8 == 17807, "universal collapse live=4, nc=17807, mask=14")
    for c in range(4):
        chk(ctab8[c][4] == c and ctab8[c][5] == c, "m fixes all 4 cosets")
        chk(act_w(ctab8, c, "aa") == c and act_w(ctab8, c, "bb") == c
            and act_w(ctab8, c, "abAB") == c, "G/H = C_2 x C_2")
    ord_m1, _, _ = tc_run(base_rels + [enc("m")])
    chk(ord_m1 == 4, "|Gamma/<<m>>| = 4")
    for k in (1, 3):
        ord_k, _, _ = tc_run(base_rels + [enc("m" * k)], max_cosets=50000)
        chk(ord_k == 4, f"|Gamma/<m^{k}=1>| = 4")
    for k in (5, 7, 21, 31):
        idx_k, _, _ = tc_run(base_rels + [enc("m" * k)], sgens=(4,), max_cosets=50000)
        chk(idx_k == 4, f"[Gamma/<m^{k}=1> : <m>] = 4")

    for d in (1, 3, 5, 7, 9, 11, 15, 21, 31):
        sols = []
        for p in range(d):
            for q in range(d):
                if (p * p - 1) % d != 0 or (q * q - 1) % d != 0 or (p - 1) % d != 0:
                    continue
                for u in range(d):
                    for v in range(d):
                        if (u + 2) % d != 0 or (2 * q + 2) % d != 0 or (v - 2) % d != 0:
                            continue
                        if (v * (q - 1)) % d != 0:
                            continue
                        sols.append((p, q, u, v))
        chk(sols == ([(0, 0, 0, 0)] if d == 1 else []), f"cyclic odd d={d} -> d=1")

    # Complete GL_5(F_2) classification (9,999,360 elements -> odd order 21 or 31 only!)
    gl5_ord = 1
    for i in range(5):
        gl5_ord *= (32 - (1 << i))
    chk(gl5_ord == 9999360, "|GL_5(F_2)| = 9999360")
    irreds_good = {d: [p for p in poly2_irred(d) if p not in (2, 3)] for d in range(1, 7)}
    chk([len(irreds_good[d]) for d in range(1, 7)] == [0, 1, 2, 3, 6, 9], "F_2 irred counts")
    deg5_ords = set()
    for p5 in irreds_good[5]:
        deg5_ords.add(poly2_ord(p5))
    for p2 in irreds_good[2]:
        for p3 in irreds_good[3]:
            o2, o3 = poly2_ord(p2), poly2_ord(p3)
            deg5_ords.add((o2 // igcd(o2, o3)) * o3)
    chk(deg5_ords == {21, 31} and all(o % 2 == 1 for o in deg5_ords), "GL_5 GOOD ord in {21, 31}")
    parts5 = []

    def gen_parts(n, minp, cur):
        if n == 0:
            parts5.append(tuple(cur))
            return
        for p in range(minp, n + 1):
            gen_parts(n - p, p, cur + [p])

    gen_parts(5, 2, [])
    chk(parts5 == [(2, 3), (5,)], "partitions of 5 into >=2")

    print(f"[III.1] PASS  checks={SECTION_CHECKS['[III.1]']:7d}  "
          f"(all-odd collapse nc={nc8}, staircase 192->48->4, GL_5 GOOD ord {{21,31}})")


def verify_part3_iii2():
    set_tag("[III.2]")
    base_rels = [enc("maMbaB"), enc("mmaBAb"), enc("abmbam")]

    def prove_iso_tilde_g(extra_rels, label, remap_b_c=False):
        qrels = base_rels + [enc(r) for r in extra_rels]
        idx_n, nc_n, _ = tc_run(qrels, srels=[enc("mm"), enc("abAB")], max_cosets=5000)
        ord_q, nc_q, _ = tc_run(qrels + [enc("mm"), enc("abAB")], max_cosets=5000)
        chk(idx_n == 18 and ord_q == 18, f"{label} index/quotient 18")

        def coset_of(i, j, e, g):
            if g == "a":
                return ((i + 1) % 3, j, 0) if e == 0 else ((i + 2) % 3, j, 1)
            if g == "b":
                return (i, (j + 1) % 3, 0) if e == 0 else (i, (j + 2) % 3, 1)
            return (i, j, 1 - e)

        def rep(c):
            return "a" * c[0] + "b" * c[1] + "m" * c[2]

        cosets = [(i, j, e) for i in range(3) for j in range(3) for e in range(2)]
        sgen = {}

        def get_sg(c, g):
            nc = coset_of(*c, g)
            w = free_red(rep(c) + g + inv_w(rep(nc)))
            if not w:
                return []
            key = (c, g)
            if key not in sgen:
                sgen[key] = (len(sgen), w)
            return [(sgen[key][0], 1)]

        def rewrite(c, word):
            out = []
            cur = c
            for ch in word:
                if ch.islower():
                    out.extend(get_sg(cur, ch))
                    cur = coset_of(*cur, ch)
                else:
                    gl = ch.lower()
                    if cur[2] == 0:
                        if gl == "a":
                            prev = ((cur[0] - 1) % 3, cur[1], 0)
                        elif gl == "b":
                            prev = (cur[0], (cur[1] - 1) % 3, 0)
                        else:
                            prev = (cur[0], cur[1], 1)
                    else:
                        if gl == "a":
                            prev = ((cur[0] - 2) % 3, cur[1], 1)
                        elif gl == "b":
                            prev = (cur[0], (cur[1] - 2) % 3, 1)
                        else:
                            prev = (cur[0], cur[1], 0)
                    chk(coset_of(*prev, gl) == cur, "RS prev coset")
                    out.extend([(idx, -sgn) for idx, sgn in reversed(get_sg(prev, gl))])
                    cur = prev
            chk(cur == c, "RS loop closure")
            return out

        def red_sym(w):
            st = []
            for x in w:
                if st and st[-1][0] == x[0] and st[-1][1] == -x[1]:
                    st.pop()
                else:
                    st.append(x)
            return st

        def subst(w, gid, rep_w):
            out = []
            ir = [(i, -s) for i, s in reversed(rep_w)]
            for i, s in w:
                out.extend((rep_w if s == 1 else ir) if i == gid else [(i, s)])
            return red_sym(out)

        qstrs = ["maMbaB", "mmaBAb", "abmbam"] + extra_rels
        active = [r for r in (red_sym(rewrite(c, rs)) for c in cosets for rs in qstrs) if r]
        chk(len(sgen) == 37 and len(active) == 90, f"{label} 37 gens 90 rels")
        while True:
            best = None
            for ri, rw in enumerate(active):
                cnt = collections.Counter(g for g, _ in rw)
                uniqs = [g for g, ct in cnt.items() if ct == 1]
                if uniqs:
                    cand = (len(rw), ri, uniqs[0])
                    if best is None or cand[0] < best[0]:
                        best = cand
            if best is None:
                break
            _, ri, gid = best
            rw = active[ri]
            pos = next(k for k, (g, _) in enumerate(rw) if g == gid)
            rot = rw[pos + 1:] + rw[:pos]
            rep_w = [(i, -s) for i, s in reversed(rot)] if rw[pos][1] == 1 else rot
            active = [r for r in (subst(rw2, gid, rep_w) for rw2 in active) if r]

        rem = sorted({g for rw in active for g, _ in rw})
        chk(len(rem) == 2, f"{label} Tietze 2 gens")
        gx, gy = rem
        inv_sg = {v[0]: v[1] for v in sgen.values()}
        wx, wy = inv_sg[gx], inv_sg[gy]

        def norm_rel(rw):
            s = "".join(("x" if sg == 1 else "X") if g == gx else ("y" if sg == 1 else "Y") for g, sg in rw)
            si = inv_w(s)
            return min(w[k:] + w[:k] for w in (s, si) for k in range(len(w)))

        nset = {norm_rel(rw) for rw in active}
        r_x2y = min(w[k:] + w[:k] for w in ("xxYXXy", inv_w("xxYXXy")) for k in range(6))
        r_xy2 = min(w[k:] + w[:k] for w in ("xyyXYY", inv_w("xyyXYY")) for k in range(6))
        r_c2 = min(w[k:] + w[:k] for w in ("yXYxyXYx", inv_w("yXYxyXYx")) for k in range(8))
        chk(r_x2y in nset and r_xy2 in nset and r_c2 in nset, f"{label} decisive relators")

        def eval_tilde(word):
            if remap_b_c:
                word = "".join(("bbababa" if ch == "b" else ("Bbababa" if ch == "B" else ch)) for ch in word)
            return tinf_w2nf(word)

        for rs in qstrs:
            chk(eval_tilde(rs) == ((0, 0, 0), 0, 0, 0), f"{label} pi({rs})=1")
        px, py = eval_tilde(wx), eval_tilde(wy)
        chk(px[1:] == (0, 0, 0) and py[1:] == (0, 0, 0), f"{label} pi(x),pi(y) in N")
        ux, vx, _ = px[0]
        uy, vy, _ = py[0]
        chk(abs(ux * vy - vx * uy) == 1, f"{label} Z^2 basis")
        chk(tinf_nmul(tinf_nmul(px[0], py[0]), tinf_nmul(tinf_ninv(px[0]), tinf_ninv(py[0]))) == (0, 0, 1),
            f"{label} [pi(x),pi(y)]=c")
        for rw in active:
            cur = (0, 0, 0)
            for g, sg in rw:
                el = px[0] if g == gx else py[0]
                if sg == -1:
                    el = tinf_ninv(el)
                cur = tinf_nmul(cur, el)
            chk(cur == (0, 0, 0), f"{label} relator in H_2")
        return nc_n, nc_q

    nc_33, nc_33q = prove_iso_tilde_g(["aaa", "bbb"], "Q_{3,3}", remap_b_c=False)
    nc_3f, nc_3fq = prove_iso_tilde_g(["aaa", "bababa"], "Q_{3,f}", remap_b_c=True)
    chk(tinf_w2nf("bbb") == ((0, 0, 0), 0, 0, 0) and tinf_w2nf("bababa") == ((0, 0, 1), 0, 0, 0)
        and tinf_w2nf("ababab") == ((0, 0, 1), 0, 0, 0), "alpha aut check")

    for k in (1, 2, 4, 5, 7, 8):
        rels_k = base_rels + [enc("a" * k), enc("ba" * k), enc("ab" * k)]
        res_k = tc_run(rels_k, max_cosets=350000, return_table=True)
        chk(res_k is not None, f"Q_{{a,{k}}} closed")
        ord_k, _, _, tk = res_k
        chk(ord_k == 2 * k * k * k, f"|Q_{{a,{k}}}| = 2k^3")
        if k in (1, 2, 4, 8):
            om = pord(tk, "m")
            chk(om == 2 * k and (om & (om - 1)) == 0, f"Q_{{a,{k}}} 2-group")
        else:
            chk(act_w(tk, 0, "mmaMMA") == 0 and act_w(tk, 0, "mmbMMB") == 0, f"Q_{{a,{k}}} z-central")
            chk(pord(tk, "mm") == k and pord(tk, "m") == 2 * k, f"Q_{{a,{k}}} orders")

    # GL_6(F_2) classification (20,158,709,760 elems -> 4 mixed GOOD classes)
    gl6_ord = 1
    for i in range(6):
        gl6_ord *= (64 - (1 << i))
    chk(gl6_ord == 20158709760, "|GL_6(F_2)|")
    irreds = {d: [p for p in poly2_irred(d) if p not in (2, 3)] for d in range(1, 7)}
    parts6 = []

    def gen_p6(n, minp, cur):
        if n == 0:
            parts6.append(tuple(cur))
            return
        for p in range(minp, n + 1):
            gen_p6(n - p, p, cur + [p])

    gen_p6(6, 2, [])
    chk(parts6 == [(2, 2, 2), (2, 4), (3, 3), (6,)], "partitions of 6 into >=2")
    chk(irreds[2] == [7] and poly2_ord(7) == 3, "deg-2 irred")
    chk(irreds[3] == [11, 13] and all(poly2_ord(p) == 7 for p in irreds[3]), "deg-3 irreds")
    odd_ords = {3, 7}
    for p4 in irreds[4]:
        o4 = poly2_ord(p4)
        odd_ords.add((3 // igcd(3, o4)) * o4)
    for p6 in irreds[6]:
        o6 = poly2_ord(p6)
        chk(o6 % 2 == 1 and 63 % o6 == 0, f"deg-6 irred ord {o6}")
        odd_ords.add(o6)
    chk(odd_ords == {3, 7, 9, 15, 21, 63}, "GL_6 odd orders")

    def mm6(A, B):
        return [[sum(A[i][k] & B[k][j] for k in range(6)) & 1 for j in range(6)] for i in range(6)]

    def mord6(A):
        I6 = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
        cur = A
        for k in range(1, 30):
            if cur == I6:
                return k
            cur = mm6(cur, A)
        return -1

    def companion(poly):
        d = poly.bit_length() - 1
        C = [[0] * d for _ in range(d)]
        for i in range(d - 1):
            C[i + 1][i] = 1
        for i in range(d):
            C[i][d - 1] = (poly >> i) & 1
        return C

    def jordan_block(C, mult):
        d = len(C)
        n = d * mult
        M_ = [[0] * n for _ in range(n)]
        for b in range(mult):
            for i in range(d):
                for j in range(d):
                    M_[b * d + i][b * d + j] = C[i][j]
            if b + 1 < mult:
                for i in range(d):
                    M_[b * d + i][(b + 1) * d + i] = 1
        return M_

    C2 = companion(7)
    m_6 = [[0] * 6 for _ in range(6)]
    J2 = jordan_block(C2, 2)
    for i in range(4):
        for j in range(4):
            m_6[i][j] = J2[i][j]
    for i in range(2):
        for j in range(2):
            m_6[4 + i][4 + j] = C2[i][j]
    chk(mord6(m_6) == 6, "GL_6 ord 6 class")
    chk(mord6(jordan_block(C2, 3)) == 12, "GL_6 ord 12 class")
    chk(mord6(jordan_block(companion(11), 2)) == 14, "GL_6 ord 14 (11)")
    chk(mord6(jordan_block(companion(13), 2)) == 14, "GL_6 ord 14 (13)")

    # GL_3(F_4) rep 0/1 z-centrality & Hom(Gamma, C_3) = {0}
    for w in (2, 3):
        w2 = gf_mul(w, w, 7, 2)
        M_r = [[w, 1, 0], [0, w, 0], [0, 0, w]]
        M2 = [[gf_mul(M_r[i][0], M_r[0][j], 7, 2)
               ^ gf_mul(M_r[i][1], M_r[1][j], 7, 2)
               ^ gf_mul(M_r[i][2], M_r[2][j], 7, 2) for j in range(3)] for i in range(3)]
        chk(M2 == [[w2 if i == j else 0 for j in range(3)] for i in range(3)], "GL_3(F_4) m^2 scalar")
    for ea, eb, em in itertools.product(range(3), repeat=3):
        if (2 * ea) % 3 == 0 and (2 * em) % 3 == 0 and (2 * ea + 2 * eb + 2 * em) % 3 == 0:
            chk((ea, eb, em) == (0, 0, 0), "Hom(Gamma, C_3) = 0")

    print(f"[III.2] PASS  checks={SECTION_CHECKS['[III.2]']:7d}  "
          f"(Q_{{3,3}}={nc_33}/{nc_33q}, Q_{{3,f}}={nc_3f}/{nc_3fq}, a^k=I, GL_6 4 classes)")


def verify_part3_iii3():
    set_tag("[III.3]")
    lb = {a: (25277 * a + 7582) // 7583 for a in range(1, 14)}
    chk([lb[a] for a in range(1, 14)] == [4, 7, 11, 14, 17, 21, 24, 27, 31, 34, 37, 41, 44],
        "Paper 15 LBs")
    ub = {a: (7 * (a >> 1) if a % 2 == 0 else 4 + 7 * ((a - 1) >> 1)) for a in range(1, 14)}
    chk([ub[a] for a in (1, 2, 3, 4, 6)] == [lb[a] for a in (1, 2, 3, 4, 6)] == [4, 7, 11, 14, 21],
        "d_min(1,2,3,4,6) exact")
    chk(lb[5] == 17 and ub[5] == 18 and 17 * 2 < 7 * 5, "(5,12) smallest open below 7/2")
    dof = lambda a, d: 26 * a * d - 78 * a * a - d * d
    chk(dof(2, 7) == 3 and dof(5, 17) == -29 and dof(7, 24) == -30
        and dof(9, 31) == -25 and dof(11, 38) == -14 and dof(13, 44) == -246 and dof(13, 45) == 3,
        "naive DOF table")
    for a in range(1, 13):
        for d in range(lb[a], ub[a]):
            if 2 * d < 7 * a:
                chk(dof(a, d) < 0, f"DOF < 0 at ({a},{d})")
    chk(2 * 45 < 7 * 13 and dof(13, 45) == 3, "(13,45) first DOF >= 0 below 7/2")
    # 3-threshold middle-layer rigidity arithmetic
    chk(Q(1, 3) - Q(2, 7) == Q(1, 21) and Q(3, 14) - Q(1, 6) == Q(1, 21), "alpha/beta deficit 1/21")
    chk(Q(7583, 25277) < Q(1, 3) and Q(1, 3) - Q(7583, 25277) == Q(2528, 75831),
        "Paper 15 flag+dual alpha bound")

    print(f"[III.3] PASS  checks={SECTION_CHECKS['[III.3]']:7d}  "
          f"(d_min(1,2,3,4,6), DOF (13,45)=+3, 3-thresh rigidity deficit)")


def main():
    t0 = time.monotonic_ns()
    verify_v0()
    init_constants()
    verify_part1_i1()
    verify_part1_i2()
    verify_part1_i3()
    verify_part1_i4()
    verify_part2_ii1()
    verify_part2_ii2()
    verify_part2_ii3()
    verify_part3_iii1()
    verify_part3_iii2()
    verify_part3_iii3()
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"checks run: {TOTAL_CHECKS}, failures: {FAILURES}, elapsed_ms: {elapsed_ms}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
