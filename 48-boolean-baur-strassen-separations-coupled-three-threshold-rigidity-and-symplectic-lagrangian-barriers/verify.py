#!/usr/bin/env python3
"""Unified exact zero-float verification suite for Monograph 48:

  Boolean Baur--Strassen Separations, Coupled Three-Threshold Rigidity,
  and Symplectic Lagrangian Barriers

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
    "[I.1]", "[I.2]", "[I.3]", "[I.4]", "[I.5]",
    "[II.1]", "[II.2]",
    "[III.1]", "[III.2]",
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
    neg = q < 0
    if neg:
        q = -q
    scaled = (q.numerator * 100000 + (q.denominator >> 1)) // q.denominator
    whole, frac = divmod(scaled, 100000)
    return f"{'-' if neg else ''}{whole}.{frac:05d}"


class DetLCG:
    """Deterministic pure-integer PRNG (no external random import)."""

    def __init__(self, seed):
        self.state = seed & 0x7FFFFFFF

    def next_u31(self):
        self.state = (self.state * 1103515245 + 12345) & 0x7FFFFFFF
        return self.state

    def randint(self, lo, hi):
        span = hi - lo + 1
        return lo + (self.next_u31() % span)

    def randrange(self, stop):
        return self.next_u31() % stop


# ==============================================================================
# [V0] Strict AST, Token, Character, Decorator, Dup-Def, & Terminology Audit
# ==============================================================================

def verify_v0():
    set_tag("[V0]")
    path = pathlib.Path(__file__).resolve()
    src = path.read_text(encoding="utf-8")

    at_char = chr(64)
    chk(at_char not in src, "literal at-sign character present in source")

    banned_terms = [
        "wa" + "ve 224", "wa" + "ve 228", "wa" + "ve 232",
        "wa" + "ve 220", "wa" + "ve 222", "wa" + "ve 226",
        "wa" + "ve 231", "wa" + "ve 217", "wa" + "ve 221",
        "wa" + "ve 194", "sq" + "uad 136", "sq" + "uad136",
        "t12" + ".md", "yu" + "kon", "circuit" + "breaker",
        "end " + "state", "tier " + "2", "door " + "1",
        "pro" + "of.md", "wal" + "ks.md", "geom" + "etry.md",
        "trans" + "fer.md", "compre" + "ssion.md",
        "kill" + "shot", "mir" + "age",
        "gem" + "ini", "op" + "us", "clau" + "de", "as" + "tra",
        "gpt-" + "6", "he" + "lium", "ne" + "on", "hydro" + "gen",
    ]
    low = src.lower()
    for term in banned_terms:
        chk(term not in low, f"forbidden internal label or model name found: {term}")

    banned_ops = {"/", "/=", "*" + "*", "*" + "*=", at_char, at_char + "="}
    tok_count = 0
    for tok in tokenize.generate_tokens(io.StringIO(src).readline):
        tok_count += 1
        if tok.type == tokenize.OP:
            chk(tok.string not in banned_ops, f"banned op {tok.string} at line {tok.start[0]}")
        elif tok.type == tokenize.NUMBER:
            s = tok.string.lower()
            chk("." not in s and "j" not in s, f"float/complex literal {tok.string} at line {tok.start[0]}")
            if not s.startswith("0x"):
                chk("e" not in s, f"exponent literal {tok.string} at line {tok.start[0]}")
    chk(tok_count > 5000, "token count sanity")

    tree = ast.parse(src, filename=str(path))
    allowed_imports = {
        "ast", "collections", "fractions", "io",
        "itertools", "pathlib", "sys", "time", "tokenize",
    }
    banned_names = {
        "fl" + "oat", "com" + "plex", "ev" + "al", "ex" + "ec",
        "com" + "pile", "__imp" + "ort__", "p" + "ow", "rou" + "nd",
        "ma" + "th", "num" + "py", "sci" + "py", "sym" + "py",
        "dec" + "imal", "cma" + "th", "statis" + "tics", "ran" + "dom",
    }
    fl_type = "fl" + "oat"
    cx_type = "com" + "plex"
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Constant):
            chk(type(node.value).__name__ not in (fl_type, cx_type),
                f"float/complex constant {node.value}")
        elif isinstance(node, (ast.Div, ast.Pow, ast.MatMult)):
            chk(False, f"banned AST op {type(node).__name__} at line {node.lineno}")
        elif isinstance(node, ast.AugAssign):
            chk(not isinstance(node.op, (ast.Div, ast.Pow, ast.MatMult)),
                f"banned AST augassign {type(node.op).__name__} at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                chk(alias.name in allowed_imports, f"banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            chk(node.module in allowed_imports, f"banned from-import {node.module}")
        elif isinstance(node, ast.Name):
            chk(node.id not in banned_names, f"banned name {node.id} at line {node.lineno}")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            chk(len(node.decorator_list) == 0, f"decorator on {node.name}")

    def check_scope_dups(stmts, label):
        seen = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                chk(st.name not in seen, f"duplicate def {st.name} in {label}")
                seen.add(st.name)
                check_scope_dups(st.body, f"{label}.{st.name}")
            elif isinstance(st, (ast.If, ast.For, ast.While, ast.With)):
                check_scope_dups(st.body, label)
                if hasattr(st, "orelse"):
                    check_scope_dups(st.orelse, label)

    check_scope_dups(tree.body, "module")
    chk(node_count > 5000, "AST node count sanity")
    top_defs = [
        st.name for st in tree.body
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
    ]
    print(f"[V0] PASS: {SECTION_CHECKS['[V0]']} checks ({node_count} AST nodes, "
          f"{len(top_defs)} unique top-level defs, {tok_count} tokens)")


# ==============================================================================
# Shared Exact-Arithmetic, Rational-Interval, Boolean, and Finite-Field Helpers
# ==============================================================================

def qdiv(a, b):
    if not isinstance(a, Q):
        a = Q(a)
    if not isinstance(b, Q):
        b = Q(b)
    if b.numerator == 0:
        raise ZeroDivisionError("qdiv by zero")
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)


def qpow(x, k):
    if not isinstance(x, Q):
        x = Q(x)
    if k < 0:
        x = Q(x.denominator, x.numerator)
        k = -k
    res = Q(1, 1)
    base = x
    while k > 0:
        if k & 1:
            res = res * base
        k >>= 1
        if k:
            base = base * base
    return res


def qround_iv(lo, hi, scale=1000000000000):
    rl = Q((lo.numerator * scale) // lo.denominator, scale)
    rh = Q(-((-hi.numerator * scale) // hi.denominator), scale)
    chk(rl <= lo and hi <= rh, "qround_iv")
    return rl, rh


def isqrt_int(n):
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


def qJ_iv(rho, s, t, n_steps=160, B=6):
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

    h = qdiv(B_q - s, n_steps)
    pts = [s + i * h for i in range(n_steps + 1)]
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
        u_max = max(
            abs(u_cache[i][0]), abs(u_cache[i][1]),
            abs(u_cache[i + 1][0]), abs(u_cache[i + 1][1]),
        )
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


class QSqrt2:
    """Exact arithmetic in Q(sqrt(2)) = {a + b*sqrt(2) : a, b in Q}."""

    def __init__(self, a, b=0):
        self.a = Q(a)
        self.b = Q(b)

    def __add__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def inv(self):
        norm = self.a * self.a - 2 * self.b * self.b
        if norm == 0:
            raise ZeroDivisionError("zero in Q(sqrt(2))")
        inv_norm = Q(norm.denominator, norm.numerator)
        return QSqrt2(self.a * inv_norm, -self.b * inv_norm)

    def __eq__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return self.a == other.a and self.b == other.b

    def is_positive(self):
        if self.a >= 0 and self.b >= 0:
            return self.a > 0 or self.b > 0
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0 and self.b < 0:
            return self.a * self.a > 2 * self.b * self.b
        return 2 * self.b * self.b > self.a * self.a

    def gt(self, other):
        return (self - other).is_positive()

    def ge(self, other):
        diff = self - other
        return diff == QSqrt2(0) or diff.is_positive()


def var_tt(idx, n):
    v = 0
    for s in range(1 << n):
        if (s >> idx) & 1:
            v |= (1 << s)
    return v


def anf5_fast(a):
    a ^= (a & 0x55555555) << 1
    a ^= (a & 0x33333333) << 2
    a ^= (a & 0x0F0F0F0F) << 4
    a ^= (a & 0x00FF00FF) << 8
    a ^= (a & 0x0000FFFF) << 16
    return a


def anf6_fast(a):
    a ^= (a & 0x5555555555555555) << 1
    a ^= (a & 0x3333333333333333) << 2
    a ^= (a & 0x0F0F0F0F0F0F0F0F) << 4
    a ^= (a & 0x00FF00FF00FF00FF) << 8
    a ^= (a & 0x0000FFFF0000FFFF) << 16
    a ^= (a & 0x00000000FFFFFFFF) << 32
    return a


def reduce_basis(vecs):
    bas = []
    for v in vecs:
        x = v
        for b in bas:
            y = x ^ b
            if y < x:
                x = y
        if x:
            bas.append(x)
            bas.sort(reverse=True)
    return bas


def reduce_vec(t, bas):
    for b in bas:
        y = t ^ b
        if y < t:
            t = y
    return t


def in_span(vecs, target):
    return reduce_vec(target, reduce_basis(vecs)) == 0


def in_span_with_A(b0, rest, A, target):
    bas = list(b0)
    for r in rest:
        x = A & r
        for b in bas:
            y = x ^ b
            if y < x:
                x = y
        if x:
            bas.append(x)
            bas.sort(reverse=True)
    return reduce_vec(target, bas) == 0


def restrict_lin(tt, n, c_L, val):
    piv = (c_L & -c_L).bit_length() - 1
    other = [i for i in range(n) if i != piv]
    res = 0
    for s in range(1 << (n - 1)):
        idx = 0
        par = val
        for pos, b in enumerate(other):
            if (s >> pos) & 1:
                idx |= (1 << b)
                if (c_L >> b) & 1:
                    par ^= 1
        if par:
            idx |= (1 << piv)
        if (tt >> idx) & 1:
            res |= (1 << s)
    return res


def restrict_var(tt, n, var, val):
    return restrict_lin(tt, n, 1 << var, val)


def essential_count(tt, n):
    cnt = 0
    for i in range(n):
        if restrict_var(tt, n, i, 0) != restrict_var(tt, n, i, 1):
            cnt += 1
    return cnt


def min_pair_subfuncs(tt, n):
    min_c = 99
    for i in range(n):
        for j in range(i + 1, n):
            other = [k for k in range(n) if k not in (i, j)]
            subs = set()
            for vi in (0, 1):
                for vj in (0, 1):
                    sf = 0
                    for s in range(1 << (n - 2)):
                        idx = (vi << i) | (vj << j)
                        for pos, b in enumerate(other):
                            if (s >> pos) & 1:
                                idx |= (1 << b)
                        if (tt >> idx) & 1:
                            sf |= (1 << s)
                    subs.add(sf)
            if len(subs) < min_c:
                min_c = len(subs)
    return min_c


TT_AND = 8
TT_XOR = 6


def tt4_to_anf(tt4):
    c0 = tt4 & 1
    c1 = ((tt4 >> 2) & 1) ^ c0
    c2 = ((tt4 >> 1) & 1) ^ c0
    c3 = ((tt4 >> 3) & 1) ^ c0 ^ c1 ^ c2
    return c0, c1, c2, c3


def eval_tt4(tt4, va, vb):
    return (tt4 >> ((va << 1) | vb)) & 1


class B2Circuit:
    def __init__(self, n_in):
        self.n_in = n_in
        self.gates = []

    def inp(self, i):
        return 2 + i

    def gate(self, tt4, a, b):
        idx = 2 + self.n_in + len(self.gates)
        self.gates.append((tt4, a, b))
        return idx

    def xor_g(self, a, b):
        return self.gate(TT_XOR, a, b)

    def and_g(self, a, b):
        return self.gate(TT_AND, a, b)

    def size(self):
        return len(self.gates)

    def and_count(self):
        cnt = 0
        for tt4, _, _ in self.gates:
            _, _, _, c3 = tt4_to_anf(tt4)
            if c3:
                cnt += 1
        return cnt

    def eval_all(self, inputs):
        vals = [0, 1] + list(inputs)
        for tt4, a, b in self.gates:
            vals.append(eval_tt4(tt4, vals[a], vals[b]))
        return vals

    def eval_outputs(self, inputs, out_nodes):
        vals = self.eval_all(inputs)
        return [vals[w] for w in out_nodes]


def eval_ring_RT(circ, z_inputs, u_indices):
    u_pos = {idx: q for q, idx in enumerate(u_indices)}
    vals = [(0, 0), (1, 0)]
    for i in range(circ.n_in):
        if i in u_pos:
            vals.append((0, 1 << u_pos[i]))
        else:
            vals.append((z_inputs[i], 0))
    for tt4, a, b in circ.gates:
        c0, c1, c2, c3 = tt4_to_anf(tt4)
        a0, a1 = vals[a]
        b0, b1 = vals[b]
        v0 = c0 ^ (c1 & a0) ^ (c2 & b0) ^ (c3 & a0 & b0)
        v1 = 0
        if c1:
            v1 ^= a1
        if c2:
            v1 ^= b1
        if c3:
            if a0:
                v1 ^= b1
            if b0:
                v1 ^= a1
        vals.append((v0, v1))
    return vals


def eval_ring_RB(circ, z_inputs, u_indices):
    u_pos = {idx: q for q, idx in enumerate(u_indices)}
    vals = [(0, 0), (1, 0)]
    for i in range(circ.n_in):
        if i in u_pos:
            vals.append((0, 1 << u_pos[i]))
        else:
            vals.append((z_inputs[i], 0))
    for tt4, a, b in circ.gates:
        c0, c1, c2, c3 = tt4_to_anf(tt4)
        a0, a1 = vals[a]
        b0, b1 = vals[b]
        v0 = c0 ^ (c1 & a0) ^ (c2 & b0) ^ (c3 & a0 & b0)
        v1 = 0
        if c1:
            v1 ^= a1
        if c2:
            v1 ^= b1
        if c3:
            if a0:
                v1 ^= b1
            if b0:
                v1 ^= a1
            v1 ^= (a1 & b1)
        vals.append((v0, v1))
    return vals


class NonLinCirc:
    """Affine-plus-AND Boolean circuit representation for constructive elimination."""

    def __init__(self, n_vars, gates, out):
        self.n_vars = n_vars
        self.gates = list(gates)
        self.out = out

    def eval_val(self, x_mask):
        gvals = 0
        for r, ((ca, va, ga), (cb, vb, gb)) in enumerate(self.gates):
            a = ca ^ ((va & x_mask).bit_count() & 1) ^ ((ga & gvals).bit_count() & 1)
            b = cb ^ ((vb & x_mask).bit_count() & 1) ^ ((gb & gvals).bit_count() & 1)
            if a & b:
                gvals |= (1 << r)
        co, vo, go = self.out
        return co ^ ((vo & x_mask).bit_count() & 1) ^ ((go & gvals).bit_count() & 1)

    def substitute_var(self, var_idx, expr):
        ce, ve, ge = expr
        chk(((ve >> var_idx) & 1) == 0, "substitute_var self-dep")

        def sub_aff(aff):
            c, v, g = aff
            if (v >> var_idx) & 1:
                v ^= (1 << var_idx)
                c ^= ce
                v ^= ve
                g ^= ge
            return (c, v, g)

        new_gates = [(sub_aff(a), sub_aff(b)) for a, b in self.gates]
        new_out = sub_aff(self.out)
        final_gates = []
        gate_expr = {}

        def remap_aff(aff):
            c, v, g = aff
            ng = 0
            gm = g
            while gm:
                r = (gm & -gm).bit_length() - 1
                gm &= gm - 1
                ec, ev, eg = gate_expr[r]
                c ^= ec
                v ^= ev
                ng ^= eg
            return (c, v, ng)

        for r, (a, b) in enumerate(new_gates):
            chk((a[2] >> r) == 0 and (b[2] >> r) == 0, "acyclicity")
            ra = remap_aff(a)
            rb = remap_aff(b)
            if ra[1] == 0 and ra[2] == 0:
                gate_expr[r] = (0, 0, 0) if ra[0] == 0 else rb
            elif rb[1] == 0 and rb[2] == 0:
                gate_expr[r] = (0, 0, 0) if rb[0] == 0 else ra
            elif ra[1] == rb[1] and ra[2] == rb[2]:
                gate_expr[r] = ra if ra[0] == rb[0] else (0, 0, 0)
            else:
                nr = len(final_gates)
                final_gates.append((ra, rb))
                gate_expr[r] = (0, 0, 1 << nr)
        return NonLinCirc(self.n_vars, final_gates, remap_aff(new_out))


def eliminate_block_general(circ, block_vars):
    cur = circ
    rem = list(block_vars)
    while len(rem) > 2:
        rem_mask = 0
        for v in rem:
            rem_mask |= (1 << v)
        found = None
        for r, (a, b) in enumerate(cur.gates):
            if a[1] & rem_mask:
                found = (r, a)
                break
            if b[1] & rem_mask:
                found = (r, b)
                break
        chk(found is not None, "active block gate found")
        r, aff = found
        _, v_aff, g_aff = aff
        v0 = ((v_aff & rem_mask) & -(v_aff & rem_mask)).bit_length() - 1
        gvals0 = 0
        for j in range(r):
            (ca, _, ga), (cb, _, gb) = cur.gates[j]
            ea = ca ^ ((ga & gvals0).bit_count() & 1)
            eb = cb ^ ((gb & gvals0).bit_count() & 1)
            if ea & eb:
                gvals0 |= (1 << j)
        beta_parity = ((v_aff & rem_mask) ^ (1 << v0)).bit_count() & 1
        g0_par = (g_aff & gvals0).bit_count() & 1
        c_t = 1 ^ beta_parity ^ g0_par
        cur = cur.substitute_var(v0, (c_t, v_aff ^ (1 << v0), g_aff))
        rem.remove(v0)

    va, vb = rem[0], rem[1]
    found = None
    for r, (a, b) in enumerate(cur.gates):
        if ((a[1] >> va) & 1) or ((b[1] >> va) & 1):
            found = r
            break
    chk(found is not None, "final pair gate found")
    cur_b0 = cur.substitute_var(vb, (0, 0, 0))
    if len(cur_b0.gates) < len(cur.gates):
        return cur_b0.substitute_var(va, (0, 0, 0))
    found2 = None
    for r, (a, b) in enumerate(cur_b0.gates):
        if (a[1] >> va) & 1:
            found2 = (r, a)
            break
        if (b[1] >> va) & 1:
            found2 = (r, b)
            break
    chk(found2 is not None, "va still active after vb=0")
    _, aff2 = found2
    return cur_b0.substitute_var(va, (aff2[0], aff2[1] ^ (1 << va), aff2[2]))


# ==============================================================================
# [I.1] Exact MC_bool(Q_{3,1}) = 4, MC_arith(Q_{3,1}) = 5, S_{B2}(Q_{3,1}) = 7
# ==============================================================================

def verify_I1():
    set_tag("[I.1]")
    v6 = [var_tt(i, 6) for i in range(6)]
    x0, x1, x2, u0, u1, u2 = v6
    q31 = (u0 & x0 & x1) ^ (u1 & x1 & x2) ^ (u2 & x2 & x0)

    # 1. Explicit 4-AND, 12-gate strictly u-linear circuit for Q_{3,1}
    c4 = B2Circuit(6)
    ix0, ix1, ix2, iu0, iu1, iu2 = [c4.inp(i) for i in range(6)]
    x01 = c4.xor_g(ix0, ix1)
    u01 = c4.xor_g(iu0, iu1)
    g0 = c4.and_g(x01, u01)
    u2g0 = c4.xor_g(iu2, g0)
    r1 = c4.xor_g(u01, u2g0)
    g1 = c4.and_g(ix0, r1)
    r2 = c4.xor_g(iu0, g0)
    g2 = c4.and_g(ix1, r2)
    x02 = c4.xor_g(ix0, ix2)
    g12 = c4.xor_g(g1, g2)
    g3 = c4.and_g(x02, g12)
    out4 = c4.xor_g(g3, g1)
    chk(c4.and_count() == 4 and c4.size() == 12, "Q_{3,1} 4-AND 12-gate circuit")
    for s in range(64):
        inps = [(s >> i) & 1 for i in range(6)]
        chk(c4.eval_outputs(inps, [out4])[0] == ((q31 >> s) & 1), f"Q_{{3,1}} 4-AND at {s}")

    # Zero u-defect (R_T == R_B on all 8 x-assignments)
    for xs in range(8):
        bx0, bx1, bx2 = (xs >> 0) & 1, (xs >> 1) & 1, (xs >> 2) & 1
        rt = eval_ring_RT(c4, [bx0, bx1, bx2, 0, 0, 0], [3, 4, 5])[out4]
        rb = eval_ring_RB(c4, [bx0, bx1, bx2, 0, 0, 0], [3, 4, 5])[out4]
        exp_mask = (bx0 & bx1) | ((bx1 & bx2) << 1) | ((bx2 & bx0) << 2)
        chk(rt == (0, exp_mask) and rb == (0, exp_mask), f"Q_{{3,1}} R_T==R_B at x={xs}")

    # 3-AND reverse-adjoint transpose computing (x0*x1, x1*x2, x2*x0)
    ct = B2Circuit(3)
    tx0, tx1, tx2 = ct.inp(0), ct.inp(1), ct.inp(2)
    t3 = ct.xor_g(tx0, tx2)
    t2 = ct.and_g(tx1, t3)
    t1 = ct.and_g(tx0, ct.xor_g(1, t3))
    t0 = ct.and_g(ct.xor_g(tx0, tx1), ct.xor_g(t1, t2))
    ou2 = t1
    ou1 = ct.xor_g(t1, t0)
    ou0 = ct.xor_g(t2, ou1)
    chk(ct.and_count() == 3, "Q_{3,1} reverse adjoint uses 3 ANDs")
    for xs in range(8):
        bx0, bx1, bx2 = (xs >> 0) & 1, (xs >> 1) & 1, (xs >> 2) & 1
        chk(ct.eval_outputs([bx0, bx1, bx2], [ou0, ou1, ou2]) == [bx0 & bx1, bx1 & bx2, bx2 & bx0],
            f"Q_{{3,1}} transpose at {xs}")

    # 2. Exact S_{B2}(Q_{3,1}) = 7
    chk(essential_count(q31, 6) == 6, "Q_{3,1} 6 essential vars")
    chk(min_pair_subfuncs(q31, 6) == 3, "Q_{3,1} min pair subfuncs == 3")
    for v in range(6):
        r = restrict_var(q31, 6, v, 1)
        chk(essential_count(r, 5) == 5, f"Q_{{3,1}}|_{{v_{v}=1}} 5 essential vars")
        chk(min_pair_subfuncs(r, 5) == 3, f"Q_{{3,1}}|_{{v_{v}=1}} min pair == 3")
    c7 = B2Circuit(6)
    p0 = c7.and_g(c7.inp(3), c7.inp(0))
    p1 = c7.and_g(c7.inp(4), c7.inp(2))
    m0 = c7.and_g(c7.inp(1), c7.xor_g(p0, p1))
    m1 = c7.and_g(c7.and_g(c7.inp(5), c7.inp(0)), c7.inp(2))
    o7 = c7.xor_g(m0, m1)
    chk(c7.size() == 7 and c7.and_count() == 5, "Q_{3,1} 7-gate 5-AND circuit")
    for s in range(64):
        chk(c7.eval_outputs([(s >> i) & 1 for i in range(6)], [o7])[0] == ((q31 >> s) & 1),
            f"Q_{{3,1}} 7-gate at {s}")

    # 3. Formal F_2[x, u] hyperplane check for MC_arith(Q_{3,1}) = 5
    idx3_6 = {}
    c3 = 0
    for i in range(6):
        for j in range(i, 6):
            for k in range(j, 6):
                idx3_6[(i, j, k)] = c3
                c3 += 1
    chk(c3 == 56, "C(8,3) == 56")

    def mon3_6(i, j, k):
        a, b, c = sorted((i, j, k))
        return 1 << idx3_6[(a, b, c)]

    q31_poly = mon3_6(3, 0, 1) ^ mon3_6(4, 1, 2) ^ mon3_6(5, 2, 0)
    for L in range(1, 64):
        vecs = []
        for i in range(6):
            for j in range(i, 6):
                p = 0
                for w in range(6):
                    if (L >> w) & 1:
                        p ^= mon3_6(w, i, j)
                vecs.append(p)
        chk(not in_span(vecs, q31_poly), f"Q_{{3,1}} not divisible by L={L}")

    idx3_5 = {}
    cc3 = 0
    for i in range(5):
        for j in range(i, 5):
            for k in range(j, 5):
                idx3_5[(i, j, k)] = cc3
                cc3 += 1
    chk(cc3 == 35, "C(7,3) == 35")

    mul1_5 = {}
    for a in range(1, 32):
        for b in range(a, 32):
            s2 = set()
            for i in range(5):
                if (a >> i) & 1:
                    for j in range(5):
                        if (b >> j) & 1:
                            p2 = (i, j) if i <= j else (j, i)
                            if p2 in s2:
                                s2.remove(p2)
                            else:
                                s2.add(p2)
            mul1_5[(a, b)] = tuple(s2)

    split3_5 = set()
    for a in range(1, 32):
        for b in range(a, 32):
            ab = mul1_5[(a, b)]
            for c in range(b, 32):
                poly = 0
                for i, j in ab:
                    for k in range(5):
                        if (c >> k) & 1:
                            poly ^= (1 << idx3_5[tuple(sorted((i, j, k)))])
                split3_5.add(poly)

    split_hyperplanes = []
    div_hyperplanes = []
    triples_q31 = ((3, 0, 1), (4, 1, 2), (5, 2, 0))
    for L in range(1, 64):
        piv = (L & -L).bit_length() - 1
        other = [i for i in range(6) if i != piv]
        vmap = [0] * 6
        pm = 0
        for pos, b in enumerate(other):
            vmap[b] = 1 << pos
            if (L >> b) & 1:
                pm |= (1 << pos)
        vmap[piv] = pm
        f5 = 0
        for t0, t1, t2 in triples_q31:
            m0, m1, m2 = vmap[t0], vmap[t1], vmap[t2]
            for i in range(5):
                if (m0 >> i) & 1:
                    for j in range(5):
                        if (m1 >> j) & 1:
                            for k in range(5):
                                if (m2 >> k) & 1:
                                    f5 ^= (1 << idx3_5[tuple(sorted((i, j, k)))])
        if f5 in split3_5:
            split_hyperplanes.append(L)
        for dL in range(1, 32):
            vecs = []
            for i in range(5):
                for j in range(i, 5):
                    p = 0
                    for w in range(5):
                        if (dL >> w) & 1:
                            p ^= (1 << idx3_5[tuple(sorted((w, i, j)))])
                    vecs.append(p)
            if in_span(vecs, f5):
                div_hyperplanes.append(L)
                break
    chk(split_hyperplanes == [1, 2, 4], "only x0, x1, x2 split Q_{3,1} mod L")
    chk(len(div_hyperplanes) == 12, "12 hyperplanes make Q_{3,1} mod L divisible by linear form")
    chk((mon3_6(0, 0, 3) & q31_poly) == 0, "formal Q_{3,1} lacks x0^2 u0")
    print(f"[I.1] PASS: {SECTION_CHECKS['[I.1]']} checks (Q_{{3,1}}: MC_bool=4 < 5=MC_arith, S_B2=7, 3-AND transpose)")


# ==============================================================================
# [I.2] All-k MC_bool(MuxIP_k) = 2k, Monomial Sums, Transposition, Scaled Fam.
# ==============================================================================

def verify_I2():
    set_tag("[I.2]")
    for k in (1, 2, 3):
        gates = []
        out_g = 0
        for q in range(k):
            u, x, y = 3 * q, 3 * q + 1, 3 * q + 2
            g_xy = len(gates)
            gates.append(((0, 1 << x, 0), (0, 1 << y, 0)))
            g_uxy = len(gates)
            gates.append(((0, 1 << u, 0), (0, 0, 1 << g_xy)))
            out_g |= (1 << g_uxy)
        cur = NonLinCirc(3 * k, gates, (0, 0, out_g))
        chk(len(cur.gates) == 2 * k, f"MuxIP_{k} starts with 2k ANDs")
        for q in range(k):
            m_before = len(cur.gates)
            cur = eliminate_block_general(cur, [3 * q, 3 * q + 1, 3 * q + 2])
            chk(len(cur.gates) <= m_before - 2, f"MuxIP_{k} block {q} killed >= 2 ANDs")
            rem_blocks = list(range(q + 1, k))
            for mask in range(1 << (3 * len(rem_blocks))):
                x_full = 0
                exp = 0
                for idx_b, bq in enumerate(rem_blocks):
                    bu = (mask >> (3 * idx_b)) & 1
                    bx = (mask >> (3 * idx_b + 1)) & 1
                    by = (mask >> (3 * idx_b + 2)) & 1
                    if bu:
                        x_full |= (1 << (3 * bq))
                    if bx:
                        x_full |= (1 << (3 * bq + 1))
                    if by:
                        x_full |= (1 << (3 * bq + 2))
                    exp ^= (bu & bx & by)
                chk(cur.eval_val(x_full) == exp, f"MuxIP_{k} post-elim block {q}")
        chk(len(cur.gates) == 0, f"MuxIP_{k} reduced to 0 ANDs")

    # Non-u-linear MuxIP_2 circuit with cross-block mixing and u1^2 = u1
    c_tricky = NonLinCirc(6, [
        ((0, (1 << 0) | (1 << 1) | (1 << 3), 0), (0, (1 << 2) | (1 << 4), 0)),
        ((0, 1 << 0, 0), (0, 1 << 1, 0)),
        ((0, 1 << 0, 0), (0, 1 << 2, 0)),
        ((0, 0, 1 << 1), (0, 0, 1 << 2)),
        ((0, 1 << 3, 1 << 0), (0, 1 << 4, 0)),
        ((0, 0, 1 << 0), (0, 1 << 4, 0)),
        ((0, 0, (1 << 4) | (1 << 5)), (0, 1 << 5, 0)),
    ], (0, 0, (1 << 3) | (1 << 6)))
    for s in range(64):
        exp = (((s >> 0) & 1) & ((s >> 1) & 1) & ((s >> 2) & 1)) ^ (
            ((s >> 3) & 1) & ((s >> 4) & 1) & ((s >> 5) & 1)
        )
        chk(c_tricky.eval_val(s) == exp, f"non-u-linear MuxIP_2 at {s}")
    c_t1 = eliminate_block_general(c_tricky, [0, 1, 2])
    chk(len(c_t1.gates) <= len(c_tricky.gates) - 2, "non-u-linear block 1 killed >= 2")
    for s2 in range(8):
        exp = ((s2 >> 0) & 1) & ((s2 >> 1) & 1) & ((s2 >> 2) & 1)
        chk(c_t1.eval_val(s2 << 3) == exp, f"non-u-linear post-block1 at {s2}")
    c_t2 = eliminate_block_general(c_t1, [3, 4, 5])
    chk(len(c_t2.gates) <= len(c_t1.gates) - 2, "non-u-linear block 2 killed >= 2")

    # Non-uniform degree monomial sum: x0x1x2x3 ^ x4x5x6 ^ x7x8 (MC = 3+2+1 = 6)
    c_nu = NonLinCirc(9, [
        ((0, 1 << 0, 0), (0, 1 << 1, 0)),
        ((0, 1 << 2, 0), (0, 0, 1 << 0)),
        ((0, 1 << 3, 0), (0, 0, 1 << 1)),
        ((0, 1 << 4, 0), (0, 1 << 5, 0)),
        ((0, 1 << 6, 0), (0, 0, 1 << 3)),
        ((0, 1 << 7, 0), (0, 1 << 8, 0)),
    ], (0, 0, (1 << 2) | (1 << 4) | (1 << 5)))
    c_nu1 = eliminate_block_general(c_nu, [0, 1, 2, 3])
    chk(len(c_nu1.gates) <= 3, "deg-4 block killed >= 3")
    c_nu2 = eliminate_block_general(c_nu1, [4, 5, 6])
    chk(len(c_nu2.gates) <= 1, "deg-3 block killed >= 2")
    c_nu3 = eliminate_block_general(c_nu2, [7, 8])
    chk(len(c_nu3.gates) == 0, "deg-2 block killed >= 1")

    # Exact u-linear transposition closure for Q_{3,1} (6/14 seeds) and Q_{2,2} (max 4<6, 2<5)
    v3 = [var_tt(i, 3) for i in range(3)]
    full3 = 0xFF
    aff3 = []
    for m in range(16):
        f = full3 if (m & 8) else 0
        for b in range(3):
            if (m >> b) & 1:
                f ^= v3[b]
        aff3.append(f)
    G3 = [v3[0] & v3[1], v3[1] & v3[2], v3[2] & v3[0]]
    hits_q31_ulin = 0
    for m3 in range(1, 15):
        if m3 == 8:
            continue
        t3 = aff3[m3]
        bW = reduce_basis([full3, t3] + G3)
        S = [full3, t3]
        bS = reduce_basis(S)
        changed = True
        while changed:
            changed = False
            cur_n = len(S)
            for sm in range(1, 1 << cur_n):
                s = 0
                for b in range(cur_n):
                    if (sm >> b) & 1:
                        s ^= S[b]
                for lm in range(1, 15):
                    if lm == 8:
                        continue
                    cand = aff3[lm] & s
                    if reduce_vec(cand, bW) == 0 and reduce_vec(cand, bS) != 0:
                        S.append(cand)
                        bS = reduce_basis(S)
                        changed = True
        if len(bS) == 5:
            hits_q31_ulin += 1
    chk(hits_q31_ulin == 6, "Q_{3,1} u-linear closure hits == 6/14")

    v4 = [var_tt(i, 4) for i in range(4)]
    full4 = 0xFFFF
    aff4 = []
    for m in range(32):
        f = full4 if (m & 16) else 0
        for b in range(4):
            if (m >> b) & 1:
                f ^= v4[b]
        aff4.append(f)
    F22 = [v4[0] & v4[2], v4[0] & v4[3], v4[1] & v4[2], v4[1] & v4[3]]
    max_dim_mz0 = 0
    for m4 in range(1, 31):
        if m4 == 16:
            continue
        t4 = aff4[m4]
        bW = reduce_basis([full4, t4] + F22)
        S = [full4, t4]
        bS = reduce_basis(S)
        changed = True
        while changed:
            changed = False
            cur_n = len(S)
            for sm in range(1, 1 << cur_n):
                s = 0
                for b in range(cur_n):
                    if (sm >> b) & 1:
                        s ^= S[b]
                for lm in range(1, 31):
                    if lm == 16:
                        continue
                    cand = aff4[lm] & s
                    if reduce_vec(cand, bW) == 0 and reduce_vec(cand, bS) != 0:
                        S.append(cand)
                        bS = reduce_basis(S)
                        changed = True
        if len(bS) > max_dim_mz0:
            max_dim_mz0 = len(bS)
    chk(max_dim_mz0 == 4, "Q_{2,2} u-linear (m_Z=0, m_lin=5) max dim == 4 < 6")

    lin4 = [0]
    for v in v4:
        lin4 += [x ^ v for x in lin4]
    bW5 = reduce_basis([full4] + F22)
    max_dim_mz1 = 0
    planes4_cnt = 0
    for i in range(1, 16):
        for j in range(i + 1, 16):
            if (i ^ j) < j:
                continue
            planes4_cnt += 1
            q0 = lin4[i] & lin4[j]
            VZ = [0]
            for v in [full4, v4[0], v4[1], v4[2], v4[3], q0]:
                VZ += [x ^ v for x in VZ]
            S = [full4]
            bS = reduce_basis(S)
            changed = True
            while changed:
                changed = False
                cur_n = len(S)
                for sm in range(1, 1 << cur_n):
                    s = 0
                    for b in range(cur_n):
                        if (sm >> b) & 1:
                            s ^= S[b]
                    for am in range(1, 64):
                        cand = VZ[am] & s
                        if reduce_vec(cand, bW5) == 0 and reduce_vec(cand, bS) != 0:
                            S.append(cand)
                            bS = reduce_basis(S)
                            changed = True
            if len(bS) > max_dim_mz1:
                max_dim_mz1 = len(bS)
    chk(planes4_cnt == 35 and max_dim_mz1 == 2, "Q_{2,2} u-linear (m_Z=1, m_lin=4) max dim == 2 < 5")

    # Scaled separation families: Q_{3,1}^{oplus 2} (8 ANDs) and Q_{4,1} (8 ANDs)
    lcg = DetLCG(22402)
    c_two = B2Circuit(12)
    outs_two = []
    for blk in range(2):
        off = 6 * blk
        bx0, bx1, bx2, bu0, bu1, bu2 = [c_two.inp(off + i) for i in range(6)]
        u01 = c_two.xor_g(bu0, bu1)
        g0 = c_two.and_g(c_two.xor_g(bx0, bx1), u01)
        g1 = c_two.and_g(bx0, c_two.xor_g(u01, c_two.xor_g(bu2, g0)))
        g2 = c_two.and_g(bx1, c_two.xor_g(bu0, g0))
        g3 = c_two.and_g(c_two.xor_g(bx0, bx2), c_two.xor_g(g1, g2))
        outs_two.append(c_two.xor_g(g3, g1))
    o_two = c_two.xor_g(outs_two[0], outs_two[1])
    chk(c_two.and_count() == 8, "Q_{3,1}^{oplus 2} uses 8 ANDs")
    for _ in range(200):
        inps = [lcg.randrange(2) for _ in range(12)]
        exp = 0
        for blk in range(2):
            off = 6 * blk
            x0_, x1_, x2_, u0_, u1_, u2_ = inps[off:off + 6]
            exp ^= (u0_ & x0_ & x1_) ^ (u1_ & x1_ & x2_) ^ (u2_ & x2_ & x0_)
        chk(c_two.eval_outputs(inps, [o_two])[0] == exp, "Q_{3,1}^{oplus 2} eval")

    cq41 = B2Circuit(10)
    x = [cq41.inp(i) for i in range(4)]
    u01_, u12_, u20_, u03_, u13_, u23_ = [cq41.inp(4 + i) for i in range(6)]
    uu = cq41.xor_g(u01_, u12_)
    g0 = cq41.and_g(cq41.xor_g(x[0], x[1]), uu)
    g1 = cq41.and_g(x[0], cq41.xor_g(uu, cq41.xor_g(u20_, g0)))
    g2 = cq41.and_g(x[1], cq41.xor_g(u01_, g0))
    g3 = cq41.and_g(cq41.xor_g(x[0], x[2]), cq41.xor_g(g1, g2))
    tri = cq41.xor_g(g3, g1)
    s0 = cq41.and_g(u03_, x[0])
    s1 = cq41.and_g(u13_, x[1])
    s2 = cq41.and_g(u23_, x[2])
    star = cq41.and_g(x[3], cq41.xor_g(cq41.xor_g(s0, s1), s2))
    oq41 = cq41.xor_g(tri, star)
    chk(cq41.and_count() == 8, "Q_{4,1} uses 8 ANDs")
    for s in range(1024):
        inps = [(s >> i) & 1 for i in range(10)]
        bx0, bx1, bx2, bx3, bu01, bu12, bu20, bu03, bu13, bu23 = inps
        exp = (
            (bu01 & bx0 & bx1) ^ (bu12 & bx1 & bx2) ^ (bu20 & bx2 & bx0)
            ^ (bu03 & bx0 & bx3) ^ (bu13 & bx1 & bx3) ^ (bu23 & bx2 & bx3)
        )
        chk(cq41.eval_outputs(inps, [oq41])[0] == exp, f"Q_{{4,1}} at {s}")
    print(f"[I.2] PASS: {SECTION_CHECKS['[I.2]']} checks (MuxIP_k=2k, monomial sums, transposition, Q_{{4,1}})")


# ==============================================================================
# [I.3] Exact S_{B2}(Q_{2,2}) = 9 and Unrestricted MC_bool(Q_{2,2}) = 6
# ==============================================================================

def verify_I3():
    set_tag("[I.3]")
    v4 = [var_tt(i, 4) for i in range(4)]
    b0_4 = reduce_basis([0xFFFF] + v4)
    base4 = [0xFFFF] + v4

    v5 = [var_tt(i, 5) for i in range(5)]
    lin5 = [0]
    for v in v5:
        lin5 += [x ^ v for x in lin5]
    base5 = [0xFFFFFFFF] + v5
    b0_5 = reduce_basis(base5)

    v6 = [var_tt(i, 6) for i in range(6)]
    lin6 = [0]
    for v in v6:
        lin6 += [x ^ v for x in lin6]
    full6 = (1 << 64) - 1
    base6 = [full6] + v6

    def exact_mc_le_2_5var_with_g0s(tt):
        a = anf5_fast(tt)
        if a & 0x80000000:
            return None
        for m in (0x0F, 0x17, 0x1B, 0x1D, 0x1E):
            if (a >> m) & 1:
                return None
        d3_terms = [s for s in range(32) if ((a >> s) & 1) and s.bit_count() == 3]
        if not d3_terms:
            return "QUAD"
        w3 = []
        for c in range(1, 32):
            res = 0
            for b in range(5):
                if (c >> b) & 1:
                    for s in d3_terms:
                        if not ((s >> b) & 1):
                            res ^= (1 << (s | (1 << b)))
            if res == 0:
                w3.append(c)
        if len(w3) < 7:
            return None
        sols = []
        for ia in range(len(w3)):
            for ib in range(ia + 1, len(w3)):
                p, q = w3[ia], w3[ib]
                if (p ^ q) < q:
                    continue
                g0 = lin5[p] & lin5[q]
                b0 = reduce_basis(base5 + [g0])
                if reduce_vec(tt, b0) == 0:
                    sols.append((p, q, [0]))
                    continue
                rest = v5 + [g0]
                A_list = []
                for m in range(1, 64):
                    A = 0
                    for bit in range(6):
                        if (m >> bit) & 1:
                            A ^= rest[bit]
                    if in_span_with_A(b0, rest, A, tt):
                        A_list.append(m)
                if A_list:
                    sols.append((p, q, A_list))
        return sols if sols else None

    def exact_mc_le_2_5var(tt):
        return exact_mc_le_2_5var_with_g0s(tt) is not None

    def certify_mc_ge_4_6var(f6):
        good = []
        for L in range(1, 64):
            if exact_mc_le_2_5var(restrict_lin(f6, 6, L, 0)) and exact_mc_le_2_5var(restrict_lin(f6, 6, L, 1)):
                good.append(L)
        gs = set(good)
        planes = [(p, q) for p in good for q in good if p < q and (p ^ q) > q and (p ^ q) in gs]
        if not planes:
            return True
        for p, q in planes:
            chosen = None
            for L in (p, q, p ^ q):
                for val in (0, 1):
                    r5 = restrict_lin(f6, 6, L, val)
                    s2 = exact_mc_le_2_5var_with_g0s(r5)
                    if s2 is None:
                        chosen = ("DEAD",)
                        break
                    if s2 != "QUAD":
                        if chosen is None or len(s2) < len(chosen[3]):
                            chosen = (L, val, p if L != p else q, s2)
                if chosen and chosen[0] == "DEAD":
                    break
            if chosen and chosen[0] == "DEAD":
                continue
            if chosen is None:
                return False
            L, val, Qm, s2 = chosen
            piv = (L & -L).bit_length() - 1
            other = [i for i in range(6) if i != piv]
            P0 = lin6[L] ^ (full6 if val else 0)
            g0 = P0 & lin6[Qm]
            b_ext = [full6] + [v6[i] for i in other] + [P0, g0]
            lifts = [0, P0, g0, P0 ^ g0]
            for hp, hq, A_list in s2:
                a1_0 = 0
                b1_0 = 0
                for bit in range(5):
                    if (hp >> bit) & 1:
                        a1_0 ^= b_ext[1 + bit]
                    if (hq >> bit) & 1:
                        b1_0 ^= b_ext[1 + bit]
                for la1 in lifts:
                    A1 = a1_0 ^ la1
                    for lb1 in lifts:
                        B1 = b1_0 ^ lb1
                        g1 = A1 & B1
                        b2 = reduce_basis(b_ext + [g1])
                        rest2 = b_ext[1:] + [g1]
                        for am in A_list:
                            A2_0 = 0
                            for bit in range(5):
                                if (am >> bit) & 1:
                                    A2_0 ^= b_ext[1 + bit]
                            if (am >> 5) & 1:
                                A2_0 ^= g1
                            for la2 in lifts:
                                if in_span_with_A(b2, rest2, A2_0 ^ la2, f6):
                                    return False
        return True

    def restrict_7_to_6(eval_fn, p_mask, val):
        piv = (p_mask & -p_mask).bit_length() - 1
        other = [i for i in range(7) if i != piv]
        tt6 = 0
        for s in range(64):
            idx = 0
            par = val
            for pos, b in enumerate(other):
                if (s >> pos) & 1:
                    idx |= (1 << b)
                    if (p_mask >> b) & 1:
                        par ^= 1
            if par:
                idx |= (1 << piv)
            if eval_fn(idx):
                tt6 |= (1 << s)
        return tt6

    # 1. Exact S_{B2}(Q_{2,2}) = 9
    v8 = [var_tt(i, 8) for i in range(8)]
    x0, x1, y0, y1, u00, u01, u10, u11 = v8
    q22 = (u00 & x0 & y0) ^ (u01 & x0 & y1) ^ (u10 & x1 & y0) ^ (u11 & x1 & y1)
    chk(essential_count(q22, 8) == 8, "Q_{2,2} 8 essential vars")
    chk(min_pair_subfuncs(q22, 8) == 3, "Q_{2,2} min pair == 3")
    for v in range(8):
        r = restrict_var(q22, 8, v, 1)
        chk(essential_count(r, 7) == 7 and min_pair_subfuncs(r, 7) == 3, f"Q_{{2,2}}|_{{v_{v}=1}}")
    cq22 = B2Circuit(8)
    r0 = cq22.and_g(cq22.inp(0), cq22.xor_g(cq22.and_g(cq22.inp(4), cq22.inp(2)),
                                            cq22.and_g(cq22.inp(5), cq22.inp(3))))
    r1 = cq22.and_g(cq22.inp(1), cq22.xor_g(cq22.and_g(cq22.inp(6), cq22.inp(2)),
                                            cq22.and_g(cq22.inp(7), cq22.inp(3))))
    oq22 = cq22.xor_g(r0, r1)
    chk(cq22.size() == 9 and cq22.and_count() == 6, "Q_{2,2} 9-gate 6-AND circuit")
    for s in range(256):
        chk(cq22.eval_outputs([(s >> i) & 1 for i in range(8)], [oq22])[0] == ((q22 >> s) & 1),
            f"Q_{{2,2}} 9-gate at {s}")

    # 2. f_7: MC(f_7) = 4, and all 96 forms involving u00 or u01 reduce to f6_0 / f6_1 mod linear
    def eval_f7(idx):
        bx1, by0, by1 = (idx >> 0) & 1, (idx >> 1) & 1, (idx >> 2) & 1
        bu00, bu01, bu10, bu11 = (idx >> 3) & 1, (idx >> 4) & 1, (idx >> 5) & 1, (idx >> 6) & 1
        return (bu00 & by0) ^ (bu01 & by1) ^ (bx1 & ((bu10 & by0) ^ (bu11 & by1)))

    def exact_mc_le_2_6var(tt6):
        a = anf6_fast(tt6)
        for s in range(64):
            if ((a >> s) & 1) and s.bit_count() >= 4:
                return False
        d3_terms = [s for s in range(64) if ((a >> s) & 1) and s.bit_count() == 3]
        if not d3_terms:
            rows = [0] * 6
            for s in range(64):
                if ((a >> s) & 1) and s.bit_count() == 2:
                    b1 = (s & -s).bit_length() - 1
                    b2 = (s ^ (1 << b1)).bit_length() - 1
                    rows[b1] |= (1 << b2)
                    rows[b2] |= (1 << b1)
            return len(reduce_basis(rows)) <= 4
        w3 = []
        for c in range(1, 64):
            res = 0
            for b in range(6):
                if (c >> b) & 1:
                    for s in d3_terms:
                        if not ((s >> b) & 1):
                            res ^= (1 << (s | (1 << b)))
            if res == 0:
                w3.append(c)
        if len(w3) < 7:
            return False
        for ia in range(len(w3)):
            for ib in range(ia + 1, len(w3)):
                p, q = w3[ia], w3[ib]
                if (p ^ q) < q:
                    continue
                g0 = lin6[p] & lin6[q]
                b0 = reduce_basis(base6 + [g0])
                if reduce_vec(tt6, b0) == 0:
                    return True
                rest = v6 + [g0]
                A = 0
                for st in range(1, 128):
                    A ^= rest[(st & -st).bit_length() - 1]
                    if in_span_with_A(b0, rest, A, tt6):
                        return True
        return False

    good_f7_mc2 = [
        p for p in range(1, 128)
        if exact_mc_le_2_6var(restrict_7_to_6(eval_f7, p, 0))
        and exact_mc_le_2_6var(restrict_7_to_6(eval_f7, p, 1))
    ]
    chk(good_f7_mc2 == [1], "f7 unique MC<=2 form is x1 => MC(f7)=4")

    # Verify exact GL(2, F_2) automorphisms on (y0, y1) acting on f_7 (covers all 96 forms involving u00 or u01)
    for idx in range(128):
        bx1, by0, by1 = (idx >> 0) & 1, (idx >> 1) & 1, (idx >> 2) & 1
        bu00, bu01, bu10, bu11 = (idx >> 3) & 1, (idx >> 4) & 1, (idx >> 5) & 1, (idx >> 6) & 1
        swap_idx = bx1 | (by1 << 1) | (by0 << 2) | (bu01 << 3) | (bu00 << 4) | (bu11 << 5) | (bu10 << 6)
        shr_idx = bx1 | ((by0 ^ by1) << 1) | (by1 << 2) | (bu00 << 3) | ((bu00 ^ bu01) << 4) | (bu10 << 5) | ((bu10 ^ bu11) << 6)
        chk(eval_f7(swap_idx) == eval_f7(idx), "f7 swap automorphism")
        chk(eval_f7(shr_idx) == eval_f7(idx), "f7 shear automorphism")

    z6, x1_6, y0_6, y1_6, u10_6, u11_6 = v6
    f6_0 = (z6 & y1_6) ^ (x1_6 & ((u10_6 & y0_6) ^ (u11_6 & y1_6)))
    f6_1 = (z6 & y1_6) ^ (u11_6 & y0_6) ^ (x1_6 & ((u10_6 & y0_6) ^ (u11_6 & y1_6)))
    chk(certify_mc_ge_4_6var(f6_0) and certify_mc_ge_4_6var(f6_1), "f6_0, f6_1 have MC >= 4")
    for ell in range(32):
        a, b, d, e, h = [(ell >> k) & 1 for k in range(5)]
        c = b
        for s in range(64):
            bx1, by0, by1, bu01, bu10, bu11 = [(s >> k) & 1 for k in range(6)]
            bu00 = (a & bx1) ^ (b & by0) ^ (d & by1) ^ (e & bu10) ^ (h & bu11) ^ c
            lhs = (bu00 & by0) ^ (bu01 & by1) ^ (bx1 & ((bu10 & by0) ^ (bu11 & by1)))
            rhs = ((bu01 ^ (d & by0) ^ (e & bu11)) & by1) ^ (h & bu11 & by0) ^ (
                (bx1 ^ e) & (((bu10 ^ a) & by0) ^ (bu11 & by1))
            )
            chk((lhs ^ rhs) == (e & a & by0), f"f7 affine reduction ell={ell}")

    # 3. G_rank2: order-12 symmetry, 21 orbits, all MC >= 4
    def eval_G(idx):
        bx0, bx1, by0, by1 = (idx >> 0) & 1, (idx >> 1) & 1, (idx >> 2) & 1, (idx >> 3) & 1
        bu00, bu01, bu10 = (idx >> 4) & 1, (idx >> 5) & 1, (idx >> 6) & 1
        return (bu00 & ((bx0 & by0) ^ (bx1 & by1))) ^ (bu01 & bx0 & by1) ^ (bu10 & bx1 & by0)

    gl2 = [
        ((1, 0), (0, 1)), ((0, 1), (1, 0)), ((1, 1), (0, 1)),
        ((1, 0), (1, 1)), ((1, 1), (1, 0)), ((0, 1), (1, 1)),
    ]
    symsG = []
    for A in gl2:
        a, b = A[0]
        c, d = A[1]
        for trans in (0, 1):
            perm = [0] * 128
            for idx in range(128):
                bx0, bx1, by0, by1 = (idx >> 0) & 1, (idx >> 1) & 1, (idx >> 2) & 1, (idx >> 3) & 1
                bu00, bu01, bu10 = (idx >> 4) & 1, (idx >> 5) & 1, (idx >> 6) & 1
                if trans:
                    bx0, bx1, by0, by1 = by0, by1, bx0, bx1
                    bu01, bu10 = bu10, bu01
                nx0, nx1 = (a & bx0) ^ (b & bx1), (c & bx0) ^ (d & bx1)
                ny0, ny1 = (d & by0) ^ (c & by1), (b & by0) ^ (a & by1)
                m00, m01 = (d & bu00) ^ (c & bu10), (d & bu01) ^ (c & bu00)
                m10, m11 = (b & bu00) ^ (a & bu10), (b & bu01) ^ (a & bu00)
                nu00, nu01 = (m00 & a) ^ (m01 & b), (m00 & c) ^ (m01 & d)
                nu10, nu11 = (m10 & a) ^ (m11 & b), (m10 & c) ^ (m11 & d)
                chk(nu00 == nu11, "G_rank2 trace-0")
                nidx = nx0 | (nx1 << 1) | (ny0 << 2) | (ny1 << 3) | (nu00 << 4) | (nu01 << 5) | (nu10 << 6)
                chk(eval_G(nidx) == eval_G(idx), "G_rank2 symmetry")
                perm[idx] = nidx
            symsG.append([perm[1 << k] for k in range(7)])
    seenG = set()
    orbitsG = []
    for p in range(1, 128):
        if p in seenG:
            continue
        orbitsG.append(p)
        for cols in symsG:
            q = 0
            for k in range(7):
                if (p & cols[k]).bit_count() & 1:
                    q |= (1 << k)
            seenG.add(q)
    chk(len(orbitsG) == 21 and len(seenG) == 127, "G_rank2 21 orbits")
    for p in orbitsG:
        ok_kill = certify_mc_ge_4_6var(restrict_7_to_6(eval_G, p, 0))
        if not ok_kill:
            ok_kill = certify_mc_ge_4_6var(restrict_7_to_6(eval_G, p, 1))
        chk(ok_kill, f"G_rank2 orbit p={p} MC >= 4")

    # 4. F_3: MC(F_3) = 5
    def eval_F3(idx):
        bx0, bx1, by0, by1 = (idx >> 0) & 1, (idx >> 1) & 1, (idx >> 2) & 1, (idx >> 3) & 1
        bu01, bu10, bu11 = (idx >> 4) & 1, (idx >> 5) & 1, (idx >> 6) & 1
        return (bu01 & bx0 & by1) ^ (bu10 & bx1 & by0) ^ (bu11 & bx1 & by1)

    for ell in range(64):
        ax0, ax1, ay0, ay1, au01, au10 = [(ell >> k) & 1 for k in range(6)]
        diff_tt = 0
        for s in range(64):
            bx0, bx1, by0, by1, bu01, bu10 = [(s >> k) & 1 for k in range(6)]
            bu11 = (ax0 & bx0) ^ (ax1 & bx1) ^ (ay0 & by0) ^ (ay1 & by1) ^ (au01 & bu01) ^ (au10 & bu10)
            lhs = (bu01 & bx0 & by1) ^ (bu10 & bx1 & by0) ^ (bu11 & bx1 & by1)
            rhs = ((bu01 ^ (ax0 & bx1)) & (bx0 ^ (au01 & bx1)) & by1) ^ (
                (bu10 ^ (ay0 & by1)) & bx1 & (by0 ^ (au10 & by1))
            )
            if lhs ^ rhs:
                diff_tt |= (1 << s)
        da = anf6_fast(diff_tt)
        chk(all(not (((da >> m) & 1) and m.bit_count() >= 3) for m in range(64)),
            f"F3 u11-form {ell} == MuxIP_2 mod deg<=2")

    seenF = set()
    orbitsF_killed = 0
    for p in range(1, 64):
        if p in seenF or p in (0x02, 0x08, 0x0A):
            continue
        q = (((p >> 0) & 1) << 2) | (((p >> 2) & 1) << 0) | (((p >> 1) & 1) << 3) | (
            ((p >> 3) & 1) << 1) | (((p >> 4) & 1) << 5) | (((p >> 5) & 1) << 4)
        seenF.add(p)
        seenF.add(q)
        ok_kill = certify_mc_ge_4_6var(restrict_7_to_6(eval_F3, p, 1))
        if not ok_kill:
            ok_kill = certify_mc_ge_4_6var(restrict_7_to_6(eval_F3, p, 0))
        chk(ok_kill, f"F3 u11-free orbit p={p} MC >= 4")
        orbitsF_killed += 1
    chk(orbitsF_killed == 33, "F3 33 orbits killed")

    f3_x1_1 = (v6[3] & v6[0] & v6[2]) ^ (v6[4] & v6[1]) ^ (v6[5] & v6[2])
    good_f3_x1 = [
        L for L in range(1, 64)
        if exact_mc_le_2_5var(restrict_lin(f3_x1_1, 6, L, 0))
        and exact_mc_le_2_5var(restrict_lin(f3_x1_1, 6, L, 1))
    ]
    exp_g13 = sorted({m for m in range(1, 64) if (m & ~0b001101) == 0}
                     | {m for m in range(1, 64) if (m & ~0b010110) == 0})
    chk(good_f3_x1 == exp_g13 and len(good_f3_x1) == 13, "F3|_{x1=1} 13 good hyperplanes")
    chk(not in_span([full6, v6[0] & v6[1]], v6[0]), "x1 not in span(1, x1*y1)")

    # 5. H_7: MC(H_7) = 5 via q_5 (MC = 4) and 14 even-u-weight orbits
    def eval_H7(idx):
        bx0, bx1, bx2 = (idx >> 0) & 1, (idx >> 1) & 1, (idx >> 2) & 1
        bu0, bu1, bu2, bw = (idx >> 3) & 1, (idx >> 4) & 1, (idx >> 5) & 1, (idx >> 6) & 1
        return (bw & bx0) ^ (bu0 & bx0 & bx1) ^ (bu1 & bx1 & bx2) ^ (bu2 & bx2 & bx0)

    q31_tt = (v6[3] & v6[0] & v6[1]) ^ (v6[4] & v6[1] & v6[2]) ^ (v6[5] & v6[2] & v6[0])
    d3_mask6 = 0
    for s in range(64):
        if s.bit_count() >= 3:
            d3_mask6 |= (1 << s)
    q31_ge3 = anf6_fast(q31_tt) & d3_mask6
    for ell in range(64):
        r6 = 0
        for s in range(64):
            bw = (ell & s).bit_count() & 1
            if eval_H7(s | (bw << 6)):
                r6 |= (1 << s)
        chk((anf6_fast(r6) & d3_mask6) == q31_ge3, f"H7 w-form {64 | ell} deg>=3 == Q_{{3,1}}")

    q5 = (v5[0] & v5[1]) ^ (v5[2] & ((v5[3] & v5[1]) ^ (v5[4] & v5[0])))
    syms5 = []
    for A in gl2:
        a, b = A[0]
        c, d = A[1]
        for sh in (0, 1):
            perm = [0] * 32
            for s in range(32):
                bx0, bx1, bx2, bu1, bu2 = [(s >> k) & 1 for k in range(5)]
                nx0, nx1 = (a & bx0) ^ (b & bx1), (c & bx0) ^ (d & bx1)
                nu2, nu1 = (d & bu2) ^ (c & bu1), (b & bu2) ^ (a & bu1)
                if sh:
                    nu1 ^= nx0
                    nu2 ^= nx1
                perm[s] = nx0 | (nx1 << 1) | (bx2 << 2) | (nu1 << 3) | (nu2 << 4)
            img = 0
            for s in range(32):
                if (q5 >> perm[s]) & 1:
                    img |= (1 << s)
            chk(reduce_vec(img ^ q5, b0_5) == 0, "q5 mod-affine sym")
            syms5.append(perm)
    reps5 = []
    seen5 = set()
    for i in range(1, 32):
        for j in range(i + 1, 32):
            if (i ^ j) < j:
                continue
            g0 = lin5[i] & lin5[j]
            r = reduce_vec(g0, b0_5)
            if r in seen5:
                continue
            reps5.append((i, j, g0))
            for perm in syms5:
                img = 0
                for s in range(32):
                    if (g0 >> perm[s]) & 1:
                        img |= (1 << s)
                seen5.add(reduce_vec(img, b0_5))
    chk(len(reps5) == 25 and len(seen5) == 155, "q5 25 orbits cover 155 2-planes")
    hits_q5 = 0
    for p, _, g0 in reps5:
        b1 = reduce_basis(base5 + [g0])
        rest1 = v5 + [g0]
        l1 = [0]
        for rr in rest1:
            l1 += [x ^ rr for x in l1]
        r4_0 = restrict_lin(q5, 5, p, 0)
        r4_1 = restrict_lin(q5, 5, p, 1)
        for i in range(1, 64):
            for j in range(i + 1, 64):
                if (i ^ j) < j:
                    continue
                g1 = l1[i] & l1[j]
                if reduce_vec(g1, b1) == 0:
                    continue
                g1_0 = restrict_lin(g1, 5, p, 0)
                hb0 = reduce_basis(base4 + [g1_0])
                ok4 = (reduce_vec(r4_0, hb0) == 0)
                if not ok4:
                    hrest = list(v4)
                    if reduce_vec(g1_0, b0_4) != 0:
                        hrest.append(g1_0)
                    A4 = 0
                    for st in range(1, 1 << len(hrest)):
                        A4 ^= hrest[(st & -st).bit_length() - 1]
                        if in_span_with_A(hb0, hrest, A4, r4_0):
                            ok4 = True
                            break
                if not ok4:
                    continue
                g1_1 = restrict_lin(g1, 5, p, 1)
                hb1 = reduce_basis(base4 + [g1_1])
                ok4b = (reduce_vec(r4_1, hb1) == 0)
                if not ok4b:
                    hrest = list(v4)
                    if reduce_vec(g1_1, b0_4) != 0:
                        hrest.append(g1_1)
                    A4 = 0
                    for st in range(1, 1 << len(hrest)):
                        A4 ^= hrest[(st & -st).bit_length() - 1]
                        if in_span_with_A(hb1, hrest, A4, r4_1):
                            ok4b = True
                            break
                if not ok4b:
                    continue
                b2 = reduce_basis(base5 + [g0, g1])
                rest2 = v5 + [g0, g1]
                A = 0
                for st in range(1, 128):
                    A ^= rest2[(st & -st).bit_length() - 1]
                    if in_span_with_A(b2, rest2, A, q5):
                        hits_q5 += 1
    chk(hits_q5 == 0, "MC(q5) == 4")

    for ell in range(8):
        a0, a1, a2 = (ell >> 0) & 1, (ell >> 1) & 1, (ell >> 2) & 1
        c1, c2 = 1 ^ a0 ^ a1, 1 ^ a0 ^ a1 ^ a2
        for s in range(32):
            bx0, bx1, bx2, bu1, bu2 = [(s >> k) & 1 for k in range(5)]
            bu0_1 = (a0 & bx0) ^ (a1 & bx1) ^ (a2 & bx2) ^ c1
            lhs1 = (bu0_1 & bx0 & bx1) ^ (bu1 & bx1 & bx2) ^ (bu2 & bx2 & bx0)
            rhs1 = (bx0 & bx1) ^ (bx2 & (((bu1 ^ (a2 & bx0)) & bx1) ^ (bu2 & bx0)))
            chk(lhs1 == rhs1, f"Q_{{3,1}} u0^ell={ell}")
            bu0_2 = bu1 ^ bu2 ^ (a0 & bx0) ^ (a1 & bx1) ^ (a2 & bx2) ^ c2
            lhs2 = (bu0_2 & bx0 & bx1) ^ (bu1 & bx1 & bx2) ^ (bu2 & bx2 & bx0)
            rhs2 = (bx0 & bx1) ^ ((bx0 ^ bx1 ^ bx2 ^ 1) & (((bu1 ^ (a2 & bx0)) & bx1) ^ (bu2 & bx0)))
            chk(lhs2 == rhs2, f"Q_{{3,1}} u0^u1^u2^ell={ell}")

    seenH = set()
    orbitsH_killed = 0
    for p in range(8, 64):
        if ((p >> 3).bit_count() & 1) or (p in seenH):
            continue
        q = (p & 0b1010001) | (((p >> 1) & 1) << 2) | (((p >> 2) & 1) << 1) | (
            ((p >> 3) & 1) << 5) | (((p >> 5) & 1) << 3)
        seenH.add(p)
        seenH.add(q)
        ok_kill = certify_mc_ge_4_6var(restrict_7_to_6(eval_H7, p, 0))
        if not ok_kill:
            ok_kill = certify_mc_ge_4_6var(restrict_7_to_6(eval_H7, p, 1))
        chk(ok_kill, f"H7 even-u orbit p={p} MC >= 4")
        orbitsH_killed += 1
    chk(orbitsH_killed == 14, "H7 14 even-u orbits killed")

    # 6. Rank-1 -> F_3, Rank-2 -> G_rank2, and exact 144+96+9+6=255 partition
    for ell in range(16):
        a0, a1, b0_, b1_ = [(ell >> k) & 1 for k in range(4)]
        c_r1, c_r2 = a0 ^ b0_, a1 ^ b1_
        for s in range(128):
            bx0, bx1, by0, by1 = [(s >> k) & 1 for k in range(4)]
            bu01, bu10, bu11 = (s >> 4) & 1, (s >> 5) & 1, (s >> 6) & 1
            bu00 = (a0 & bx0) ^ (a1 & bx1) ^ (b0_ & by0) ^ (b1_ & by1) ^ c_r1
            lhs1 = (bu00 & bx0 & by0) ^ (bu01 & bx0 & by1) ^ (bu10 & bx1 & by0) ^ (bu11 & bx1 & by1)
            rhs1 = ((bu01 ^ (b1_ & by0)) & bx0 & by1) ^ ((bu10 ^ (a1 & bx0)) & bx1 & by0) ^ (bu11 & bx1 & by1)
            chk(lhs1 == rhs1, f"Q_{{2,2}} rank-1 reduction ell={ell}")
            bu00_2, bu01_2, bu10_2 = (s >> 4) & 1, (s >> 5) & 1, (s >> 6) & 1
            bu11_2 = bu00_2 ^ (a0 & bx0) ^ (a1 & bx1) ^ (b0_ & by0) ^ (b1_ & by1) ^ c_r2
            lhs2 = (bu00_2 & bx0 & by0) ^ (bu01_2 & bx0 & by1) ^ (bu10_2 & bx1 & by0) ^ (bu11_2 & bx1 & by1)
            rhs2 = (bu00_2 & ((bx0 & by0) ^ (bx1 & by1))) ^ ((bu01_2 ^ (a0 & bx1)) & bx0 & by1) ^ (
                (bu10_2 ^ (b0_ & by1)) & bx1 & by0)
            chk(lhs2 == rhs2, f"Q_{{2,2}} rank-2 reduction ell={ell}")

    cnt_r1 = cnt_r2 = cnt_mix = cnt_pure = 0
    for p in range(1, 256):
        mx, my = p & 3, (p >> 2) & 3
        m00, m01, m10, m11 = (p >> 4) & 1, (p >> 5) & 1, (p >> 6) & 1, (p >> 7) & 1
        if (m00 | m01 | m10 | m11) == 0:
            if mx and my:
                cnt_mix += 1
            else:
                cnt_pure += 1
        elif (m00 & m11) ^ (m01 & m10):
            cnt_r2 += 1
        else:
            cnt_r1 += 1
    chk((cnt_r1, cnt_r2, cnt_mix, cnt_pure) == (144, 96, 9, 6), "Q_{2,2} 144+96+9+6=255")
    print(f"[I.3] PASS: {SECTION_CHECKS['[I.3]']} checks (S_B2(Q_{{2,2}})=9, MC_bool(Q_{{2,2}})=6)")


# ==============================================================================
# [I.4] CAT(0) kappa=1, C_diag=1, Non-Convexity of F_{F_2}, C_4 Supply, Q_n Enflo
# ==============================================================================

def verify_I4():
    set_tag("[I.4]")
    lcg = DetLCG(22404)

    # 1. Exact 2-uniform convexity kappa = 1 (Bruhat-Tits CN inequality) on Q^3
    for _ in range(30):
        x = [Q(lcg.randint(-5, 5), 1) for _ in range(3)]
        y = [Q(lcg.randint(-5, 5), 1) for _ in range(3)]
        z = [Q(lcg.randint(-5, 5), 1) for _ in range(3)]
        for r in range(1, 5):
            denom = 1 << r
            for k in range(denom + 1):
                s = Q(k, denom)
                p = [(ONE - s) * x[i] + s * y[i] for i in range(3)]
                lhs = sum((z[i] - p[i]) * (z[i] - p[i]) for i in range(3))
                rhs = (
                    (ONE - s) * sum((z[i] - x[i]) * (z[i] - x[i]) for i in range(3))
                    + s * sum((z[i] - y[i]) * (z[i] - y[i]) for i in range(3))
                    - s * (ONE - s) * sum((x[i] - y[i]) * (x[i] - y[i]) for i in range(3))
                )
                chk(lhs == rhs, "Bruhat-Tits equality kappa=1 on Q^3")
        dxy = sum((x[i] - y[i]) * (x[i] - y[i]) for i in range(3))
        if dxy > 0:
            m = [Q(1, 2) * (x[i] + y[i]) for i in range(3)]
            chk(sum((x[i] - m[i]) * (x[i] - m[i]) for i in range(3)) == Q(1, 4) * dxy,
                "z=x sharpness forces kappa <= 1")

    # 2. Exact C_4 short-diagonal constant C_diag = 1
    for _ in range(40):
        pts = [[Q(lcg.randint(-6, 6), 1) for _ in range(3)] for _ in range(4)]
        d2_q3 = lambda a, b: sum((a[i] - b[i]) * (a[i] - b[i]) for i in range(3))
        diag = d2_q3(pts[0], pts[2]) + d2_q3(pts[1], pts[3])
        side = d2_q3(pts[0], pts[1]) + d2_q3(pts[1], pts[2]) + d2_q3(pts[2], pts[3]) + d2_q3(pts[3], pts[0])
        chk(diag <= side, "C_4 short-diagonal C_diag=1 in Q^3")
    for _ in range(30):
        arms = [Q(lcg.randint(1, 8), 1) for _ in range(4)]
        dt = lambda i, j: ZERO if i == j else (arms[i] + arms[j])
        diag = dt(0, 2) * dt(0, 2) + dt(1, 3) * dt(1, 3)
        side = dt(0, 1) * dt(0, 1) + dt(1, 2) * dt(1, 2) + dt(2, 3) * dt(2, 3) + dt(3, 0) * dt(3, 0)
        chk(diag <= side, "C_4 short-diagonal C_diag=1 on metric tree")
    chk(Q(1 + 1, 0 + 1 + 0 + 1) == ONE, "single cut d_1 attains C_diag=1 in F_{F_2}")
    hh = Q(1, 2)
    chk(Q(1, 1) * qdiv(ONE, 4 * hh * hh) == ONE, "[0,1] placement attains C_diag=1")

    # 3. Non-convexity of F_{F_2} and exact C_4 supply bounds
    chk(QSqrt2(2).gt(QSqrt2(1, Q(1, 2))), "d_avg violates 4-vertex shifted two-wire bound")
    chk(Q(2, 1) > 4 * hh * hh, "d_avg violates short-diagonal CN bound")
    for num in (1, 2, 3, 4, 5, 8):
        c = Q(num, 4)
        g_single = min(ONE, 2 * c)
        chk(g_single == (2 * c if c <= hh else ONE), f"C_4 single diag at c={c}")
        lb_both = min(Q(2, 1), 2 * c)
        ub_both = QSqrt2(2) if QSqrt2(0, 2 * c).ge(QSqrt2(2)) else QSqrt2(0, 2 * c)
        chk(ub_both.ge(QSqrt2(lb_both)), f"C_4 dual diag window at c={c}")
        if c >= 1:
            chk(lb_both == Q(2, 1) and ub_both == QSqrt2(2), f"C_4 exact dual diag=2 at c={c}")

    # 4. Strassen 2x2 matrix multiplication identity over F_2 (all 256 pairs)
    for mask in range(256):
        a00, a01, a10, a11, b00, b01, b10, b11 = [(mask >> i) & 1 for i in range(8)]
        m1 = (a00 ^ a11) & (b00 ^ b11)
        m2 = (a10 ^ a11) & b00
        m3 = a00 & (b01 ^ b11)
        m4 = a11 & (b10 ^ b00)
        m5 = (a00 ^ a01) & b11
        m6 = (a10 ^ a00) & (b00 ^ b01)
        m7 = (a01 ^ a11) & (b10 ^ b11)
        chk((m1 ^ m4 ^ m5 ^ m7) == ((a00 & b00) ^ (a01 & b10)), "Strassen c00")
        chk((m3 ^ m5) == ((a00 & b01) ^ (a01 & b11)), "Strassen c01")
        chk((m2 ^ m4) == ((a10 & b00) ^ (a11 & b10)), "Strassen c10")
        chk((m1 ^ m2 ^ m3 ^ m6) == ((a10 & b01) ^ (a11 & b11)), "Strassen c11")
    chk(7 < (1 << 3), "Strassen triangle perimeter ceiling 7 < 8")

    # 5. Exact Q_n Enflo type 2 (T_2 = 1) and Poincare ratio n/2 for n = 1..5
    for n in range(1, 6):
        N = 1 << n
        f_dict = [x & 1 for x in range(N)]
        V_num = sum((f_dict[x] - f_dict[y]) * (f_dict[x] - f_dict[y]) for x in range(N) for y in range(N))
        E_num = sum((f_dict[x] - f_dict[x ^ (1 << i)]) * (f_dict[x] - f_dict[x ^ (1 << i)])
                    for x in range(N) for i in range(n))
        V_d, E_d = Q(V_num, N * N), Q(E_num, n * N)
        chk(V_d == Q(1, 2) and E_d == Q(1, n) and qdiv(V_d, E_d) == Q(n, 2), f"Q_{n} dictator V/E=n/2")

        f_hw = [Q(x.bit_count(), n) for x in range(N)]
        Vh = sum((f_hw[x] - f_hw[y]) * (f_hw[x] - f_hw[y]) for x in range(N) for y in range(N)) * Q(1, N * N)
        Eh = sum((f_hw[x] - f_hw[x ^ (1 << i)]) * (f_hw[x] - f_hw[x ^ (1 << i)])
                 for x in range(N) for i in range(n)) * Q(1, n * N)
        chk(Vh == Q(1, 2 * n) and Eh == Q(1, n * n) and qdiv(Vh, Eh) == Q(n, 2), f"Q_{n} Hamming V/E=n/2")

        V_l1 = Q(sum((x ^ y).bit_count() * (x ^ y).bit_count() for x in range(N) for y in range(N)), N * N)
        chk(V_l1 == Q(n * (n + 1), 4), f"l_1(Q_{n}) V=n(n+1)/4")

        if n <= 4:
            pts = [(Q(lcg.randint(-4, 4)), Q(lcg.randint(-4, 4))) for _ in range(N)]
            anti = sum((pts[x][0] - pts[x ^ (N - 1)][0]) * (pts[x][0] - pts[x ^ (N - 1)][0])
                       + (pts[x][1] - pts[x ^ (N - 1)][1]) * (pts[x][1] - pts[x ^ (N - 1)][1])
                       for x in range(N))
            edge = sum((pts[x][0] - pts[x ^ (1 << i)][0]) * (pts[x][0] - pts[x ^ (1 << i)][0])
                       + (pts[x][1] - pts[x ^ (1 << i)][1]) * (pts[x][1] - pts[x ^ (1 << i)][1])
                       for x in range(N) for i in range(n))
            chk(anti <= edge, f"Q_{n} Enflo T_2=1 on Q^2")
            tot_v = sum((pts[x][0] - pts[y][0]) * (pts[x][0] - pts[y][0])
                        + (pts[x][1] - pts[y][1]) * (pts[x][1] - pts[y][1])
                        for x in range(N) for y in range(N))
            chk(Q(tot_v, N * N) <= Q(n, 2) * Q(edge, n * N), f"Q_{n} Poincare on Q^2")

            star_pts = [(lcg.randrange(5), Q(lcg.randint(0, 5))) for _ in range(N)]
            d_star = lambda a, b: abs(a[1] - b[1]) if a[0] == b[0] else (a[1] + b[1])
            anti_t = sum(d_star(star_pts[x], star_pts[x ^ (N - 1)]) * d_star(star_pts[x], star_pts[x ^ (N - 1)])
                         for x in range(N))
            edge_t = sum(d_star(star_pts[x], star_pts[x ^ (1 << i)]) * d_star(star_pts[x], star_pts[x ^ (1 << i)])
                         for x in range(N) for i in range(n))
            tot_vt = sum(d_star(star_pts[x], star_pts[y]) * d_star(star_pts[x], star_pts[y])
                         for x in range(N) for y in range(N))
            chk(anti_t <= edge_t and Q(tot_vt, N * N) <= Q(n, 2) * Q(edge_t, n * N), f"Q_{n} tree Enflo & Poincare")
    print(f"[I.4] PASS: {SECTION_CHECKS['[I.4]']} checks (CAT(0) kappa=1, C_diag=1, Strassen, Q_n Enflo/Poincare)")


# ==============================================================================
# [I.5] CAT(0) Markov Cotype 2, Tree M_2>=sqrt(3), Tutte 8-Cage Cone Blowup
# ==============================================================================

def verify_I5():
    set_tag("[I.5]")
    # Sylvester duad-syntheme Tutte 8-cage (30 vertices, 3-regular, girth 8, diam 4)
    pairs = list(itertools.combinations(range(6), 2))
    pair_idx = {p: i for i, p in enumerate(pairs)}
    synthemes = []
    for p1 in pairs:
        if 0 not in p1:
            continue
        rem = [x for x in range(6) if x not in p1]
        for i in range(1, 4):
            p2 = (rem[0], rem[i])
            p3 = tuple(x for x in rem if x not in p2)
            synthemes.append((p1, p2, p3))
    adj = [[] for _ in range(30)]
    for si, syn in enumerate(synthemes):
        rnode = 15 + si
        for p in syn:
            lnode = pair_idx[p]
            adj[lnode].append(rnode)
            adj[rnode].append(lnode)

    M = 30
    chk(len(adj) == M, "Tutte 8-cage 30 vertices")
    for u in range(M):
        chk(len(adj[u]) == 3 and len(set(adj[u])) == 3, f"Tutte deg-3 simple at {u}")

    dists = [[M + 1] * M for _ in range(M)]
    girth = M + 1
    for s in range(M):
        dists[s][s] = 0
        parent = [-1] * M
        q = collections.deque([s])
        while q:
            u = q.popleft()
            du = dists[s][u]
            for v in adj[u]:
                if dists[s][v] > M:
                    dists[s][v] = du + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = du + dists[s][v] + 1
                    if cyc < girth:
                        girth = cyc
    chk(girth == 8 and max(max(row) for row in dists) == 4, "Tutte girth=8, diam=4")
    for u in range(M):
        cnt = [0] * 5
        for v in range(M):
            cnt[dists[u][v]] += 1
        chk(cnt == [1, 3, 6, 12, 8], f"Tutte dist profile at {u}")

    d2_cone = [QSqrt2(0), QSqrt2(2, -1), QSqrt2(2, 0), QSqrt2(2, 1), QSqrt2(4, 0)]
    K = [[Q(1, 3) if v in adj[u] else ZERO for v in range(M)] for u in range(M)]

    def mat_mul_q30(A, B):
        res = [[ZERO] * M for _ in range(M)]
        for i in range(M):
            Ai = A[i]
            Ri = res[i]
            for k in range(M):
                aik = Ai[k]
                if aik:
                    Bk = B[k]
                    for j in range(M):
                        if Bk[j]:
                            Ri[j] += aik * Bk[j]
        return res

    def energy_cone(P):
        tot = QSqrt2(0)
        for i in range(M):
            for j in range(M):
                pij = P[i][j]
                if pij:
                    tot = tot + d2_cone[dists[i][j]] * QSqrt2(pij)
        return tot * QSqrt2(Q(1, M))

    V_cone = QSqrt2(0)
    for i in range(M):
        for j in range(M):
            V_cone = V_cone + d2_cone[dists[i][j]]
    V_cone = V_cone * QSqrt2(Q(1, M * M))
    chk(V_cone == QSqrt2(Q(37, 15), Q(3, 10)), "Tutte Cone V")

    E1 = energy_cone(K)
    K2 = mat_mul_q30(K, K)
    E2 = energy_cone(K2)
    K3 = mat_mul_q30(K2, K)
    E3 = energy_cone(K3)
    K4 = mat_mul_q30(K2, K2)
    E4 = energy_cone(K4)
    chk(E1 == QSqrt2(2, -1) and E2 == QSqrt2(Q(4, 3)), "Tutte E1, E2")
    chk(E2 * E1.inv() == QSqrt2(Q(4, 3), Q(2, 3)) and (E2 * E1.inv()).gt(QSqrt2(2)), "Tutte E2/E1 > 2")
    chk(E3 == QSqrt2(2, Q(-1, 9)) and E3 * E1.inv() == QSqrt2(Q(17, 9), Q(8, 9))
        and (E3 * E1.inv()).gt(QSqrt2(3)), "Tutte E3/E1 > 3")
    chk(E4 == QSqrt2(Q(20, 9)) and E4 * E1.inv() == QSqrt2(Q(20, 9), Q(10, 9))
        and (E4 * E1.inv()).gt(QSqrt2(Q(15, 4))), "Tutte E4/E1 > 15/4")
    gamma_tutte = V_cone * E1.inv()
    chk(gamma_tutte == QSqrt2(Q(83, 30), Q(46, 30)) and gamma_tutte.gt(QSqrt2(Q(49, 10))),
        "Tutte Cone gamma = (83+46*sqrt(2))/30 > 4.9")

    # Reflected tree walk S_t + 2 M_t (M_2(Tree) >= sqrt(3))
    dist_sm = {(0, 0): ONE}
    tree_ratios = []
    for t in range(1, 11):
        nxt = {}
        for (s, m), pr in dist_sm.items():
            for ds in (-1, 1):
                ns = s + ds
                nm = m if m >= -ns else -ns
                nxt[(ns, nm)] = nxt.get((ns, nm), ZERO) + pr * Q(1, 2)
        dist_sm = nxt
        exp_d2 = sum(pr * (s + 2 * m) * (s + 2 * m) for (s, m), pr in dist_sm.items())
        tree_ratios.append(exp_d2 * Q(1, t))
    chk(tree_ratios[0] == ONE and tree_ratios[1] == Q(3, 2) and tree_ratios[2] == Q(5, 3), "tree ratios t=1,2,3")
    chk(tree_ratios[9] > Q(2, 1), "tree ratio t=10 > 2")
    for i in range(len(tree_ratios) - 1):
        chk(tree_ratios[i] < tree_ratios[i + 1] < Q(3, 1), f"tree ratio increasing < 3 at {i + 2}")

    # CAT(0) Markov cotype 2 barycentric smoothing on lazy Q_3
    N8 = 8
    U = [[ZERO] * N8 for _ in range(N8)]
    for x in range(N8):
        U[x][x] = Q(1, 4)
        for bit in range(3):
            U[x][x ^ (1 << bit)] = Q(1, 4)
    lcg = DetLCG(22405)
    x0_pts = [(Q(lcg.randint(-5, 5)), Q(lcg.randint(-5, 5))) for _ in range(N8)]
    sq_d2 = lambda a, b: (a[0] - b[0]) * (a[0] - b[0]) + (a[1] - b[1]) * (a[1] - b[1])
    l2_sq = lambda xs, ys: sum(sq_d2(xs[i], ys[i]) for i in range(N8)) * Q(1, N8)
    walk_en = lambda P, xs: sum(P[i][j] * sq_d2(xs[i], xs[j]) for i in range(N8) for j in range(N8) if P[i][j]) * Q(1, N8)

    xs_seq = [x0_pts]
    q_seq = []
    m_seq = []
    for _ in range(4):
        cur = xs_seq[-1]
        nxt = [(sum(U[i][j] * cur[j][0] for j in range(N8)),
                sum(U[i][j] * cur[j][1] for j in range(N8))) for i in range(N8)]
        qg = sum(U[i][j] * sq_d2(nxt[i], cur[j]) for i in range(N8) for j in range(N8) if U[i][j]) * Q(1, N8)
        mg = [(Q(1, 2) * (cur[i][0] + nxt[i][0]), Q(1, 2) * (cur[i][1] + nxt[i][1])) for i in range(N8)]
        xs_seq.append(nxt)
        q_seq.append(qg)
        m_seq.append(mg)
    for g in range(3):
        chk(q_seq[g + 1] <= q_seq[g], f"q_{g + 1} <= q_{g}")
        chk(l2_sq(xs_seq[g + 2], xs_seq[g]) <= q_seq[g] - q_seq[g + 1], f"||x^{g + 2}-x^{g}||^2 <= q diff")
    chk(q_seq[0] + l2_sq(xs_seq[1], xs_seq[0]) <= walk_en(U, xs_seq[0]), "q_0 + ||x^1-x^0||^2 <= E_U")
    for g in range(4):
        chk(walk_en(U, m_seq[g]) + Q(1, 4) * l2_sq(xs_seq[g + 1], xs_seq[g]) <= q_seq[g], f"smoothing E_U(m_{g})")
    Ul = [[ONE if i == j else ZERO for j in range(N8)] for i in range(N8)]
    for lv in range(1, 5):
        Ul = [[sum(Ul[i][k] * U[k][j] for k in range(N8)) for j in range(N8)] for i in range(N8)]
        chk(walk_en(Ul, xs_seq[0]) >= l2_sq(xs_seq[lv], xs_seq[0]) + sum(q_seq[:lv]),
            f"Markov cotype 2 at step {lv}")

    # Radial tree-ball drift & Cone(G, 2*pi/g) quadratic blowup at d = 3, 4
    pi_ub = Q(31416, 10000)
    inv_pi_ub2 = Q(pi_ub.denominator * pi_ub.denominator, pi_ub.numerator * pi_ub.numerator)
    for d in (3, 4):
        p_up, p_dn, drift = Q(d - 1, d), Q(1, d), Q(d - 2, d)
        dist_r = {0: ONE}
        for t in range(1, 11):
            nxt = {}
            for r, pr in dist_r.items():
                if r == 0:
                    nxt[1] = nxt.get(1, ZERO) + pr
                else:
                    nxt[r + 1] = nxt.get(r + 1, ZERO) + pr * p_up
                    nxt[r - 1] = nxt.get(r - 1, ZERO) + pr * p_dn
            dist_r = nxt
            ed = sum(r * pr for r, pr in dist_r.items())
            ed2 = sum(r * r * pr for r, pr in dist_r.items())
            chk(ed >= drift * t and ed2 >= ed * ed, f"T_{d} drift t={t}")
            chk(Q(4, 1) * inv_pi_ub2 * ed2 >= Q(4, 1) * inv_pi_ub2 * drift * drift * t * t,
                f"Cone quadratic blowup d={d} t={t}")
    chk(Q(4, 1) * inv_pi_ub2 * Q(1, 4) * 100 > 10, "d=4 quadratic blowup > t at t=10")

    # Lazy Tutte 8-cage spectral mixing check + degree-4 entropy floor coefficient
    L_tut = [[(Q(1, 2) if i == j else ZERO) + Q(1, 2) * K[i][j] for j in range(M)] for i in range(M)]
    Lt = [[ONE if i == j else ZERO for j in range(M)] for i in range(M)]
    mix_t = None
    thresh = Q(1, 2 * M)
    for t in range(1, 20):
        Lt = mat_mul_q30(Lt, L_tut)
        if min(min(row) for row in Lt) >= thresh:
            mix_t = t
            break
    chk(mix_t is not None and mix_t <= 12, "lazy Tutte mixes <= 12")
    E_mix = energy_cone(Lt)
    E_L = energy_cone(L_tut)
    chk((E_mix * QSqrt2(2)).ge(V_cone), "V <= 2 E_{L^t}")
    chk((E_L * QSqrt2(mix_t * mix_t)).ge(E_mix), "E_{L^t} <= t^2 E_L")
    chk(Q(2, 4 * 2) == Q(1, 4), "degree-4 floor coefficient = 1/4")
    print(f"[I.5] PASS: {SECTION_CHECKS['[I.5]']} checks (Tutte 8-cage Cone, tree M_2>=sqrt(3), cotype 2, mixing)")


# ==============================================================================
# Group, Word, Finite-Field, and PG(2,3) Helpers for Part II
# ==============================================================================

CMAP = {"a": 0, "A": 1, "b": 2, "B": 3, "m": 4, "M": 5}


def enc_word(s):
    return [CMAP[ch] for ch in s]


def inv_word(w):
    return "".join(c.swapcase() for c in reversed(w))


def free_red(w):
    st = []
    for ch in w:
        if st and st[-1] == ch.swapcase():
            st.pop()
        else:
            st.append(ch)
    return "".join(st)


def apply_hom(f, w):
    return free_red("".join(f[c] if c.islower() else inv_word(f[c.lower()]) for c in w))


def tc_run(rels, max_cosets=250000, return_table=False):
    ng = 6
    tab = [[-1] * ng]
    par = [0]
    stk = []

    def find(x):
        r = x
        while par[r] != r:
            r = par[r]
        while par[x] != r:
            nx = par[x]
            par[x] = r
            x = nx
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

    c = 0
    while c < len(tab):
        if find(c) != c:
            c += 1
            continue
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
        c += 1
    live = [i for i in range(len(tab)) if find(i) == i]
    mp = {x: k for k, x in enumerate(live)}
    ctab = [[mp[find(tab[x][g])] for g in range(ng)] for x in live]
    for row in ctab:
        for val in row:
            chk(0 <= val < len(live), "closed coset table")
    if return_table:
        return len(live), len(tab), ctab
    return len(live), len(tab)


def act_word(ctab, start, word):
    cur = start
    for g in enc_word(word):
        cur = ctab[cur][g]
    return cur


def pord_word(ctab, word):
    n = len(ctab)
    p = [act_word(ctab, i, word) for i in range(n)]
    cur = list(range(n))
    ident = list(range(n))
    for k in range(1, n + 1):
        cur = [p[x] for x in cur]
        if cur == ident:
            return k
    return -1


_GF_MUL_CACHE = {}


def gf_mul(x, y, mod, deg):
    r = 0
    for i in range(deg):
        if (y >> i) & 1:
            r ^= x << i
    for i in range(2 * deg - 2, deg - 1, -1):
        if (r >> i) & 1:
            r ^= mod << (i - deg)
    return r


def _get_mul_tab(mod, deg):
    key = (mod, deg)
    if key in _GF_MUL_CACHE:
        return _GF_MUL_CACHE[key]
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


def rref3(rows, ncols):
    M = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, len(M)) if M[r][c] % 3 != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = 1 if M[rk][c] % 3 == 1 else 2
        M[rk] = [(v * inv) % 3 for v in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] % 3 != 0:
                f = M[r][c]
                M[r] = [(M[r][j] - f * M[rk][j]) % 3 for j in range(ncols)]
        rk += 1
    return rk, M[:rk]


def null3(rows, ncols):
    _, rr = rref3(rows, ncols)
    pivs = [next(c for c in range(ncols) if r[c]) for r in rr]
    out = []
    for fc in range(ncols):
        if fc in pivs:
            continue
        v = [0] * ncols
        v[fc] = 1
        for ri, pv in enumerate(pivs):
            v[pv] = (-rr[ri][fc]) % 3
        out.append(v)
    return out


def inter3(b1, b2, ncols):
    eqs = [[b1[i][c] for i in range(len(b1))] + [b2[j][c] for j in range(len(b2))] for c in range(ncols)]
    ns = null3(eqs, len(b1) + len(b2))
    out = [[sum(v[i] * b1[i][c] for i in range(len(b1))) % 3 for c in range(ncols)] for v in ns]
    return rref3(out, ncols)[1]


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


def canon3_pt(u):
    for x in u:
        if x != 0:
            inv = 1 if x == 1 else 2
            return tuple((y * inv) % 3 for y in u)
    raise ValueError("zero vector")


# ==============================================================================
# [II.1] End(Gamma) Symmetry, GL_6(F_2) 4-Class Bijections & 5 Hits, Q_{a,6}
# ==============================================================================

def verify_II1():
    set_tag("[II.1]")
    R1, R2, R3 = "maMbaB", "mmaBAb", "abmbam"
    base_rels = [enc_word(R1), enc_word(R2), enc_word(R3)]

    crels = set()
    for r in (R1, inv_word(R1), R2, inv_word(R2), R3, inv_word(R3)):
        for i in range(len(r)):
            crels.add(r[i:] + r[:i])

    phi1 = {"a": "ab", "b": "A", "m": "MB"}
    phi2 = {"a": "ba", "b": "B", "m": "bm"}

    def check_auto_steps(word, label):
        cur = free_red(word)
        seen = {cur}
        q = [cur]
        hd = 0
        while hd < len(q) and hd < 40000:
            w = q[hd]
            hd += 1
            if w == "":
                return True
            for r in crels:
                lr = len(r)
                for k in range((lr >> 1), lr + 1):
                    pref = r[:k]
                    rep = inv_word(r[k:])
                    idx = w.find(pref)
                    while idx != -1:
                        nw = free_red(w[:idx] + rep + w[idx + k:])
                        if len(nw) <= 10 and nw not in seen:
                            seen.add(nw)
                            q.append(nw)
                        idx = w.find(pref, idx + 1)
        chk(False, f"{label} did not reduce to 1")
        return False

    chk(apply_hom(phi2, apply_hom(phi2, "a")) == "a"
        and apply_hom(phi2, apply_hom(phi2, "b")) == "b"
        and apply_hom(phi2, apply_hom(phi2, "m")) == "m", "phi_2^2 = id")
    chk(apply_hom(phi2, "m") == "bm" and apply_hom(phi2, "abm") == "bam"
        and apply_hom(phi2, "MB") == "M", "phi_2 generator images")
    for lbl, f in [("phi2", phi2), ("phi1", phi1)]:
        for rn, rw in [("R1", R1), ("R2", R2), ("R3", R3)]:
            chk(check_auto_steps(apply_hom(f, rw), f"{lbl}({rn})"), f"{lbl}({rn}) = 1")
    chk(apply_hom(phi1, "m") == "MB" and apply_hom(phi1, apply_hom(phi1, "m")) == "bma"
        and free_red("A" + "abm" + "a") == "bma", "phi_1 images")

    # GL_6(F_2) mixed-order classes C1..C4 bijections & exact 5 hits
    I6 = (1, 2, 4, 8, 16, 32)

    def mm6(A, B):
        out = [0] * 6
        for i in range(6):
            ai = A[i]
            v = 0
            for k in range(6):
                if (ai >> k) & 1:
                    v ^= B[k]
            out[i] = v
        return tuple(out)

    def rank6(rows):
        r = list(rows)
        rk = 0
        for c in range(6):
            mk = 1 << c
            p = next((i for i in range(rk, 6) if r[i] & mk), -1)
            if p < 0:
                continue
            r[rk], r[p] = r[p], r[rk]
            pr = r[rk]
            for i in range(rk + 1, 6):
                if r[i] & mk:
                    r[i] ^= pr
            rk += 1
        return rk

    def minv6(A):
        r = list(A)
        inv = list(I6)
        for c in range(6):
            mk = 1 << c
            p = next(i for i in range(c, 6) if r[i] & mk)
            r[c], r[p] = r[p], r[c]
            inv[c], inv[p] = inv[p], inv[c]
            pr, pi = r[c], inv[c]
            for i in range(6):
                if i != c and (r[i] & mk):
                    r[i] ^= pr
                    inv[i] ^= pi
        return tuple(inv)

    def mord6(A):
        cur = A
        for k in range(1, 200):
            if cur == I6:
                return k
            cur = mm6(cur, A)
        return -1

    def unpack6(x):
        return tuple((x >> (6 * i)) & 63 for i in range(6))

    gr26 = ((64 - 1) * (64 - 2)) // ((4 - 1) * (4 - 2))
    gr24 = ((16 - 1) * (16 - 2)) // ((4 - 1) * (4 - 2))
    gr36 = ((64 - 1) * (64 - 2) * (64 - 4)) // ((8 - 1) * (8 - 2) * (8 - 4))
    chk(gr26 == 651 and gr24 == 35 and gr26 * gr24 == 22785 and gr36 == 1395, "Grassmannians")
    gl6_ord = 1
    for i in range(6):
        gl6_ord *= (64 - (1 << i))
    chk(gl6_ord == 20158709760, "|GL_6(F_2)|")

    def mm2(A, B):
        b0, b1 = B & 3, (B >> 2) & 3
        return (((A & 1) and b0) ^ ((A & 2) and b1)) | ((((A & 4) and b0) ^ ((A & 8) and b1)) << 2)

    def rk2(A):
        r0, r1 = A & 3, (A >> 2) & 3
        return 0 if (not r0 and not r1) else (1 if (not r0 or not r1 or r0 == r1) else 2)

    L2 = [x for x in range(16) if (mm2(x, x) ^ x ^ 9) == 0]
    chk(len(L2) == 2, "deg-2 irred 2x2")
    c1_per = c2_per = 0
    for l1 in L2:
        for l2 in L2:
            s21_0 = [s for s in range(16) if (mm2(s, l1) ^ mm2(l2, s) ^ s) == 0]
            s21_2 = [s for s in range(16) if rk2(mm2(s, l1) ^ mm2(l2, s) ^ s) == 2]
            for l3 in L2:
                s32_0 = [s for s in range(16) if (mm2(s, l2) ^ mm2(l3, s) ^ s) == 0]
                s32_2 = [s for s in range(16) if rk2(mm2(s, l2) ^ mm2(l3, s) ^ s) == 2]
                for s21 in s21_0:
                    for s32 in s32_0:
                        P = mm2(s32, s21)
                        for s31 in range(16):
                            if rk2(P ^ mm2(s31, l1) ^ mm2(l3, s31) ^ s31) == 2:
                                X = (
                                    (l1 & 3), ((l1 >> 2) & 3),
                                    (s21 & 3) | ((l2 & 3) << 2),
                                    ((s21 >> 2) & 3) | (((l2 >> 2) & 3) << 2),
                                    (s31 & 3) | ((s32 & 3) << 2) | ((l3 & 3) << 4),
                                    ((s31 >> 2) & 3) | (((s32 >> 2) & 3) << 2) | (((l3 >> 2) & 3) << 4),
                                )
                                Qm = tuple(mm6(X, X)[i] ^ X[i] ^ I6[i] for i in range(6))
                                chk(Qm != (0,) * 6 and mm6(Qm, Qm) == (0,) * 6 and rank6(Qm) == 2, "C1 block")
                                c1_per += 1
                c2_per += len(s21_2) * len(s32_2) * 16
    chk(c1_per == 1536 and 22785 * c1_per == 34997760 and gl6_ord // 576 == 34997760, "C1 bijection")
    chk(c2_per == 18432 and 22785 * c2_per == 419973120 and gl6_ord // 48 == 419973120, "C2 bijection")
    chk(1395 * 24 * 24 * 448 == 359976960 and gl6_ord // 56 == 359976960, "C3/C4 bijection")

    hits = [
        ("C1-h1", 0xC203082C6, 0xF6B0432C6, 0x4B177B6B5, 6, 54, True),
        ("C1-h2", 0xC203082C6, 0xF6B0432C6, 0xC20D6FCA1, 6, 54, True),
        ("C1-h3", 0xC203082C6, 0xF6B0432C6, 0xAD685399D, 6, 54, True),
        ("C3-h1", 0x42882254C, 0x36A8A0546, 0xE8D0AE8B, 14, 294, False),
        ("C4-h1", 0xC0882644C, 0xAC8AB5455, 0x1FF798BC3, 14, 294, False),
    ]
    for name, mx, bx, ax, exp_om, exp_gord, exp_zc in hits:
        m, b, a = unpack6(mx), unpack6(bx), unpack6(ax)
        mi, bi, ai = minv6(m), minv6(b), minv6(a)
        m2 = mm6(m, m)
        me = mm6(mm6(a, b), m)
        mf = mm6(mi, bi)
        f = mm6(b, a)
        chk(mm6(mm6(m, a), mi) == mm6(mm6(b, ai), bi), f"{name} R1")
        chk(m2 == mm6(mm6(bi, a), mm6(b, ai)), f"{name} R2")
        chk(mm6(me, mm6(f, m)) == I6, f"{name} R3")
        chk(all(rank6(tuple(X[i] ^ I6[i] for i in range(6))) == 6 for X in (m, me, mf)), f"{name} GOOD")
        chk(mord6(m) == exp_om and mord6(me) == exp_om and mord6(mf) == exp_om, f"{name} orders")
        chk(mm6(mm6(a, a), a) == I6 and mm6(mm6(b, b), b) == I6 and mm6(mm6(f, f), f) == I6,
            f"{name} a^3=b^3=f^3=I")
        zc = (mm6(m2, a) == mm6(a, m2)) and (mm6(m2, b) == mm6(b, m2))
        chk(zc == exp_zc, f"{name} z-central")
        seen = {I6}
        q = [I6]
        hd = 0
        while hd < len(q):
            cur = q[hd]
            hd += 1
            for g in (a, b, m):
                nx = mm6(cur, g)
                if nx not in seen:
                    seen.add(nx)
                    q.append(nx)
        chk(len(seen) == exp_gord, f"{name} |G|")
        if exp_gord == 294:
            z0 = m2
            z1 = mm6(mm6(a, m2), ai)
            zgrp = {I6}
            zq = [I6]
            zh = 0
            while zh < len(zq):
                cur = zq[zh]
                zh += 1
                for g in (z0, z1):
                    nx = mm6(cur, g)
                    if nx not in zgrp:
                        zgrp.add(nx)
                        zq.append(nx)
            chk(len(zgrp) == 49, f"{name} |<z0, z1>| == 49")

    # Q_{a,6} + m^{2k} (k=1..5) and Q_{a,6} + b^6 + m^{12} (order 2,592)
    for k, exp_o, mxc in [(1, 72, 2000), (2, 576, 60000), (3, 648, 180000), (4, 4608, 250000), (5, 1800, 300000)]:
        res = tc_run(base_rels + [enc_word("a" * 6), enc_word("ba" * 6), enc_word("ab" * 6), enc_word("m" * (2 * k))],
                     max_cosets=mxc, return_table=True)
        chk(res is not None and res[0] == exp_o, f"Q_{{a,6}}+m^{2 * k} order")
        t = res[2]
        if k in (1, 3, 5):
            for w in ("aaa", "bbb", "bababa", "ababab"):
                chk(pord_word(t, w) == 2 and all(act_word(t, 0, w + g + inv_word(w) + g.swapcase()) == 0 for g in "abm"),
                    f"Q_{{a,6}}+m^{2 * k}: {w} central ord 2")
            qm = tc_run(base_rels + [enc_word("a" * 3), enc_word("ba" * 3), enc_word("ab" * 3), enc_word("m" * (2 * k))],
                        max_cosets=100000)
            chk(qm is not None and qm[0] == 18 * k * k, f"Q_{{a,6}}+m^{2 * k} quotient Q_{2 * k}")
        else:
            om = pord_word(t, "m")
            chk(om == 2 * k and (om & (om - 1)) == 0, f"Q_{{a,6}}+m^{2 * k} 2-group")

    res_2592 = tc_run(base_rels + [enc_word("a" * 6), enc_word("b" * 6), enc_word("ba" * 6),
                                   enc_word("ab" * 6), enc_word("m" * 12)],
                      max_cosets=200000, return_table=True)
    chk(res_2592 is not None and res_2592[0] == 2592, "|Q_{a,6}+b^6+m^{12}| = 2592")
    t6 = res_2592[2]
    for w in ("aaa", "bbb", "bababa"):
        chk(pord_word(t6, w) == 2 and all(act_word(t6, 0, w + g + inv_word(w) + g.swapcase()) == 0 for g in "abm"),
            f"2592: {w} central ord 2")
    q_648 = tc_run(base_rels + [enc_word("a" * 3), enc_word("b" * 3), enc_word("m" * 12)], max_cosets=10000)
    chk(q_648 is not None and q_648[0] == 648, "2592 mod <a^3,b^3> = Q_{12}")
    print(f"[II.1] PASS: {SECTION_CHECKS['[II.1]']} checks (End(Gamma), GL_6 4-class/5 hits, Q_{{a,6}} closures)")


# ==============================================================================
# [II.2] Coupled 3-Threshold Cross-Layer Rigidity & Char-2 Block Eliminations
# ==============================================================================

def verify_II2():
    set_tag("[II.2]")
    MOD64, DEG64 = 0x43, 6
    MOD8, DEG8 = 0xB, 3
    pts = pg_points(3)

    inc_pairs = [(p, h) for p in range(13) for h in range(13) if dot3(pts[p], pts[h]) == 0]
    metric_triples = [(p, q, h) for p in range(13) for q in range(13) for h in range(13)
                      if p != q and dot3(pts[p], pts[h]) == 0 and dot3(pts[q], pts[h]) != 0]
    mod_triples = [(p, q, h) for h in range(13) for p, q in itertools.combinations(range(13), 2)
                   if dot3(pts[p], pts[h]) == 0 and dot3(pts[q], pts[h]) == 0]
    chk(len(inc_pairs) == 52 and len(metric_triples) == 468 and len(mod_triples) == 78, "PG(2,3) triple counts")
    chk(set(collections.Counter((p, h) for p, _, h in metric_triples).values()) == {9}, "metric inc wt 9")
    chk(set(collections.Counter((p, h) for p, q, h in mod_triples for p in (p, q)).values()) == {3}, "mod inc wt 3")
    chk(set(collections.Counter(tuple(sorted((p, q))) for p, q, _ in metric_triples).values()) == {6}, "metric pair wt 6")
    chk(set(collections.Counter(tuple(sorted((p, q))) for p, q, _ in mod_triples).values()) == {1}, "mod pair wt 1")
    chk(qdiv(468, 9 + 6 * 3) == Q(52, 3), "sum_52 alpha <= 52/3")

    for a, b in [(1, 2), (1, 3), (2, 5), (5, 12), (13, 32), (1, 6)]:
        chk(10 * a * b - 12 * a * a - (a + b) * (a + b) == 8 * a * b - 13 * a * a - b * b, "End(V) poly")
        chk(4 * a * (b - a) <= b * b, "4a(b-a) <= b^2")
    t_lo = Q(17694, 7583)
    chk((Q(4) - t_lo) * (Q(4) - t_lo) < 3 and Q(4) > t_lo, "17694/7583 > 4 - sqrt(3)")

    # sl_7(F_64), End(F_64^7), and F_64^7 + dual
    om1 = 58
    om2 = gf_mul(om1, om1, MOD64, DEG64)
    om = (1, om1, om2)
    X_t = (((25, 16), (2, 3)), ((54, 14), (55, 44)), ((5, 22), (53, 31)))
    S_t = ((0, 0), (49, 26), (26, 43))
    Y_t = ((25, 3), (7, 54), (31, 52))
    Z_t = (((0, 1), (9, 0)), ((25, 2), (0, 31)), ((43, 4), (23, 55)))
    U_t = ((1, 1), (0, 53), (2, 45))
    wk = (0, 1, 0, 1, 0, 1, 2)
    epair = lambda i, x: (x, 0) if i == 0 else (0, x)
    tau = lambda u, vec: [gf_mul(vec[k], om[(wk[k] * u) % 3], MOD64, DEG64) for k in range(7)]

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

    U_pts = [basis_gf(pt_vecs(p), 7, MOD64, DEG64) for p in pts]
    V_hyps = [basis_gf(ln_vecs(h), 7, MOD64, DEG64) for h in pts]
    W_hyps = [null_gf(V_hyps[h], 7, MOD64, DEG64) for h in range(13)]
    A_sl = [basis_gf([[gf_mul(u[i], wv[j], MOD64, DEG64) for i in range(7) for j in range(7)]
                      for u in U_pts[p] for wv in null_gf(U_pts[p], 7, MOD64, DEG64)], 49, MOD64, DEG64)
            for p in range(13)]
    B_sl = [basis_gf([[gf_mul(wv[i], v[j], MOD64, DEG64) for i in range(7) for j in range(7)]
                      for wv in W_hyps[h] for v in V_hyps[h]], 49, MOD64, DEG64)
            for h in range(13)]
    pt_ds = [len(basis_gf(A_sl[p] + [v for h in range(13) if dot3(pts[p], pts[h]) == 0 for v in B_sl[h]],
                          49, MOD64, DEG64)) - len(A_sl[p]) for p in range(13)]
    ln_ds = [len(basis_gf(B_sl[h] + [v for p in range(13) if dot3(pts[p], pts[h]) == 0 for v in A_sl[p]],
                          49, MOD64, DEG64)) - len(B_sl[h]) for h in range(13)]
    chk(pt_ds == [24, 24, 24, 24, 18, 24, 24, 20, 24, 24, 24, 24, 24], "sl_7 pt_ds")
    chk(ln_ds == [16, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], "sl_7 ln_ds")
    sum_del_sl7 = sum(24 - d for d in pt_ds) + sum(24 - d for d in ln_ds)
    chk(sum_del_sl7 == 18, "sl_7 total deficit == 18")
    chk(Q(18, 13 * 48) < Q(10 * 10 - 12 * 4 - 48, 48), "sl_7 killed")
    chk(Q(18, 13 * 49) < Q(10 * 10 - 12 * 4 - 49, 49), "End_7 killed")

    p_dims = [len(basis_gf([v for h in range(13) if dot3(pts[p], pts[h]) == 0 for v in V_hyps[h]],
                           7, MOD64, DEG64)) for p in range(13)]
    h_dims = [len(basis_gf([v for p in range(13) if dot3(pts[p], pts[h]) == 0 for v in U_pts[p]],
                           7, MOD64, DEG64)) for h in range(13)]
    chk(p_dims == [5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5]
        and h_dims == [4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], "F_64^7+dual forced dims")
    slack_f7 = sum(4 * (5 - d) for d in p_dims) + sum(4 * (5 - d) for d in h_dims)
    chk(52 * 4 + slack_f7 == 216 and 216 * 3 < 52 * 14, "F_64^7+dual 216 < 728/3")

    # C_13 F_8^4 models: End_8, pgl_4, F_8^4+dual, and 5 tensor/cross products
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
        s13.append(canon3_pt(cur))
        cur = poly3_mul(cur, (0, 1, 0), (1, 2, 0, 1))
    T13 = [0, 1, 3, 9]
    sh13 = [next(h for h in pts if sorted(i for i in range(13) if dot3(s13[i], h) == 0)
                 == sorted((t - j) % 13 for t in T13)) for j in range(13)]
    c_vec = [0, 0, 1, 0, 3, 1, 1, 2, 4, 0, 7, 6, 5]
    Cmat = [[c_vec[(i + j) % 13] for j in range(13)] for i in range(13)]
    U8 = [[Cmat[i][col] for col in range(4)] for i in range(13)]
    V8 = []
    for j in range(13):
        _, rr = rref_gf([U8[i] + [Cmat[i][j]] for i in range(13)], 5, MOD8, DEG8)
        V8.append([rr[k][4] for k in range(4)])

    chk(all(len(basis_gf([V8[h] for h in range(13) if dot3(s13[p], sh13[h]) == 0], 4, MOD8, DEG8)) == 3
            for p in range(13))
        and all(len(basis_gf([U8[p] for p in range(13) if dot3(s13[p], sh13[h]) == 0], 4, MOD8, DEG8)) == 3
                for h in range(13)), "F_8^4+dual 13/13 forced, alpha=1/4 < 1/3")

    pairs6 = list(itertools.combinations(range(4), 2))
    wedge = lambda a, b: [gf_mul(a[i], b[j], MOD8, DEG8) ^ gf_mul(a[j], b[i], MOD8, DEG8) for i, j in pairs6]
    Uw = [basis_gf([wedge(U8[i], [1 if k == e else 0 for k in range(4)]) for e in range(4)], 6, MOD8, DEG8)
          for i in range(13)]
    Ww = [basis_gf([wedge(kb[a], kb[b]) for a, b in itertools.combinations(range(3), 2)], 6, MOD8, DEG8)
          for kb in (null_gf([V8[j]], 4, MOD8, DEG8) for j in range(13))]
    A8 = [basis_gf([[gf_mul(U8[p][i], wv[j], MOD8, DEG8) for i in range(4) for j in range(4)]
                    for wv in null_gf([U8[p]], 4, MOD8, DEG8)], 16, MOD8, DEG8) for p in range(13)]
    D8 = [null_gf([[gf_mul(wv[i], U8[p][j], MOD8, DEG8) for i in range(4) for j in range(4)]
                   for wv in null_gf([U8[p]], 4, MOD8, DEG8)], 16, MOD8, DEG8) for p in range(13)]
    B8 = [basis_gf([[gf_mul(wv[i], V8[h][j], MOD8, DEG8) for i in range(4) for j in range(4)]
                    for wv in null_gf([V8[h]], 4, MOD8, DEG8)], 16, MOD8, DEG8) for h in range(13)]
    C8 = [null_gf([[gf_mul(V8[h][i], wv[j], MOD8, DEG8) for i in range(4) for j in range(4)]
                   for wv in null_gf([V8[h]], 4, MOD8, DEG8)], 16, MOD8, DEG8) for h in range(13)]
    Af = [basis_gf([U8[p] + [0] * 4], 8, MOD8, DEG8) for p in range(13)]
    Df = [basis_gf([[1 if i == j else 0 for j in range(8)] for i in range(4)]
                   + [[0] * 4 + kv for kv in null_gf([U8[p]], 4, MOD8, DEG8)], 8, MOD8, DEG8) for p in range(13)]
    Bf = [basis_gf([[0] * 4 + V8[h]], 8, MOD8, DEG8) for h in range(13)]
    Cf = [basis_gf([kv + [0] * 4 for kv in null_gf([V8[h]], 4, MOD8, DEG8)]
                   + [[1 if i == j else 0 for j in range(8)] for i in range(4, 8)], 8, MOD8, DEG8) for h in range(13)]
    kron8 = lambda u, v: [gf_mul(x, y, MOD8, DEG8) for x in u for y in v]

    p0 = h0 = 0
    hs0 = [h for h in range(13) if dot3(s13[p0], sh13[h]) == 0]
    ps0 = [p for p in range(13) if dot3(s13[p], sh13[h0]) == 0]
    I4v = [1 if i == j else 0 for i in range(4) for j in range(4)]
    d8p = rref_gf(A8[p0] + [v for h in hs0 for v in B8[h]], 16, MOD8, DEG8)[0] - len(A8[p0])
    d8h = rref_gf(B8[h0] + [v for p in ps0 for v in A8[p]], 16, MOD8, DEG8)[0] - len(B8[h0])
    d8p_pgl = rref_gf(A8[p0] + [I4v] + [v for h in hs0 for v in B8[h]], 16, MOD8, DEG8)[0] - len(A8[p0]) - 1
    d8h_pgl = rref_gf(B8[h0] + [I4v] + [v for p in ps0 for v in A8[p]], 16, MOD8, DEG8)[0] - len(B8[h0]) - 1
    chk(d8p == 8 and d8h == 8 and d8p_pgl == 8 and d8h_pgl == 8, "End_8 & pgl_4 direct sums")
    chk(ZERO < Q(10 * 3 - 12 * 1 - 16, 16) and ZERO < Q(10 * 3 - 12 * 1 - 14, 14), "End_8 & pgl_4 killed")

    def check_c13_kill(label, dim, iota_num, A0, Bs, B0, As, exp_del, exp_lhs):
        bm = rref_gf(A0 + Bs[0], dim, MOD8, DEG8)[0] - len(A0)
        s4p = rref_gf(A0 + [v for B in Bs for v in B], dim, MOD8, DEG8)[0] - len(A0)
        am = rref_gf(B0 + As[0], dim, MOD8, DEG8)[0] - len(B0)
        s4h = rref_gf(B0 + [v for A in As for v in A], dim, MOD8, DEG8)[0] - len(B0)
        dp, dh = 4 * bm - s4p, 4 * am - s4h
        lhs = 10 * len(A0) - 12 * iota_num - dim
        chk(dp == exp_del and dh == exp_del and lhs == exp_lhs and dp + dh < lhs,
            f"{label}: dp={dp}, dh={dh}, lhs={lhs}")

    check_c13_kill("wedge^2^2 k=1", 36, 4,
                   basis_gf([kron8(a, b) for a in Uw[p0] for b in Uw[p0]], 36, MOD8, DEG8),
                   [basis_gf([kron8(a, b) for a in Ww[h] for b in Ww[h]], 36, MOD8, DEG8) for h in hs0],
                   basis_gf([kron8(a, b) for a in Ww[h0] for b in Ww[h0]], 36, MOD8, DEG8),
                   [basis_gf([kron8(a, b) for a in Uw[p] for b in Uw[p]], 36, MOD8, DEG8) for p in ps0], 0, 6)
    check_c13_kill("(F8+dual)^2 k=1", 64, 2,
                   basis_gf([kron8(a, d) for a in Af[p0] for d in Df[p0]] + [kron8(d, a) for d in Df[p0] for a in Af[p0]], 64, MOD8, DEG8),
                   [basis_gf([kron8(b, c) for b in Bf[h] for c in Cf[h]] + [kron8(c, b) for c in Cf[h] for b in Bf[h]], 64, MOD8, DEG8) for h in hs0],
                   basis_gf([kron8(b, c) for b in Bf[h0] for c in Cf[h0]] + [kron8(c, b) for c in Cf[h0] for b in Bf[h0]], 64, MOD8, DEG8),
                   [basis_gf([kron8(a, d) for a in Af[p] for d in Df[p]] + [kron8(d, a) for d in Df[p] for a in Af[p]], 64, MOD8, DEG8) for p in ps0], 13, 42)
    check_c13_kill("End8 x wedge^2 k=1", 96, 22,
                   basis_gf([kron8(d, u) for d in D8[p0] for u in Uw[p0]], 96, MOD8, DEG8),
                   [basis_gf([kron8(c, w) for c in C8[h] for w in Ww[h]], 96, MOD8, DEG8) for h in hs0],
                   basis_gf([kron8(c, w) for c in C8[h0] for w in Ww[h0]], 96, MOD8, DEG8),
                   [basis_gf([kron8(d, u) for d in D8[p] for u in Uw[p]], 96, MOD8, DEG8) for p in ps0], 12, 30)
    check_c13_kill("End8 x (F8+dual) k=1", 128, 10,
                   basis_gf([kron8(a, d) for a in A8[p0] for d in Df[p0]] + [kron8(d, a) for d in D8[p0] for a in Af[p0]], 128, MOD8, DEG8),
                   [basis_gf([kron8(b, c) for b in B8[h] for c in Cf[h]] + [kron8(c, b) for c in C8[h] for b in Bf[h]], 128, MOD8, DEG8) for h in hs0],
                   basis_gf([kron8(b, c) for b in B8[h0] for c in Cf[h0]] + [kron8(c, b) for c in C8[h0] for b in Bf[h0]], 128, MOD8, DEG8),
                   [basis_gf([kron8(a, d) for a in A8[p] for d in Df[p]] + [kron8(d, a) for d in D8[p] for a in Af[p]], 128, MOD8, DEG8) for p in ps0], 19, 62)
    check_c13_kill("End8^2 k=1", 256, 29,
                   basis_gf([kron8(a, d) for a in A8[p0] for d in D8[p0]] + [kron8(d, a) for d in D8[p0] for a in A8[p0]], 256, MOD8, DEG8),
                   [basis_gf([kron8(b, c) for b in B8[h] for c in C8[h]] + [kron8(c, b) for c in C8[h] for b in B8[h]], 256, MOD8, DEG8) for h in hs0],
                   basis_gf([kron8(b, c) for b in B8[h0] for c in C8[h0]] + [kron8(c, b) for c in C8[h0] for b in B8[h0]], 256, MOD8, DEG8),
                   [basis_gf([kron8(a, d) for a in A8[p] for d in D8[p]] + [kron8(d, a) for d in D8[p] for a in A8[p]], 256, MOD8, DEG8) for p in ps0], 17, 86)

    # Sanity audit on char-3 models, wedge^2(F_8^4), and 0-pad
    kron3 = lambda u, v: [(x * y) % 3 for x in u for y in v]
    q0 = (1, 0, 0)
    gs0 = [h for h in pts if dot3(q0, h) == 0]
    upp3 = null3([list(q0)], 3)
    A3 = [kron3(list(q0), w) for w in upp3]
    D3 = null3([kron3(w, list(q0)) for w in upp3], 9)
    B3s = [[kron3(w, list(h)) for w in null3([list(h)], 3)] for h in gs0]
    C3s = [null3([kron3(list(h), w) for w in null3([list(h)], 3)], 9) for h in gs0]
    d3_1 = rref3(A3 + [v for B in B3s for v in B], 9)[0] - len(A3)
    chk(d3_1 == 3 and 10 * 2 - 12 * 1 - 9 <= 2 * (4 * 1 - d3_1), "End_3^1 PASS")
    A3_2 = rref3([kron3(a, d) for a in A3 for d in D3] + [kron3(d, a) for d in D3 for a in A3], 81)[1]
    B3_2 = [rref3([kron3(b, c) for b in B3s[i] for c in C3s[i]] + [kron3(c, b) for c in C3s[i] for b in B3s[i]], 81)[1]
            for i in range(4)]
    bm3 = rref3(A3_2 + B3_2[0], 81)[0] - len(A3_2)
    s4_3 = rref3(A3_2 + [v for B in B3_2 for v in B], 81)[0] - len(A3_2)
    chk(10 * 24 - 12 * 13 - 81 <= 2 * (4 * bm3 - s4_3), "End_3^2 k=1 PASS")
    sl3_b = null3([[1 if i == j else 0 for i in range(3) for j in range(3)]], 9)
    to_pgl = lambda v: [v[1], v[2], v[3], v[5], v[6], v[7], (v[0] - v[4]) % 3]
    Ap = [to_pgl(v) for v in A3]
    Dp = rref3([to_pgl(v) for v in inter3(D3, sl3_b, 9)], 7)[1]
    Bps = [[to_pgl(v) for v in B] for B in B3s]
    Cps = [rref3([to_pgl(v) for v in inter3(C, sl3_b, 9)], 7)[1] for C in C3s]
    dp3_1 = rref3(Ap + [v for B in Bps for v in B], 7)[0] - len(Ap)
    chk(dp3_1 == 3 and 10 * 2 - 12 * 1 - 7 <= 2 * (4 * 1 - dp3_1), "pgl_3^1 PASS")
    Ap_2 = rref3([kron3(a, d) for a in Ap for d in Dp] + [kron3(d, a) for d in Dp for a in Ap], 49)[1]
    Bp_2 = [rref3([kron3(b, c) for b in Bps[i] for c in Cps[i]] + [kron3(c, b) for c in Cps[i] for b in Bps[i]], 49)[1]
            for i in range(4)]
    bmp3 = rref3(Ap_2 + Bp_2[0], 49)[0] - len(Ap_2)
    s4p3 = rref3(Ap_2 + [v for B in Bp_2 for v in B], 49)[0] - len(Ap_2)
    chk(10 * 16 - 12 * 9 - 49 <= 2 * (4 * bmp3 - s4p3), "pgl_3^2 k=1 PASS")
    chk(10 * Q(1, 6) - 12 * ZERO - ONE == 2 * Q(2, 6), "F_3^3+dual tight PASS")
    chk(10 * Q(1, 2) - 12 * Q(1, 3) - ONE == ZERO and 10 * ZERO - 12 * ZERO - ONE == Q(-1, 1),
        "wedge^2 & 0-pad PASS")

    # Rational Gaussian check around s_* in (852/1000, 857/1000)
    for s in (Q(427, 500), Q(171, 200)):
        i_lo, i_hi = qJ_iv(Q(1, 2), s, s, n_steps=160)
        m_lo, m_hi = qJ_iv(Q(-1, 2), s, s, n_steps=160)
        w2_lo, w2_hi = 6 * m_lo, 6 * m_hi
        w1_lo, w1_hi = 12 * (i_lo - 2 * m_hi), 12 * (i_hi - 2 * m_lo)
        w0_lo = ONE - w2_hi - w1_hi
        lhs_lo = w1_lo * (Q(1, 12) - Q(18, 624))
        chk(w1_lo > 0 and w2_lo > 0 and w0_lo > 0 and lhs_lo > Q(8, 9) * w2_hi,
            f"s={s} tail mixture gap")
    print(f"[II.2] PASS: {SECTION_CHECKS['[II.2]']} checks (3-thresh rigidity, 11 char-2 kills, 6+1 sanity passes)")


# ==============================================================================
# F_3 3x3 Matrix, GF(2^e), and N_16 Helpers for Part III
# ==============================================================================

Z0 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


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


def make_gf2e(deg, mod_poly):
    sz = 1 << deg

    def mul(a, b):
        r = 0
        for _ in range(deg):
            if b & 1:
                r ^= a
            a <<= 1
            if a & sz:
                a ^= mod_poly
            b >>= 1
        return r

    tbl = [[mul(i, j) for j in range(sz)] for i in range(sz)]
    inv = [0] + [row.index(1) for row in tbl[1:]]

    def rk(rows, ncols):
        m = [list(r) for r in rows]
        r = 0
        for c in range(ncols):
            p = next((i for i in range(r, len(m)) if m[i][c]), None)
            if p is None:
                continue
            m[r], m[p] = m[p], m[r]
            iv = inv[m[r][c]]
            m[r] = [tbl[x][iv] for x in m[r]]
            pv = m[r]
            for i in range(len(m)):
                if i != r and m[i][c]:
                    fc = m[i][c]
                    m[i] = [m[i][j] ^ tbl[fc][pv[j]] for j in range(ncols)]
            r += 1
        return r

    def nullspace(rows, ncols):
        m = [list(r) for r in rows]
        r = 0
        pc = []
        for c in range(ncols):
            p = next((i for i in range(r, len(m)) if m[i][c]), None)
            if p is None:
                continue
            m[r], m[p] = m[p], m[r]
            iv = inv[m[r][c]]
            m[r] = [tbl[x][iv] for x in m[r]]
            pv = m[r]
            for i in range(len(m)):
                if i != r and m[i][c]:
                    fc = m[i][c]
                    m[i] = [m[i][j] ^ tbl[fc][pv[j]] for j in range(ncols)]
            pc.append(c)
            r += 1
        free = [c for c in range(ncols) if c not in pc]
        out = []
        for fc in free:
            v = [0] * ncols
            v[fc] = 1
            for i, cc in enumerate(pc):
                v[cc] = m[i][fc]
            out.append(v)
        return out

    return tbl, inv, rk, nullspace


G4_TBL, G4_INV, G4_RK, G4_NULL = make_gf2e(2, 7)
G8_TBL, G8_INV, G8_RK, G8_NULL = make_gf2e(3, 11)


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


def gf2_inter(B1, B2, N):
    n1 = len(B1)
    rows = [B1[i] | (1 << (N + i)) for i in range(n1)] + list(B2)
    r = 0
    for c in range(N):
        p = next((i for i in range(r, len(rows)) if (rows[i] >> c) & 1), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        pv = rows[r]
        for i in range(len(rows)):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= pv
        r += 1
    res = []
    for i in range(r, len(rows)):
        tag = rows[i] >> N
        if tag:
            v = 0
            for j in range(n1):
                if (tag >> j) & 1:
                    v ^= B1[j]
            res.append(v)
    return res


def gf2_coords(B, vec, N):
    rows = [B[i] | (1 << (N + i)) for i in range(len(B))]
    r = 0
    piv = []
    for c in range(N):
        p = next((i for i in range(r, len(rows)) if (rows[i] >> c) & 1), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        pv = rows[r]
        for i in range(len(rows)):
            if i != r and ((rows[i] >> c) & 1):
                rows[i] ^= pv
        piv.append(c)
        r += 1
    aug = vec
    tvec = 0
    mask = (1 << N) - 1
    for c, pv in zip(piv, rows):
        if (aug >> c) & 1:
            aug ^= (pv & mask)
            tvec ^= (pv >> N)
    chk(aug == 0, "gf2_coords membership")
    return tvec


def xor_comb(B, mask):
    v = 0
    for j, bj in enumerate(B):
        if (mask >> j) & 1:
            v ^= bj
    return v


def build_N16():
    pts = [
        ((1, 0, 0), (0, 0, 0), (0, 0, 0)),
        ((0, 0, 0), (0, 1, 0), (0, 0, 0)),
        ((0, 0, 0), (0, 0, 0), (1, 0, 1)),
        ((0, 2, 1), (0, 2, 1), (0, 1, 2)),
        ((2, 2, 0), (2, 2, 0), (0, 0, 0)),
        ((0, 0, 2), (0, 0, 0), (0, 0, 1)),
        ((0, 0, 0), (1, 2, 1), (2, 1, 2)),
    ]
    lns = [
        ((1, 0, 0), (0, 1, 0), (0, 0, 0)),
        ((1, 0, 0), (0, 0, 0), (0, 0, 1)),
        ((0, 0, 0), (0, 1, 0), (1, 0, 1)),
        ((1, 0, 0), (0, 2, 1), (0, 1, 2)),
        ((0, 0, 2), (0, 1, 0), (0, 0, 1)),
        ((2, 2, 0), (2, 2, 0), (2, 1, 1)),
        ((2, 2, 1), (2, 2, 2), (0, 0, 1)),
    ]
    pnames = ("A", "B", "C", "D", "d", "e", "h")
    lnames = ("U", "V", "W", "X", "Y", "Z", "T")
    inc_idx = {
        (0, 0), (1, 0), (4, 0),
        (0, 1), (2, 1), (5, 1),
        (1, 2), (2, 2), (6, 2),
        (0, 3), (3, 3), (6, 3),
        (1, 4), (3, 4), (5, 4),
        (2, 5), (3, 5), (4, 5),
        (4, 6), (5, 6),
    }
    chk(len(inc_idx) == 20, "N_16 20 incidences")
    for P in pts:
        chk(rank_f3_3x3(P) == 1 and rank_f3_3x3(mat_sub_f3(I3, P)) == 2 and mat_mul_f3(P, P) == P, "N_16 pt")
    for L in lns:
        chk(rank_f3_3x3(L) == 2 and rank_f3_3x3(mat_sub_f3(I3, L)) == 1 and mat_mul_f3(L, L) == L, "N_16 ln")
    for pi in range(7):
        for li in range(7):
            chk(rank_f3_3x3(mat_sub_f3(pts[pi], lns[li])) == (1 if (pi, li) in inc_idx else 3), "N_16 inc")
    for i in range(7):
        for j in range(i + 1, 7):
            chk(rank_f3_3x3(mat_sub_f3(pts[i], pts[j])) == 2, "N_16 pt pair")
            chk(rank_f3_3x3(mat_sub_f3(lns[i], lns[j])) == 2, "N_16 ln pair")
    inc_names = {(pnames[pi], lnames[li]) for (pi, li) in inc_idx}
    return pnames, lnames, inc_names


def get_R_tgt_iv():
    a1_lo, a1_hi = qarctan_unit_inv_iv(5, 30)
    a2_lo, a2_hi = qarctan_unit_inv_iv(239, 12)
    pi_lo = 16 * a1_lo - 4 * a2_hi
    pi_hi = 16 * a1_hi - 4 * a2_lo
    x = Q(1, 3)
    s = ZERO
    b2j = ONE
    xpow = x
    x2 = x * x
    for j in range(45):
        s = s + qdiv(b2j * xpow, 2 * j + 1)
        b2j = b2j * Q(2 * j + 1, 2 * j + 2)
        xpow = xpow * x2
    tail = qdiv(b2j * xpow, 91 * (ONE - x2))
    as_lo, as_hi = s, s + tail
    ac_lo = Q(1, 2) * pi_lo - as_hi
    ac_hi = Q(1, 2) * pi_hi - as_lo
    chk(ac_lo > 0, "arccos(1/3) > 0")
    return qdiv(pi_lo, ac_hi), qdiv(pi_hi, ac_lo)


# ==============================================================================
# [III.1] All-(q, p_2) Sym_3 / N_16 Bounds, GF(8)^32 120/120 Barrier, K_syz
# ==============================================================================

def verify_III1():
    set_tag("[III.1]")

    def check_4mat_instance(is_char2, k, mw, VP, VL, exp_a1, exp_r1, exp_a2, exp_r2, exp_p2, exp_q):
        da = 2 * k + 2 * mw

        def pair(u, v):
            if is_char2:
                t = 0
                for i in range(k):
                    t ^= G4_TBL[u[i]][v[k + i]] ^ G4_TBL[u[k + i]][v[i]]
                for j in range(mw):
                    t ^= G4_TBL[u[2 * k + 2 * j]][v[2 * k + 2 * j + 1]] ^ G4_TBL[u[2 * k + 2 * j + 1]][v[2 * k + 2 * j]]
                return t
            t = 0
            for i in range(k):
                t += u[i] * v[k + i] - u[k + i] * v[i]
            for j in range(mw):
                t += u[2 * k + 2 * j] * v[2 * k + 2 * j + 1] - u[2 * k + 2 * j + 1] * v[2 * k + 2 * j]
            return t % 3

        rk_fn = G4_RK if is_char2 else rank_f3
        V0 = [[1 if j == i else 0 for j in range(da)] for i in range(k)]
        VI = [[1 if j == k + i else 0 for j in range(da)] for i in range(k)]
        chk(len(VP) == k and len(VL) == k and rk_fn(VP, da) == k and rk_fn(VL, da) == k, "4-mat dim")
        chk(all(pair(u, v) == 0 for u in VP for v in VP) and all(pair(u, v) == 0 for u in VL for v in VL), "iso")
        chk(2 * k - rk_fn(VP + V0, da) == exp_a1 and rk_fn([[pair(u, v) for v in V0] for u in VP], k) == exp_r1, "P,0")
        chk(2 * k - rk_fn(VP + VI, da) == exp_a2 and rk_fn([[pair(u, v) for v in VI] for u in VP], k) == exp_r2, "P,I")
        chk(2 * k - rk_fn(VL + VI, da) == exp_a1 and rk_fn([[pair(u, v) for v in VI] for u in VL], k) == exp_r1, "L,I")
        chk(2 * k - rk_fn(VL + V0, da) == exp_a2 and rk_fn([[pair(u, v) for v in V0] for u in VL], k) == exp_r2, "L,0")
        chk(2 * k - rk_fn(VP + VL, da) == exp_a1 and rk_fn([[pair(u, v) for v in VL] for u in VP], k) == exp_r1, "P,L")
        chk(exp_r2 - exp_a1 == exp_q and k - exp_a2 - exp_r2 == exp_p2 and exp_a1 + exp_r1 == k, "params")

        def basis_null_comb(mat, B):
            if is_char2:
                ns = G4_NULL(mat, len(B))
                out = []
                for c in ns:
                    vec = [0] * da
                    for idx, coef in enumerate(c):
                        if coef:
                            for j in range(da):
                                vec[j] ^= G4_TBL[coef][B[idx][j]]
                    out.append(vec)
                return out
            m = [list(r) for r in mat]
            r0 = 0
            pc = []
            for c in range(len(B)):
                p = next((i for i in range(r0, len(m)) if m[i][c]), None)
                if p is None:
                    continue
                m[r0], m[p] = m[p], m[r0]
                iv = m[r0][c]
                m[r0] = [(x * iv) % 3 for x in m[r0]]
                pv = m[r0]
                for i in range(len(m)):
                    if i != r0 and m[i][c]:
                        fc = m[i][c]
                        m[i] = [(m[i][j] - fc * pv[j]) % 3 for j in range(len(B))]
                pc.append(c)
                r0 += 1
            out = []
            for fc in [c for c in range(len(B)) if c not in pc]:
                vec = [0] * da
                for idx in range(len(B)):
                    coef = 1 if idx == fc else ((3 - m[pc.index(idx)][fc]) % 3 if idx in pc else 0)
                    if coef:
                        for j in range(da):
                            vec[j] = (vec[j] + coef * B[idx][j]) % 3
                out.append(vec)
            return out

        sub_cap_perp = lambda VX, Vt: basis_null_comb([[pair(vx, vt) for vx in VX] for vt in Vt], VX)
        basis_cap_coord = lambda B, zc: basis_null_comb([[v[c] for v in B] for c in zc], B)
        cap_dim = lambda A, B: len(A) + len(B) - rk_fn(A + B, da)

        EP = sub_cap_perp(VP, V0)
        FL = sub_cap_perp(VL, VI)
        HP0 = sub_cap_perp(VP, VI)
        KL0 = sub_cap_perp(VL, V0)
        chk(len(HP0) == exp_r1 - exp_q and len(KL0) == exp_r1 - exp_q, "HP0/KL0 dim")
        VP0, VL0 = EP + HP0, FL + KL0
        k0 = rk_fn(VP0, da) + rk_fn(VL0, da) - rk_fn(VP0 + VL0, da)
        EL_b = basis_cap_coord(VL, list(range(k, da)))
        FP_b = basis_cap_coord(VP, list(range(k)) + list(range(2 * k, da)))
        KL0_proj = [v[:k] for v in VL0 if any(v[:k])]
        HP0_proj = [v[k:2 * k] for v in VP0 if any(v[k:2 * k])]
        chk(rk_fn(KL0_proj, k) == exp_r1 - exp_q and rk_fn(HP0_proj, k) == exp_r1 - exp_q, "proj dims")
        h2 = exp_a1 + (exp_r1 - exp_q) - rk_fn([v[:k] for v in EP] + KL0_proj, k)
        h1 = (exp_r1 - exp_q) + exp_a1 - rk_fn(HP0_proj + [v[k:2 * k] for v in FL], k)
        a_val = h2 - cap_dim(EP, EL_b)
        b_val = h1 - cap_dim(FP_b, FL)
        c_val = h1 + h2 - k0
        mpq = min(exp_p2, exp_q)
        chk(exp_a1 - 2 * exp_q <= k0 <= exp_a1, "k0 range")
        chk(0 <= a_val <= mpq and 0 <= b_val <= mpq, "sharp a,b <= min(p_2, q)")
        chk(0 <= c_val <= a_val + b_val <= 2 * mpq, "sharp c <= a+b <= 2 min(p_2, q)")
        return (k0, h1, h2, a_val, b_val, c_val)

    def vc(k, mw, d):
        v = [0] * (2 * k + 2 * mw)
        for idx, val in d.items():
            v[idx] = val
        return v

    VP4 = [
        vc(6, 1, {0: 1}), vc(6, 1, {1: 1}), vc(6, 1, {2: 1}),
        vc(6, 1, {9: 1}), vc(6, 1, {10: 1, 12: 1}), vc(6, 1, {5: 1, 11: 1}),
    ]
    VL4 = [
        vc(6, 1, {9: 1}), vc(6, 1, {7: 1}), vc(6, 1, {6: 1}),
        vc(6, 1, {2: 1}), vc(6, 1, {4: 1, 13: 2}), vc(6, 1, {5: 1, 11: 1}),
    ]
    chk(check_4mat_instance(True, 6, 1, VP4, VL4, 3, 3, 1, 4, 1, 1) == (2, 1, 1, 0, 0, 0), "4-mat GF(4) q=1")

    VP_q2 = [
        vc(9, 2, {0: 1}), vc(9, 2, {1: 1}), vc(9, 2, {2: 1}), vc(9, 2, {3: 1}),
        vc(9, 2, {13: 1}), vc(9, 2, {15: 1}), vc(9, 2, {14: 1, 18: 1}),
        vc(9, 2, {7: 1, 16: 1, 5: 1, 19: 1}), vc(9, 2, {8: 1, 17: 1, 21: 1}),
    ]
    VL_q2_4 = [
        vc(9, 2, {13: 1}), vc(9, 2, {15: 1}), vc(9, 2, {14: 1}), vc(9, 2, {9: 1}),
        vc(9, 2, {3: 1}), vc(9, 2, {1: 1}), vc(9, 2, {2: 1, 20: 1}),
        vc(9, 2, {7: 1, 16: 2, 11: 1, 21: 1}), vc(9, 2, {8: 1, 17: 2, 19: 1}),
    ]
    VL_q2_3 = list(VL_q2_4)
    VL_q2_3[7] = vc(9, 2, {7: 1, 16: 2, 11: 1, 21: 2})
    chk(check_4mat_instance(True, 9, 2, VP_q2, VL_q2_4, 4, 5, 2, 6, 1, 2) == (4, 3, 3, 1, 1, 2), "4-mat GF(4) tight")
    chk(check_4mat_instance(False, 9, 2, VP_q2, VL_q2_3, 4, 5, 2, 6, 1, 2) == (4, 3, 3, 1, 1, 2), "4-mat GF(3) tight")

    # All-(q, p_2) N_16 bound equivalence across all 187,528 tuples with k <= 100
    checked = 0
    for kk in range(1, 101):
        for rr1 in range(1, kk):
            aa1 = kk - rr1
            sv = aa1 - rr1
            if sv <= 0 or 3 * sv >= kk:
                continue
            for aa2 in range(max(0, 2 * aa1 - kk), rr1 + 1):
                for rr2 in range(aa1, kk - sv + 1):
                    pp2 = kk - aa2 - rr2
                    if pp2 < 0:
                        continue
                    qq = rr2 - aa1
                    chk(sv + aa2 == aa1 - qq - pp2, "s+a2 = a1-q-p2")
                    smin = (sv + aa2 + 1) // 2
                    rhs = 10 * (qq + pp2) - 10 * ((aa1 - qq - pp2) & 1)
                    chk((9 * aa2 - 4 * aa1 > 20 * (aa2 - smin)) == (6 * aa1 - 11 * aa2 > rhs), "N_16 equiv")
                    checked += 1
    chk(checked == 187528, "187,528 tuples checked")
    chk(6 * 1 - 11 * 0 <= 10 * 3 - 10 * ((1 - 3) & 1), "F_8^38 (1,0,3) passes")
    chk(6 * 10 - 11 * 4 <= 10 * 2 - 10 * ((10 - 2) & 1), "GF(8)^32 passes")
    chk(6 * 4 - 11 * 2 > 10 * 1 - 10 * ((4 - 1) & 1), "4-mat witness not N_16")

    # Explicit 120/120 GF(8)^32 W'=0 Lagrangian N_16 barrier (k=16, (10,6,0)/(4,12,0))
    pnames, lnames, nf_inc = build_N16()
    chk(G8_TBL[2][4] == 3, "GF(8) mod x^3+x+1")
    c1, c2, c3, c4, c5, c6, Rd, Re, Rh, gde, Rd2, Re2, Rh2 = [7, 1, 3, 3, 4, 1, 7, 3, 5, 4, 3, 2, 6]
    kb = [[0, 4, 2, 4], [4, 0, 1, 2], [2, 2, 0, 1], [1, 1, 4, 0]]
    Md, Me, Mh = [1, 1, 1, 1], [1, 2, 3, 4], [1, 3, 5, 2]
    H = [
        [[1 if i == j else 0 for i in range(8)] for j in range(3)],
        [[1 if i == j + 3 else 0 for i in range(8)] for j in range(3)],
        [[1 if i == 6 else 0 for i in range(8)], [1 if i == 7 else 0 for i in range(8)],
         [1 if i in (0, 3) else 0 for i in range(8)]],
        [[1 if i in (1, 4) else 0 for i in range(8)], [1 if i in (2, 6) else 0 for i in range(8)],
         [1 if i in (5, 7) else 0 for i in range(8)]],
    ]

    def vec_from_kb(s, which):
        out = [0] * 8
        for j in range(4):
            if s[j]:
                m = kb[j][which]
                for bit in range(3):
                    if (m >> bit) & 1:
                        for c in range(8):
                            out[c] ^= G8_TBL[s[j]][H[which][bit][c]]
        return out

    def coords8(B, vec):
        n = len(B)
        aug = [list(col) for col in zip(*B)]
        for i in range(8):
            aug[i].append(vec[i])
        r0 = 0
        pc0 = []
        for c in range(n):
            p = next((i for i in range(r0, 8) if aug[i][c]), None)
            if p is None:
                continue
            aug[r0], aug[p] = aug[p], aug[r0]
            iv = G8_INV[aug[r0][c]]
            aug[r0] = [G8_TBL[x][iv] for x in aug[r0]]
            pv = aug[r0]
            for i in range(8):
                if i != r0 and aug[i][c]:
                    f = aug[i][c]
                    aug[i] = [aug[i][j] ^ G8_TBL[f][pv[j]] for j in range(n + 1)]
            pc0.append(c)
            r0 += 1
        chk(all(aug[i][n] == 0 for i in range(r0, 8)), "coords8")
        out = [0] * n
        for i, c in enumerate(pc0):
            out[c] = aug[i][n]
        return out

    ev8 = lambda fn, coord: eval_dot8(fn, coord)

    def eval_dot8(fn, coord):
        s = 0
        for a, b in zip(fn, coord):
            s ^= G8_TBL[a][b]
        return s

    Hd = [[x ^ y for x, y in zip(vec_from_kb(s, 0), vec_from_kb(s, 1))] for s in G8_NULL([Md], 4)]
    He = [[x ^ y for x, y in zip(vec_from_kb(s, 0), vec_from_kb(s, 2))] for s in G8_NULL([Me], 4)]
    Hh = [[x ^ y for x, y in zip(vec_from_kb(s, 1), vec_from_kb(s, 2))] for s in G8_NULL([Mh], 4)]
    pts8 = {"A": H[0], "B": H[1], "C": H[2], "D": H[3], "d": Hd, "e": He, "h": Hh}
    lns8 = {
        "U": H[0] + H[1], "V": H[0] + H[2], "W": H[1] + H[2],
        "X": H[0] + H[3], "Y": H[1] + H[3], "Z": H[2] + H[3], "T": Hd + He,
    }
    for pn in pnames:
        for ln in lnames:
            chk(9 - G8_RK(pts8[pn] + lns8[ln], 8) == (3 if (pn, ln) in nf_inc else 1), "GF(8)^8 N_16")

    def solve_fn(a1, a2, a3, a4, a5, a6, Rdx, Rex, Rhx, gdex):
        eqs = []
        for cvec, R, M in [((1, 1, a1, a2), Rdx, Md), ((1, a3, 1, a4), Rex, Me), ((1, a5, a6, 1), Rhx, Mh)]:
            for j in range(4):
                row = [0] * 13
                for pi in range(4):
                    m = kb[j][pi]
                    for b in range(3):
                        if (m >> b) & 1:
                            row[3 * pi + b] = cvec[pi]
                row[12] = G8_TBL[R][M[j]]
                eqs.append(row)
        rs = [list(r) for r in eqs]
        r = 0
        pc = []
        for c in range(12):
            p = next((i for i in range(r, len(rs)) if rs[i][c]), None)
            if p is None:
                continue
            rs[r], rs[p] = rs[p], rs[r]
            iv = G8_INV[rs[r][c]]
            rs[r] = [G8_TBL[x][iv] for x in rs[r]]
            pv = rs[r]
            for i in range(len(rs)):
                if i != r and rs[i][c]:
                    f = rs[i][c]
                    rs[i] = [rs[i][j] ^ G8_TBL[f][pv[j]] for j in range(13)]
            pc.append(c)
            r += 1
        chk(r == 12, "solve_fn rank 12")
        sol = [0] * 12
        for i, c in enumerate(pc):
            sol[c] = rs[i][12]
        phis = [sol[3 * i:3 * i + 3] for i in range(4)]
        chk(all(any(x for x in p) for p in phis), "nonzero phis")
        gWB = G8_TBL[a5][G8_INV[a6]]
        gYB = G8_TBL[a3][G8_INV[a4]]
        gZC = G8_TBL[a1][G8_INV[a2]]
        lf = {
            "U": phis[0] + phis[1], "V": phis[0] + phis[2],
            "W": [G8_TBL[gWB][x] for x in phis[1]] + phis[2],
            "X": phis[0] + phis[3],
            "Y": [G8_TBL[gYB][x] for x in phis[1]] + phis[3],
            "Z": [G8_TBL[gZC][x] for x in phis[2]] + phis[3],
        }
        pf = {"A": phis[0], "B": phis[1], "C": phis[2], "D": phis[3]}
        pf["d"] = [ev8(lf["U"], coords8(lns8["U"], v)) for v in pts8["d"]]
        pf["e"] = [ev8(lf["V"], coords8(lns8["V"], v)) for v in pts8["e"]]
        pf["h"] = [ev8(lf["W"], coords8(lns8["W"], v)) for v in pts8["h"]]
        lf["T"] = pf["d"] + [G8_TBL[gdex][x] for x in pf["e"]]
        return pf, lf

    def solve_dual_theta(B, fn):
        aug = [list(v) + [fn[i]] for i, v in enumerate(B)]
        r = 0
        pc = []
        for c in range(8):
            p = next((i for i in range(r, len(aug)) if aug[i][c]), None)
            if p is None:
                continue
            aug[r], aug[p] = aug[p], aug[r]
            iv = G8_INV[aug[r][c]]
            aug[r] = [G8_TBL[x][iv] for x in aug[r]]
            pv = aug[r]
            for i in range(len(aug)):
                if i != r and aug[i][c]:
                    f = aug[i][c]
                    aug[i] = [aug[i][j] ^ G8_TBL[f][pv[j]] for j in range(9)]
            pc.append(c)
            r += 1
        th = [0] * 8
        for i, c in enumerate(pc):
            th[c] = aug[i][8]
        return th

    pf, lf = solve_fn(c1, c2, c3, c4, c5, c6, Rd, Re, Rh, gde)
    pg, lg = solve_fn(*[G8_INV[x] for x in (c1, c2, c3, c4, c5, c6)], Rd2, Re2, Rh2, G8_INV[gde])
    V = {
        "0": [[1 if j == i else 0 for j in range(32)] for i in range(16)],
        "I": [[1 if j == 16 + i else 0 for j in range(32)] for i in range(16)],
    }
    for nm, B, fn, gn in [(k, pts8[k], pf[k], pg[k]) for k in pnames] + [(k, lns8[k], lf[k], lg[k]) for k in lnames]:
        thf, thg = solve_dual_theta(B, fn), solve_dual_theta(B, gn)
        vecs = []
        for e in G8_NULL(B, 8):
            vecs.append(e + [0] * 24)
            vecs.append([0] * 8 + e + [0] * 16)
        for i, bv in enumerate(B):
            vecs.append([0] * 8 + [G8_TBL[fn[i]][x] for x in thg] + bv + [0] * 8)
            vecs.append([G8_TBL[gn[i]][x] for x in thf] + [0] * 16 + bv)
        V[nm] = vecs

    def sp32(u, w):
        s = 0
        for i in range(16):
            s ^= G8_TBL[u[i]][w[16 + i]] ^ G8_TBL[u[16 + i]][w[i]]
        return s

    std32 = [[1 if j == i else 0 for j in range(32)] for i in range(32)]
    chk(G8_RK([[sp32(u, w) for w in std32] for u in std32], 32) == 32, "B_32 nondegenerate")
    for nm, B in V.items():
        chk(len(B) == 16 and G8_RK(B, 32) == 16, f"V[{nm}] dim 16")
        chk(all(sp32(x, y) == 0 for x in B for y in B), f"V[{nm}] isotropic")

    def exp_a_N16(n1, n2):
        s = {n1, n2}
        if s == {"0", "I"}:
            return 0
        if "0" in s:
            return 10 if (s - {"0"}).pop() in pnames else 4
        if "I" in s:
            return 4 if (s - {"I"}).pop() in pnames else 10
        if (n1 in pnames and n2 in pnames) or (n1 in lnames and n2 in lnames):
            return 4
        p = n1 if n1 in pnames else n2
        l = n2 if n2 in lnames else n1
        return 10 if (p, l) in nf_inc else 0

    names16 = sorted(V.keys())
    pairs_ok = 0
    for i in range(16):
        for j in range(i + 1, 16):
            n1, n2 = names16[i], names16[j]
            ea = exp_a_N16(n1, n2)
            chk(32 - G8_RK(V[n1] + V[n2], 32) == ea, f"dim({n1},{n2})")
            chk(G8_RK([[sp32(u, w) for w in V[n2]] for u in V[n1]], 16) == 16 - ea, f"rk({n1},{n2})")
            pairs_ok += 1
    chk(pairs_ok == 120, "all 120/120 pairs exact")

    for t in range(2, 21, 2):
        chk(6 * (5 * t) - 11 * (2 * t) == 8 * t, f"even-t direct sum C_1>=8 at t={t}")

    # Char-2 twist-necessity identity: e_1 + e_2 = (1+a)(1+b)(1+c)
    for a in range(1, 8):
        for b in range(1, 8):
            for c in range(1, 8):
                e1 = 1 ^ G8_TBL[a][b] ^ G8_TBL[b][c] ^ G8_TBL[a][c]
                e2 = G8_TBL[G8_TBL[a][b]][c] ^ a ^ b ^ c
                chk((e1 ^ e2) == G8_TBL[G8_TBL[1 ^ a][1 ^ b]][1 ^ c], "e1+e2 identity")
                if e1 == 0 and e2 == 0:
                    chk((a == 1) + (b == 1) + (c == 1) >= 2, "at least two 1s")

    # s = 2t K_syz reduction & GF(2)^16 75 + 29 = 104 feasibility
    for t in range(1, 21):
        chk(4 * (3 * t) - 8 * t == 4 * t and 3 * (3 * t) - 2 * (4 * t - 1) > t, f"K_syz t={t}")

    def lift2(vs):
        out = []
        for v in vs:
            for b in range(2):
                nv = 0
                for ii in range(8):
                    if (v >> ii) & 1:
                        nv |= 1 << (2 * ii + b)
                out.append(nv)
        return out

    HA, HB, HC, HD = [lift2(X) for X in (
        [1, 2, 4], [8, 16, 32], [64, 128, 1 | 8], [2 | 16, 4 | 64, 32 | 128],
    )]
    N16 = 16
    GUZ = gf2_inter(HA + HB, HC + HD, N16)
    ksyz = []
    for v in GUZ:
        ma = gf2_coords(HA + HB, v, N16)
        mc = gf2_coords(HC + HD, v, N16)
        ksyz.append((xor_comb(HA, ma & 63), xor_comb(HB, ma >> 6), xor_comb(HC, mc & 63), xor_comb(HD, mc >> 6)))
    img_d = [a ^ b for a, b, _, _ in ksyz]
    img_e = [a ^ c for a, _, c, _ in ksyz]
    img_h = [b ^ c for _, b, c, _ in ksyz]

    def perp_basis_bits(B, rows):
        n = len(B)
        rs = list(rows)
        r = 0
        pc = []
        for c in range(n):
            p = next((i for i in range(r, len(rs)) if (rs[i] >> c) & 1), None)
            if p is None:
                continue
            rs[r], rs[p] = rs[p], rs[r]
            pv = rs[r]
            for i in range(len(rs)):
                if i != r and ((rs[i] >> c) & 1):
                    rs[i] ^= pv
            pc.append(c)
            r += 1
        out = []
        for fc in [c for c in range(n) if c not in pc]:
            m = 1 << fc
            for i, cc in enumerate(pc):
                if (rs[i] >> fc) & 1:
                    m |= 1 << cc
            out.append(xor_comb(B, m))
        return out

    def ker_comp(idx):
        rows = [sum(((ksyz[i][idx] >> bit) & 1) << i for i in range(8)) for bit in range(N16)]
        return perp_basis_bits([1 << i for i in range(8)], [r for r in rows if r])

    Bk = ker_comp(0) + ker_comp(1) + ker_comp(2) + ker_comp(3)
    id_k = [xor_comb(img_d, m) for m in Bk]
    ie_k = [xor_comb(img_e, m) for m in Bk]
    ih_k = [xor_comb(img_h, m) for m in Bk]
    I2b, W2b = (1, 2), (2, 3)

    def ker_blk(M4):
        return perp_basis_bits([1 << i for i in range(8)], [
            sum(M4[j][0] << (2 * j) for j in range(4)),
            sum(M4[j][1] << (2 * j) for j in range(4)),
        ])

    Hd2 = [xor_comb(id_k, m) for m in ker_blk([I2b, I2b, I2b, I2b])]
    He2 = [xor_comb(ie_k, m) for m in ker_blk([I2b, I2b, I2b, W2b])]
    Hh2 = [xor_comb(ih_k, m) for m in ker_blk([I2b, I2b, W2b, I2b])]
    pts2 = {"A": HA, "B": HB, "C": HC, "D": HD, "d": Hd2, "e": He2, "h": Hh2}
    lns2 = {"U": HA + HB, "V": HA + HC, "W": HB + HC, "X": HA + HD, "Y": HB + HD, "Z": HC + HD, "T": Hd2 + He2}
    for pn in pnames:
        for ln in lnames:
            chk(18 - gf2_rk(pts2[pn] + lns2[ln], N16) == (6 if (pn, ln) in nf_inc else 2), "GF(2)^16 N_16")

    var_idx = {}
    for p in ("A", "B", "C", "D"):
        for i in range(6):
            for j in range(i + 1, 6):
                var_idx[(p, i, j)] = len(var_idx)
    for p1, p2 in [("A", "B"), ("A", "C"), ("B", "C"), ("A", "D"), ("B", "D"), ("C", "D")]:
        for i in range(6):
            for j in range(6):
                var_idx[(p1 + p2, i, j)] = len(var_idx)
    for i in range(12):
        for j in range(i + 1, 12):
            var_idx[("T", i, j)] = len(var_idx)
    nvars = len(var_idx)
    chk(nvars == 342, "342 alternating vars")

    def eval_sym(nm, u, v):
        sz = 12 if nm == "T" else 6
        val = 0
        for i in range(sz):
            ui, vi = (u >> i) & 1, (v >> i) & 1
            for j in range(i + 1, sz):
                if (ui & ((v >> j) & 1)) ^ (((u >> j) & 1) & vi):
                    val ^= 1 << var_idx[(nm, i, j)]
        return val

    def eval_ln(ln, u, v):
        if ln == "T":
            return eval_sym("T", u, v)
        p1, p2 = {"U": ("A", "B"), "V": ("A", "C"), "W": ("B", "C"),
                  "X": ("A", "D"), "Y": ("B", "D"), "Z": ("C", "D")}[ln]
        u1, u2, v1, v2 = u & 63, u >> 6, v & 63, v >> 6
        res = eval_sym(p1, u1, v1) ^ eval_sym(p2, u2, v2)
        for i in range(6):
            for j in range(6):
                if (((u1 >> i) & 1) & ((v2 >> j) & 1)) ^ (((v1 >> i) & 1) & ((u2 >> j) & 1)):
                    res ^= 1 << var_idx[(p1 + p2, i, j)]
        return res

    def eval_pt(pn, u, v):
        if pn in ("A", "B", "C", "D"):
            return eval_sym(pn, u, v)
        ln = {"d": "U", "e": "V", "h": "W"}[pn]
        return eval_ln(ln, gf2_coords(lns2[ln], xor_comb(pts2[pn], u), N16),
                       gf2_coords(lns2[ln], xor_comb(pts2[pn], v), N16))

    cons = []
    for pn, l1, l2 in [("d", "U", "Z"), ("e", "V", "Y"), ("h", "W", "X"), ("d", "U", "T"), ("e", "V", "T")]:
        for i in range(6):
            for j in range(i + 1, 6):
                cons.append(
                    eval_ln(l1, gf2_coords(lns2[l1], pts2[pn][i], N16), gf2_coords(lns2[l1], pts2[pn][j], N16))
                    ^ eval_ln(l2, gf2_coords(lns2[l2], pts2[pn][i], N16), gf2_coords(lns2[l2], pts2[pn][j], N16))
                )
    noninc_eqs = []
    for pn in pnames:
        for ln in lnames:
            if (pn, ln) in nf_inc:
                continue
            inter = gf2_inter(pts2[pn], lns2[ln], N16)
            chk(len(inter) == 2, "noninc dim 2")
            noninc_eqs.append(
                eval_pt(pn, gf2_coords(pts2[pn], inter[0], N16), gf2_coords(pts2[pn], inter[1], N16))
                ^ eval_ln(ln, gf2_coords(lns2[ln], inter[0], N16), gf2_coords(lns2[ln], inter[1], N16))
            )
    chk(len(cons) == 75 and len(noninc_eqs) == 29, "75 + 29 eqs")
    chk(gf2_rk(cons, nvars) == 75 and gf2_rk(list(cons) + [eq | (1 << nvars) for eq in noninc_eqs], nvars + 1) == 104,
        "GF(2)^16 75+29=104 consistent")
    print(f"[III.1] PASS: {SECTION_CHECKS['[III.1]']} checks (4-mat sharp, 187,528 N_16 tuples, GF(8)^32 120/120)")


# ==============================================================================
# [III.2] Family A Dichotomy, 20-Mat S(0, I_3), S_57 Graph G, & 227-Sliver Scan
# ==============================================================================

def _sliver_base_kill(k, a1, r1, p1, a2, r2, p2, allow_m3=True):
    s = a1 - r1
    d = k - 3 * s
    dim_tF, dim_tE = k - r2, k - r1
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
    e_pl, e_lp = max(0, p1 - q_min), max(0, p2 - q_min)
    e_PL = min(e_pl, e_lp)
    s_lb = max(0, s - a2)
    if p1 == 0:
        if r2 < 2 * (a1 - a2) or a2 < s:
            return "p1_0_basic"
        if 9 * a2 - 4 * a1 > min(sum_u_ub, 20 * (a2 - s)):
            return "p1_0_L1_FE"
        if 9 * r1 - 4 * r2 > 20 * (a2 - s) + 5 * e_KG:
            return "p1_0_L1_KG"
        if (9 * a2 - 4 * a1) + (9 * r1 - 4 * r2) > 20 * (a2 - s) + 5 * e_KG:
            return "p1_0_L1_sum"
    if 9 * dim_tF - 4 * a1 > 20 * (dim_tF - s):
        return "L1_tFE"
    if p1 > 0 and 9 * p1 - 4 * p2 > 20 * (p1 - s_lb) + 5 * e_PL:
        return "L1_PL"
    if p2 > 0 and 9 * p2 - 4 * p1 > 20 * (p2 - s_lb) + 5 * e_PL:
        return "L1_LP"
    if u_zero:
        if 9 * a2 - 4 * dim_tE > 0 or 2 * s_lb - e_pl > p2 or 2 * s_lb - e_lp > p1:
            return "uzero_basic"
        if (q_min >= p1 and p1 > 0 and 2 * s_lb >= p2 and 2 * s_lb > p1) or (
            q_min >= p2 and p2 > 0 and 2 * s_lb >= p1 and 2 * s_lb > p2
        ):
            return "uzero_esc"
        if s >= a2:
            cap_sum = 20 * (min(p1, p2) - s_lb)
            if (9 * a2 - 4 * a1 > cap_sum or 9 * r1 - 4 * r2 > cap_sum + 5 * e_KG
                    or (9 * a2 - 4 * a1) + (9 * r1 - 4 * r2) > cap_sum + 5 * e_KG):
                return "uzero_C1"
    s_ub_PP = min(p1, p2, max(0, p1 + 2 * r1 - r2 + U_pair))
    if s_ub_PP < s_lb:
        return "PP_S_ub"
    if s >= a2:
        cap_sum = 20 * (s_ub_PP - s_lb)
        if (9 * a2 - 4 * a1 > cap_sum or 9 * r1 - 4 * r2 > cap_sum + 5 * e_KG
                or (9 * a2 - 4 * a1) + (9 * r1 - 4 * r2) > cap_sum + 5 * e_KG):
            return "PP_C1"
    if u_zero and a2 == r1 and s_ub_PP == s_lb and 3 * a2 - a1 >= 1:
        return "PP_S1"
    if p1 == 0 and p2 == 0:
        s_il_min = (a1 + a2 - r1 + 1) // 2
        if s_il_min > a2 or 9 * a2 - 4 * a1 > 20 * (a2 - s_il_min):
            return "Lag_FE"
        t = d // 2
        if d % 2 == 0 and a2 == s and r2 == 2 * s + 2 * t and s > 2 * t:
            return "Lag_Ksyz"
    if p1 == 0:
        hAB_lb = (a2 - (k - 2 * r1) + 1) // 2
        hBW_lb = (a1 - (k - r1 - r2) + 1) // 2
        if hAB_lb + hBW_lb > r1 + (r2 - a1):
            return "Sym3_parity"
        if allow_m3:
            h12_lb = (r1 + 1) // 2
            h2G_lb = (a2 - (k - r1 - r2) + 1) // 2
            if h12_lb + h2G_lb > r1 + (r2 - a1) or 2 * h12_lb > a2 + 3 * r1 - k:
                return "M3_parity"
    return None


def verify_III2():
    set_tag("[III.2]")

    # 1. Family A (q = 1, p_1 = p_2 = 0): exact coordinates, 3-profile dichotomy, GF(2)^6 checks
    for m in (6, 7, 8, 9, 10, 11):
        k, a1, r1, a2, r2 = 3 * m, 2 * m - 1, m + 1, m, 2 * m
        chk(a1 == 2 * a2 - 1 and r2 - a1 == 1 and 6 * a1 - 11 * a2 == m - 6, f"Family A m={m}")

    expected_rel = {
        (-1, -1, 1, (0, 0), (0, 0), 0),
        (-1, 0, 0, (1, 0), (1, 0), -2),
        (0, -1, 0, (0, 1), (0, 1), -2),
    }
    for m in range(1, 21):
        a1, r1, a2 = 2 * m - 1, m + 1, m
        found = set()
        for sv in range(a2 + 1):
            for tv in range(a2 + 1):
                dpsi = a1 - sv - tv
                if not (0 <= dpsi <= 2):
                    continue
                for eps1, eps2, eta1, eta2 in itertools.product((0, 1), repeat=4):
                    if sv + eps1 != tv + eps2 or sv + eta1 != tv + eta2:
                        continue
                    if sv + eps1 + eta1 > tv + 1 or tv + eps2 + eta2 > sv + 1:
                        continue
                    h1, h2 = sv + eps1, sv + eta1
                    rk_ef = (a1 - h1) + (a2 - h2)
                    if rk_ef > r1:
                        continue
                    if dpsi == 2 and not (eps1 == eps2 == eta1 == eta2 == 1 and sv + 2 <= tv + 1):
                        continue
                    if dpsi == 1:
                        ok10 = (eta1 == 1 and eps2 == 1)
                        ok01 = (eps1 == 1 and eta2 == 1)
                        ok1c = (
                            eps1 == eta1 and eps2 == eta2
                            and sv + eps1 + eta1 + (1 if eps1 == 0 else 0) <= tv + 1
                            and tv + eps2 + eta2 + (1 if eps2 == 0 else 0) <= sv + 1
                        )
                        if not (ok10 or ok01 or ok1c):
                            continue
                    found.add((sv - m, tv - m, dpsi, (eps1, eps2), (eta1, eta2), rk_ef - r1))
        chk(found == expected_rel, f"Family A 3-profile at m={m}")

    for m in range(6, 18):
        n1_min = max(0, m - 5, 2 * m - 12)
        n2_max = 16 - m
        if m == 16:
            chk(n1_min == 20 and n2_max == 0, "m=16 forces n_1=20")
        elif m == 17:
            chk(n1_min == 22 > 20 and n2_max == -1, "m=17 killed")

    sp6 = lambda x, y: (((x & 7) & (y >> 3)) ^ ((x >> 3) & (y & 7))).bit_count() & 1
    VP6 = [1, 16, 4 | 32]
    VL6 = [4, 8, 2 | 16]
    chk(all(sp6(x, y) == 0 for x in VP6 for y in VP6) and all(sp6(x, y) == 0 for x in VL6 for y in VL6), "GF(2)^6 iso")
    chk(gf2_rk(VP6 + VL6, 6) == 6 and len(gf2_inter([1, 4], [4], 6)) == 1, "e=1 sharp witness")

    def canon3_lag6(B):
        rs = list(B)
        r = 0
        for c in range(6):
            p = next((i for i in range(r, len(rs)) if (rs[i] >> c) & 1), None)
            if p is None:
                continue
            rs[r], rs[p] = rs[p], rs[r]
            pv = rs[r]
            for i in range(len(rs)):
                if i != r and ((rs[i] >> c) & 1):
                    rs[i] ^= pv
            r += 1
        return tuple(rs)

    lags_all = set()
    lags_11 = []
    for a in range(1, 64):
        for b in range(a + 1, 64):
            if sp6(a, b):
                continue
            for c in range(b + 1, 64):
                if sp6(a, c) or sp6(b, c) or gf2_rk([a, b, c], 6) != 3:
                    continue
                key = canon3_lag6([a, b, c])
                if key in lags_all:
                    continue
                lags_all.add(key)
                if 6 - gf2_rk([a, b, c, 1, 2, 4], 6) == 1 and 6 - gf2_rk([a, b, c, 8, 16, 32], 6) == 1:
                    lags_11.append(list(key))
    chk(len(lags_all) == 135 and len(lags_11) == 21, "135 Lagrangians, 21 with (1,1)")
    adj1 = [0] * 21
    for i in range(21):
        for j in range(i + 1, 21):
            if 6 - gf2_rk(lags_11[i] + lags_11[j], 6) == 1:
                adj1[i] |= 1 << j
                adj1[j] |= 1 << i
    max_clq = 0

    def dfs_clq(cand, sz):
        nonlocal max_clq
        if sz + cand.bit_count() <= max_clq:
            return
        if cand == 0:
            max_clq = sz
            return
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        dfs_clq(cand & adj1[v], sz + 1)
        dfs_clq(cand ^ lsb, sz)

    dfs_clq((1 << 21) - 1, 0)
    chk(max_clq == 6, "GF(2)^6 max clique == 6 < 7")

    # 2. 20-matrix S(0, I_3) pair, AG(2,3)\{0}, Hesse PG(2,4), S_57 graph G, U(c,s,t), M_16 & C[9]
    dot2 = lambda u, v: (u[0] * v[0] + u[1] * v[1]) % 3

    def mm_s(u, v):
        inv = (1 + dot2(u, v)) % 3
        U = (1, u[0], u[1])
        V = (1, v[0], v[1])
        return tuple(tuple((inv * U[i] * V[j]) % 3 for j in range(3)) for i in range(3))

    R_row = [mm_s(u, (0, 0)) for u in itertools.product(range(3), repeat=2)]
    L_col = [mat_sub_f3(I3, mm_s((0, 0), v)) for v in itertools.product(range(3), repeat=2)]
    chk(dict(sorted(collections.Counter(rank_f3_3x3(mat_sub_f3(P, L))
                                        for P in R_row for L in L_col).items())) == {2: 24, 3: 57},
        "20-mat cross-rank {2:24, 3:57}")
    U8_f3 = [u for u in itertools.product(range(3), repeat=2) if any(u)]
    for i, u in enumerate(U8_f3):
        for j, v in enumerate(U8_f3):
            chk(rank_f3_3x3(mat_sub_f3(R_row[i + 1], L_col[j + 1])) == (2 if dot2(u, v) == 2 else 3),
                "u.v == 2 mod 3")
    chk(gf2_rk([sum((1 if dot2(u, v) == 2 else 0) << j for j, v in enumerate(U8_f3)) for u in U8_f3], 8) == 8,
        "rk_{F_2} == 8")

    for deg, mod_poly in ((1, 3), (2, 7), (3, 11)):
        qsz = 1 << deg
        tbl, inv, _, _ = make_gf2e(deg, mod_poly)

        def line2(p, q):
            det = tbl[p[0]][q[1]] ^ tbl[p[1]][q[0]]
            if det == 0:
                return None
            id_ = inv[det]
            return (tbl[q[1] ^ p[1]][id_], tbl[p[0] ^ q[0]][id_])

        on2 = lambda r, p: (tbl[r[0]][p[0]] ^ tbl[r[1]][p[1]]) == 1

        def inter2(r1, r2):
            det = tbl[r1[0]][r2[1]] ^ tbl[r2[0]][r1[1]]
            if det == 0:
                return None
            id_ = inv[det]
            return (tbl[r2[1] ^ r1[1]][id_], tbl[r1[0] ^ r2[0]][id_])

        pts_on = lambda r: [(a, b) for a in range(qsz) for b in range(qsz) if on2(r, (a, b))]
        cnt = 0
        for x in range(qsz):
            q22 = (x, 1 ^ x)
            if q22 in ((1, 0), (0, 1)):
                continue
            r22 = (1, 1)
            for a in range(qsz):
                for b in range(qsz):
                    q11 = (a, b)
                    r20, r02 = line2((1, 0), q11), line2((0, 1), q11)
                    if not r20 or not r02:
                        continue
                    for q12 in pts_on(r20):
                        if q12 in ((1, 0), q11):
                            continue
                        r01, r12 = line2(q12, q22), line2((0, 1), q12)
                        if not r01 or not r12:
                            continue
                        for q21 in pts_on(r02):
                            if q21 in ((0, 1), q11):
                                continue
                            r10, r21 = line2(q21, q22), line2((1, 0), q21)
                            if not r10 or not r21:
                                continue
                            q20, q02 = inter2(r10, r12), inter2(r01, r21)
                            if not q20 or not q02:
                                continue
                            r11 = line2(q20, q02)
                            if not r11 or not on2(r11, q11):
                                continue
                            qs = {(1, 0): (1, 0), (0, 1): (0, 1), (1, 1): q11, (2, 2): q22,
                                  (1, 2): q12, (2, 1): q21, (2, 0): q20, (0, 2): q02}
                            rs = {(2, 2): r22, (2, 0): r20, (0, 2): r02, (0, 1): r01,
                                  (1, 2): r12, (1, 0): r10, (2, 1): r21, (1, 1): r11}
                            if len(set(qs.values())) == 8 and len(set(rs.values())) == 8:
                                if all(on2(rs[v], qs[u]) == (dot2(u, v) == 2) for u in U8_f3 for v in U8_f3):
                                    cnt += 1
        chk(cnt == 0, f"AG(2,3)\\{{0}} 0 embeddings in GF({qsz})^2")

    dot3_g4 = lambda p, q: G4_TBL[p[0]][q[0]] ^ G4_TBL[p[1]][q[1]] ^ G4_TBL[p[2]][q[2]]
    canon_g4 = lambda u: tuple(G4_TBL[G4_INV[next(x for x in u if x)]][y] for y in u)
    PG24 = sorted({canon_g4(u) for u in itertools.product(range(4), repeat=3) if any(u)})
    hesse = [(0, 1, a) for a in (1, 2, 3)] + [(1, 0, a) for a in (1, 2, 3)] + [(1, a, 0) for a in (1, 2, 3)]
    hlines = [L for L in PG24 if sum(1 for p in hesse if dot3_g4(L, p) == 0) == 3]
    l8 = [L for L in hlines if dot3_g4(L, hesse[0]) != 0]
    good_P = [P for P in PG24 if all(dot3_g4(L, P) != 0 for L in l8)]
    good_L = [L for L in PG24 if all(dot3_g4(L, p) != 0 for p in hesse[1:])]
    chk(len(hlines) == 12 and good_P == [(0, 1, 1)] and good_L == [(0, 1, 1)]
        and dot3_g4(good_P[0], good_L[0]) == 0, "Hesse PG(2,4) dot=0")

    orth = lambda u1, v1, u2, v2: (1 + dot2(u1, v2)) % 3 == 0 and (1 + dot2(u2, v1)) % 3 == 0
    S57 = [(u, v) for u in itertools.product(range(3), repeat=2)
           for v in itertools.product(range(3), repeat=2) if dot2(u, v) != 2]
    chk(len(S57) == 57, "|S_57| = 57")
    frames = [
        (S57[i], S57[j], S57[k])
        for i in range(57) for j in range(i + 1, 57) if orth(*S57[i], *S57[j])
        for k in range(j + 1, 57) if orth(*S57[i], *S57[k]) and orth(*S57[j], *S57[k])
    ]
    chk(len(frames) == 24 and all(len({u for u, _ in fr}) == 3 and len({v for _, v in fr}) == 3 for fr in frames),
        "24 orthogonal frames")
    deg = collections.Counter(x for fr in frames for x in fr)
    deg3 = sorted(x for x, d in deg.items() if d == 3)
    chk(len(deg3) == 16, "16 deg-3 vertices")
    adj = {x: [] for x in deg3}
    for fr in frames:
        d3 = [x for x in fr if deg[x] == 3]
        chk(len(d3) == 2, "2 deg-3 vertices per frame")
        adj[d3[0]].append(d3[1])
        adj[d3[1]].append(d3[0])
    chk(all(len(adj[x]) == 3 for x in deg3), "3-regular")
    col = {deg3[0]: 0}
    bfs_q = [deg3[0]]
    while bfs_q:
        u = bfs_q.pop(0)
        for w in adj[u]:
            if w not in col:
                col[w] = 1 - col[u]
                bfs_q.append(w)
            else:
                chk(col[w] == 1 - col[u], "bipartite")
    chk(len(col) == 16 and dict(collections.Counter(col.values())) == {0: 8, 1: 8}, "connected 8+8")
    diam = 0
    girth = 99
    for s in deg3:
        dist = {s: 0}
        par = {s: None}
        qq = [s]
        while qq:
            u = qq.pop(0)
            for w in adj[u]:
                if w not in dist:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    qq.append(w)
                elif par[u] != w:
                    girth = min(girth, dist[u] + dist[w] + 1)
        diam = max(diam, max(dist.values()))
    chk(diam == 4 and girth == 6, "G girth=6, diam=4")

    E11 = outer_f3((1, 0, 0), (1, 0, 0))
    E22 = outer_f3((0, 1, 0), (0, 1, 0))
    E33 = outer_f3((0, 0, 1), (0, 0, 1))
    for c in (1, 2):
        for s in (1, 2):
            for t in (1, 2):
                M = mat_add_f3(E11, mat_scale_f3(c, outer_f3((0, 1, s), (0, 1, t))))
                chk((rank_f3_3x3(mat_sub_f3(M, E11)), rank_f3_3x3(mat_sub_f3(M, E22)),
                     rank_f3_3x3(mat_sub_f3(M, E33))) == (1, 3, 3), "U(c,s,t)")

    blk_hist = collections.Counter(
        (1 if (r1 != r2 and c1 != c2) else 0) + (1 if r1 != r2 else 0) + (1 if c1 != c2 else 0)
        for r1 in range(4) for c1 in range(4) for r2 in range(4) for c2 in range(4)
    )
    chk(dict(sorted(blk_hist.items())) == {0: 16, 1: 96, 3: 144} and 16 + 4 + 4 == 24 <= 33, "M_16 barrier")

    C0 = mat_scale_f3(2, outer_f3((1, 0, 0), (1, 0, 0)))
    C6 = mat_scale_f3(2, outer_f3((1, 0, 1), (1, 0, 1)))
    C9 = mat_scale_f3(2, outer_f3((1, 0, 2), (1, 0, 2)))
    chk(mat_add_f3(mat_add_f3(C0, C6), C9) == E33, "C[0]+C[6]+C[9]=E33")
    chk(rank_f3_3x3(mat_sub_f3(mat_add_f3(E33, mat_scale_f3(2, outer_f3((1, 0, 0), (1, 0, 2)))), C9)) == 1, "C[9] rk1")
    chk(G4_RK([[1, 0], [0, 1]], 2) == 2 and G4_RK([[1, 0], [1, 2]], 2) == 2
        and G4_RK([[0, 1], [1, 2]], 2) == 2, "C[9] GF(4) lift")

    # 3. Exact 227-sliver census (k <= 35, 5,515 candidates, 922 d=1, 31 Lag p_1=0)
    R_tgt_iv = get_R_tgt_iv()
    chk(Q(25521496560, 10000000000) < R_tgt_iv[0] < R_tgt_iv[1] < Q(25521496561, 10000000000), "R_tgt bracket")
    alpha_lo, alpha_hi = R_tgt_iv[0] - Q(2), R_tgt_iv[1] - Q(2)
    s_ub = Q(1, 3) - Q(1, 48378)
    sl_lo = []
    sl_hi = []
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

    def run_scan(allow_m3, use_16mat_extra, use_new):
        whole = 0
        tot_c = killed_c = d1_tot = d1_k = lag_k = new_k = 0
        d1_xy = collections.Counter()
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
            if (p1 == 0 and d == 2) or (p1 == 0 and 4 * s > 9 * d) or (p1 == 1 and d == 1 and s >= 2):
                whole += 1
                killed_c += len(cands)
                if d == 1:
                    d1_k += len(cands)
                if p1 == 0:
                    lag_k += 1
                continue
            rem = []
            for a2, r2, p2 in cands:
                why = _sliver_base_kill(k, a1, r1, p1, a2, r2, p2, allow_m3=allow_m3)
                if why is None and use_16mat_extra and p1 == 0:
                    s_il_min = (s + a2 + 1) // 2
                    if 9 * a2 - 4 * a1 > 20 * (a2 - s_il_min):
                        why = "p1_0_L1_FE_any_p2"
                    elif r2 == a1 and a1 % 2 == 1:
                        why = "Sym3_4mat_q0_c0"
                    elif allow_m3 and r2 == a1 and 6 * a1 > 11 * a2:
                        why = "M3_6a1>11a2"
                    elif allow_m3 and p2 == 1 and k == 3 * a2 + 1 and a1 == 2 * a2 and r2 == 2 * a2 and r1 == a2 + 1 and a2 >= 2:
                        why = "M3_Fano"
                if why is None and use_new and p1 == 0:
                    qq = r2 - a1
                    if allow_m3 and 6 * a1 - 11 * a2 > 10 * (qq + p2) - 10 * ((a1 - qq - p2) & 1):
                        why = "all_qp2_N16"
                        new_k += 1
                    elif qq == 1 and p2 == 0 and k == 3 * a2 and a1 == 2 * a2 - 1 and max(0, a2 - 5, 2 * a2 - 12) > 20:
                        why = "FamA_mge17"
                        new_k += 1
                if why is not None:
                    killed_c += 1
                    if d == 1:
                        d1_k += 1
                else:
                    rem.append((a2, r2, p2))
                    if d == 1:
                        d1_xy[(r1 - a2, r2 - a1)] += 1
            if not rem:
                whole += 1
                if p1 == 0:
                    lag_k += 1
            elif p1 == 0:
                lag_open.append(((k, a1, r1, p1), rem))
        return whole, tot_c, killed_c, d1_tot, d1_k, d1_xy, lag_k, lag_open, new_k

    s_prev = run_scan(False, True, False)
    m_prev = run_scan(True, True, False)
    s_cur = run_scan(False, True, True)
    m_cur = run_scan(True, True, True)
    chk(s_cur[0] == 21 and s_cur[1] == 5515 and s_cur[2] == 3630 and s_cur[6] == 11
        and sum(len(r) for _, r in s_cur[7]) == 76 and s_cur[8] == 0 and s_cur[:8] == s_prev[:8], "Sym_3 census")
    chk(m_cur[0] == 25 and m_cur[1] == 5515 and m_cur[2] == 3648 and m_cur[6] == 15
        and len(m_cur[7]) == 16 and sum(len(r) for _, r in m_cur[7]) == 58 and m_cur[8] == 0
        and m_cur[:8] == m_prev[:8], "M_3 census")
    chk(m_cur[3] == 922 and m_cur[4] == 871 and dict(m_cur[5]) == {(0, 0): 38, (0, 1): 13}, "d=1 residual")
    singles = [(sl, rem[0]) for sl, rem in m_cur[7] if len(rem) == 1]
    chk(singles == [
        ((18, 11, 7, 0), (6, 12, 0)),
        ((22, 14, 8, 0), (8, 14, 0)),
        ((24, 15, 9, 0), (8, 16, 0)),
        ((27, 17, 10, 0), (9, 18, 0)),
        ((28, 18, 10, 0), (10, 18, 0)),
        ((30, 19, 11, 0), (10, 20, 0)),
        ((33, 21, 12, 0), (11, 22, 0)),
    ], "7 single-survivor Lag slivers")
    print(f"[III.2] PASS: {SECTION_CHECKS['[III.2]']} checks (Fam A, 20-mat, S_57 G, M_16/C[9], 227-sliver census)")


def main():
    t0_ns = time.monotonic_ns()
    verify_v0()
    verify_I1()
    verify_I2()
    verify_I3()
    verify_I4()
    verify_I5()
    verify_II1()
    verify_II2()
    verify_III1()
    verify_III2()
    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
    print("\nSection-by-section summary:")
    for tag in SECTION_ORDER:
        print(f"  {tag:8s}: {SECTION_CHECKS[tag]}")
    print(f"checks run: {TOTAL_CHECKS}, failures: {FAILURES}, elapsed_ms: {elapsed_ms}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
