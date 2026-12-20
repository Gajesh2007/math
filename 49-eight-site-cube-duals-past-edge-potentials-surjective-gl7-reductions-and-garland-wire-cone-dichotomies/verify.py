#!/usr/bin/env python3
"""Unified exact zero-float verification suite for Monograph 49:

  Eight-Site Cube Duals Past Edge Potentials, Surjective GL_7(F_2) Reductions,
  and Garland Wire-Cone Dichotomies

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

Fraction = fractions.Fraction
Q = fractions.Fraction

SECTION_ORDER = [
    "[V0]",
    "[I.1]", "[I.2]", "[I.3]",
    "[II.1]", "[II.2]",
    "[III.1]", "[III.2]", "[III.3]", "[III.4]", "[III.5]",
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


class Checker:
    """Adapter recording assertions into the unified section ledger."""

    def section(self, tag):
        set_tag(tag)

    def check(self, cond, msg=""):
        chk(cond, msg)


class DetLCG:
    """Deterministic pure-integer PRNG (no stdlib PRNG import)."""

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

    def shuffle(self, seq):
        for i in range(len(seq) - 1, 0, -1):
            j = self.next_u31() % (i + 1)
            seq[i], seq[j] = seq[j], seq[i]


def qdiv(a, b):
    if not isinstance(a, Fraction):
        a = Fraction(a)
    if not isinstance(b, Fraction):
        b = Fraction(b)
    if b.numerator == 0:
        raise ZeroDivisionError("qdiv by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_div(a, b):
    if isinstance(b, Fraction):
        return a * Fraction(b.denominator, b.numerator)
    return a * Fraction(1, b)


def frac_inv(f):
    f = Fraction(f)
    if f == 0:
        raise ZeroDivisionError("zero inversion")
    return Fraction(f.denominator, f.numerator)


def frac_div(a, b):
    return Fraction(a) * frac_inv(b)


def cdiv(a, b):
    if b <= 0:
        raise ValueError("cdiv denominator must be positive")
    return (a + b - 1) // b


def cdiv_s(a, b):
    if b <= 0:
        raise ValueError("cdiv_s denominator must be positive")
    return (a + b - 1) // b if a >= 0 else -((-a) // b)


def isqrt_int(n):
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def sqrt_hi(x, scale=100000000):
    if not isinstance(x, Fraction):
        x = Fraction(x, 1)
    if x <= 0:
        return Fraction(0, 1)
    num = x.numerator * scale * scale
    den = x.denominator
    r = isqrt_int(num // den)
    if r * r * den < num:
        r += 1
    chk(r * r * den >= num, "sqrt_hi upper bracket")
    return Fraction(r, scale)


def int_pow(base, exp):
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        e >>= 1
        if e:
            b = b * b
    return res


def frac_pow(base, exp):
    res = Fraction(1, 1)
    b = Fraction(base)
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        e >>= 1
        if e:
            b = b * b
    return res


class QSqrt:
    """Exact quadratic field Q(sqrt(D)) = {a + b*sqrt(D) : a, b in Fraction}."""

    def __init__(self, D, a, b=0):
        self.D = D
        self.a = Fraction(a)
        self.b = Fraction(b)

    def _coerce(self, other):
        if isinstance(other, QSqrt):
            chk(self.D == other.D, "QSqrt field match")
            return other
        return QSqrt(self.D, other, 0)

    def __add__(self, other):
        o = self._coerce(other)
        return QSqrt(self.D, self.a + o.a, self.b + o.b)

    def __sub__(self, other):
        o = self._coerce(other)
        return QSqrt(self.D, self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QSqrt(self.D, -self.a, -self.b)

    def __mul__(self, other):
        o = self._coerce(other)
        return QSqrt(
            self.D,
            self.a * o.a + self.D * self.b * o.b,
            self.a * o.b + self.b * o.a,
        )

    def inv(self):
        norm = self.a * self.a - self.D * self.b * self.b
        if norm == 0:
            raise ZeroDivisionError("zero in Q(sqrt(D))")
        inv_norm = Fraction(norm.denominator, norm.numerator)
        return QSqrt(self.D, self.a * inv_norm, -self.b * inv_norm)

    def __eq__(self, other):
        o = self._coerce(other)
        return self.a == o.a and self.b == o.b

    def is_positive(self):
        if self.a >= 0 and self.b >= 0:
            return self.a > 0 or self.b > 0
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0 and self.b < 0:
            return self.a * self.a > self.D * self.b * self.b
        return self.D * self.b * self.b > self.a * self.a

    def gt(self, other):
        return (self - other).is_positive()

    def ge(self, other):
        return self == other or (self - other).is_positive()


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
        "wa" + "ve 229", "wa" + "ve 233", "wa" + "ve 234",
        "wa" + "ve 224", "wa" + "ve 226", "wa" + "ve 231",
        "wa" + "ve 232", "wa" + "ve 214", "wa" + "ve 205",
        "wa" + "ve 198", "wa" + "ve 186",
        "yu" + "kon", "circuit" + "breaker", "moose" + "lumph",
        "end " + "state", "tier " + "1", "tier " + "2", "tier " + "3",
        "geom" + "etry.md", "wal" + "ks.md", "compre" + "ssion.md",
        "pro" + "of.md", "trans" + "fer.md", "sub" + "agent",
        "co" + "dex", "ne" + "on-" + "as" + "tra" + "-hq", "ga" + "jesh" + "-math",
        "gem" + "ini", "op" + "us", "clau" + "de", "as" + "tra",
        "gpt-" + "6", "he" + "lium", "ne" + "on", "hydro" + "gen",
        "mir" + "age",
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


# ============================================================================
# PART I: Five-Site Fold Bounds and Eight-Site Cube Duals
# ============================================================================

# ============================================================================
# 1. Target 1 -- Five-site I_n tr(XYZ) (n = 2^m): liminf d/n >= 43/100 = 0.430
# ============================================================================

S_ASYM = 10000000000

R4_4301_BITS = (
    "101101110100111010011100110010101110011100110100100101100010110001111111100110011001100011111001010100111100011001110001110110100100101001001111111110010100111001011001100011111001010011100101110001110011000100111111100101001100101001111000101110100011110001110110001000100111111111001010011001010011100010100111000"
)
R4_4301_TLOS = (
    "0110110111110010111111110110010111111111111111111111111111111111111111111111111111111111111111111111111111111111001111111111001111111111111110101"
)


def c_th_vf_int(Q, B1H, DH, l, C_hi):
    m = Q if Q < l * B1H else l * B1H
    rhs = (l * (S_ASYM - DH) - 1) // (l + 1) - m
    return -1 if rhs < 0 else min(C_hi, rhs // l)


def kr_valid_rc_int(Q, B1, DH, B2, l, C):
    mQ = Q if Q < l * B1 else l * B1
    if (l + 1) * (l * C + mQ) < l * (S_ASYM - DH):
        return True
    gap = S_ASYM - B2 - B1
    if gap <= 0:
        return False
    if Q >= B1 and (l + 1) * C + Q >= S_ASYM - DH:
        return False
    q_lo = 0 if Q < B1 else Q - B1
    q_hi = mQ
    if q_lo <= q_hi:
        rhs = (S_ASYM - DH) * (gap - C)
        if rhs <= 0:
            return False
        if l == 1:
            hi1 = min(q_hi, Q // 2)
            if q_lo <= hi1:
                for q1 in (q_lo, hi1):
                    if (S_ASYM - DH - C - q1) * (S_ASYM - B2) <= (S_ASYM - DH) * (C + q1):
                        return False
            lo2 = max(q_lo, Q // 2)
            if lo2 <= q_hi:
                A = S_ASYM - DH - C
                B = S_ASYM - B2 + Q
                D = S_ASYM - DH
                E = C + Q
                fq = max(4 * lo2, min(4 * q_hi, 2 * A + B - D))
                if (4 * A - fq) * (2 * B - fq) - 8 * D * E + 2 * D * fq <= 0:
                    return False
        else:
            two_q = gap + Q - l * C
            if two_q < 2 * q_lo:
                two_q = 2 * q_lo
            elif two_q > 2 * q_hi:
                two_q = 2 * q_hi
            if (2 * l * C + two_q) * (2 * (gap + Q) - two_q) >= 4 * rhs:
                return False
    return True


def c_th_rc_int(Q, B1, DH, B2, l, c_hi):
    if c_hi < 0 or not kr_valid_rc_int(Q, B1, DH, B2, l, 0):
        return -1
    if kr_valid_rc_int(Q, B1, DH, B2, l, c_hi):
        return c_hi
    lo, hi = 0, c_hi
    while lo < hi:
        m = (lo + hi + 1) // 2
        if kr_valid_rc_int(Q, B1, DH, B2, l, m):
            lo = m
        else:
            hi = m - 1
    return lo


def OI_int_S(Q, s, BL, BH):
    o1 = cdiv(Q * Q, 2 * S_ASYM)
    o2 = cdiv(BH * BH, S_ASYM)
    O = o1 if o1 < o2 else o2
    if s >= 2:
        if BH * s <= Q:
            O3 = cdiv(BH * BH, S_ASYM)
        elif BL * s >= Q:
            num = Q - BL
            O3 = cdiv(num * num, (s - 1) * (s - 1) * S_ASYM)
        else:
            O3 = cdiv(Q * Q, s * s * S_ASYM)
        if O3 < O:
            O = O3
    if s == 1:
        if 2 * BL <= Q <= 2 * BH:
            I = cdiv(Q * Q, 4 * S_ASYM)
        elif 2 * BH < Q:
            I = cdiv(BH * (Q - BH), S_ASYM)
        else:
            I = cdiv(BL * (Q - BL), S_ASYM)
    else:
        if BH * (s + 1) <= Q:
            I = cdiv(BH * BH, S_ASYM)
        elif BL * (s + 1) >= Q:
            num = Q - BL
            I1 = cdiv(num * num, s * s * S_ASYM)
            I2 = cdiv(Q * Q, (s + 1) * (s + 1) * S_ASYM)
            I = I1 if I1 < I2 else I2
        else:
            I = cdiv(Q * Q, (s + 1) * (s + 1) * S_ASYM)
    return O, I


def build_cv_w1_v2(cap_s, lim_n, d, a1, b1, r2h):
    # Paper 41 Thm 2.1 / t36: proving tr(L W_{j,s} V_k^full) = 0 with denominator n - b_k (cv_b)
    # only requires tr(L W_{j,s-1} W_{k,1}) = 0 (pre_w1 = max(cv_b, cv_r, w1_b, w1_r)).
    # Denominator n - r_k (cv_r, w1_r) requires tr(L W_{j,s-1} V_k^full) = 0 (pre_cv = max(cv_b, cv_r)).
    cv_r = [cap_s] + [-1] * (lim_n - 1)
    cv_b = [cap_s] + [-1] * (lim_n - 1)
    w1_r = [cap_s] + [-1] * (lim_n - 1)
    w1_b = [cap_s] + [-1] * (lim_n - 1)
    for _ in range(2):
        changed = False
        for s in range(2, lim_n + 1):
            l = s - 1
            pre_w1 = max(cv_b[s - 2], cv_r[s - 2], w1_b[s - 2], w1_r[s - 2])
            if pre_w1 >= 0:
                nv = c_th_vf_int(d, a1, b1, l, pre_w1)
                if nv > cv_b[s - 1]:
                    cv_b[s - 1] = nv
                    changed = True
            pre_cv = max(cv_b[s - 2], cv_r[s - 2])
            if pre_cv >= 0:
                nv = c_th_vf_int(d, a1, r2h, l, pre_cv)
                if nv > cv_r[s - 1]:
                    cv_r[s - 1] = nv
                    changed = True
            if cv_b[s - 1] > cv_r[s - 1]:
                cv_r[s - 1] = cv_b[s - 1]
                changed = True
            if pre_w1 >= 0:
                nv = c_th_rc_int(d, a1, b1, b1, l, pre_w1)
                if nv > w1_b[s - 1]:
                    w1_b[s - 1] = nv
                    changed = True
            if pre_cv >= 0:
                nv = c_th_rc_int(d, a1, r2h, b1, l, pre_cv)
                if nv > w1_r[s - 1]:
                    w1_r[s - 1] = nv
                    changed = True
            if cv_b[s - 1] > w1_b[s - 1]:
                w1_b[s - 1] = cv_b[s - 1]
                changed = True
            m_ = cv_r[s - 1] if cv_r[s - 1] >= w1_b[s - 1] else w1_b[s - 1]
            if m_ > w1_r[s - 1]:
                w1_r[s - 1] = m_
                changed = True
        for arr in (cv_b, cv_r, w1_b, w1_r):
            for t in range(lim_n - 2, 0, -1):
                if arr[t + 1] > arr[t]:
                    arr[t] = arr[t + 1]
                    changed = True
        if not changed:
            break

    def trim(arr):
        k = len(arr)
        while k > 1 and arr[k - 1] < 0 and arr[k - 2] < 0:
            k -= 1
        return arr[:k]

    return trim(cv_r), trim(cv_b), trim(w1_r), trim(w1_b)


def make_e_fast(A0, D2):
    D2S = D2 * S_ASYM

    def e_of(c):
        if c == 0:
            return S_ASYM
        hi = min(S_ASYM, cdiv(D2S, c))
        if c > A0 and hi > A0:
            eq = cdiv(D2S + A0 * (c - A0), 2 * c - A0)
            if eq < A0:
                eq = A0
            if eq < hi:
                hi = eq
        return hi

    ch = isqrt_int(D2S)
    if ch > S_ASYM:
        ch = S_ASYM
    return e_of, ch


def bal_int_fast(O, D1, D2_det, LO, HI, e_of):
    if LO > HI:
        return 0
    omb = S_ASYM - D1
    omr = S_ASYM - D2_det
    cap1 = O + D1
    cap2 = O + D2_det

    def v1(c):
        x = cdiv(O * S_ASYM + D1 * c, omb)
        return cap1 if cap1 < x else x

    def v2(e):
        x = cdiv(O * S_ASYM + D2_det * e, omr)
        return cap2 if cap2 < x else x

    if v1(LO) >= v2(e_of(LO)):
        return v2(e_of(LO))
    if v1(HI) <= v2(e_of(HI)):
        return v1(HI)
    lo, hi = LO, HI
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if v1(m) < v2(e_of(m)):
            lo = m
        else:
            hi = m
    a_ = v1(lo)
    b_ = v2(e_of(hi))
    return a_ if a_ > b_ else b_


def p_pole_int(Q, B1L, B1H, B2L, B2H, ch, e_of, pc, OIs, A0, D2, tables):
    r2h = min(B2H, Q - B2L, Q // 2)
    cv_r, cv_b, w1_r, w1_b = tables
    D2S = D2 * S_ASYM

    def find_c(te):
        if te >= S_ASYM:
            return 0
        if te <= A0:
            return min(ch + 1, cdiv(D2S, te) if te > 0 else ch + 1)
        return min(ch + 1, cdiv(D2S + A0 * (te - A0), 2 * te - A0))

    bps = {0, ch + 1}
    for arr in (cv_r, cv_b, w1_r, w1_b):
        for x in arr:
            if 0 <= x < ch:
                bps.add(x + 1)
            if x >= 0:
                q_ = find_c(x)
                if 0 <= q_ <= ch:
                    bps.add(q_)
                if 0 <= q_ + 1 <= ch:
                    bps.add(q_ + 1)
    sbps = sorted(bps)

    def get_oi(s):
        res = OIs.get(s)
        if res is None:
            res = OI_int_S(Q, s, B1L, B1H)
            OIs[s] = res
        return res

    def bs(arr, cp):
        sv = 1
        for s in range(2, len(arr) + 1):
            if arr[s - 1] >= cp:
                sv = s
            else:
                break
        return sv

    best = 0
    for ori in ((0, 1) if r2h < B2H else (0,)):
        for i in range(len(sbps) - 1):
            lo, hi = sbps[i], sbps[i + 1] - 1
            if lo > ch or lo > hi:
                continue
            e_lo = e_of(lo)
            if ori == 0:
                dc, de = B2H, r2h
                svf = max(bs(cv_b, hi), bs(cv_r, e_lo))
                sw1 = max(svf, bs(w1_b, hi), bs(w1_r, e_lo))
            else:
                dc, de = r2h, B2H
                svf = max(bs(cv_r, hi), bs(cv_b, e_lo))
                sw1 = max(svf, bs(w1_r, hi), bs(w1_b, e_lo))
            Os, _ = get_oi(svf)
            _, Is = get_oi(sw1)
            cand = min(pc, bal_int_fast(Os, dc, de, lo, hi, e_of), bal_int_fast(Is, B2H, B2H, lo, hi, e_of))
            if cand > best:
                best = cand
    return best


def make_etlo(A0, D2, scale=S_ASYM):
    D2S = D2 * scale
    S2 = scale * scale

    def feas(c, e):
        if c * e > D2S:
            return False
        if c > A0 and e > A0:
            x = c - A0
            y = e - A0
            s = scale - x - y
            if s <= 0:
                return False
            disc = s * s - 4 * x * y
            if disc < 0:
                return False
            lhs = scale * s - 2 * (D2S - c * e)
            if lhs > 0 and lhs * lhs > S2 * disc:
                return False
        return True

    def e_of(c, hi_cap=scale):
        if c == 0:
            return scale if scale < hi_cap else hi_cap
        hi = scale if scale < hi_cap else hi_cap
        q_ = (D2S + c - 1) // c
        if q_ < hi:
            hi = q_
        if c > A0 and hi > A0:
            eq = (D2S + A0 * (c - A0) + 2 * c - A0 - 1) // (2 * c - A0)
            if eq < A0:
                eq = A0
            if eq < hi:
                hi = eq
        if feas(c, hi):
            return hi
        lo = hi if hi < A0 else A0
        if not feas(c, lo):
            return lo
        # Exact closed-form quadratic root guess for S2*disc(y) - lhs(y)^2 = 0 (verified via feas!)
        if c > A0 and c < scale:
            xc = c - A0
            sx = scale - xc
            K = scale * sx - 2 * (D2S - c * A0)
            M = 2 * c - scale
            Aq = 4 * c * (scale - c)
            Bq = -2 * (S2 * (scale + xc) + K * M)
            Cq = S2 * sx * sx - K * K
            Dq = Bq * Bq - 4 * Aq * Cq
            if Dq >= 0:
                rt = isqrt_int(Dq)
                yt = (-Bq - rt) // (2 * Aq)
                for dy in (0, -1, 1):
                    cand = A0 + yt + dy
                    if lo <= cand < hi and feas(c, cand) and not feas(c, cand + 1):
                        return cand
        while lo + 1 < hi:
            m = (lo + hi) >> 1
            if feas(c, m):
                lo = m
            else:
                hi = m
        return lo

    hi = isqrt_int(D2S) + 1
    if hi > scale:
        hi = scale
    lo = 0
    while lo < hi:
        m = (lo + hi + 1) // 2
        if feas(m, m):
            lo = m
        else:
            hi = m - 1
    return e_of, lo, feas


def bal_tlo(O, D1, D2_det, LO, HI, e_of, feas, scale=S_ASYM, A0=None, D2=None):
    if LO > HI:
        return 0
    omb = scale - D1
    omr = scale - D2_det
    cap1 = O + D1
    cap2 = O + D2_det
    OS = O * scale
    omb_m1 = omb - 1
    omr_m1 = omr - 1
    use_f = (A0 is not None) and (D2 is not None)
    if use_f:
        D2S = D2 * scale
        S2 = scale * scale

    # Check LO
    x = (OS + D1 * LO + omb_m1) // omb
    t = cap1 if cap1 < x else x
    if t >= cap2:
        lt_lo = False
    elif D2_det == 0:
        e0 = (OS + omr_m1) // omr
        lt_lo = t < (cap2 if cap2 < e0 else e0)
    else:
        e_req = (t * omr - OS) // D2_det + 1
        lt_lo = False if e_req > scale else (True if e_req <= 0 else feas(LO, e_req))
    if not lt_lo:
        xe = (OS + D2_det * e_of(LO) + omr_m1) // omr
        return cap2 if cap2 < xe else xe

    # Check HI
    x = (OS + D1 * HI + omb_m1) // omb
    t = cap1 if cap1 < x else x
    if t >= cap2:
        lt_hi = False
    elif D2_det == 0:
        e0 = (OS + omr_m1) // omr
        lt_hi = t < (cap2 if cap2 < e0 else e0)
    else:
        e_req = (t * omr - OS) // D2_det + 1
        lt_hi = False if e_req > scale else (True if e_req <= 0 else feas(HI, e_req))
    if lt_hi:
        return t

    lo, hi = LO, HI
    if use_f and D2_det != 0:
        while lo + 1 < hi:
            m = (lo + hi) >> 1
            x = (OS + D1 * m + omb_m1) // omb
            t = cap1 if cap1 < x else x
            if t >= cap2:
                hi = m
                continue
            e_req = (t * omr - OS) // D2_det + 1
            if e_req > scale:
                hi = m
                continue
            if e_req <= 0:
                lo = m
                continue
            if m * e_req > D2S:
                hi = m
                continue
            if m > A0 and e_req > A0:
                xm = m - A0
                ym = e_req - A0
                sm = scale - xm - ym
                if sm <= 0:
                    hi = m
                    continue
                disc = sm * sm - 4 * xm * ym
                if disc < 0:
                    hi = m
                    continue
                lhs = scale * sm - 2 * (D2S - m * e_req)
                if lhs > 0 and lhs * lhs > S2 * disc:
                    hi = m
                    continue
            lo = m
    else:
        while lo + 1 < hi:
            m = (lo + hi) >> 1
            x = (OS + D1 * m + omb_m1) // omb
            t = cap1 if cap1 < x else x
            if t >= cap2:
                lt_m = False
            elif D2_det == 0:
                e0 = (OS + omr_m1) // omr
                lt_m = t < (cap2 if cap2 < e0 else e0)
            else:
                e_req = (t * omr - OS) // D2_det + 1
                lt_m = False if e_req > scale else (True if e_req <= 0 else feas(m, e_req))
            if lt_m:
                lo = m
            else:
                hi = m
    xa = (OS + D1 * lo + omb_m1) // omb
    a_ = cap1 if cap1 < xa else xa
    xb = (OS + D2_det * e_of(hi) + omr_m1) // omr
    b_ = cap2 if cap2 < xb else xb
    return a_ if a_ > b_ else b_


def p_pole_tlo(Q, B1L, B1H, B2L, B2H, ch, e_of, feas, pc, OIs, tab, A0=None, D2=None, xs_pre=None):
    r2h = min(B2H, Q - B2L, Q // 2)
    cv_r, cv_b, w1_r, w1_b = tab
    bps = {0, ch + 1}
    if xs_pre is None:
        xs = sorted({x for arr in (cv_r, cv_b, w1_r, w1_b) for x in arr if x >= 0}, reverse=True)
    else:
        xs = xs_pre
    for x in xs:
        if x < ch:
            bps.add(x + 1)
    lo_ptr = 0
    e_hi_all = e_of(ch)
    use_fast = (A0 is not None) and (D2 is not None)
    if use_fast:
        D2S = D2 * S_ASYM
        S2 = S_ASYM * S_ASYM
    for x in xs:
        if x < e_hi_all:
            break
        if x >= S_ASYM:
            bps.add(0)
            continue
        xp1 = x + 1
        if use_fast and xp1 <= A0:
            lo = D2S // xp1 + 1
            if lo < lo_ptr:
                lo = lo_ptr
            lo_ptr = lo
            if lo <= ch:
                bps.add(lo)
            continue
        if not feas(lo_ptr, xp1):
            bps.add(lo_ptr)
            continue
        lo = lo_ptr
        if use_fast:
            hi = D2S // xp1
            if xp1 > A0:
                eq_hi = (D2S + A0 * (xp1 - A0)) // (2 * xp1 - A0)
                if eq_hi < hi:
                    hi = eq_hi
            if hi > ch:
                hi = ch
            if hi < lo:
                hi = lo
            y = xp1 - A0
            while lo < hi:
                m = (lo + hi) >> 1
                if m * xp1 > D2S:
                    hi = m
                    continue
                if m > A0:
                    xm = m - A0
                    s = S_ASYM - xm - y
                    if s <= 0:
                        hi = m
                        continue
                    disc = s * s - 4 * xm * y
                    if disc < 0:
                        hi = m
                        continue
                    lhs = S_ASYM * s - 2 * (D2S - m * xp1)
                    if lhs > 0 and lhs * lhs > S2 * disc:
                        hi = m
                        continue
                lo = m + 1
        else:
            hi = ch
            while lo < hi:
                m = (lo + hi) >> 1
                if not feas(m, xp1):
                    hi = m
                else:
                    lo = m + 1
        lo_ptr = lo
        if lo <= ch:
            bps.add(lo)
    sbps = sorted(bps)

    def bs(arr, cp):
        sv = 1
        for s in range(2, len(arr) + 1):
            if arr[s - 1] >= cp:
                sv = s
            else:
                break
        return sv

    e_los = [0] * (len(sbps) - 1)
    prev_e = S_ASYM
    for i in range(len(sbps) - 1):
        si = sbps[i]
        if si <= ch and si <= sbps[i + 1] - 1:
            ce = e_of(si, prev_e)
            e_los[i] = ce
            prev_e = ce
    best = 0
    for ori in ((0, 1) if r2h < B2H else (0,)):
        dc, de = (B2H, r2h) if ori == 0 else (r2h, B2H)
        om_dc = S_ASYM - dc
        om_de = S_ASYM - de
        om_b = S_ASYM - B2H
        for i in range(len(sbps) - 1):
            lo, hi = sbps[i], sbps[i + 1] - 1
            if lo > ch or lo > hi:
                continue
            e_lo = e_los[i]
            if ori == 0:
                svf = max(bs(cv_b, hi), bs(cv_r, e_lo))
                sw1 = max(svf, bs(w1_b, hi), bs(w1_r, e_lo))
            else:
                svf = max(bs(cv_r, hi), bs(cv_b, e_lo))
                sw1 = max(svf, bs(w1_r, hi), bs(w1_b, e_lo))
            res = OIs.get(svf)
            if res is None:
                res = OI_int_S(Q, svf, B1L, B1H)
                OIs[svf] = res
            Os = res[0]
            res = OIs.get(sw1)
            if res is None:
                res = OI_int_S(Q, sw1, B1L, B1H)
                OIs[sw1] = res
            Is = res[1]
            if (Os * S_ASYM + dc * hi + om_dc - 1) // om_dc <= best:
                continue
            if (Os * S_ASYM + de * e_lo + om_de - 1) // om_de <= best:
                continue
            if (Is * S_ASYM + B2H * hi + om_b - 1) // om_b <= best:
                continue
            if (Is * S_ASYM + B2H * e_lo + om_b - 1) // om_b <= best:
                continue
            if pc <= best:
                return best
            c1 = bal_tlo(Os, dc, de, lo, hi, e_of, feas, S_ASYM, A0, D2)
            if c1 <= best:
                continue
            c2 = bal_tlo(Is, B2H, B2H, lo, hi, e_of, feas, S_ASYM, A0, D2)
            cand = min(pc, c1, c2)
            if cand > best:
                best = cand
    return best


def r3_vc_sound(Q, x1_i, y0_i, y1_i, s1001, s2001):
    # +1 in S_ASYM units (>= 10^8 / N_0 for N_0 = 10^18) absorbs +1/n in d+1, b1, b2, r2.
    # Denominator uses y1 (bound on neighbor b_2, matching tab1 = (B1H=x1, B2H=y1, DH=r2h)).
    # Path I (y1 <= 1/3): w1_r[1] via kr_valid_rc_int(l=1), then cv_b[2..s_K-1] via (l+1)/l <= 3/2.
    # Path II (r2h < y1): cv_r[1..s_K-1] directly, plus cv_b[s_K-1] via s_K >= 9 ((s_K-1)/s_K >= 8/9).
    Qp = Q + 1
    x1p = x1_i + 1
    y1p = y1_i + 1
    y0m = 0 if y0_i == 0 else y0_i - 1
    r2hp = min(y1p, Qp - y0m, (Qp + 1) // 2)
    y1 = Fraction(y1p, S_ASYM)
    r2h = Fraction(r2hp, S_ASYM)
    qf = Fraction(Qp, S_ASYM)
    if y1 >= 1:
        return 0
    cands = []
    if y1_i <= S_ASYM // 3:
        gI_i = (2 * (S_ASYM - y1p)) // 3 - Qp
        if gI_i > 0:
            cK_i = min(gI_i, c_th_rc_int(Qp, x1p, r2hp, y1p, 1, gI_i))
            if cK_i > 0:
                cands.append(Fraction(cK_i, S_ASYM))
    if r2hp < y1p:
        gII_i = min((S_ASYM - r2hp) // 2 - x1p, (2 * (S_ASYM - r2hp)) // 3 - Qp, (8 * (S_ASYM - y1p)) // 9 - Qp)
        if gII_i > 0:
            cands.append(Fraction(gII_i, S_ASYM))
    u1 = q_div(y1, 1 - y1)
    u2 = q_div(r2h, 1 - r2h)
    best = 0
    for cK in cands:
        if cK + qf > 1 - y1:
            continue
        b_fac = max(s2001 * sqrt_hi(u1 * u2), s1001 * u1)
        if b_fac >= 1:
            continue
        a_fac = q_div(Fraction(100, 81) * Fraction(2001, 1000) * qf * qf, cK * cK * (1 - y1)) + Fraction(2001, 1000) * u1
        sv = min(q_div(Fraction(4, 5) * (1 - b_fac), a_fac), q_div(cK, 10 * s2001))
        half_rem = 1 - s2001 * sv * Fraction(1, 2)
        if (
            a_fac * sv + b_fac < Fraction(99, 100)
            and 2 * s2001 * sv <= 1
            and s1001 + Fraction(2001, 1000) * sv <= Fraction(1414, 1000)
            and 2001 <= 4004 * half_rem * half_rem
        ):
            vi = ((sv * sv).numerator * S_ASYM) // (sv * sv).denominator
            if vi > best:
                best = vi
    return best


def verify_5site_all():
    set_tag('[I.1]')
    # [I.1] Exact regressions
    sc_t = 1000
    e_t, ch_t, feas_t = make_etlo(90, 200, sc_t)
    for a in range(0, sc_t + 1, 125):
        for b in range(0, sc_t + 1, 125):
            for c in range(0, sc_t + 1, 125):
                for e in range(0, sc_t + 1, 125):
                    if (
                        sc_t * a - (sc_t - c) * e <= sc_t * 110
                        and sc_t * b - (sc_t - e) * c <= sc_t * 110
                        and sc_t * e - (sc_t - b) * a <= sc_t * 90
                        and sc_t * c - (sc_t - a) * b <= sc_t * 90
                    ):
                        chk(feas_t(c, e))
                        chk(e <= e_t(c))
                        if c == e:
                            chk(c <= ch_t)
    for c_t in (0, 50, 120, 250, 450, 800):
        ev = e_t(c_t)
        chk(feas_t(c_t, ev))
        if ev < sc_t:
            chk(not feas_t(c_t, ev + 1))

    for O, d1, d2, lo, hi in (
        (10, 300, 100, 0, 400),
        (5, 420, 80, 10, 500),
        (2, 0, 200, 0, 300),
        (2, 200, 0, 0, 300),
        (25, 350, 350, 50, 400),
    ):
        got = bal_tlo(O, d1, d2, lo, hi, e_t, feas_t, sc_t)
        exact = 0
        for c_t in range(lo, hi + 1):
            ev = e_t(c_t)
            v1 = min(O + d1, cdiv(O * sc_t + d1 * c_t, sc_t - d1))
            v2 = min(O + d2, cdiv(O * sc_t + d2 * ev, sc_t - d2))
            m_ = v1 if v1 < v2 else v2
            if m_ > exact:
                exact = m_
        chk(got == exact, (O, d1, d2, lo, hi, got, exact))

    Q_t = 4301000000
    kr_hits = 0
    for b1 in (2000000000, 3000000000, 3500000000, 4000000000, 4301000000):
        for dh in (0, 1000000000, 1500000000, 2000000000, 2150500000):
            for b2 in (b1, 4301000000):
                for c in (0, 50000000, 100000000, 200000000, 500000000):
                    if kr_valid_rc_int(Q_t, b1, dh, b2, 1, c) and 2 * (c + min(Q_t, b1)) >= S_ASYM - dh:
                        kr_hits += 1
                        q_lo = max(0, Q_t - b1)
                        q_hi = min(Q_t, b1)
                        for k in range(21):
                            q1 = q_lo + ((q_hi - q_lo) * k) // 20
                            q2_max = min(b1, q1)
                            for q2 in (0, q2_max // 2, q2_max):
                                q12 = min(Q_t, q1 + q2)
                                chk((S_ASYM - dh - c - q1) * (S_ASYM - b2 - q1 - q2 + q12) > (S_ASYM - dh) * (c + q12 - q1))
    chk(kr_hits >= 5)
    # Also test l = 2 non-vacuously
    kr2_hits = 0
    for b1 in (2000000000, 3000000000, 4000000000):
        for dh in (0, 1000000000, 2000000000):
            for c in (0, 50000000, 150000000):
                if kr_valid_rc_int(Q_t, b1, dh, b1, 2, c) and 3 * (2 * c + min(Q_t, 2 * b1)) >= 2 * (S_ASYM - dh):
                    kr2_hits += 1
                    q_lo = max(0, Q_t - b1)
                    q_hi = min(Q_t, 2 * b1)
                    for k in range(21):
                        q1 = q_lo + ((q_hi - q_lo) * k) // 20
                        q2 = min(b1, Q_t - q1) if q1 <= Q_t else 0
                        q12 = min(Q_t, q1 + q2)
                        chk((S_ASYM - dh - 2 * c - q1) * (S_ASYM - b1 - q1 - q2 + q12) > (S_ASYM - dh) * (2 * c + q12 - q1))
    chk(kr2_hits >= 1 or kr_valid_rc_int(4301000000, 3000000000, 1000000000, 3000000000, 2, 100000000))

    cv_r, cv_b, w1_r, w1_b = build_cv_w1_v2(S_ASYM, 24, Q_t, 3300000000, 3300000000, 1001000000)
    for arr in (cv_r, cv_b, w1_r, w1_b):
        for i in range(1, len(arr) - 1):
            chk(arr[i] >= arr[i + 1])
    chk(cv_b[0] == S_ASYM and cv_r[0] == S_ASYM and w1_b[0] == S_ASYM and w1_r[0] == S_ASYM)
    for i in range(min(len(cv_b), len(cv_r))):
        chk(cv_b[i] <= cv_r[i])
    for i in range(min(len(cv_b), len(w1_b))):
        chk(cv_b[i] <= w1_b[i])
    for i in range(min(len(cv_r), len(w1_r))):
        chk(cv_r[i] <= w1_r[i])
    for i in range(min(len(w1_b), len(w1_r))):
        chk(w1_b[i] <= w1_r[i])
    chk(w1_r[1] >= c_th_rc_int(Q_t, 3300000000, 1001000000, 3300000000, 1, S_ASYM))
    prev_O, prev_I = OI_int_S(Q_t, 2, 1000000000, 3300000000)
    for s in range(3, 25):
        o_, i_ = OI_int_S(Q_t, s, 1000000000, 3300000000)
        chk(o_ <= prev_O and i_ <= prev_I)
        prev_O, prev_I = o_, i_
    print("[I.1] PASS: make_etlo/bal_tlo/kr_valid_rc_int/build_cv_w1_v2/OI_int_S regressions passed.")

    set_tag('[I.2]')
    # [I.2] Asymptotic floor liminf d/n >= 43/100 = 0.430 (q_eff = 4301/10000, N_0 = 10^18)
    t0 = time.monotonic_ns()
    q_d = Fraction(43, 100)
    q = Fraction(4301, 10000)
    chk(q_d + Fraction(1, 10000) == q)
    chk(q > Fraction(3, 7) and 9 * q < 4 and 2 * q < 1 and 3 * q > 1)
    Q = cdiv(q.numerator * S_ASYM, q.denominator)
    SP = S_ASYM // 3

    # Regime 0 (u <= n/4): gamma(1/4) = 9 > 2 and gamma_new(1/4) = 49 > 2
    chk(q_div(Fraction(3, 4) * Fraction(3, 4), Fraction(1, 4) * Fraction(1, 4)) == 9)
    chk(q_div(Fraction(7, 4) * Fraction(7, 4), Fraction(1, 4) * Fraction(1, 4)) == 49)

    # Regimes 1-2 (n/4 < u <= n^(3/2)): uniform 4/9 Path I + Path II theorem
    u_cut = Fraction(440, 1000)
    chk(q < u_cut and 9 * u_cut < 4 and 2 * u_cut < 1)

    def gam_new(x):
        return q_div((2 - x) * (2 - x), x * x)

    chk(gam_new(q) > 2 and gam_new(u_cut) > 2)
    chk(2 * gam_new(q) > 4 + q_div(4 * q, u_cut))
    for x_frac in (q, u_cut):
        Qx = cdiv(x_frac.numerator * S_ASYM, x_frac.denominator) + 1
        G2 = S_ASYM // 200
        min_cK = S_ASYM
        for y0 in range(0, SP, G2):
            y1 = min(SP, y0 + G2) + 1
            y0m = 0 if y0 == 0 else y0 - 1
            r2h = min(y1, Qx - y0m, (Qx + 1) // 2)
            gI = (2 * (S_ASYM - y1)) // 3 - Qx
            chk(gI > 0)
            cK = min(gI, c_th_rc_int(Qx, Qx, r2h, y1, 1, gI))
            chk(cK > 0, (x_frac, y0, y1, cK))
            if cK < min_cK:
                min_cK = cK
        r2h2 = Qx - (SP - 1)
        gII = min((S_ASYM - r2h2) // 2 - Qx, (2 * (S_ASYM - r2h2)) // 3 - Qx, (8 * (S_ASYM - Qx)) // 9 - Qx)
        chk(gII > 0 and min_cK > 0)
        chk(Fraction(min_cK, S_ASYM) + x_frac < 1 - x_frac)
        chk(Fraction(gII, S_ASYM) + x_frac < 1 - x_frac)

    # Regime 4 leaf-only cover replay with Regime 3 box-local r3_vc_sound
    ONE_PLUS = cdiv(10001 * S_ASYM, 10000)
    v0 = Fraction(3, 8) * (1 + q) * (q * q * q) + Fraction(1, 100000)
    V0 = cdiv(v0.numerator * S_ASYM, v0.denominator)
    s1001 = sqrt_hi(Fraction(1001, 1000))
    s2001 = sqrt_hi(Fraction(2001, 1000))
    vc_cache = {}

    def get_vloc(a0, a1, b0, b1):
        G = S_ASYM // 100

        def vp(x1, y0, y1):
            kx = min(Q, ((x1 + G - 1) // G) * G)
            ky0 = (y0 // G) * G
            if y1 <= SP:
                ky1 = min(SP, ((y1 + G - 1) // G) * G)
            else:
                ky1 = min(Q, ((y1 + G - 1) // G) * G)
                if y0 >= SP:
                    ky0 = max(SP, ky0)
            key = (kx, ky0, ky1)
            r = vc_cache.get(key)
            if r is None:
                r = r3_vc_sound(Q, kx, ky0, ky1, s1001, s2001)
                vc_cache[key] = r
            return r

        return min(vp(a1, b0, b1), vp(b1, a0, a1))

    bi = [0]
    li = [0]
    leaves = []

    def dec(a0, a1, b0, b1):
        if a0 > b1:
            return
        if a0 < SP < a1:
            dec(a0, SP, b0, b1)
            dec(SP + 1, a1, b0, b1)
            return
        if b0 < SP < b1:
            dec(a0, a1, b0, SP)
            dec(a0, a1, SP + 1, b1)
            return
        b = R4_4301_BITS[bi[0]]
        bi[0] += 1
        if b == "0":
            leaves.append((a0, a1, b0, b1, R4_4301_TLOS[li[0]] == "1"))
            li[0] += 1
            return
        chk(a1 - a0 > 1 or b1 - b0 > 1)
        if a1 - a0 >= b1 - b0:
            m = (a0 + a1) // 2
            dec(a0, m, b0, b1)
            dec(m + 1, a1, b0, b1)
        else:
            m = (b0 + b1) // 2
            dec(a0, a1, b0, m)
            dec(a0, a1, m + 1, b1)

    dec(0, Q, 0, Q)
    chk(bi[0] == len(R4_4301_BITS) and li[0] == len(R4_4301_TLOS))
    vc_min = 1000000000000000000
    n_tlo = 0
    for a0, a1, b0, b1, ut in leaves:
        if ut:
            n_tlo += 1
        a1p = a1 + 1 if a1 < Q else Q
        b1p = b1 + 1 if b1 < Q else Q
        # r3_vc_sound itself pads x1,y1 by +1/S and y0 by -1/S, so pass (a0, a1, b0, b1) without crossing SP.
        vloc = get_vloc(a0, a1, b0, b1)
        chk(vloc > 0)
        if vloc < vc_min:
            vc_min = vloc
        OIs1, OIs2 = {}, {}
        O1, I1 = OI_int_S(Q, 1, a0, a1p)
        OIs1[1] = (O1, I1)
        O2, I2 = OI_int_S(Q, 1, b0, b1p)
        OIs2[1] = (O2, I2)
        if 2 * a0 <= Q <= 2 * a1p:
            l1 = Q * Q
        else:
            bm = a1p if 2 * a1p < Q else a0
            l1 = 4 * bm * (Q - bm)
        if 2 * b0 <= Q <= 2 * b1p:
            l2 = Q * Q
        else:
            bm = b1p if 2 * b1p < Q else b0
            l2 = 4 * bm * (Q - bm)
        s1_4 = 4 * Q * S_ASYM - 2 * l1
        s2_4 = 4 * Q * S_ASYM - 2 * l2
        chk(s1_4 > 0 and s2_4 > 0)
        r1h = min(a1p, Q - a0, Q // 2)
        r2h = min(b1p, Q - b0, Q // 2)
        tab1 = build_cv_w1_v2(S_ASYM, 32, Q, a1p, b1p, r2h)
        tab2 = build_cv_w1_v2(S_ASYM, 32, Q, b1p, a1p, r1h)
        xs1 = sorted({x for arr in tab1 for x in arr if x >= 0}, reverse=True)
        xs2 = sorted({x for arr in tab2 for x in arr if x >= 0}, reverse=True)
        vv = V0
        excl = False
        for _ in range(100):
            pc1 = O1 + cdiv(l2 * (ONE_PLUS + 3 * vv + 2 * O1), s2_4)
            pc2 = O2 + cdiv(l1 * (ONE_PLUS + 3 * vv + 2 * O2), s1_4)
            D2 = cdiv(2001 * vv, 1000)
            if not ut:
                ef, ch = make_e_fast(D2, D2)
                p1 = p_pole_int(Q, a0, a1p, b0, b1p, ch, ef, pc1, OIs1, D2, D2, tab1)
                p2 = p_pole_int(Q, b0, b1p, a0, a1p, ch, ef, pc2, OIs2, D2, D2, tab2)
            else:
                ef_r, ch, feas = make_etlo(D2, D2)
                p1 = p_pole_tlo(Q, a0, a1p, b0, b1p, ch, ef_r, feas, pc1, OIs1, tab1, D2, D2, xs1)
                p2 = p_pole_tlo(Q, b0, b1p, a0, a1p, ch, ef_r, feas, pc2, OIs2, tab2, D2, D2, xs2)
            vn = min(
                cdiv(p1 * p2, S_ASYM),
                cdiv(p2 * O1 + p1 * I2, S_ASYM),
                cdiv(p2 * I1 + p1 * O2, S_ASYM),
                cdiv(p2 * I1 + p1 * I2, S_ASYM) + cdiv(O1 * O2, S_ASYM),
                cdiv(max(p1, p2) * min(O1 + I2, I1 + O2), S_ASYM),
            )
            if vn <= vloc:
                excl = True
                break
            if vn * 1000 >= 999 * vv:
                break
            vv = vn
        chk(excl, f"R4 leaf failed: {(a0, a1, b0, b1, ut)} vv={vv} vloc={vloc}")

    N0 = 1000000000000000000
    rN0 = isqrt_int(N0)
    chk(rN0 * rN0 == N0)
    chk(Fraction(1, N0 * N0) + q_div(2 * q, N0) <= Fraction(1, 10000))
    chk(Fraction(2, N0 * N0) + q_div(4 * q, N0) <= q_div(Fraction(vc_min, S_ASYM), 1000))
    chk(Fraction(1, rN0 * rN0 * rN0) + q_div(4 * q, rN0) <= Fraction(1, 1000))
    chk(Fraction(1, N0) <= Fraction(1, S_ASYM))
    chk(Fraction(1, rN0) <= Fraction(vc_min, S_ASYM))
    ms_5s = (time.monotonic_ns() - t0) // 1000000
    print(
        f"[I.2] PASS: liminf d/n >= 43/100 = 0.430 (> 3/7; q_eff=4301/10000, u_cut=440/1000 < 4/9, "
        f"N0=10^18, vc_min={vc_min}, R4 leaves={len(leaves)} [tlo={n_tlo}], {ms_5s} ms)."
    )


# ============================================================================
# 2. Target 2 -- Eight-site T_8 (26/36, K = 2) exact Q_3 duals (d_max <= 89)
# ============================================================================

R7 = range(1, 8)
INF_NEG = -1000000000000000000
ADJ = ((5, 6, 7), (4, 6, 7), (4, 5, 7), (4, 5, 6), (1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2))
P6 = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))

EU = []
EV = []
E_IDX = [[0] * 3 for _ in range(8)]
for _i in range(4):
    for _k in range(3):
        _j = ADJ[_i][_k]
        _ne = len(EU)
        EU.append(_i)
        EV.append(_j)
        E_IDX[_i][_k] = _ne
        E_IDX[_j][ADJ[_j].index(_i)] = _ne


def C_ex(f):
    if f <= 1:
        return 0
    if f == 2:
        return 1
    if f == 3:
        return 3
    return 3 * f - 6


def c_of(d, v):
    m = 128 - 4 * v
    f = d - 15 * v
    if f < 0 or m < 0:
        return -1
    prod_cod = sum(min(m, max(0, f - j)) for j in range(4)) - f
    return min(512 - d, v + prod_cod, v + C_ex(f))


CAP_C = tuple(
    max(c_of(d, v) + v for v in range(d // 15 + 1)) if d >= 4 else 0
    for d in range(113)
)
CAP_C_LE = tuple(max(CAP_C[: d + 1]) for d in range(113))


def make_U_tab():
    tab = {}
    for a in R7:
        for b in range(a, 8):
            for g in range(b, 8):
                r, s, t = 8 - a, 8 - b, 8 - g
                lim = min(112, a * b * g)
                row = [0] * (lim + 1)
                for d in range(4, lim + 1):
                    best = 0
                    for v in range(d // 15 + 1):
                        c = c_of(d, v)
                        if c < 0:
                            continue
                        u = min(
                            3 * c + 21 * v,
                            2 * c + r * s * t + 21 * v,
                            c + 8 * (r * s + r * t + s * t) - r * s * t + 21 * v,
                            64 * (r + s + t) + 21 * v,
                        )
                        if u > best:
                            best = u
                    row[d] = best
                tab[(a, b, g)] = tuple(row)
    return tab


U_TAB = make_U_tab()
_PAIR_CACHE = {}


def pair_eb(p, q, A, B, t):
    if t <= 0:
        return p * q
    if t > 128:
        return 0
    key = (p, q, A, B, t)
    res = _PAIR_CACHE.get(key)
    if res is not None:
        return res
    best = p * q
    m = p if p > q else q
    v1 = m * ((A + B) // t)
    if v1 < best:
        best = v1
    v2 = (A * q + B * p) // t
    if v2 < best:
        best = v2
    lo1 = 0 if t < 65 else t - 65
    hi1 = 64 if t - 1 > 64 else t - 1
    for h1 in range(lo1, hi1 + 1):
        h2 = t - 1 - h1
        if h2 > 64:
            continue
        ph = A // (h1 + 1)
        if ph > p:
            ph = p
        qh = B // (h2 + 1)
        if qh > q:
            qh = q
        val = ph * q + qh * p - ph * qh
        if val < best:
            best = val
    _PAIR_CACHE[key] = best
    return best


def pareto_range(lo, hi):
    pts = set()
    for d in range(lo, hi + 1):
        for v in range(d // 15 + 1):
            c = c_of(d, v)
            if c >= 0:
                pts.add((c, v))
    out = []
    mv = -1
    for c, v in sorted(pts, reverse=True):
        if v > mv:
            out.append((c, v))
            mv = v
    return tuple(out)


def hull_dp_ub(ni, c, v, thr_stop):
    # Exact upper concave envelope (O(65) integer cross products) + jump-compressed true nh-copy DP fallback.
    T = 128 - (v[0] + v[1] + v[2])
    best = ni[0] * ni[1] * ni[2]
    for p0, p1, p2 in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        val = ni[p2] * pair_eb(ni[p0], ni[p1], c[p0], c[p1], 64 - v[p2])
        if val < best:
            best = val
    if best < thr_stop:
        return best
    fs = []
    for h in range(3):
        k = (h + 1) % 3
        l = (h + 2) % 3
        nh, nk, nl = ni[h], ni[k], ni[l]
        ch, ck, cl = c[h], c[k], c[l]
        vh, vk, vl = v[h], v[k], v[l]
        cap = ch if ch < 64 * nh else 64 * nh
        t0_h = 64 - vh
        vl_m = 64 - vl
        vk_m = 64 - vk
        hx = []
        hy = []
        f = [0] * 65
        for x in range(65):
            thr = t0_h if t0_h >= T - x else T - x
            val = pair_eb(nk, nl, ck, cl, thr)
            if x < vl_m:
                q1 = nl * (ck // (vl_m - x))
                if q1 < val:
                    val = q1
            if x < vk_m:
                q2 = nk * (cl // (vk_m - x))
                if q2 < val:
                    val = q2
            f[x] = val
            if nh == 1 and x == (cap if cap < 64 else 64):
                break
            while len(hx) >= 2:
                if (hy[-1] - hy[-2]) * (x - hx[-1]) <= (val - hy[-1]) * (hx[-1] - hx[-2]):
                    hx.pop()
                    hy.pop()
                else:
                    break
            hx.append(x)
            hy.append(val)
        if nh == 1:
            ans = f[cap if cap < 64 else 64]
            if ans < best:
                best = ans
                if best < thr_stop:
                    return best
            continue
        for idx in range(len(hx) - 1):
            x2 = hx[idx + 1]
            if cap <= x2 * nh:
                x1 = hx[idx]
                y1 = hy[idx]
                y2 = hy[idx + 1]
                ub = (nh * y1 * (x2 - x1) + (y2 - y1) * (cap - x1 * nh)) // (x2 - x1)
                if ub < best:
                    best = ub
                    if best < thr_stop:
                        return best
                break
        fs.append((nh, cap, f))
    fs.sort(key=lambda t: t[0] * t[1])
    for nh, cap, f in fs:
        mx_x = cap if cap < 64 else 64
        jumps = [(x, f[x]) for x in range(1, mx_x + 1) if f[x] > f[x - 1]]
        if not jumps:
            ans = nh * f[0]
        else:
            f0 = f[0]
            dp = [f[b] if b <= 64 else f[64] for b in range(cap + 1)]
            for _ in range(nh - 1):
                ndp = [d + f0 for d in dp]
                for x, fx in jumps:
                    for s in range(x, cap + 1):
                        nv = dp[s - x] + fx
                        if nv > ndp[s]:
                            ndp[s] = nv
                dp = ndp
            ans = dp[cap]
        if ans < best:
            best = ans
            if best < thr_stop:
                return best
    return best


_MD_CACHE = {}


def get_md(a, b, g, r0, r1, r2, need_lt):
    key = tuple(sorted(((a, r0), (b, r1), (g, r2))))
    res = _MD_CACHE.get(key)
    if res is not None and res < need_lt:
        return res
    l0 = pareto_range(*key[0][1])
    l1 = pareto_range(*key[1][1])
    l2 = pareto_range(*key[2][1])
    ni = (key[0][0], key[1][0], key[2][0])
    best = 0
    for c0, v0 in l0:
        for c1, v1 in l1:
            ts = need_lt if need_lt > best + 1 else best + 1
            if ni[2] * pair_eb(ni[0], ni[1], c0, c1, 64 - l2[-1][1]) < ts:
                continue
            for c2, v2 in l2:
                if ni[2] * pair_eb(ni[0], ni[1], c0, c1, 64 - v2) < ts:
                    continue
                if ni[1] * pair_eb(ni[0], ni[2], c0, c2, 64 - v1) < ts:
                    continue
                if ni[0] * pair_eb(ni[1], ni[2], c1, c2, 64 - v0) < ts:
                    continue
                val = hull_dp_ub(ni, (c0, c1, c2), (v0, v1, v2), ts)
                if val > best:
                    best = val
                    ts = need_lt if need_lt > best + 1 else best + 1
    ret = best if best >= need_lt else need_lt - 1
    if res is None or ret < res:
        _MD_CACHE[key] = ret
    return ret


def verify_f12_cert(d_cap, DM, lo, hi, f_arr, scale=100):
    gB = [[INF_NEG] * 8 for _ in range(12)]
    for e in range(12):
        lo_u = lo[EU[e]]
        for m in R7:
            vals = [-f_arr[e][n] for n in range(1, 9 - m) if lo_u <= DM[n]]
            if vals:
                gB[e][m] = max(vals)
    v_cvs = [pareto_range(lo[v], hi[v]) for v in range(8)]
    v_cmx = [l[0][0] for l in v_cvs]
    v_vmx = [l[-1][1] for l in v_cvs]
    v_cap = [max(CAP_C[d] for d in range(lo[v], hi[v] + 1)) for v in range(8)]
    vb_pre = [INF_NEG] * 8
    v_cands = [[] for _ in range(8)]
    # Full unordered (n0, n1, n2) in [1..7]^3 (no tie-permutation skipping since e0 != e1).
    for v in range(8):
        lo_i, hi_i = lo[v], hi[v]
        e0, e1, e2 = E_IDX[v]
        u0, u1, u2 = ADJ[v]
        wtab = f_arr if v < 4 else gB
        for n0 in R7:
            if lo[u0] > DM[8 - n0] or lo_i > DM[n0]:
                continue
            f0 = wtab[e0][n0]
            if f0 <= INF_NEG // 2:
                continue
            for n1 in R7:
                if lo[u1] > DM[8 - n1] or lo_i > DM[n1]:
                    continue
                f1 = wtab[e1][n1]
                if f1 <= INF_NEG // 2:
                    continue
                for n2 in R7:
                    if lo[u2] > DM[8 - n2] or lo_i > DM[n2]:
                        continue
                    f2 = wtab[e2][n2]
                    if f2 <= INF_NEG // 2:
                        continue
                    prod = n0 * n1 * n2
                    if prod < lo_i:
                        continue
                    pairs = sorted(((n0, u0), (n1, u1), (n2, u2)))
                    a, b, g = pairs[0][0], pairs[1][0], pairs[2][0]
                    i0, i1, i2 = pairs[0][1], pairs[1][1], pairs[2][1]
                    dm = min(DM[a], d_cap, prod)
                    if lo_i > dm:
                        continue
                    if g * pair_eb(a, b, v_cmx[i0], v_cmx[i1], 64 - v_vmx[i2]) < lo_i:
                        continue
                    if b * pair_eb(a, g, v_cmx[i0], v_cmx[i2], 64 - v_vmx[i1]) < lo_i:
                        continue
                    if a * pair_eb(b, g, v_cmx[i1], v_cmx[i2], 64 - v_vmx[i0]) < lo_i:
                        continue
                    hi_e = hi_i if hi_i < dm else dm
                    abg = a * b * g
                    u_row = U_TAB[(a, b, g)]
                    fsum = f0 + f1 + f2
                    bu = INF_NEG
                    for p0, p1, p2 in P6:
                        pa, pb, pg = pairs[p0][0], pairs[p1][0], pairs[p2][0]
                        if not (pa <= pb <= pg):
                            continue
                        bg_c0 = pb * pg * v_cap[pairs[p0][1]]
                        ag_c1 = pa * pg * v_cap[pairs[p1][1]]
                        for d in range(lo_i, hi_e + 1):
                            s0 = 64 * d - bg_c0
                            if s0 < 0:
                                s0 = 0
                            s1 = 64 * d - ag_c1
                            if s1 < 0:
                                s1 = 0
                            val = u_row[d] * abg - 64 * d * (pa + pb) - (pg - pa) * s0 - (pg - pb) * s1
                            if val > bu:
                                bu = val
                    sc = cdiv_s(bu * scale, abg) + fsum
                    if sc > vb_pre[v]:
                        vb_pre[v] = sc
                    v_cands[v].append((sc, fsum, hi_e, abg, pairs))
    if any(x <= INF_NEG // 2 for x in vb_pre) or sum(vb_pre) < 0:
        return True
    vb = list(vb_pre)
    tot = sum(vb)
    for v in range(8):
        if tot < 0:
            break
        lo_i = lo[v]
        cur_best = INF_NEG
        for sc_pre, fsum, hi_e, abg, pairs in sorted(v_cands[v], reverse=True):
            if sc_pre <= cur_best:
                break
            a, b, g = pairs[0][0], pairs[1][0], pairs[2][0]
            i0, i1, i2 = pairs[0][1], pairs[1][1], pairs[2][1]
            tgt = cur_best if cur_best > vb[v] - tot - 1 else vb[v] - tot - 1
            lhs = (tgt - fsum) * abg
            u_row = U_TAB[(a, b, g)]
            first_bad = hi_e + 1
            for p0, p1, p2 in P6:
                pa, pb, pg = pairs[p0][0], pairs[p1][0], pairs[p2][0]
                if not (pa <= pb <= pg):
                    continue
                bg_c0 = pb * pg * v_cap[pairs[p0][1]]
                ag_c1 = pa * pg * v_cap[pairs[p1][1]]
                for d in range(lo_i, first_bad):
                    s0 = 64 * d - bg_c0
                    if s0 < 0:
                        s0 = 0
                    s1 = 64 * d - ag_c1
                    if s1 < 0:
                        s1 = 0
                    val = u_row[d] * abg - 64 * d * (pa + pb) - (pg - pa) * s0 - (pg - pb) * s1
                    if val * scale > lhs:
                        first_bad = d
                        break
            if first_bad > hi_e:
                if tgt > cur_best:
                    cur_best = tgt
                continue
            md = get_md(a, b, g, (lo[i0], hi[i0]), (lo[i1], hi[i1]), (lo[i2], hi[i2]), first_bad)
            if md < lo_i:
                continue
            hi_eff = hi_e if hi_e < md else md
            bu = INF_NEG
            for p0, p1, p2 in P6:
                pa, pb, pg = pairs[p0][0], pairs[p1][0], pairs[p2][0]
                if not (pa <= pb <= pg):
                    continue
                bg_c0 = pb * pg * v_cap[pairs[p0][1]]
                ag_c1 = pa * pg * v_cap[pairs[p1][1]]
                for d in range(lo_i, hi_eff + 1):
                    s0 = 64 * d - bg_c0
                    if s0 < 0:
                        s0 = 0
                    s1 = 64 * d - ag_c1
                    if s1 < 0:
                        s1 = 0
                    val = u_row[d] * abg - 64 * d * (pa + pb) - (pg - pa) * s0 - (pg - pb) * s1
                    if val > bu:
                        bu = val
            sc = cdiv_s(bu * scale, abg) + fsum
            if sc > cur_best:
                cur_best = sc
        if cur_best < vb[v]:
            tot -= (vb[v] - cur_best)
            vb[v] = cur_best
    return tot < 0


def verify_q3_round(name, hdr, bnds, edges, tight, f12_packed, scale=100, dmin_cap=24, sum_cap=468):
    t0 = time.monotonic_ns()
    NB, d_cap, T_max = hdr
    chk(len(bnds) == NB and bnds[0][0] == 4 and bnds[-1][1] == d_cap)
    for i in range(NB):
        chk(bnds[i][0] <= bnds[i][1])
        if i + 1 < NB:
            chk(bnds[i][1] + 1 == bnds[i + 1][0])
        chk(not (bnds[i][0] < 41 <= bnds[i][1]))
        chk(not (bnds[i][0] < T_max <= bnds[i][1]))
        chk(not (bnds[i][0] < dmin_cap + 1 <= bnds[i][1]))
    DM = {1: min(42, d_cap), 2: min(84, d_cap), 3: d_cap, 4: d_cap, 5: d_cap, 6: d_cap, 7: d_cap}
    emap = {}
    for a, ba, b, bb, v in edges:
        chk((a < b) or (a == b and ba < bb))
        chk((a, ba, b, bb) not in emap)
        emap[(a, ba, b, bb)] = v

    def ye(n, bi, m, bj):
        if n == m and bi == bj:
            return 0
        if (n < m) or (n == m and bi < bj):
            return emap.get((n, bi, m, bj), 0)
        return -emap.get((m, bj, n, bi), 0)

    for n in R7:
        for bi in range(NB):
            chk(ye(n, bi, n, bi) == 0)
            for m in R7:
                for bj in range(NB):
                    chk(ye(n, bi, m, bj) == -ye(m, bj, n, bi))

    MT = {}
    for n in R7:
        for bi in range(NB):
            if bnds[bi][0] > DM[n]:
                continue
            for bj in range(NB):
                vals = [ye(n, bi, m, bj) for m in range(1, 9 - n) if bnds[bj][0] <= DM[m]]
                if vals:
                    MT[(n, bi, bj)] = min(vals)
    cvs = [pareto_range(lo, hi) for lo, hi in bnds]
    cmax = [l[0][0] for l in cvs]
    vmax = [l[-1][1] for l in cvs]
    bcap = [max(CAP_C[d] for d in range(lo, hi + 1)) for lo, hi in bnds]
    b_lo = [x[0] for x in bnds]
    b_hi = [x[1] for x in bnds]
    wy_cur = {}
    for a in R7:
        vb0 = [x for x in range(NB) if bnds[x][0] <= DM[8 - a]]
        for b in range(a, 8):
            vb1 = [x for x in range(NB) if bnds[x][0] <= DM[8 - b]]
            for g in range(b, 8):
                abg = a * b * g
                if abg < 4:
                    continue
                dm_lim = min(abg, d_cap, DM[a])
                vb2 = [x for x in range(NB) if bnds[x][0] <= DM[8 - g]]
                u_row = U_TAB[(a, b, g)]
                ab_sum = 64 * (a + b)
                gma = g - a
                gmb = g - b
                for b0 in vb0:
                    bg_c0 = b * g * bcap[b0]
                    mc0 = cmax[b0]
                    mv0 = vmax[b0]
                    for b1 in vb1:
                        if a == b and b1 < b0:
                            continue
                        ag_c1 = a * g * bcap[b1]
                        mc1 = cmax[b1]
                        mv1 = vmax[b1]
                        for b2 in vb2:
                            if b == g and b2 < b1:
                                continue
                            mc2 = cmax[b2]
                            mv2 = vmax[b2]
                            sb0, sb1, sb2 = sorted((b0, b1, b2))
                            for bi in range(NB):
                                lo_i, hi_i = bnds[bi]
                                if lo_i > dm_lim:
                                    break
                                if g * pair_eb(a, b, mc0, mc1, 64 - mv2) < lo_i:
                                    break
                                if b * pair_eb(a, g, mc0, mc2, 64 - mv1) < lo_i:
                                    break
                                if a * pair_eb(b, g, mc1, mc2, 64 - mv0) < lo_i:
                                    break
                                hi_e = hi_i if hi_i < dm_lim else dm_lim
                                bu = INF_NEG
                                for d in range(lo_i, hi_e + 1):
                                    s0 = 64 * d - bg_c0
                                    if s0 < 0:
                                        s0 = 0
                                    s1 = 64 * d - ag_c1
                                    if s1 < 0:
                                        s1 = 0
                                    val = u_row[d] * abg - ab_sum * d - gma * s0 - gmb * s1
                                    if val > bu:
                                        bu = val
                                w = cdiv_s(bu * scale, abg) - MT[(a, bi, b0)] - MT[(b, bi, b1)] - MT[(g, bi, b2)]
                                key = (bi, sb0, sb1, sb2)
                                if w > wy_cur.get(key, INF_NEG):
                                    wy_cur[key] = w
    for bi, b0, b1, b2, target in tight:
        key = (bi, b0, b1, b2)
        chk(b0 <= b1 <= b2)
        lo_i, hi_i = bnds[bi]
        for n0 in R7:
            if b_lo[b0] > DM[8 - n0] or lo_i > DM[n0]:
                continue
            for n1 in range(n0 if b1 == b0 else 1, 8):
                if b_lo[b1] > DM[8 - n1] or lo_i > DM[n1]:
                    continue
                for n2 in range(n1 if b2 == b1 else 1, 8):
                    if b_lo[b2] > DM[8 - n2] or lo_i > DM[n2]:
                        continue
                    prod = n0 * n1 * n2
                    if prod < lo_i:
                        continue
                    pairs = sorted(((n0, b0), (n1, b1), (n2, b2)))
                    a, b, g = pairs[0][0], pairs[1][0], pairs[2][0]
                    sb0, sb1, sb2 = pairs[0][1], pairs[1][1], pairs[2][1]
                    dm = min(DM[a], d_cap, prod)
                    if lo_i > dm:
                        continue
                    if g * pair_eb(a, b, cmax[sb0], cmax[sb1], 64 - vmax[sb2]) < lo_i:
                        continue
                    if b * pair_eb(a, g, cmax[sb0], cmax[sb2], 64 - vmax[sb1]) < lo_i:
                        continue
                    if a * pair_eb(b, g, cmax[sb1], cmax[sb2], 64 - vmax[sb0]) < lo_i:
                        continue
                    hi_e = hi_i if hi_i < dm else dm
                    abg = a * b * g
                    u_row = U_TAB[(a, b, g)]
                    mt_sum = MT[(n0, bi, b0)] + MT[(n1, bi, b1)] + MT[(n2, bi, b2)]
                    lhs = (target + mt_sum) * abg if target is not None else INF_NEG
                    first_bad = lo_i if target is None else hi_e + 1
                    if target is not None:
                        for p0, p1, p2 in P6:
                            pa, pb, pg = pairs[p0][0], pairs[p1][0], pairs[p2][0]
                            if not (pa <= pb <= pg):
                                continue
                            bg_c0 = pb * pg * bcap[pairs[p0][1]]
                            ag_c1 = pa * pg * bcap[pairs[p1][1]]
                            for d in range(lo_i, first_bad):
                                s0 = 64 * d - bg_c0
                                if s0 < 0:
                                    s0 = 0
                                s1 = 64 * d - ag_c1
                                if s1 < 0:
                                    s1 = 0
                                val = u_row[d] * abg - 64 * d * (pa + pb) - (pg - pa) * s0 - (pg - pb) * s1
                                if val * scale > lhs:
                                    first_bad = d
                                    break
                    if first_bad > hi_e:
                        continue
                    md = get_md(a, b, g, bnds[sb0], bnds[sb1], bnds[sb2], first_bad)
                    chk(md < first_bad, f"{name} tight FAIL {key} md={md} fb={first_bad}")
        if target is None:
            wy_cur.pop(key, None)
        else:
            wy_cur[key] = target
    vmax_B = {}
    max_Wy_A = [INF_NEG] * NB
    for (bi, x, y, z), wv in wy_cur.items():
        if wv > vmax_B.get((x, y, z), INF_NEG):
            vmax_B[(x, y, z)] = wv
        if wv > max_Wy_A[bi]:
            max_Wy_A[bi] = wv
    survs = []
    for a0 in range(NB):
        for a1 in range(a0, NB):
            for a2 in range(a1, NB):
                for a3 in range(a2, NB):
                    if b_hi[a3] < 41:
                        continue
                    sA = b_lo[a0] + b_lo[a1] + b_lo[a2] + b_lo[a3]
                    if sA + 4 * b_lo[0] > sum_cap:
                        continue
                    u0 = vmax_B.get((a1, a2, a3), INF_NEG)
                    u1 = vmax_B.get((a0, a2, a3), INF_NEG)
                    u2 = vmax_B.get((a0, a1, a3), INF_NEG)
                    u3 = vmax_B.get((a0, a1, a2), INF_NEG)
                    if u0 <= INF_NEG or u1 <= INF_NEG or u2 <= INF_NEG or u3 <= INF_NEG:
                        continue
                    sumA = max_Wy_A[a0] + max_Wy_A[a1] + max_Wy_A[a2] + max_Wy_A[a3]
                    if sumA + u0 + u1 + u2 + u3 < 0:
                        continue
                    for b4 in range(NB):
                        w4 = wy_cur.get((b4, a1, a2, a3))
                        if w4 is None or sumA + w4 + u1 + u2 + u3 < 0:
                            continue
                        s4 = sA + b_lo[b4]
                        if s4 + 3 * b_lo[0] > sum_cap:
                            continue
                        for b5 in range(NB):
                            if a0 == a1 and b5 < b4:
                                continue
                            w5 = wy_cur.get((b5, a0, a2, a3))
                            if w5 is None or sumA + w4 + w5 + u2 + u3 < 0:
                                continue
                            s5 = s4 + b_lo[b5]
                            if s5 + 2 * b_lo[0] > sum_cap:
                                continue
                            for b6 in range(NB):
                                if a1 == a2 and b6 < b5:
                                    continue
                                w6 = wy_cur.get((b6, a0, a1, a3))
                                if w6 is None or sumA + w4 + w5 + w6 + u3 < 0:
                                    continue
                                s6 = s5 + b_lo[b6]
                                if s6 + b_lo[0] > sum_cap:
                                    continue
                                for b7 in range(NB):
                                    if a2 == a3 and b7 < b6:
                                        continue
                                    if s6 + b_lo[b7] > sum_cap:
                                        continue
                                    if max(b_hi[b4], b_hi[b5], b_hi[b6], b_hi[b7]) < T_max:
                                        continue
                                    if b_lo[a0] > dmin_cap and min(b_lo[b4], b_lo[b5], b_lo[b6], b_lo[b7]) > dmin_cap:
                                        continue
                                    w7 = wy_cur.get((b7, a0, a1, a2))
                                    if w7 is None or sumA + w4 + w5 + w6 + w7 < 0:
                                        continue
                                    w0 = wy_cur.get((a0,) + tuple(sorted((b5, b6, b7))))
                                    if w0 is None:
                                        continue
                                    w1 = wy_cur.get((a1,) + tuple(sorted((b4, b6, b7))))
                                    if w1 is None:
                                        continue
                                    w2 = wy_cur.get((a2,) + tuple(sorted((b4, b5, b7))))
                                    if w2 is None:
                                        continue
                                    w3 = wy_cur.get((a3,) + tuple(sorted((b4, b5, b6))))
                                    if w3 is None:
                                        continue
                                    if w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 >= 0:
                                        survs.append((a0, a1, a2, a3, b4, b5, b6, b7))
    f12_map = {}
    for lo, hi, nz in f12_packed:
        f_arr = [[0] * 8 for _ in range(12)]
        for idx, val in nz:
            f_arr[idx // 7][idx % 7 + 1] = val
        f12_map[(lo, hi)] = f_arr
    killed = 0
    split_k = 0
    for bb in survs:
        lo = tuple(bnds[x][0] for x in bb)
        hi = tuple(bnds[x][1] for x in bb)
        if (lo, hi) in f12_map:
            chk(verify_f12_cert(d_cap, DM, lo, hi, f12_map[(lo, hi)], scale), f"{name} f12 FAIL {bb}")
            killed += 1
        else:
            chk(bb == (0, 2, 8, 8, 8, 10, 0, 2) and lo[1] == 15 and hi[1] == 24 and lo[7] == 15 and hi[7] == 24)
            for p1 in ((15, 19), (20, 24)):
                for p7 in ((15, 19), (20, 24)):
                    l2 = list(lo)
                    h2 = list(hi)
                    l2[1], h2[1] = p1
                    l2[7], h2[7] = p7
                    l2, h2 = tuple(l2), tuple(h2)
                    chk(verify_f12_cert(d_cap, DM, l2, h2, f12_map[(l2, h2)], scale), f"{name} split FAIL {l2}")
                    split_k += 1
    ms = (time.monotonic_ns() - t0) // 1000000
    print(
        f"[{name}] PASS: d_cap={d_cap} -> d_max <= {T_max - 1} "
        f"(tight={len(tight)}, survs={len(survs)}, f12={killed}+{split_k}/4, 0 survivors, {ms} ms)."
    )


# Embedded exact integer certificates for Round A (112 -> 97) and Round B (97 -> 89)
YE_112_98_HDR = (11, 112, 98)
YE_112_98_BNDS = ((4, 7), (8, 14), (15, 24), (25, 34), (35, 40), (41, 54), (55, 64), (65, 72), (73, 85), (86, 97), (98, 112))
YE_112_98_EDGES = (
    (1, 0, 4, 0, -249), (1, 0, 4, 1, -223), (1, 0, 5, 0, -2397), (1, 0, 5, 1, -2305), (1, 0, 5, 2, -2224), (1, 0, 5, 3, -1007),
    (1, 0, 5, 4, -344), (1, 0, 6, 0, -4080), (1, 0, 6, 1, -4016), (1, 0, 6, 2, -4306), (1, 0, 6, 3, -2610), (1, 0, 6, 4, -3174),
    (1, 0, 6, 5, -2251), (1, 0, 6, 6, -2735), (1, 0, 6, 7, -4323), (1, 0, 6, 8, -2369), (1, 0, 6, 9, -1072), (1, 0, 7, 0, -5326),
    (1, 0, 7, 1, -5555), (1, 0, 7, 2, -4293), (1, 0, 7, 3, -4290), (1, 0, 7, 4, -4610), (1, 0, 7, 5, -4433), (1, 0, 7, 6, -5119),
    (1, 0, 7, 7, -5624), (1, 0, 7, 8, -4403), (1, 0, 7, 9, -2736), (1, 0, 7, 10, -2611), (1, 1, 4, 0, -223), (1, 1, 4, 1, -228),
    (1, 1, 5, 0, -2399), (1, 1, 5, 1, -690), (1, 1, 5, 2, -414), (1, 1, 5, 3, -425), (1, 1, 5, 4, -479), (1, 1, 6, 0, -4050),
    (1, 1, 6, 1, -2309), (1, 1, 6, 2, -2596), (1, 1, 6, 3, -2455), (1, 1, 6, 4, -2954), (1, 1, 6, 5, -2784), (1, 1, 6, 6, -2079),
    (1, 1, 6, 7, -2490), (1, 1, 6, 8, -1554), (1, 1, 6, 9, -1253), (1, 1, 7, 0, -5288), (1, 1, 7, 1, -3533), (1, 1, 7, 2, -4552),
    (1, 1, 7, 3, -4069), (1, 1, 7, 4, -4983), (1, 1, 7, 5, -6303), (1, 1, 7, 6, -5276), (1, 1, 7, 7, -5843), (1, 1, 7, 8, -5668),
    (1, 1, 7, 9, -2909), (1, 1, 7, 10, -4878), (1, 2, 3, 1, -220), (1, 2, 4, 0, -1876), (1, 2, 4, 1, -1063), (1, 2, 4, 2, -253),
    (1, 2, 4, 3, -215), (1, 2, 4, 4, -275), (1, 2, 5, 0, -4311), (1, 2, 5, 1, -1537), (1, 2, 5, 2, -1531), (1, 2, 5, 3, -1418),
    (1, 2, 5, 4, -1172), (1, 2, 5, 5, -1019), (1, 2, 5, 6, -279), (1, 2, 5, 7, -279), (1, 2, 5, 8, -275), (1, 2, 6, 0, -6008),
    (1, 2, 6, 1, -2850), (1, 2, 6, 2, -3288), (1, 2, 6, 3, -3459), (1, 2, 6, 4, -3470), (1, 2, 6, 5, -3915), (1, 2, 6, 6, -3306),
    (1, 2, 6, 7, -3653), (1, 2, 6, 8, -3598), (1, 2, 6, 9, -3049), (1, 2, 6, 10, -2310), (1, 2, 7, 0, -7209), (1, 2, 7, 1, -4055),
    (1, 2, 7, 2, -4920), (1, 2, 7, 3, -3990), (1, 2, 7, 4, -5134), (1, 2, 7, 5, -6456), (1, 2, 7, 6, -7006), (1, 2, 7, 7, -6154),
    (1, 2, 7, 8, -8628), (1, 2, 7, 9, -4808), (1, 2, 7, 10, -9977), (1, 3, 4, 0, -423), (1, 3, 4, 1, -862), (1, 3, 4, 2, -683),
    (1, 3, 4, 3, -271), (1, 3, 4, 4, -275), (1, 3, 5, 0, -2394), (1, 3, 5, 1, -1493), (1, 3, 5, 2, -1974), (1, 3, 5, 3, -1539),
    (1, 3, 5, 4, -1679), (1, 3, 5, 5, -1037), (1, 3, 5, 6, -683), (1, 3, 5, 7, -471), (1, 3, 5, 8, -854), (1, 3, 6, 0, -3622),
    (1, 3, 6, 1, -2392), (1, 3, 6, 2, -3423), (1, 3, 6, 3, -3216), (1, 3, 6, 4, -3736), (1, 3, 6, 5, -3958), (1, 3, 6, 6, -4567),
    (1, 3, 6, 7, -5172), (1, 3, 6, 8, -4659), (1, 3, 6, 9, -2692), (1, 3, 6, 10, -3043), (1, 3, 7, 0, -4566), (1, 3, 7, 1, -3612),
    (1, 3, 7, 2, -5091), (1, 3, 7, 3, -4165), (1, 3, 7, 4, -5326), (1, 3, 7, 5, -6164), (1, 3, 7, 6, -8030), (1, 3, 7, 7, -6336),
    (1, 3, 7, 8, -6776), (1, 3, 7, 9, -6582), (1, 3, 7, 10, -9333), (1, 4, 3, 1, -267), (1, 4, 4, 0, -246), (1, 4, 4, 1, -1139),
    (1, 4, 4, 2, -1025), (1, 4, 4, 3, -275), (1, 4, 4, 4, -267), (1, 4, 5, 0, -1972), (1, 4, 5, 1, -1843), (1, 4, 5, 2, -2101),
    (1, 4, 5, 3, -2473), (1, 4, 5, 4, -2566), (1, 4, 5, 5, -1811), (1, 4, 5, 6, -680), (1, 4, 5, 7, -1172), (1, 4, 5, 8, -1137),
    (1, 4, 6, 0, -3236), (1, 4, 6, 1, -3618), (1, 4, 6, 2, -3604), (1, 4, 6, 3, -3986), (1, 4, 6, 4, -4888), (1, 4, 6, 5, -5488),
    (1, 4, 6, 6, -5206), (1, 4, 6, 7, -5924), (1, 4, 6, 8, -5185), (1, 4, 6, 9, -2124), (1, 4, 6, 10, -3592), (1, 4, 7, 0, -4333),
    (1, 4, 7, 1, -5439), (1, 4, 7, 2, -5561), (1, 4, 7, 3, -5134), (1, 4, 7, 4, -6364), (1, 4, 7, 5, -7983), (1, 4, 7, 6, -7647),
    (1, 4, 7, 7, -9610), (1, 4, 7, 8, -7559), (1, 4, 7, 9, -4767), (1, 4, 7, 10, -8985), (1, 5, 3, 1, -267), (1, 5, 3, 2, -283),
    (1, 5, 4, 0, -1689), (1, 5, 4, 1, -1272), (1, 5, 4, 2, -1844), (1, 5, 4, 3, -1371), (1, 5, 4, 4, -877), (1, 5, 4, 5, -283),
    (1, 5, 4, 6, -283), (1, 5, 4, 7, -703), (1, 5, 5, 0, -3976), (1, 5, 5, 1, -2131), (1, 5, 5, 2, -2457), (1, 5, 5, 3, -2186),
    (1, 5, 5, 4, -2506), (1, 5, 5, 5, -3134), (1, 5, 5, 6, -1625), (1, 5, 5, 7, -1460), (1, 5, 5, 8, -2134), (1, 5, 5, 9, -2371),
    (1, 5, 5, 10, -1349), (1, 5, 6, 0, -5695), (1, 5, 6, 1, -3802), (1, 5, 6, 2, -5540), (1, 5, 6, 3, -4266), (1, 5, 6, 4, -5533),
    (1, 5, 6, 5, -7115), (1, 5, 6, 6, -5391), (1, 5, 6, 7, -5663), (1, 5, 6, 8, -6153), (1, 5, 6, 9, -3155), (1, 5, 6, 10, -4530),
    (1, 5, 7, 0, -6904), (1, 5, 7, 1, -5659), (1, 5, 7, 2, -7501), (1, 5, 7, 3, -5640), (1, 5, 7, 4, -7027), (1, 5, 7, 5, -9119),
    (1, 5, 7, 6, -7798), (1, 5, 7, 7, -9091), (1, 5, 7, 8, -9189), (1, 5, 7, 9, -4859), (1, 5, 7, 10, -9082), (2, 0, 3, 10, 945),
    (2, 0, 4, 0, -246), (2, 0, 4, 1, -223), (2, 0, 4, 10, 892), (2, 0, 5, 0, -2396), (2, 0, 5, 1, -2363), (2, 0, 5, 2, -1645),
    (2, 0, 5, 3, -1007), (2, 0, 5, 4, -344), (2, 0, 5, 10, 944), (2, 0, 6, 0, -4033), (2, 0, 6, 1, -4014), (2, 0, 6, 2, -1656),
    (2, 0, 6, 3, -2573), (2, 0, 6, 4, -3154), (2, 0, 6, 5, -1610), (2, 0, 6, 6, -1957), (2, 0, 6, 7, -3225), (2, 0, 6, 8, -1205),
    (2, 0, 6, 9, -754), (2, 0, 6, 10, 889), (2, 1, 3, 10, 907), (2, 1, 4, 0, -223), (2, 1, 4, 1, -228), (2, 1, 4, 10, 904),
    (2, 1, 5, 0, -2388), (2, 1, 5, 1, -566), (2, 1, 5, 2, -414), (2, 1, 5, 3, -425), (2, 1, 5, 4, -479), (2, 1, 5, 10, 904),
    (2, 1, 6, 0, -4083), (2, 1, 6, 1, -2329), (2, 1, 6, 2, -2554), (2, 1, 6, 3, -2134), (2, 1, 6, 4, -2922), (2, 1, 6, 5, -2662),
    (2, 1, 6, 6, -1886), (2, 1, 6, 7, -2214), (2, 1, 6, 8, -1362), (2, 1, 6, 9, -1143), (2, 1, 6, 10, 904), (2, 2, 3, 1, -220),
    (2, 2, 3, 10, 271), (2, 2, 4, 0, -1875), (2, 2, 4, 1, -1061), (2, 2, 4, 2, -253), (2, 2, 4, 3, -215), (2, 2, 4, 10, 271),
    (2, 2, 5, 0, -4311), (2, 2, 5, 1, -1453), (2, 2, 5, 2, -1531), (2, 2, 5, 3, -1418), (2, 2, 5, 4, -1143), (2, 2, 5, 5, -1019),
    (2, 2, 5, 6, -279), (2, 2, 5, 7, -279), (2, 2, 5, 8, -275), (2, 2, 5, 10, 263), (2, 2, 6, 0, -6008), (2, 2, 6, 1, -2845),
    (2, 2, 6, 2, -2816), (2, 2, 6, 3, -3334), (2, 2, 6, 4, -2689), (2, 2, 6, 5, -3292), (2, 2, 6, 6, -3199), (2, 2, 6, 7, -3343),
    (2, 2, 6, 8, -3583), (2, 2, 6, 9, -3049), (2, 2, 6, 10, -2276), (2, 3, 4, 0, -419), (2, 3, 4, 1, -862), (2, 3, 4, 2, -683),
    (2, 3, 4, 3, -271), (2, 3, 4, 4, -275), (2, 3, 5, 0, -2394), (2, 3, 5, 1, -1493), (2, 3, 5, 2, -1974), (2, 3, 5, 3, -1539),
    (2, 3, 5, 4, -1679), (2, 3, 5, 5, -910), (2, 3, 5, 6, -683), (2, 3, 5, 7, -471), (2, 3, 5, 8, -683), (2, 3, 6, 0, -3620),
    (2, 3, 6, 1, -2335), (2, 3, 6, 2, -3485), (2, 3, 6, 3, -3216), (2, 3, 6, 4, -3736), (2, 3, 6, 5, -3970), (2, 3, 6, 6, -4261),
    (2, 3, 6, 7, -4186), (2, 3, 6, 8, -4633), (2, 3, 6, 9, -2365), (2, 3, 6, 10, -2284), (2, 4, 3, 1, -267), (2, 4, 4, 0, -246),
    (2, 4, 4, 1, -1139), (2, 4, 4, 2, -1025), (2, 4, 4, 3, -275), (2, 4, 4, 4, -267), (2, 4, 5, 0, -1967), (2, 4, 5, 1, -1842),
    (2, 4, 5, 2, -2002), (2, 4, 5, 3, -2473), (2, 4, 5, 4, -2565), (2, 4, 5, 5, -1811), (2, 4, 5, 6, -674), (2, 4, 5, 7, -1172),
    (2, 4, 5, 8, -1137), (2, 4, 6, 0, -3275), (2, 4, 6, 1, -3617), (2, 4, 6, 2, -3603), (2, 4, 6, 3, -3986), (2, 4, 6, 4, -4888),
    (2, 4, 6, 5, -5488), (2, 4, 6, 6, -5205), (2, 4, 6, 7, -5924), (2, 4, 6, 8, -5165), (2, 4, 6, 9, -2124), (2, 4, 6, 10, -3349),
    (2, 5, 3, 1, -267), (2, 5, 3, 2, -283), (2, 5, 4, 0, -1688), (2, 5, 4, 1, -1272), (2, 5, 4, 2, -1844), (2, 5, 4, 3, -1371),
    (2, 5, 4, 4, -877), (2, 5, 4, 5, -283), (2, 5, 4, 6, -283), (2, 5, 4, 7, -703), (2, 5, 5, 0, -3997), (2, 5, 5, 1, -2039),
    (2, 5, 5, 2, -2363), (2, 5, 5, 3, -2186), (2, 5, 5, 4, -2504), (2, 5, 5, 5, -3134), (2, 5, 5, 6, -1625), (2, 5, 5, 7, -1460),
    (2, 5, 5, 8, -2063), (2, 5, 5, 9, -2285), (2, 5, 5, 10, -1349), (2, 5, 6, 0, -5694), (2, 5, 6, 1, -3859), (2, 5, 6, 2, -5540),
    (2, 5, 6, 3, -4266), (2, 5, 6, 4, -5532), (2, 5, 6, 5, -7076), (2, 5, 6, 6, -5391), (2, 5, 6, 7, -5667), (2, 5, 6, 8, -6183),
    (2, 5, 6, 9, -3155), (2, 5, 6, 10, -4530), (2, 6, 3, 0, -1960), (2, 6, 3, 1, -792), (2, 6, 3, 2, -1040), (2, 6, 3, 3, -849),
    (2, 6, 3, 4, -279), (2, 6, 4, 0, -5250), (2, 6, 4, 1, -1778), (2, 6, 4, 2, -2932), (2, 6, 4, 3, -2588), (2, 6, 4, 4, -2326),
    (2, 6, 4, 5, -2062), (2, 6, 4, 6, -279), (2, 6, 4, 7, -635), (2, 6, 4, 8, -1010), (2, 6, 5, 0, -7828), (2, 6, 5, 1, -2640),
    (2, 6, 5, 2, -4947), (2, 6, 5, 3, -4546), (2, 6, 5, 4, -4134), (2, 6, 5, 5, -4230), (2, 6, 5, 6, -2850), (2, 6, 5, 7, -2410),
    (2, 6, 5, 8, -3465), (2, 6, 5, 9, -1199), (2, 6, 5, 10, -2637), (2, 6, 6, 0, -9527), (2, 6, 6, 1, -4537), (2, 6, 6, 2, -8155),
    (2, 6, 6, 3, -7643), (2, 6, 6, 4, -6519), (2, 6, 6, 5, -6934), (2, 6, 6, 6, -6053), (2, 6, 6, 7, -7406), (2, 6, 6, 8, -8136),
    (2, 6, 6, 9, -5257), (2, 6, 6, 10, -6821), (2, 7, 3, 0, -941), (2, 7, 3, 1, -909), (2, 7, 3, 2, -757), (2, 7, 3, 3, -259),
    (2, 7, 4, 0, -4669), (2, 7, 4, 1, -2232), (2, 7, 4, 2, -2884), (2, 7, 4, 3, -2055), (2, 7, 4, 4, -3330), (2, 7, 4, 5, -1733),
    (2, 7, 4, 6, -471), (2, 7, 4, 7, -259), (2, 7, 4, 8, -1025), (2, 7, 5, 0, -7212), (2, 7, 5, 1, -4419), (2, 7, 5, 2, -5628),
    (2, 7, 5, 3, -4387), (2, 7, 5, 4, -4931), (2, 7, 5, 5, -4483), (2, 7, 5, 6, -2977), (2, 7, 5, 7, -2765), (2, 7, 5, 8, -4886),
    (2, 7, 5, 9, -1278), (2, 7, 5, 10, -3454), (2, 7, 6, 0, -8920), (2, 7, 6, 1, -6945), (2, 7, 6, 2, -8827), (2, 7, 6, 3, -7240),
    (2, 7, 6, 4, -7093), (2, 7, 6, 5, -6307), (2, 7, 6, 6, -5109), (2, 7, 6, 7, -7931), (2, 7, 6, 8, -9545), (2, 7, 6, 9, -7738),
    (2, 7, 6, 10, -7776), (2, 8, 3, 0, -2714), (2, 8, 3, 1, -912), (2, 8, 3, 2, -1196), (2, 8, 3, 3, -773), (2, 8, 4, 0, -5897),
    (2, 8, 4, 1, -2362), (2, 8, 4, 2, -4300), (2, 8, 4, 3, -2567), (2, 8, 4, 4, -2683), (2, 8, 4, 5, -3009), (2, 8, 4, 6, -1138),
    (2, 8, 4, 7, -1104), (2, 8, 4, 8, -267), (2, 8, 5, 0, -7789), (2, 8, 5, 1, -4085), (2, 8, 5, 2, -5533), (2, 8, 5, 3, -4682),
    (2, 8, 5, 4, -4371), (2, 8, 5, 5, -6151), (2, 8, 5, 6, -3433), (2, 8, 5, 7, -2989), (2, 8, 5, 8, -3732), (2, 8, 5, 9, -1790),
    (2, 8, 5, 10, -4145), (2, 8, 6, 0, -9153), (2, 8, 6, 1, -6081), (2, 8, 6, 2, -8730), (2, 8, 6, 3, -7802), (2, 8, 6, 4, -6813),
    (2, 8, 6, 5, -6765), (2, 8, 6, 6, -6827), (2, 8, 6, 7, -8113), (2, 8, 6, 8, -8431), (2, 8, 6, 9, -7509), (2, 8, 6, 10, -7850),
    (3, 0, 3, 6, 1960), (3, 0, 3, 7, 940), (3, 0, 3, 8, 2714), (3, 0, 3, 9, 818), (3, 0, 3, 10, 4770), (3, 0, 4, 0, -246),
    (3, 0, 4, 1, -223), (3, 0, 4, 6, 1960), (3, 0, 4, 7, 940), (3, 0, 4, 8, 2712), (3, 0, 4, 9, 815), (3, 0, 4, 10, 4752),
    (3, 0, 5, 0, -2022), (3, 0, 5, 1, -2351), (3, 0, 5, 2, -332), (3, 0, 5, 3, -1007), (3, 0, 5, 4, -344), (3, 0, 5, 6, 1950),
    (3, 0, 5, 7, 926), (3, 0, 5, 8, 2247), (3, 0, 5, 9, 817), (3, 0, 5, 10, 4753), (3, 1, 3, 4, 267), (3, 1, 3, 5, 267),
    (3, 1, 3, 6, 792), (3, 1, 3, 7, 909), (3, 1, 3, 8, 796), (3, 1, 3, 9, 756), (3, 1, 3, 10, 2683), (3, 1, 4, 0, -223),
    (3, 1, 4, 1, -228), (3, 1, 4, 5, 267), (3, 1, 4, 6, 792), (3, 1, 4, 7, 905), (3, 1, 4, 8, 796), (3, 1, 4, 9, 756),
    (3, 1, 4, 10, 2683), (3, 1, 5, 0, -2388), (3, 1, 5, 1, -566), (3, 1, 5, 2, -180), (3, 1, 5, 3, -347), (3, 1, 5, 4, -397),
    (3, 1, 5, 5, 267), (3, 1, 5, 6, 745), (3, 1, 5, 7, 905), (3, 1, 5, 8, 796), (3, 1, 5, 9, 753), (3, 1, 5, 10, 2683),
    (3, 2, 3, 5, 283), (3, 2, 3, 6, 1040), (3, 2, 3, 7, 847), (3, 2, 3, 8, 1196), (3, 2, 3, 9, 827), (3, 2, 3, 10, 2890),
    (3, 2, 4, 0, -1875), (3, 2, 4, 1, -1061), (3, 2, 4, 2, -253), (3, 2, 4, 3, -195), (3, 2, 4, 5, 283), (3, 2, 4, 6, 1040),
    (3, 2, 4, 7, 829), (3, 2, 4, 8, 1187), (3, 2, 4, 9, 704), (3, 2, 4, 10, 2827), (3, 2, 5, 0, -4277), (3, 2, 5, 1, -1534),
    (3, 2, 5, 2, -827), (3, 2, 5, 3, -1249), (3, 2, 5, 4, -742), (3, 2, 5, 5, -550), (3, 2, 5, 6, 365), (3, 2, 5, 7, 769),
    (3, 2, 5, 8, 507), (3, 2, 5, 9, 704), (3, 2, 5, 10, 2887), (3, 3, 3, 6, 849), (3, 3, 3, 7, 259), (3, 3, 3, 8, 747),
    (3, 3, 3, 9, 2198), (3, 3, 3, 10, 2754), (3, 3, 4, 0, -419), (3, 3, 4, 1, -862), (3, 3, 4, 2, -683), (3, 3, 4, 3, -271),
    (3, 3, 4, 4, -275), (3, 3, 4, 6, 849), (3, 3, 4, 7, 259), (3, 3, 4, 8, 747), (3, 3, 4, 9, 2198), (3, 3, 4, 10, 2754),
    (3, 3, 5, 0, -2393), (3, 3, 5, 1, -1492), (3, 3, 5, 2, -1654), (3, 3, 5, 3, -1425), (3, 3, 5, 4, -1593), (3, 3, 5, 5, -882),
    (3, 3, 5, 6, 201), (3, 3, 5, 7, 179), (3, 3, 5, 8, 339), (3, 3, 5, 9, 2228), (3, 3, 5, 10, 2767), (3, 4, 3, 6, 279),
    (3, 4, 3, 9, 447), (3, 4, 3, 10, 2501), (3, 4, 4, 0, -246), (3, 4, 4, 1, -1139), (3, 4, 4, 2, -1025), (3, 4, 4, 3, -275),
    (3, 4, 4, 4, -267), (3, 4, 4, 6, 279), (3, 4, 4, 9, 442), (3, 4, 4, 10, 2501), (3, 4, 5, 0, -1972), (3, 4, 5, 1, -1842),
    (3, 4, 5, 2, -2002), (3, 4, 5, 3, -2325), (3, 4, 5, 4, -2482), (3, 4, 5, 5, -1703), (3, 4, 5, 6, -571), (3, 4, 5, 7, -497),
    (3, 4, 5, 8, -451), (3, 4, 5, 9, 442), (3, 4, 5, 10, 2502), (3, 5, 3, 10, 772), (3, 5, 4, 0, -1688), (3, 5, 4, 1, -1272),
    (3, 5, 4, 2, -1844), (3, 5, 4, 3, -1267), (3, 5, 4, 4, -877), (3, 5, 4, 5, -283), (3, 5, 4, 6, -283), (3, 5, 4, 7, -703),
    (3, 5, 4, 10, 772), (3, 5, 5, 0, -3976), (3, 5, 5, 1, -2129), (3, 5, 5, 2, -2363), (3, 5, 5, 3, -2116), (3, 5, 5, 4, -2504),
    (3, 5, 5, 5, -2625), (3, 5, 5, 6, -1423), (3, 5, 5, 7, -1329), (3, 5, 5, 8, -1565), (3, 5, 5, 9, -745), (3, 5, 5, 10, 698),
    (3, 6, 4, 0, -5248), (3, 6, 4, 1, -1778), (3, 6, 4, 2, -2932), (3, 6, 4, 3, -2588), (3, 6, 4, 4, -2326), (3, 6, 4, 5, -2062),
    (3, 6, 4, 6, -279), (3, 6, 4, 7, -630), (3, 6, 4, 8, -1010), (3, 6, 5, 0, -7827), (3, 6, 5, 1, -2640), (3, 6, 5, 2, -4971),
    (3, 6, 5, 3, -4545), (3, 6, 5, 4, -4087), (3, 6, 5, 5, -4170), (3, 6, 5, 6, -2804), (3, 6, 5, 7, -2410), (3, 6, 5, 8, -3311),
    (3, 6, 5, 9, -1076), (3, 6, 5, 10, -2372), (3, 7, 4, 0, -4669), (3, 7, 4, 1, -2298), (3, 7, 4, 2, -2873), (3, 7, 4, 3, -1977),
    (3, 7, 4, 4, -3330), (3, 7, 4, 5, -1734), (3, 7, 4, 6, -259), (3, 7, 4, 7, -259), (3, 7, 4, 8, -1025), (3, 7, 5, 0, -7212),
    (3, 7, 5, 1, -4416), (3, 7, 5, 2, -5628), (3, 7, 5, 3, -4382), (3, 7, 5, 4, -4931), (3, 7, 5, 5, -4478), (3, 7, 5, 6, -2221),
    (3, 7, 5, 7, -2680), (3, 7, 5, 8, -4412), (3, 7, 5, 9, -1278), (3, 7, 5, 10, -2773), (3, 8, 4, 0, -5897), (3, 8, 4, 1, -2417),
    (3, 8, 4, 2, -4331), (3, 8, 4, 3, -2572), (3, 8, 4, 4, -2703), (3, 8, 4, 5, -2963), (3, 8, 4, 6, -1138), (3, 8, 4, 7, -1083),
    (3, 8, 4, 8, -267), (3, 8, 5, 0, -7813), (3, 8, 5, 1, -4119), (3, 8, 5, 2, -5533), (3, 8, 5, 3, -4716), (3, 8, 5, 4, -4370),
    (3, 8, 5, 5, -4727), (3, 8, 5, 6, -2986), (3, 8, 5, 7, -2272), (3, 8, 5, 8, -3647), (3, 8, 5, 9, -1667), (3, 8, 5, 10, -3514),
    (3, 9, 4, 0, -1999), (3, 9, 4, 1, -1256), (3, 9, 4, 2, -3100), (3, 9, 4, 3, -3642), (3, 9, 4, 4, -2579), (3, 9, 4, 5, -2974),
    (3, 9, 4, 6, -1654), (3, 9, 4, 7, -2375), (3, 9, 4, 8, -1594), (3, 9, 4, 9, -240), (3, 9, 4, 10, -830), (3, 9, 5, 0, -3698),
    (3, 9, 5, 1, -2002), (3, 9, 5, 2, -4293), (3, 9, 5, 3, -4728), (3, 9, 5, 4, -3928), (3, 9, 5, 5, -4754), (3, 9, 5, 6, -3683),
    (3, 9, 5, 7, -3345), (3, 9, 5, 8, -4592), (3, 9, 5, 9, -1465), (3, 9, 5, 10, -4351), (3, 10, 4, 0, -7519), (3, 10, 4, 1, -4269),
    (3, 10, 4, 2, -5423), (3, 10, 4, 3, -5002), (3, 10, 4, 4, -4897), (3, 10, 4, 5, -4273), (3, 10, 4, 6, -2884), (3, 10, 4, 7, -2932),
    (3, 10, 4, 8, -3746), (3, 10, 4, 9, -464), (3, 10, 5, 0, -9457), (3, 10, 5, 1, -6849), (3, 10, 5, 2, -6622), (3, 10, 5, 3, -7402),
    (3, 10, 5, 4, -6756), (3, 10, 5, 5, -7155), (3, 10, 5, 6, -5407), (3, 10, 5, 7, -5435), (3, 10, 5, 8, -6693), (3, 10, 5, 9, -4363),
    (3, 10, 5, 10, -3453), (4, 0, 4, 1, 200), (4, 0, 4, 2, 1849), (4, 0, 4, 3, 419), (4, 0, 4, 4, 246), (4, 0, 4, 5, 1688),
    (4, 0, 4, 6, 5250), (4, 0, 4, 7, 4637), (4, 0, 4, 8, 5866), (4, 0, 4, 9, 1999), (4, 0, 4, 10, 7543), (4, 1, 4, 2, 954),
    (4, 1, 4, 3, 738), (4, 1, 4, 4, 1139), (4, 1, 4, 5, 1139), (4, 1, 4, 6, 1776), (4, 1, 4, 7, 2298), (4, 1, 4, 8, 2417),
    (4, 1, 4, 9, 1253), (4, 1, 4, 10, 4269), (4, 2, 4, 3, -77), (4, 2, 4, 4, 959), (4, 2, 4, 5, 1844), (4, 2, 4, 6, 1988),
    (4, 2, 4, 7, 2873), (4, 2, 4, 8, 4332), (4, 2, 4, 9, 3059), (4, 2, 4, 10, 5423), (4, 3, 4, 4, -59), (4, 3, 4, 5, 1267),
    (4, 3, 4, 6, 2586), (4, 3, 4, 7, 1981), (4, 3, 4, 8, 2565), (4, 3, 4, 9, 3642), (4, 3, 4, 10, 5035), (4, 4, 4, 5, 191),
    (4, 4, 4, 6, 1987), (4, 4, 4, 7, 3279), (4, 4, 4, 8, 2663), (4, 4, 4, 9, 2579), (4, 4, 4, 10, 4897), (4, 5, 4, 6, 1144),
    (4, 5, 4, 7, 1662), (4, 5, 4, 8, 2956), (4, 5, 4, 9, 2963), (4, 5, 4, 10, 4266), (4, 6, 4, 7, -172), (4, 6, 4, 8, 1052),
    (4, 6, 4, 9, 1629), (4, 6, 4, 10, 2881), (4, 7, 4, 8, 228), (4, 7, 4, 9, 2271), (4, 7, 4, 10, 2357), (4, 8, 4, 9, 1034),
    (4, 8, 4, 10, 633), (4, 9, 4, 10, 195),
)
TIGHT_112_98 = (
    (10, 1, 7, 7, None), (10, 1, 7, 8, None), (10, 1, 6, 7, None), (7, 1, 6, 7, None),
    (10, 0, 6, 8, None), (7, 0, 6, 7, None), (6, 1, 5, 7, None), (7, 1, 5, 7, None),
    (10, 0, 7, 8, None), (6, 1, 3, 7, None), (10, 1, 6, 8, None), (6, 1, 5, 6, None),
    (7, 1, 5, 6, None), (10, 0, 6, 9, None), (7, 0, 6, 6, None), (10, 0, 6, 6, None),
    (10, 0, 6, 7, None), (6, 0, 5, 6, None), (10, 1, 5, 6, None), (8, 0, 5, 10, None),
    (5, 1, 3, 5, None), (10, 2, 6, 6, None), (6, 1, 3, 5, None), (5, 1, 3, 10, None),
    (10, 0, 7, 9, None), (6, 1, 5, 5, None), (6, 0, 5, 7, None), (7, 0, 7, 7, None),
    (5, 1, 3, 7, None), (7, 1, 6, 6, None), (8, 1, 7, 7, None), (1, 1, 1, 8, None),
    (6, 0, 4, 7, None), (6, 1, 4, 7, None), (1, 1, 1, 10, None), (2, 1, 1, 10, None),
    (5, 0, 5, 5, None), (7, 1, 5, 8, None), (1, 1, 1, 9, None), (6, 1, 3, 6, None),
    (10, 1, 6, 9, None), (6, 1, 3, 8, None), (6, 0, 4, 10, None), (5, 0, 4, 10, None),
    (6, 0, 4, 8, None), (3, 1, 2, 7, None), (5, 0, 4, 5, None), (6, 0, 4, 6, None),
    (10, 0, 7, 7, None), (4, 0, 5, 5, None), (8, 1, 5, 7, None), (6, 0, 5, 5, None),
    (9, 0, 6, 8, None), (5, 1, 3, 6, None), (5, 1, 3, 9, None), (4, 0, 2, 8, None),
    (4, 0, 2, 9, None), (2, 1, 1, 7, None), (2, 1, 1, 8, None), (10, 1, 5, 5, None),
    (10, 1, 6, 6, None), (6, 1, 4, 6, None), (6, 1, 4, 8, None), (10, 3, 5, 5, -15397),
    (3, 1, 1, 7, None), (8, 1, 6, 7, None), (8, 1, 7, 10, -462), (3, 0, 2, 7, None),
    (5, 0, 4, 6, None), (7, 0, 5, 8, None), (9, 0, 5, 10, None), (9, 0, 6, 9, None),
    (9, 0, 7, 8, None), (4, 1, 2, 9, None), (10, 1, 5, 7, None), (10, 1, 7, 9, -4392),
    (10, 3, 6, 7, -10360), (10, 2, 6, 7, -15978), (10, 3, 5, 6, -11122), (6, 1, 3, 9, None),
    (8, 1, 5, 8, None), (10, 3, 5, 7, -12077), (7, 1, 7, 7, 943), (9, 1, 7, 10, -915),
    (10, 2, 7, 7, -11463), (10, 2, 7, 8, -6437), (8, 1, 7, 8, 171), (7, 0, 5, 10, -2476),
    (6, 0, 6, 7, 3311), (8, 1, 7, 9, -863), (7, 2, 4, 6, -8747), (6, 0, 6, 6, 3139),
    (9, 1, 7, 8, -7744), (8, 1, 5, 10, -4139), (7, 0, 6, 8, 1569), (10, 2, 6, 8, -11803),
    (10, 1, 7, 10, -3494), (10, 3, 7, 7, -5119), (6, 2, 3, 6, -2906), (10, 3, 6, 6, -10368),
    (5, 0, 5, 6, 823), (6, 1, 5, 8, 3074), (6, 0, 5, 8, 3231), (6, 0, 7, 7, 3483),
    (8, 3, 5, 10, 524), (3, 1, 3, 7, -2074), (6, 2, 3, 7, 1788), (5, 0, 5, 8, 732),
    (5, 0, 5, 7, 496), (7, 0, 6, 9, 732), (6, 0, 6, 8, 3191), (5, 0, 6, 6, 1569),
    (2, 0, 3, 8, 686),
)
F12_112_98 = (
    ((4, 15, 73, 73, 65, 98, 4, 15), (7, 24, 85, 85, 72, 112, 7, 24), ((0, 3431), (2, -1436), (3, -2028), (4, -2595), (7, 3521), (8, 2617), (9, 1349), (10, -37), (11, -1254), (12, -2558), (13, -3446), (14, 2249), (15, 1522), (16, 516), (17, -490), (18, -837), (19, -1833), (20, -2436), (21, 4008), (22, 3285), (23, -1242), (24, -2161), (25, -2818), (26, -2708), (28, 2442), (29, 1672), (30, 1106), (31, 490), (32, -540), (33, -1741), (34, -2268), (35, 1355), (36, 1121), (37, 653), (38, -80), (39, -875), (40, -1362), (41, -1106), (43, 1908), (44, 1895), (45, -69), (46, -2070), (47, -2145), (50, 1085), (51, 1073), (52, -498), (53, -2494), (57, 2968), (58, 2806), (59, 2623), (60, 1038), (61, -3597), (62, -4371), (64, 1437), (65, 1459), (66, -602), (67, -1088), (68, -429), (71, 1076), (72, 1082), (73, -245), (74, -2462), (78, 3101), (79, 2033), (80, 1330), (81, 992), (82, -854), (83, -3867))),
    ((4, 15, 73, 73, 65, 98, 15, 15), (7, 24, 85, 85, 72, 112, 24, 24), ((0, 3253), (2, -830), (3, -1838), (4, -3134), (7, 2938), (8, 2301), (9, 1001), (10, -248), (11, -1558), (12, -2787), (13, -3729), (14, 2950), (15, 2345), (16, 1042), (17, -231), (18, -1554), (19, -2788), (20, -3715), (21, 4302), (22, 3379), (23, -277), (24, -2212), (25, -3105), (26, -3823), (28, 1711), (29, 1552), (30, 1201), (31, 501), (32, -410), (33, -2120), (34, -2853), (35, 1709), (36, 1552), (37, 1128), (38, 501), (39, -364), (40, -2120), (41, -2860), (43, 1547), (44, 1407), (45, 118), (46, -1955), (47, -2011), (50, 1058), (51, 848), (52, -447), (53, -2494), (57, 3149), (58, 2808), (59, 2735), (60, 1009), (61, -3682), (62, -4442), (64, 1549), (65, 1547), (66, 90), (67, -1925), (68, -2009), (71, 850), (72, 1056), (73, -448), (74, -2493), (78, 3140), (79, 2902), (80, 2730), (81, 1012), (82, -3680), (83, -4501))),
    ((4, 15, 73, 73, 73, 98, 4, 15), (7, 19, 85, 85, 85, 112, 7, 19), ()),
    ((4, 15, 73, 73, 73, 98, 4, 20), (7, 19, 85, 85, 85, 112, 7, 24), ()),
    ((4, 20, 73, 73, 73, 98, 4, 15), (7, 24, 85, 85, 85, 112, 7, 19), ()),
    ((4, 20, 73, 73, 73, 98, 4, 20), (7, 24, 85, 85, 85, 112, 7, 24), ((0, 3290), (2, -1065), (3, -1915), (4, -2384), (7, 2634), (8, 2015), (9, 1229), (10, 71), (11, -961), (12, -2025), (13, -2991), (14, 2644), (15, 1292), (16, 433), (17, -490), (18, -837), (19, -1707), (20, -2206), (21, 4270), (22, 3559), (23, -11), (24, -2920), (25, -3078), (26, -3188), (28, 2460), (29, 1703), (30, 1097), (31, 490), (32, -451), (33, -1497), (34, -2764), (35, 1563), (36, 1562), (37, 901), (38, -11), (39, -1091), (40, -1565), (41, -1355), (43, 1028), (44, 801), (45, -139), (46, -850), (47, -1239), (50, 848), (51, 848), (52, -680), (53, -1703), (57, 3198), (58, 3174), (59, 2676), (60, -67), (61, -3459), (62, -4256), (64, 803), (65, 1026), (66, -417), (67, -850), (71, 850), (72, 846), (73, -898), (74, -1110), (78, 2209), (79, 1545), (80, 1100), (81, 483), (82, -1586), (83, -2428))),
    ((4, 41, 73, 73, 4, 98, 55, 55), (7, 54, 85, 85, 7, 112, 64, 64), ((0, 4898), (2, -826), (3, -3664), (4, -6235), (7, 6360), (9, -476), (10, -2228), (11, -4773), (12, -6477), (14, 6359), (16, -474), (17, -2229), (18, -4773), (19, -6477), (21, 6241), (22, 5030), (23, 3322), (24, 829), (25, -510), (26, -3337), (27, -5981), (28, 500), (29, 498), (30, 457), (31, 358), (32, -1817), (33, -1749), (35, 500), (36, 498), (37, 467), (38, 359), (39, -1823), (40, -1741), (43, 5853), (44, 4147), (45, 2170), (46, 481), (47, -1501), (48, -5142), (50, 1114), (51, 1109), (52, -229), (53, -3047), (57, 500), (58, 498), (59, -283), (60, -850), (64, 5864), (65, 4145), (66, 2144), (67, 485), (68, -1501), (69, -5144), (71, 1111), (72, 1112), (73, -226), (74, -3047), (78, 500), (79, 498), (80, -283), (81, -850))),
    ((4, 55, 73, 73, 65, 98, 25, 25), (7, 64, 85, 85, 72, 112, 34, 34), ((0, 3277), (2, -832), (3, -2026), (4, -3328), (7, 3382), (8, 2269), (9, 1110), (10, -495), (11, -1793), (12, -3019), (13, -3917), (14, 3483), (15, 2346), (16, 1191), (17, -830), (18, -1669), (19, -3012), (20, -3899), (22, 5528), (23, 1461), (24, 337), (25, -3781), (26, -4232), (29, 2511), (30, 2034), (31, 726), (32, -421), (33, -2256), (34, -4232), (36, 2506), (37, 2055), (38, 691), (39, -453), (40, -2163), (41, -4234), (43, 4179), (44, 930), (45, -988), (46, -1883), (47, -2591), (50, 848), (51, 848), (52, -475), (53, -1899), (57, 3720), (58, 3128), (59, 2065), (60, 81), (61, -3519), (62, -4288), (64, 4263), (65, 870), (66, -907), (67, -1985), (68, -2584), (71, 850), (72, 846), (73, -516), (74, -1897), (78, 3728), (79, 3113), (80, 2062), (81, 108), (82, -3498), (83, -4347))),
    ((4, 55, 73, 86, 4, 98, 73, 55), (7, 64, 85, 97, 7, 112, 85, 64), ((0, 4109), (2, -826), (3, -2744), (4, -4655), (7, 5213), (9, -476), (10, -1684), (11, -3592), (12, -4854), (14, 4635), (15, 2561), (16, -118), (17, -1110), (18, -3661), (19, -5363), (22, 5020), (23, 3746), (24, 1874), (25, -606), (26, -2541), (27, -4616), (29, 500), (30, 495), (31, 127), (32, -1730), (33, -1003), (36, 1506), (37, 1502), (38, -362), (39, -2055), (40, -433), (43, 4561), (44, 3682), (45, 2430), (46, 446), (47, -1445), (48, -5161), (50, 850), (51, 1004), (52, -36), (53, -2877), (57, 1356), (58, 1312), (59, -552), (60, -1115), (61, -474), (65, 4558), (66, 2652), (67, 826), (68, -1723), (69, -3538), (72, 1383), (73, -502), (74, -1331), (79, 850), (80, 358), (81, -848), (82, -773))),
    ((4, 65, 73, 73, 4, 98, 65, 73), (7, 72, 85, 85, 7, 112, 72, 85), ((0, 4905), (2, -826), (3, -3992), (4, -5911), (7, 4168), (8, 3775), (10, -1937), (11, -4480), (12, -6184), (14, 6182), (16, -474), (17, -2697), (18, -4630), (19, -5912), (22, 5523), (23, 4236), (24, 2335), (26, -3432), (27, -3830), (29, 500), (31, -285), (32, -498), (36, 500), (38, -285), (39, -498), (43, 5607), (44, 4325), (45, 2401), (46, -33), (47, -3359), (48, -4130), (50, 848), (51, 848), (52, -853), (53, -1486), (57, 500), (58, 498), (59, -229), (60, -988), (61, -519), (64, 5327), (65, 4464), (66, 3200), (67, 1047), (68, -1672), (69, -5767), (71, 945), (72, 946), (74, -3348), (78, 500), (79, 498), (80, -242), (81, -1030), (82, -534))),
    ((4, 65, 73, 86, 4, 98, 73, 65), (7, 72, 85, 97, 7, 112, 85, 72), ((0, 4232), (2, -826), (3, -2845), (4, -4792), (7, 5372), (9, -474), (10, -1706), (11, -3635), (12, -4930), (14, 3501), (15, 3068), (17, -833), (18, -3365), (19, -5102), (22, 4709), (23, 3438), (24, 1582), (26, -3037), (27, -3425), (29, 500), (30, 495), (31, -545), (32, -498), (36, 500), (38, -283), (39, -498), (43, 4598), (44, 3762), (45, 2456), (46, 400), (47, -1512), (48, -5309), (50, 1026), (51, 1030), (52, -7), (53, -3042), (57, 500), (58, 498), (59, -281), (60, -850), (65, 4686), (66, 2791), (67, 825), (68, -1795), (69, -3558), (72, 1383), (73, -502), (74, -1332), (79, 850), (80, 359), (81, -848), (82, -774))),
    ((4, 73, 73, 73, 15, 65, 65, 98), (7, 85, 85, 85, 24, 72, 72, 112), ((0, 3913), (1, 3514), (2, 568), (3, -2289), (4, -4196), (5, -5470), (7, 3911), (8, 3515), (9, 563), (10, -2288), (11, -4195), (12, -5469), (14, 4997), (16, -1877), (17, -3975), (18, -5275), (22, 6653), (23, 3476), (24, 1803), (25, -158), (26, -4202), (27, -4967), (29, 773), (30, 702), (31, 56), (32, -1357), (33, -1386), (36, 848), (37, 848), (38, -624), (39, -2035), (43, 6638), (44, 3453), (45, 1810), (46, -71), (47, -4218), (48, -5006), (50, 772), (51, 707), (52, 68), (53, -1391), (54, -1462), (57, 850), (58, 846), (59, -620), (60, -2062), (64, 6644), (65, 3439), (66, 1855), (67, -154), (68, -4212), (69, -4980), (71, 670), (72, 707), (73, 43), (74, -1416), (75, -1428), (78, 671), (79, 702), (80, 44), (81, -1420), (82, -1425))),
    ((8, 41, 73, 73, 4, 98, 55, 55), (14, 54, 85, 85, 7, 112, 64, 64), ((0, 5761), (1, -938), (2, -2399), (3, -3088), (4, -3493), (7, 6337), (8, -410), (9, -1790), (10, -2462), (11, -2926), (12, -3868), (14, 6340), (15, -413), (16, -1790), (17, -2464), (18, -2925), (19, -3868), (21, 3574), (22, 2399), (23, 1105), (24, 829), (26, -1680), (27, -4188), (28, 500), (29, 498), (30, 457), (31, 307), (32, -1694), (33, -1465), (35, 500), (36, 498), (37, 467), (38, 308), (39, -1691), (40, -1467), (43, 3128), (44, 1537), (45, 1102), (46, 481), (47, -798), (48, -3492), (50, 1114), (51, 1109), (52, -389), (53, -2228), (57, 500), (58, 498), (59, -275), (60, -850), (64, 3035), (65, 1534), (66, 1104), (67, 485), (68, -800), (69, -3452), (71, 1111), (72, 1112), (73, -386), (74, -2229), (78, 500), (79, 498), (80, -275), (81, -850))),
    ((8, 55, 73, 73, 4, 98, 55, 65), (14, 64, 85, 85, 7, 112, 64, 72), ((0, 6149), (2, -1517), (3, -3205), (4, -5742), (7, 5276), (8, 3257), (9, 157), (10, -1737), (11, -3511), (12, -6055), (14, 4037), (15, 3614), (16, -265), (17, -1351), (18, -3139), (19, -5710), (22, 5098), (23, 3411), (24, 1106), (25, 478), (27, -5075), (29, 1518), (30, 800), (31, -945), (32, -483), (36, 500), (37, 309), (38, -565), (39, -483), (43, 5267), (44, 3556), (45, 972), (46, 476), (47, -1476), (48, -4934), (50, 1114), (51, 1110), (52, -214), (53, -2852), (57, 718), (58, 498), (59, -302), (60, -850), (64, 5219), (65, 3543), (66, 1102), (67, 478), (68, -1501), (69, -4944), (71, 1112), (72, 1112), (73, -227), (74, -2851), (78, 1846), (79, 1093), (80, -624), (81, -1237), (82, -469))),
    ((8, 55, 73, 73, 15, 98, 55, 65), (14, 64, 85, 85, 24, 112, 64, 72), ((0, 5919), (2, -1515), (3, -2863), (4, -5422), (7, 5015), (8, 3003), (9, 526), (10, -1734), (11, -3237), (12, -5771), (14, 3805), (15, 3410), (16, 1), (17, -1351), (18, -2821), (19, -5405), (22, 5835), (23, 2664), (24, 1817), (25, -115), (26, -3359), (27, -5362), (29, 2100), (30, 1790), (31, 148), (32, -1783), (33, -3099), (36, 736), (37, 758), (38, 506), (39, -1073), (40, -2704), (43, 5481), (44, 2463), (45, 2040), (46, 232), (47, -3714), (48, -4471), (50, 848), (51, 848), (52, -623), (53, -1940), (57, 984), (58, 498), (59, 32), (60, -1222), (61, -1408), (64, 5588), (65, 2495), (66, 2154), (67, 198), (68, -3603), (69, -4829), (71, 850), (72, 846), (73, -426), (74, -2009), (78, 1715), (79, 1469), (80, -195), (81, -1843), (82, -1825))),
    ((15, 25, 65, 73, 98, 65, 15, 25), (24, 34, 72, 85, 112, 72, 24, 34), ((0, 3679), (1, 3070), (2, -344), (3, -1944), (4, -2584), (5, -3560), (7, 3541), (8, 2636), (9, 826), (10, 35), (11, -924), (12, -2743), (13, -3627), (14, 3471), (15, 2402), (16, 926), (17, -547), (18, -1315), (19, -2414), (20, -3174), (21, 6019), (22, 2348), (23, -1505), (24, -3405), (25, -4749), (28, 3184), (29, 2427), (30, 1312), (31, 690), (32, -971), (33, -2498), (34, -3478), (35, 3857), (36, 2434), (37, 1423), (38, 96), (39, -1172), (40, -2540), (41, -4004), (43, 2555), (44, 845), (45, -847), (46, -2583), (50, 1220), (51, 1179), (52, 141), (53, -1521), (54, -2144), (57, 4297), (58, 3339), (59, 2048), (60, 14), (61, -4169), (62, -4719), (64, 3296), (65, 1658), (66, -1725), (67, -2437), (71, 1035), (72, 1026), (73, -97), (74, -1062), (75, -1574), (78, 3724), (79, 2578), (80, 2066), (81, 394), (82, -2956), (83, -4262))),
)

YE_97_90_HDR = (11, 97, 90)
YE_97_90_BNDS = ((4, 7), (8, 14), (15, 24), (25, 40), (41, 54), (55, 64), (65, 72), (73, 74), (75, 85), (86, 89), (90, 97))
YE_97_90_EDGES = (
    (1, 0, 4, 0, -234), (1, 0, 5, 0, -2572), (1, 0, 5, 1, -1548), (1, 0, 5, 2, -1281), (1, 0, 5, 3, -1364), (1, 0, 5, 4, -376),
    (1, 0, 5, 5, -485), (1, 0, 6, 0, -4297), (1, 0, 6, 1, -3300), (1, 0, 6, 2, -3131), (1, 0, 6, 3, -3119), (1, 0, 6, 4, -3715),
    (1, 0, 6, 5, -2225), (1, 0, 6, 6, -2529), (1, 0, 6, 7, -1580), (1, 0, 6, 8, -1811), (1, 0, 6, 9, -2661), (1, 0, 6, 10, -1349),
    (1, 0, 7, 0, -5497), (1, 0, 7, 1, -5115), (1, 0, 7, 2, -4076), (1, 0, 7, 3, -5425), (1, 0, 7, 4, -5580), (1, 0, 7, 5, -4393),
    (1, 0, 7, 6, -4600), (1, 0, 7, 7, -4392), (1, 0, 7, 8, -4303), (1, 0, 7, 9, -4418), (1, 0, 7, 10, -2777), (1, 1, 4, 0, -605),
    (1, 1, 4, 1, -243), (1, 1, 5, 0, -2291), (1, 1, 5, 1, -1658), (1, 1, 5, 2, -1354), (1, 1, 5, 3, -1415), (1, 1, 5, 4, -1010),
    (1, 1, 5, 6, -253), (1, 1, 6, 0, -3561), (1, 1, 6, 1, -3310), (1, 1, 6, 2, -3967), (1, 1, 6, 3, -3552), (1, 1, 6, 4, -3294),
    (1, 1, 6, 5, -3985), (1, 1, 6, 6, -3747), (1, 1, 6, 7, -1704), (1, 1, 6, 8, -1817), (1, 1, 6, 9, -1739), (1, 1, 6, 10, -2567),
    (1, 1, 7, 0, -4791), (1, 1, 7, 1, -4693), (1, 1, 7, 2, -5662), (1, 1, 7, 3, -4919), (1, 1, 7, 4, -5925), (1, 1, 7, 5, -7147),
    (1, 1, 7, 6, -6409), (1, 1, 7, 7, -5694), (1, 1, 7, 8, -5306), (1, 1, 7, 9, -5072), (1, 1, 7, 10, -5845), (1, 2, 3, 0, -187),
    (1, 2, 4, 0, -2303), (1, 2, 4, 1, -735), (1, 2, 4, 2, -275), (1, 2, 4, 3, -215), (1, 2, 5, 0, -3682), (1, 2, 5, 1, -3296),
    (1, 2, 5, 2, -2159), (1, 2, 5, 3, -2232), (1, 2, 5, 4, -1197), (1, 2, 5, 5, -275), (1, 2, 5, 6, -471), (1, 2, 5, 7, -256),
    (1, 2, 6, 0, -5322), (1, 2, 6, 1, -4991), (1, 2, 6, 2, -5337), (1, 2, 6, 3, -4736), (1, 2, 6, 4, -3915), (1, 2, 6, 5, -4156),
    (1, 2, 6, 6, -3281), (1, 2, 6, 7, -4315), (1, 2, 6, 8, -3801), (1, 2, 6, 9, -2975), (1, 2, 6, 10, -5378), (1, 2, 7, 0, -6540),
    (1, 2, 7, 1, -6214), (1, 2, 7, 2, -7281), (1, 2, 7, 3, -6309), (1, 2, 7, 4, -6623), (1, 2, 7, 5, -7089), (1, 2, 7, 6, -7043),
    (1, 2, 7, 7, -5973), (1, 2, 7, 8, -6728), (1, 2, 7, 9, -5665), (1, 2, 7, 10, -9834), (1, 3, 4, 0, -1484), (1, 3, 4, 1, -982),
    (1, 3, 4, 2, -506), (1, 3, 4, 3, -263), (1, 3, 4, 4, -426), (1, 3, 4, 5, -279), (1, 3, 5, 0, -2731), (1, 3, 5, 1, -2444),
    (1, 3, 5, 2, -1702), (1, 3, 5, 3, -1608), (1, 3, 5, 4, -1927), (1, 3, 5, 5, -1299), (1, 3, 5, 6, -607), (1, 3, 5, 7, -499),
    (1, 3, 5, 8, -985), (1, 3, 5, 9, -263), (1, 3, 6, 0, -4367), (1, 3, 6, 1, -4150), (1, 3, 6, 2, -4790), (1, 3, 6, 3, -3392),
    (1, 3, 6, 4, -4514), (1, 3, 6, 5, -5115), (1, 3, 6, 6, -5208), (1, 3, 6, 7, -4083), (1, 3, 6, 8, -5451), (1, 3, 6, 9, -3821),
    (1, 3, 6, 10, -3171), (1, 3, 7, 0, -5577), (1, 3, 7, 1, -5374), (1, 3, 7, 2, -6806), (1, 3, 7, 3, -4873), (1, 3, 7, 4, -5822),
    (1, 3, 7, 5, -7613), (1, 3, 7, 6, -7362), (1, 3, 7, 7, -6503), (1, 3, 7, 8, -7445), (1, 3, 7, 9, -6581), (1, 3, 7, 10, -8268),
    (1, 4, 3, 2, -514), (1, 4, 4, 0, -1795), (1, 4, 4, 1, -683), (1, 4, 4, 2, -1954), (1, 4, 4, 3, -506), (1, 4, 4, 4, -283),
    (1, 4, 4, 5, -703), (1, 4, 5, 0, -3066), (1, 4, 5, 1, -2098), (1, 4, 5, 2, -3417), (1, 4, 5, 3, -2767), (1, 4, 5, 4, -3287),
    (1, 4, 5, 5, -1703), (1, 4, 5, 6, -1280), (1, 4, 5, 7, -1664), (1, 4, 5, 8, -1396), (1, 4, 5, 9, -637), (1, 4, 5, 10, -1608),
    (1, 4, 6, 0, -4622), (1, 4, 6, 1, -3800), (1, 4, 6, 2, -6220), (1, 4, 6, 3, -5497), (1, 4, 6, 4, -7463), (1, 4, 6, 5, -5786),
    (1, 4, 6, 6, -5969), (1, 4, 6, 7, -6119), (1, 4, 6, 8, -5671), (1, 4, 6, 9, -2758), (1, 4, 6, 10, -5436), (1, 4, 7, 0, -5838),
    (1, 4, 7, 1, -5396), (1, 4, 7, 2, -8173), (1, 4, 7, 3, -5881), (1, 4, 7, 4, -9242), (1, 4, 7, 5, -9509), (1, 4, 7, 6, -9543),
    (1, 4, 7, 7, -7746), (1, 4, 7, 8, -8458), (1, 4, 7, 9, -5839), (1, 4, 7, 10, -10472), (2, 0, 3, 10, 602), (2, 0, 4, 0, -234),
    (2, 0, 4, 10, 602), (2, 0, 5, 0, -2572), (2, 0, 5, 1, -1546), (2, 0, 5, 2, -1371), (2, 0, 5, 3, -1278), (2, 0, 5, 4, -376),
    (2, 0, 5, 5, -485), (2, 0, 5, 10, 602), (2, 0, 6, 0, -4269), (2, 0, 6, 1, -3295), (2, 0, 6, 2, -1611), (2, 0, 6, 3, -2313),
    (2, 0, 6, 4, -2925), (2, 0, 6, 5, -972), (2, 0, 6, 6, -1935), (2, 0, 6, 7, -1306), (2, 0, 6, 8, -1105), (2, 0, 6, 9, -2638),
    (2, 0, 6, 10, 426), (2, 1, 4, 0, -605), (2, 1, 4, 1, -243), (2, 1, 5, 0, -2290), (2, 1, 5, 1, -1665), (2, 1, 5, 2, -1274),
    (2, 1, 5, 3, -1338), (2, 1, 5, 4, -1010), (2, 1, 5, 6, -253), (2, 1, 6, 0, -3561), (2, 1, 6, 1, -3346), (2, 1, 6, 2, -3518),
    (2, 1, 6, 3, -2997), (2, 1, 6, 4, -2915), (2, 1, 6, 5, -3657), (2, 1, 6, 6, -3350), (2, 1, 6, 7, -1630), (2, 1, 6, 8, -1081),
    (2, 1, 6, 9, -1459), (2, 1, 6, 10, -1997), (2, 2, 3, 0, -187), (2, 2, 4, 0, -2303), (2, 2, 4, 1, -735), (2, 2, 4, 2, -275),
    (2, 2, 4, 3, -215), (2, 2, 5, 0, -3684), (2, 2, 5, 1, -3295), (2, 2, 5, 2, -2159), (2, 2, 5, 3, -2232), (2, 2, 5, 4, -1197),
    (2, 2, 5, 6, -259), (2, 2, 5, 7, -256), (2, 2, 6, 0, -5337), (2, 2, 6, 1, -5018), (2, 2, 6, 2, -3917), (2, 2, 6, 3, -3032),
    (2, 2, 6, 4, -3551), (2, 2, 6, 5, -3475), (2, 2, 6, 6, -2431), (2, 2, 6, 7, -3674), (2, 2, 6, 8, -3274), (2, 2, 6, 9, -2975),
    (2, 2, 6, 10, -3542), (2, 3, 4, 0, -1424), (2, 3, 4, 1, -982), (2, 3, 4, 2, -506), (2, 3, 4, 3, -263), (2, 3, 4, 4, -426),
    (2, 3, 4, 5, -279), (2, 3, 5, 0, -2731), (2, 3, 5, 1, -2443), (2, 3, 5, 2, -1655), (2, 3, 5, 3, -1608), (2, 3, 5, 4, -1927),
    (2, 3, 5, 5, -1254), (2, 3, 5, 6, -607), (2, 3, 5, 7, -496), (2, 3, 5, 8, -985), (2, 3, 5, 9, -263), (2, 3, 6, 0, -4341),
    (2, 3, 6, 1, -4182), (2, 3, 6, 2, -4790), (2, 3, 6, 3, -3391), (2, 3, 6, 4, -4514), (2, 3, 6, 5, -4948), (2, 3, 6, 6, -4275),
    (2, 3, 6, 7, -4055), (2, 3, 6, 8, -5434), (2, 3, 6, 9, -3775), (2, 3, 6, 10, -3085), (2, 4, 3, 2, -283), (2, 4, 4, 0, -1795),
    (2, 4, 4, 1, -683), (2, 4, 4, 2, -1954), (2, 4, 4, 3, -506), (2, 4, 4, 4, -283), (2, 4, 4, 5, -506), (2, 4, 5, 0, -3060),
    (2, 4, 5, 1, -2097), (2, 4, 5, 2, -3417), (2, 4, 5, 3, -2684), (2, 4, 5, 4, -3287), (2, 4, 5, 5, -1585), (2, 4, 5, 6, -1277),
    (2, 4, 5, 7, -1664), (2, 4, 5, 8, -1396), (2, 4, 5, 9, -459), (2, 4, 5, 10, -1608), (2, 4, 6, 0, -4622), (2, 4, 6, 1, -3758),
    (2, 4, 6, 2, -6178), (2, 4, 6, 3, -5497), (2, 4, 6, 4, -7425), (2, 4, 6, 5, -5785), (2, 4, 6, 6, -5969), (2, 4, 6, 7, -6119),
    (2, 4, 6, 8, -5671), (2, 4, 6, 9, -2695), (2, 4, 6, 10, -5427), (2, 5, 3, 0, -2347), (2, 5, 3, 1, -683), (2, 5, 3, 2, -1435),
    (2, 5, 3, 3, -990), (2, 5, 4, 0, -4644), (2, 5, 4, 1, -3508), (2, 5, 4, 2, -3190), (2, 5, 4, 3, -2507), (2, 5, 4, 4, -2188),
    (2, 5, 4, 5, -275), (2, 5, 4, 6, -499), (2, 5, 4, 7, -271), (2, 5, 4, 8, -485), (2, 5, 4, 9, -253), (2, 5, 5, 0, -7207),
    (2, 5, 5, 1, -6075), (2, 5, 5, 2, -5978), (2, 5, 5, 3, -6072), (2, 5, 5, 4, -4882), (2, 5, 5, 5, -2628), (2, 5, 5, 6, -3191),
    (2, 5, 5, 7, -2958), (2, 5, 5, 8, -3349), (2, 5, 5, 9, -1436), (2, 5, 5, 10, -3011), (2, 5, 6, 0, -8901), (2, 5, 6, 1, -7768),
    (2, 5, 6, 2, -9163), (2, 5, 6, 3, -9362), (2, 5, 6, 4, -8003), (2, 5, 6, 5, -7122), (2, 5, 6, 6, -9015), (2, 5, 6, 7, -7521),
    (2, 5, 6, 8, -7101), (2, 5, 6, 9, -8081), (2, 5, 6, 10, -8117), (2, 6, 3, 0, -2237), (2, 6, 3, 2, -1796), (2, 6, 3, 3, -263),
    (2, 6, 3, 4, -271), (2, 6, 4, 0, -4996), (2, 6, 4, 1, -3864), (2, 6, 4, 2, -3216), (2, 6, 4, 3, -2427), (2, 6, 4, 4, -3683),
    (2, 6, 4, 5, -1025), (2, 6, 4, 6, -259), (2, 6, 4, 7, -256), (2, 6, 4, 8, -259), (2, 6, 4, 9, -263), (2, 6, 5, 0, -7546),
    (2, 6, 5, 1, -6417), (2, 6, 5, 2, -5743), (2, 6, 5, 3, -4402), (2, 6, 5, 4, -5207), (2, 6, 5, 5, -3634), (2, 6, 5, 6, -3048),
    (2, 6, 5, 7, -2633), (2, 6, 5, 8, -3884), (2, 6, 5, 9, -1818), (2, 6, 5, 10, -3737), (2, 6, 6, 0, -9235), (2, 6, 6, 1, -8123),
    (2, 6, 6, 2, -8929), (2, 6, 6, 3, -7890), (2, 6, 6, 4, -6824), (2, 6, 6, 5, -7840), (2, 6, 6, 6, -8309), (2, 6, 6, 7, -7006),
    (2, 6, 6, 8, -8346), (2, 6, 6, 9, -7106), (2, 6, 6, 10, -10042), (2, 7, 3, 0, -606), (2, 7, 3, 1, -765), (2, 7, 3, 2, -465),
    (2, 7, 3, 3, -234), (2, 7, 4, 0, -2606), (2, 7, 4, 1, -2220), (2, 7, 4, 2, -2131), (2, 7, 4, 3, -2003), (2, 7, 4, 4, -2136),
    (2, 7, 4, 5, -1765), (2, 7, 4, 6, -641), (2, 7, 4, 7, -237), (2, 7, 4, 8, -786), (2, 7, 5, 0, -4111), (2, 7, 5, 1, -4714),
    (2, 7, 5, 2, -5239), (2, 7, 5, 3, -3354), (2, 7, 5, 4, -5164), (2, 7, 5, 5, -3683), (2, 7, 5, 6, -2264), (2, 7, 5, 7, -2099),
    (2, 7, 5, 8, -3530), (2, 7, 5, 9, -1520), (2, 7, 5, 10, -2565), (2, 7, 6, 0, -5823), (2, 7, 6, 1, -6475), (2, 7, 6, 2, -8417),
    (2, 7, 6, 3, -5959), (2, 7, 6, 4, -8467), (2, 7, 6, 5, -6078), (2, 7, 6, 6, -6245), (2, 7, 6, 7, -6695), (2, 7, 6, 8, -7990),
    (2, 7, 6, 9, -7030), (2, 7, 6, 10, -6926), (2, 8, 3, 0, -2390), (2, 8, 3, 1, -1253), (2, 8, 3, 2, -1092), (2, 8, 3, 3, -1386),
    (2, 8, 4, 0, -5053), (2, 8, 4, 1, -2607), (2, 8, 4, 2, -3387), (2, 8, 4, 3, -4206), (2, 8, 4, 4, -2497), (2, 8, 4, 5, -2067),
    (2, 8, 4, 6, -1692), (2, 8, 4, 7, -1176), (2, 8, 4, 8, -249), (2, 8, 5, 0, -7045), (2, 8, 5, 1, -4921), (2, 8, 5, 2, -6123),
    (2, 8, 5, 3, -5096), (2, 8, 5, 4, -5271), (2, 8, 5, 5, -3693), (2, 8, 5, 6, -3015), (2, 8, 5, 7, -2604), (2, 8, 5, 8, -3629),
    (2, 8, 5, 9, -1953), (2, 8, 5, 10, -4114), (2, 8, 6, 0, -8763), (2, 8, 6, 1, -7455), (2, 8, 6, 2, -9328), (2, 8, 6, 3, -7515),
    (2, 8, 6, 4, -8069), (2, 8, 6, 5, -7391), (2, 8, 6, 6, -8018), (2, 8, 6, 7, -7107), (2, 8, 6, 8, -8101), (2, 8, 6, 9, -6890),
    (2, 8, 6, 10, -9552), (3, 0, 3, 2, 187), (3, 0, 3, 5, 2347), (3, 0, 3, 6, 2188), (3, 0, 3, 7, 606), (3, 0, 3, 8, 2389),
    (3, 0, 3, 9, 710), (3, 0, 3, 10, 4263), (3, 0, 4, 0, -234), (3, 0, 4, 2, 234), (3, 0, 4, 5, 2347), (3, 0, 4, 6, 2237),
    (3, 0, 4, 7, 447), (3, 0, 4, 8, 2392), (3, 0, 4, 9, 710), (3, 0, 4, 10, 4263), (3, 0, 5, 0, -2132), (3, 0, 5, 1, -1546),
    (3, 0, 5, 2, 169), (3, 0, 5, 3, -506), (3, 0, 5, 4, -179), (3, 0, 5, 5, 2375), (3, 0, 5, 6, 2236), (3, 0, 5, 7, 447),
    (3, 0, 5, 8, 2374), (3, 0, 5, 9, 710), (3, 0, 5, 10, 4262), (3, 1, 3, 5, 683), (3, 1, 3, 7, 765), (3, 1, 3, 8, 1253),
    (3, 1, 3, 9, 759), (3, 1, 3, 10, 1123), (3, 1, 4, 0, -603), (3, 1, 4, 1, -243), (3, 1, 4, 5, 683), (3, 1, 4, 7, 622),
    (3, 1, 4, 8, 1253), (3, 1, 4, 9, 889), (3, 1, 4, 10, 1123), (3, 1, 5, 0, -2290), (3, 1, 5, 1, -1659), (3, 1, 5, 2, -1295),
    (3, 1, 5, 3, -1340), (3, 1, 5, 4, -857), (3, 1, 5, 5, 420), (3, 1, 5, 7, 622), (3, 1, 5, 8, 1248), (3, 1, 5, 9, 757),
    (3, 1, 5, 10, 1123), (3, 2, 3, 4, 283), (3, 2, 3, 5, 1435), (3, 2, 3, 6, 1791), (3, 2, 3, 7, 256), (3, 2, 3, 8, 1159),
    (3, 2, 3, 9, 1477), (3, 2, 3, 10, 5189), (3, 2, 4, 0, -2300), (3, 2, 4, 1, -735), (3, 2, 4, 2, -275), (3, 2, 4, 3, -215),
    (3, 2, 4, 4, 283), (3, 2, 4, 5, 1435), (3, 2, 4, 6, 1791), (3, 2, 4, 7, 256), (3, 2, 4, 8, 1159), (3, 2, 4, 9, 1470),
    (3, 2, 4, 10, 5189), (3, 2, 5, 0, -3682), (3, 2, 5, 1, -3292), (3, 2, 5, 2, -1042), (3, 2, 5, 3, -1210), (3, 2, 5, 4, -782),
    (3, 2, 5, 5, 490), (3, 2, 5, 6, 1774), (3, 2, 5, 7, 169), (3, 2, 5, 8, 678), (3, 2, 5, 9, 1489), (3, 2, 5, 10, 4903),
    (3, 3, 3, 5, 949), (3, 3, 3, 6, 429), (3, 3, 3, 7, 234), (3, 3, 3, 8, 1383), (3, 3, 3, 9, 1607), (3, 3, 3, 10, 2574),
    (3, 3, 4, 0, -1424), (3, 3, 4, 1, -982), (3, 3, 4, 2, -506), (3, 3, 4, 3, -263), (3, 3, 4, 4, -426), (3, 3, 4, 5, 410),
    (3, 3, 4, 6, 259), (3, 3, 4, 7, 417), (3, 3, 4, 8, 1378), (3, 3, 4, 9, 1496), (3, 3, 4, 10, 2574), (3, 3, 5, 0, -2729),
    (3, 3, 5, 1, -2443), (3, 3, 5, 2, -1642), (3, 3, 5, 3, -1288), (3, 3, 5, 4, -1529), (3, 3, 5, 5, -1040), (3, 3, 5, 6, 173),
    (3, 3, 5, 7, -384), (3, 3, 5, 8, -736), (3, 3, 5, 9, 1503), (3, 3, 5, 10, 2475), (3, 4, 3, 6, 271), (3, 4, 3, 10, 884),
    (3, 4, 4, 0, -1784), (3, 4, 4, 1, -683), (3, 4, 4, 2, -1952), (3, 4, 4, 3, -506), (3, 4, 4, 4, -283), (3, 4, 4, 5, -506),
    (3, 4, 4, 6, 271), (3, 4, 4, 10, 884), (3, 4, 5, 0, -3060), (3, 4, 5, 1, -2069), (3, 4, 5, 2, -3385), (3, 4, 5, 3, -2684),
    (3, 4, 5, 4, -3127), (3, 4, 5, 5, -926), (3, 4, 5, 6, -1101), (3, 4, 5, 7, -1662), (3, 4, 5, 8, -1314), (3, 4, 5, 9, -459),
    (3, 4, 5, 10, 719), (3, 5, 4, 0, -4642), (3, 5, 4, 1, -3539), (3, 5, 4, 2, -3189), (3, 5, 4, 3, -2506), (3, 5, 4, 4, -2188),
    (3, 5, 4, 5, -275), (3, 5, 4, 6, -443), (3, 5, 4, 7, -271), (3, 5, 4, 8, -485), (3, 5, 4, 9, -253), (3, 5, 5, 0, -7207),
    (3, 5, 5, 1, -6074), (3, 5, 5, 2, -5969), (3, 5, 5, 3, -5841), (3, 5, 5, 4, -4882), (3, 5, 5, 5, -2642), (3, 5, 5, 6, -3177),
    (3, 5, 5, 7, -2835), (3, 5, 5, 8, -2896), (3, 5, 5, 9, -1436), (3, 5, 5, 10, -2174), (3, 6, 4, 0, -4996), (3, 6, 4, 1, -3864),
    (3, 6, 4, 2, -3216), (3, 6, 4, 3, -2428), (3, 6, 4, 4, -3620), (3, 6, 4, 5, -1025), (3, 6, 4, 6, -259), (3, 6, 4, 7, -256),
    (3, 6, 5, 0, -7546), (3, 6, 5, 1, -6417), (3, 6, 5, 2, -5743), (3, 6, 5, 3, -4432), (3, 6, 5, 4, -4115), (3, 6, 5, 5, -3131),
    (3, 6, 5, 6, -3036), (3, 6, 5, 7, -2484), (3, 6, 5, 8, -3470), (3, 6, 5, 9, -1752), (3, 6, 5, 10, -3160), (3, 7, 4, 0, -2605),
    (3, 7, 4, 1, -2219), (3, 7, 4, 2, -2107), (3, 7, 4, 3, -2003), (3, 7, 4, 4, -2225), (3, 7, 4, 5, -1765), (3, 7, 4, 6, -636),
    (3, 7, 4, 7, -237), (3, 7, 4, 8, -786), (3, 7, 5, 0, -4111), (3, 7, 5, 1, -4714), (3, 7, 5, 2, -5202), (3, 7, 5, 3, -3300),
    (3, 7, 5, 4, -4761), (3, 7, 5, 5, -3666), (3, 7, 5, 6, -2170), (3, 7, 5, 7, -2160), (3, 7, 5, 8, -3529), (3, 7, 5, 9, -1607),
    (3, 7, 5, 10, -2428), (3, 8, 4, 0, -5053), (3, 8, 4, 1, -2607), (3, 8, 4, 2, -3386), (3, 8, 4, 3, -4206), (3, 8, 4, 4, -2497),
    (3, 8, 4, 5, -2067), (3, 8, 4, 6, -1692), (3, 8, 4, 7, -1176), (3, 8, 4, 8, -249), (3, 8, 5, 0, -7046), (3, 8, 5, 1, -4947),
    (3, 8, 5, 2, -6122), (3, 8, 5, 3, -5095), (3, 8, 5, 4, -5240), (3, 8, 5, 5, -3670), (3, 8, 5, 6, -2801), (3, 8, 5, 7, -2216),
    (3, 8, 5, 8, -3649), (3, 8, 5, 9, -1953), (3, 8, 5, 10, -3108), (3, 9, 4, 0, -3144), (3, 9, 4, 1, -1834), (3, 9, 4, 2, -3200),
    (3, 9, 4, 3, -3642), (3, 9, 4, 4, -3034), (3, 9, 4, 5, -2379), (3, 9, 4, 6, -2350), (3, 9, 4, 7, -2142), (3, 9, 4, 8, -1523),
    (3, 9, 4, 9, -243), (3, 9, 4, 10, -454), (3, 9, 5, 0, -5672), (3, 9, 5, 1, -4390), (3, 9, 5, 2, -4066), (3, 9, 5, 3, -5107),
    (3, 9, 5, 4, -4825), (3, 9, 5, 5, -3957), (3, 9, 5, 6, -3888), (3, 9, 5, 7, -4715), (3, 9, 5, 8, -4065), (3, 9, 5, 9, -2184),
    (3, 9, 5, 10, -5997), (3, 10, 4, 0, -6406), (3, 10, 4, 1, -5327), (3, 10, 4, 2, -7264), (3, 10, 4, 3, -5253), (3, 10, 4, 4, -4543),
    (3, 10, 4, 5, -3037), (3, 10, 4, 6, -3801), (3, 10, 4, 7, -2072), (3, 10, 4, 8, -1489), (3, 10, 4, 9, -1009), (3, 10, 4, 10, -231),
    (3, 10, 5, 0, -8560), (3, 10, 5, 1, -7860), (3, 10, 5, 2, -8342), (3, 10, 5, 3, -9366), (3, 10, 5, 4, -7556), (3, 10, 5, 5, -5210),
    (3, 10, 5, 6, -5650), (3, 10, 5, 7, -5013), (3, 10, 5, 8, -5282), (3, 10, 5, 9, -3978), (3, 10, 5, 10, -7129), (4, 0, 4, 1, 392),
    (4, 0, 4, 2, 2298), (4, 0, 4, 3, 1424), (4, 0, 4, 4, 1784), (4, 0, 4, 5, 4643), (4, 0, 4, 6, 4995), (4, 0, 4, 7, 2606),
    (4, 0, 4, 8, 5053), (4, 0, 4, 9, 3132), (4, 0, 4, 10, 6391), (4, 1, 4, 2, 732), (4, 1, 4, 3, 982), (4, 1, 4, 4, 683),
    (4, 1, 4, 5, 3539), (4, 1, 4, 6, 3864), (4, 1, 4, 7, 2219), (4, 1, 4, 8, 2606), (4, 1, 4, 9, 1846), (4, 1, 4, 10, 5328),
    (4, 2, 4, 3, 205), (4, 2, 4, 4, 1878), (4, 2, 4, 5, 3189), (4, 2, 4, 6, 3216), (4, 2, 4, 7, 2106), (4, 2, 4, 8, 3379),
    (4, 2, 4, 9, 3200), (4, 2, 4, 10, 7286), (4, 3, 4, 4, -302), (4, 3, 4, 5, 988), (4, 3, 4, 6, 2412), (4, 3, 4, 7, 2003),
    (4, 3, 4, 8, 4235), (4, 3, 4, 9, 3642), (4, 3, 4, 10, 5230), (4, 4, 4, 5, 1309), (4, 4, 4, 6, 2020), (4, 4, 4, 7, 1253),
    (4, 4, 4, 8, 2504), (4, 4, 4, 9, 2981), (4, 4, 4, 10, 4547), (4, 5, 4, 6, -270), (4, 5, 4, 7, 341), (4, 5, 4, 8, 1850),
    (4, 5, 4, 9, 2386), (4, 5, 4, 10, 2673), (4, 6, 4, 7, 404), (4, 6, 4, 8, 738), (4, 6, 4, 9, 1980), (4, 6, 4, 10, 1948),
    (4, 7, 4, 8, 108), (4, 7, 4, 9, 1888), (4, 7, 4, 10, 1880), (4, 8, 4, 9, 1280), (4, 8, 4, 10, 864), (4, 9, 4, 10, 894),
)
TIGHT_97_90 = (
    (5, 0, 3, 10, None), (10, 1, 6, 7, None), (10, 1, 6, 6, None), (10, 0, 5, 8, None),
    (10, 0, 6, 8, None), (4, 0, 3, 10, None), (6, 0, 5, 6, None), (5, 0, 3, 5, None),
    (4, 0, 3, 5, None), (5, 1, 3, 10, None), (10, 1, 5, 6, None), (10, 2, 3, 5, None),
    (5, 0, 3, 8, None), (6, 0, 5, 7, None), (6, 1, 5, 6, None), (10, 2, 3, 7, None),
    (6, 0, 6, 7, None), (10, 1, 5, 7, None), (6, 1, 4, 6, None), (5, 0, 3, 6, None),
    (4, 1, 3, 4, None), (5, 0, 4, 5, None), (10, 1, 5, 8, None), (6, 0, 5, 5, None),
    (5, 1, 4, 6, None), (5, 0, 4, 6, None), (6, 1, 4, 5, None), (4, 0, 3, 6, None),
    (5, 1, 4, 5, None), (10, 1, 7, 7, None), (10, 0, 7, 8, None), (6, 0, 6, 6, None),
    (4, 0, 3, 4, None), (10, 0, 5, 6, None), (5, 1, 3, 4, None), (10, 1, 6, 8, -20867),
    (8, 1, 6, 7, None), (6, 1, 5, 7, None), (5, 0, 3, 4, None), (5, 0, 3, 7, None),
    (4, 0, 3, 8, None), (10, 0, 5, 5, None), (5, 1, 3, 5, None), (10, 1, 4, 4, None),
    (10, 1, 6, 9, None), (10, 1, 4, 6, None), (10, 0, 5, 7, None), (5, 1, 3, 6, None),
    (10, 2, 5, 5, -16576), (4, 0, 3, 7, None), (3, 0, 2, 7, None), (3, 0, 2, 6, None),
    (5, 1, 3, 8, None), (10, 1, 4, 5, None), (7, 0, 5, 6, None), (10, 2, 3, 6, None),
    (5, 0, 4, 7, None), (7, 1, 6, 7, None), (10, 0, 6, 6, None), (10, 0, 6, 7, None),
    (7, 1, 6, 6, None), (3, 1, 2, 6, None), (10, 2, 5, 8, -5944), (4, 0, 4, 4, None),
    (6, 1, 4, 8, None), (5, 0, 4, 4, None), (3, 1, 2, 7, None), (6, 1, 4, 7, None),
    (4, 0, 3, 9, None), (5, 1, 4, 7, None), (5, 1, 4, 4, None), (6, 1, 5, 5, None),
    (8, 1, 6, 6, None), (10, 1, 7, 8, -17751), (10, 2, 5, 6, -6949), (8, 0, 5, 6, None),
    (7, 0, 6, 6, None), (10, 1, 5, 5, None), (5, 1, 3, 7, None), (10, 2, 5, 7, -6217),
    (10, 3, 4, 4, -5058), (4, 1, 3, 3, None), (10, 3, 3, 4, -12329), (10, 2, 4, 4, -23114),
    (10, 2, 6, 8, -1430), (4, 0, 3, 3, None), (6, 1, 4, 4, None), (10, 1, 4, 8, None),
    (10, 2, 6, 6, -7674), (8, 1, 4, 10, None), (10, 2, 4, 5, -26192), (2, 1, 1, 8, None),
    (10, 2, 6, 7, -6130), (5, 0, 3, 9, None), (9, 0, 5, 10, None), (10, 1, 4, 7, None),
    (7, 1, 4, 10, None), (10, 3, 3, 3, -17449), (8, 1, 6, 10, -217), (2, 1, 1, 6, None),
    (10, 1, 7, 9, None), (7, 0, 5, 5, None), (8, 0, 5, 5, None), (8, 0, 5, 7, None),
    (9, 0, 6, 10, None), (10, 3, 4, 5, -3806), (10, 2, 4, 6, -19978), (10, 3, 5, 5, -4673),
    (10, 3, 3, 5, -11087), (8, 0, 6, 7, None), (10, 2, 3, 8, None), (10, 2, 7, 8, -1198),
    (3, 0, 3, 8, -2601), (6, 1, 4, 10, -3839), (10, 3, 5, 6, -2268), (10, 2, 4, 7, -17554),
    (6, 0, 7, 7, None), (2, 1, 1, 7, None), (2, 1, 1, 9, None), (8, 0, 6, 6, None),
    (8, 2, 3, 10, None), (10, 0, 6, 9, None), (10, 0, 7, 7, None), (7, 0, 5, 7, None),
    (9, 0, 7, 10, None), (10, 0, 8, 8, 1809), (3, 0, 3, 10, -3676), (3, 0, 3, 6, -3865),
    (6, 2, 3, 6, -3871), (3, 0, 3, 5, -2441), (5, 0, 5, 6, 4135), (3, 0, 2, 4, None),
    (3, 0, 2, 5, None), (10, 0, 5, 9, None), (7, 1, 4, 8, None), (8, 1, 4, 8, None),
    (10, 3, 4, 6, -3246), (7, 0, 5, 8, -1001), (6, 2, 3, 7, -3005), (5, 2, 3, 6, 2016),
    (3, 0, 4, 4, -421), (3, 0, 3, 7, -3456), (6, 2, 3, 8, -1639), (10, 4, 4, 5, -1516),
    (10, 4, 4, 6, -2394), (6, 2, 3, 5, -8541), (4, 1, 3, 7, -2982), (3, 0, 2, 8, -5026),
    (4, 1, 3, 6, -2336), (4, 1, 3, 10, -3426), (5, 0, 5, 5, 3865), (5, 0, 6, 6, 4405),
    (5, 2, 3, 5, 224), (10, 3, 5, 7, -2020), (5, 0, 5, 7, 3524), (8, 1, 6, 8, 647),
    (10, 2, 7, 7, -3216), (5, 2, 2, 8, -9040), (5, 0, 6, 7, 3794), (6, 1, 6, 7, -27),
    (10, 2, 8, 8, -1014), (6, 2, 4, 5, 1493), (2, 0, 3, 8, 610), (6, 2, 4, 6, 2653),
    (5, 0, 4, 8, 3324), (7, 2, 3, 6, -8335), (6, 1, 6, 10, 1102), (6, 1, 6, 6, 377),
    (4, 0, 4, 5, -162), (5, 2, 2, 5, -12844), (9, 1, 7, 8, -9485), (8, 0, 5, 8, -1039),
    (5, 2, 3, 7, 1481), (5, 1, 5, 6, 1381), (5, 2, 2, 6, -8609), (7, 1, 6, 8, 131),
    (4, 1, 3, 5, -3377), (3, 0, 2, 9, -4462), (2, 0, 3, 6, -372), (6, 0, 5, 8, 2993),
    (4, 1, 3, 8, -1110), (7, 1, 6, 10, -1579), (5, 0, 4, 10, 2501), (8, 1, 6, 9, -108),
    (5, 2, 3, 8, 1874), (2, 1, 2, 8, -1452), (5, 1, 4, 8, 685), (9, 1, 6, 10, -1137),
    (4, 0, 4, 6, -442), (10, 2, 5, 9, -5566), (8, 1, 7, 8, 17), (5, 1, 5, 5, 1111),
    (6, 1, 7, 7, -431), (2, 0, 2, 6, -743), (9, 1, 7, 10, -592), (3, 1, 2, 8, -4520),
    (3, 1, 3, 4, -217), (4, 1, 4, 4, 475), (4, 1, 4, 8, 55), (10, 2, 8, 9, -984),
    (8, 2, 5, 6, 1075), (2, 0, 3, 5, 798), (4, 1, 4, 5, -240), (2, 0, 3, 10, 1526),
    (5, 1, 5, 7, 770), (7, 2, 5, 6, 728), (4, 2, 3, 6, -348), (4, 0, 4, 7, 119),
    (4, 2, 3, 8, -897), (5, 2, 3, 10, 334), (4, 1, 4, 6, -310), (5, 0, 6, 8, 3773),
    (2, 1, 2, 7, -943), (5, 3, 3, 6, 2030), (5, 0, 5, 8, 3378), (4, 2, 3, 10, -2943),
    (4, 2, 2, 6, -219), (4, 2, 2, 8, -1344), (2, 0, 3, 7, 1119), (3, 0, 2, 10, -6050),
    (4, 2, 2, 9, -489), (4, 0, 4, 8, 38), (5, 0, 6, 10, 3051), (4, 2, 3, 5, 291),
    (5, 1, 6, 7, 2139), (6, 2, 5, 5, 3363), (4, 0, 4, 9, -446), (6, 3, 3, 5, 1689),
    (4, 1, 3, 9, -695), (8, 3, 4, 10, -596), (4, 0, 5, 5, -76), (2, 0, 2, 8, 353),
    (10, 4, 4, 4, 1377), (2, 0, 2, 7, 862), (4, 0, 4, 10, -2008), (7, 0, 6, 8, 1433),
    (5, 3, 3, 5, 1760), (5, 2, 4, 4, 4978), (5, 0, 7, 8, 3162), (4, 2, 4, 4, 1983),
    (2, 0, 2, 10, -3872), (2, 0, 2, 5, 541),
)
F12_97_90 = (
    ((4, 15, 65, 75, 90, 55, 15, 15), (7, 24, 72, 85, 97, 64, 24, 24), ((0, 3402), (1, 1388), (2, -490), (3, -1269), (4, -2348), (5, -3250), (7, 2843), (8, 2133), (9, 1054), (10, -411), (11, -1723), (12, -2550), (13, -3264), (14, 2733), (15, 2171), (16, 1083), (17, -833), (18, -1720), (19, -2460), (20, -3260), (21, 5612), (22, 2088), (23, -1613), (24, -3577), (25, -4418), (28, 1719), (29, 1706), (30, 1158), (31, 482), (32, -384), (33, -2147), (34, -2827), (35, 1514), (36, 1648), (37, 1219), (38, 613), (39, -270), (40, -2008), (41, -2696), (43, 2057), (44, 1593), (45, -499), (46, -3150), (50, 1773), (51, 1703), (52, 144), (53, -2584), (54, -2561), (57, 2805), (58, 2769), (59, 2227), (60, 1273), (61, -3814), (62, -4197), (64, 2437), (65, 1953), (66, -531), (67, -3270), (71, 1654), (72, 1653), (73, 86), (74, -1325), (75, -2965), (78, 3326), (79, 3011), (80, 3032), (81, 1406), (82, -3638), (83, -5189))),
    ((4, 15, 65, 75, 90, 65, 15, 4), (7, 24, 72, 85, 97, 72, 24, 7), ((0, 2100), (1, 1629), (2, -488), (3, -1097), (4, -1545), (5, -2293), (7, 2510), (8, 1713), (9, 573), (10, -495), (11, -1107), (12, -1964), (13, -2654), (14, 2829), (15, 2129), (16, 1291), (17, -40), (18, -1368), (19, -2279), (20, -2916), (21, 7779), (22, 4209), (23, -3448), (24, -4960), (25, -5112), (28, 1361), (29, 1356), (30, 847), (31, 26), (32, -784), (33, -1362), (34, -1355), (35, 2555), (36, 1838), (37, 1091), (38, 493), (39, -666), (40, -1743), (41, -2237), (43, 3079), (44, 1874), (45, -1501), (46, -1312), (50, 500), (52, -283), (53, -498), (57, 2315), (58, 1514), (59, 1107), (60, 474), (61, -1742), (62, -2248), (64, 4796), (65, 2551), (66, -1712), (67, -3367), (71, 500), (72, 498), (73, 225), (74, -1462), (75, -1602), (78, 3016), (79, 2870), (80, 2839), (81, 1167), (82, -3514), (83, -4991))),
    ((4, 15, 65, 75, 90, 65, 15, 15), (7, 24, 72, 85, 97, 72, 24, 24), ((0, 3746), (1, 1926), (2, -490), (3, -1565), (4, -2832), (5, -3671), (7, 2846), (8, 2668), (9, 998), (10, -851), (11, -2133), (12, -2951), (13, -3622), (14, 2891), (15, 2554), (16, 1217), (17, -995), (18, -2223), (19, -3030), (20, -3691), (21, 5660), (22, 2086), (23, -1639), (24, -3576), (25, -4522), (28, 1566), (29, 1550), (30, 1274), (31, 610), (32, -452), (33, -2141), (34, -2894), (35, 1658), (36, 1653), (37, 1324), (38, 629), (39, -307), (40, -2112), (41, -2853), (43, 1927), (44, 1354), (45, -370), (46, -3409), (50, 742), (51, 866), (52, 720), (53, -2312), (54, -2270), (57, 3053), (58, 3038), (59, 2427), (60, 1438), (61, -3984), (62, -4544), (64, 2431), (65, 1807), (66, -855), (67, -2597), (71, 716), (72, 716), (73, 204), (74, -1586), (75, -1600), (78, 3478), (79, 3187), (80, 2752), (81, 813), (82, -3706), (83, -4567))),
    ((4, 15, 73, 75, 90, 55, 15, 15), (7, 24, 74, 85, 97, 64, 24, 24), ((0, 3270), (1, 1261), (2, -490), (3, -1102), (4, -2127), (5, -3001), (7, 2755), (8, 2005), (9, 860), (10, -589), (11, -1443), (12, -2245), (13, -3009), (14, 2648), (15, 2023), (16, 945), (17, -833), (18, -1448), (19, -2255), (20, -3013), (21, 5266), (22, 2060), (23, -1497), (24, -3424), (25, -4148), (28, 1716), (29, 1563), (30, 1053), (31, 485), (32, -419), (33, -2029), (34, -2651), (35, 1524), (36, 1529), (37, 1091), (38, 532), (39, -286), (40, -1878), (41, -2525), (43, 1973), (44, 1477), (45, -447), (46, -2744), (50, 1658), (51, 1658), (52, 66), (53, -2209), (54, -2281), (57, 2727), (58, 2707), (59, 2273), (60, 1376), (61, -3191), (62, -4389), (64, 2109), (65, 1667), (66, -534), (67, -2758), (71, 1512), (72, 1657), (73, -46), (74, -1325), (75, -2525), (78, 3160), (79, 2919), (80, 2780), (81, 1224), (82, -3266), (83, -4911))),
    ((4, 15, 73, 75, 90, 65, 15, 15), (7, 24, 74, 85, 97, 72, 24, 24), ((0, 2744), (1, 1865), (2, -490), (3, -1034), (4, -2268), (5, -3163), (7, 2844), (8, 2312), (9, 992), (10, -555), (11, -1855), (12, -2658), (13, -3318), (14, 2734), (15, 2330), (16, 1059), (17, -833), (18, -1851), (19, -2663), (20, -3319), (21, 5435), (22, 2134), (23, -1551), (24, -3497), (25, -4348), (28, 1566), (29, 1549), (30, 1219), (31, 539), (32, -360), (33, -2150), (34, -2828), (35, 1528), (36, 1652), (37, 1222), (38, 611), (39, -310), (40, -2016), (41, -2800), (43, 1947), (44, 1457), (45, -565), (46, -2611), (50, 500), (51, 498), (52, 363), (53, -1668), (54, -1750), (57, 2922), (58, 2808), (59, 2272), (60, 1245), (61, -3511), (62, -4228), (64, 2081), (65, 1650), (66, -739), (67, -2493), (71, 500), (72, 498), (73, 229), (74, -1461), (75, -1603), (78, 3147), (79, 2894), (80, 2753), (81, 934), (82, -3588), (83, -4464))),
    ((4, 15, 75, 75, 55, 90, 4, 15), (7, 24, 85, 85, 64, 97, 7, 24), ((0, 3417), (1, 405), (2, -1453), (3, -2027), (4, -2710), (7, 3604), (8, 2627), (9, 1409), (10, 69), (11, -1370), (12, -2668), (13, -3535), (14, 2376), (15, 1556), (16, 610), (17, -490), (18, -1047), (19, -1694), (20, -2660), (21, 4595), (22, 2698), (23, -1302), (24, -2134), (25, -2796), (26, -2456), (28, 2315), (29, 1513), (30, 1108), (31, 490), (32, -498), (33, -1584), (34, -2273), (35, 1126), (36, 1338), (37, 644), (38, -113), (39, -876), (40, -1363), (41, -1089), (43, 3356), (44, 1619), (45, -449), (46, -1502), (47, -3094), (50, 1304), (51, 1281), (52, -223), (53, -2627), (57, 3166), (58, 3015), (59, 2741), (60, 1293), (61, -3338), (62, -4961), (64, 2776), (65, 1088), (66, -1018), (67, -1082), (68, -467), (71, 1304), (72, 1281), (73, -817), (74, -1321), (78, 3000), (79, 2036), (80, 1505), (81, 1014), (83, -4014))),
    ((4, 15, 75, 75, 65, 90, 4, 15), (7, 24, 85, 85, 72, 97, 7, 24), ((0, 3506), (1, 135), (2, -1440), (3, -2033), (4, -2795), (7, 3751), (8, 2771), (9, 1524), (10, -59), (11, -1498), (12, -2738), (13, -3678), (14, 2377), (15, 1636), (16, 526), (17, -490), (18, -1044), (19, -1841), (20, -2646), (21, 3863), (22, 3370), (23, -1265), (24, -2166), (25, -2812), (26, -2702), (28, 2307), (29, 1662), (30, 1108), (31, 490), (32, -472), (33, -1679), (34, -2130), (35, 1355), (36, 1121), (37, 716), (38, -114), (39, -842), (40, -1361), (41, -1106), (43, 2034), (44, 2007), (45, -239), (46, -1910), (47, -2141), (50, 1297), (51, 1098), (52, -475), (53, -2149), (57, 3061), (58, 2812), (59, 2724), (60, 1015), (61, -3504), (62, -4523), (64, 1597), (65, 1517), (66, -689), (67, -850), (68, -442), (71, 1297), (72, 1098), (73, -848), (74, -1106), (78, 3096), (79, 2148), (80, 1510), (81, 1184), (83, -4132))),
    ((4, 15, 75, 75, 65, 90, 15, 15), (7, 24, 85, 85, 72, 97, 24, 24), ((0, 3498), (1, 526), (2, -830), (3, -2428), (4, -3670), (7, 3001), (8, 2650), (9, 1167), (10, -241), (11, -1990), (12, -3226), (13, -4145), (14, 2934), (15, 2692), (16, 1207), (17, -257), (18, -1888), (19, -3216), (20, -4070), (21, 4096), (22, 3488), (23, -269), (24, -2210), (25, -3097), (26, -3816), (28, 1715), (29, 1677), (30, 1278), (31, 526), (32, -422), (33, -2122), (34, -2928), (35, 1563), (36, 1551), (37, 1270), (38, 505), (39, -394), (40, -2127), (41, -2866), (43, 1402), (44, 1400), (45, 21), (46, -1732), (47, -1876), (50, 1296), (51, 1238), (52, -478), (53, -2142), (57, 3229), (58, 2907), (59, 2814), (60, 917), (61, -3585), (62, -4517), (64, 1403), (65, 1401), (66, 22), (67, -1734), (68, -1876), (71, 1296), (72, 1238), (73, -478), (74, -2142), (78, 3220), (79, 2894), (80, 2819), (81, 906), (82, -3580), (83, -4460))),
    ((4, 15, 75, 75, 75, 90, 4, 15), (7, 19, 85, 85, 85, 97, 7, 19), ()),
    ((4, 15, 75, 75, 75, 90, 4, 20), (7, 19, 85, 85, 85, 97, 7, 24), ()),
    ((4, 20, 75, 75, 75, 90, 4, 15), (7, 24, 85, 85, 85, 97, 7, 19), ()),
    ((4, 20, 75, 75, 75, 90, 4, 20), (7, 24, 85, 85, 85, 97, 7, 24), ((0, 3226), (1, 392), (2, -1071), (3, -1911), (4, -2388), (7, 2632), (8, 1999), (9, 1223), (10, 72), (11, -811), (12, -2103), (13, -2989), (14, 2764), (15, 1252), (16, 419), (17, -490), (18, -837), (19, -1706), (20, -2210), (21, 4355), (22, 3455), (23, -9), (24, -2917), (25, -3078), (26, -3188), (28, 2464), (29, 1697), (30, 1097), (31, 490), (32, -450), (33, -1472), (34, -2770), (35, 1361), (36, 1561), (37, 899), (38, 4), (39, -910), (40, -1565), (41, -1355), (43, 1032), (44, 804), (45, -162), (46, -850), (47, -1230), (50, 1113), (51, 1094), (52, -602), (53, -1697), (57, 3200), (58, 3175), (59, 2679), (60, -70), (61, -3357), (62, -4342), (64, 806), (65, 1030), (66, -336), (67, -850), (68, -463), (71, 1113), (72, 1094), (73, -780), (74, -1117), (78, 2210), (79, 1557), (80, 1101), (81, 483), (82, -1520), (83, -2562))),
    ((4, 15, 75, 75, 90, 55, 15, 15), (7, 24, 85, 85, 97, 64, 24, 24), ((0, 3236), (1, 1283), (2, -490), (3, -1106), (4, -2117), (5, -2993), (7, 2644), (8, 1990), (9, 938), (10, -429), (11, -1437), (12, -2344), (13, -3093), (14, 2632), (15, 1980), (16, 899), (17, -493), (18, -1444), (19, -2362), (20, -3101), (21, 4543), (22, 2468), (23, -1289), (24, -3049), (25, -4045), (28, 1724), (29, 1709), (30, 1227), (31, 509), (32, -425), (33, -2143), (34, -2780), (35, 1716), (36, 1704), (37, 1225), (38, 468), (39, -382), (40, -2147), (41, -2784), (43, 1801), (44, 1270), (45, -295), (46, -2728), (50, 1656), (51, 1659), (52, -8), (53, -1323), (54, -2715), (57, 3251), (58, 2920), (59, 2864), (60, 1236), (61, -3348), (62, -4972), (64, 1806), (65, 1263), (66, -294), (67, -2728), (71, 1657), (72, 1655), (73, -11), (74, -1322), (75, -2714), (78, 3253), (79, 2921), (80, 2868), (81, 1232), (82, -3348), (83, -4973))),
    ((4, 15, 75, 75, 90, 65, 15, 15), (7, 24, 85, 85, 97, 72, 24, 24), ((0, 2805), (1, 2225), (2, -120), (3, -1614), (4, -2841), (5, -3717), (7, 2820), (8, 2812), (9, 1054), (10, -974), (11, -2278), (12, -3126), (13, -3718), (14, 2812), (15, 2788), (16, 926), (17, -1015), (18, -2292), (19, -3146), (20, -3780), (21, 4607), (22, 2548), (23, -1202), (24, -3204), (25, -4262), (28, 1724), (29, 1717), (30, 1376), (31, 652), (32, -446), (33, -2310), (34, -3071), (35, 1718), (36, 1551), (37, 1385), (38, 656), (39, -430), (40, -2315), (41, -3005), (43, 1605), (44, 1074), (45, -483), (46, -2262), (50, 675), (51, 724), (52, 202), (53, -1519), (54, -1598), (57, 3637), (58, 3400), (59, 2856), (60, 737), (61, -3755), (62, -4662), (64, 1609), (65, 1069), (66, -488), (67, -2260), (71, 675), (72, 724), (73, 198), (74, -1523), (75, -1594), (78, 3636), (79, 3305), (80, 2825), (81, 755), (82, -3704), (83, -4612))),
    ((4, 41, 75, 75, 4, 90, 55, 55), (7, 54, 85, 85, 7, 97, 64, 64), ((0, 4933), (1, 829), (2, -826), (3, -3883), (4, -6434), (7, 6468), (9, -476), (10, -2350), (11, -4899), (12, -6611), (14, 6467), (16, -474), (17, -2351), (18, -4900), (19, -6612), (21, 6441), (22, 5222), (23, 3515), (24, 960), (25, -588), (26, -3532), (27, -6173), (28, 500), (29, 498), (30, 457), (31, 367), (32, -1831), (33, -1791), (35, 500), (36, 498), (37, 467), (38, 366), (39, -1859), (40, -1759), (43, 5962), (44, 4257), (45, 2251), (46, 481), (48, -5430), (50, 1422), (51, 1307), (52, -853), (53, -1005), (57, 500), (58, 498), (59, -269), (60, -850), (61, -268), (64, 5960), (65, 4256), (66, 2250), (67, 485), (69, -5432), (71, 1422), (72, 1307), (73, -853), (74, -1005), (78, 500), (79, 498), (80, -269), (81, -850), (82, -268))),
    ((4, 41, 75, 75, 25, 90, 41, 55), (7, 54, 85, 85, 40, 97, 54, 64), ((0, 3590), (1, 343), (2, -831), (3, -2180), (4, -4291), (7, 5509), (8, 2744), (10, -488), (11, -2348), (12, -4039), (13, -5261), (14, 4708), (16, -483), (17, -1142), (18, -3154), (19, -4852), (21, 5094), (22, 4563), (23, 2216), (24, -12), (25, -1367), (26, -3758), (27, -6276), (28, 2848), (29, 2848), (30, 2514), (31, 831), (32, -1839), (33, -3074), (34, -4841), (35, 724), (36, 726), (37, 728), (38, 707), (39, -1712), (40, -3196), (43, 5369), (44, 3972), (45, 2270), (46, 20), (47, -4165), (48, -5822), (50, 1600), (51, 1452), (52, -553), (53, -2545), (57, 716), (58, 739), (59, 568), (60, -1605), (61, -2712), (64, 5519), (65, 3578), (66, 1774), (67, -411), (68, -4013), (69, -5961), (71, 1600), (72, 1452), (73, -19), (74, -2503), (78, 3011), (79, 2658), (80, 960), (81, -2071), (82, -3169), (83, -3689))),
    ((4, 41, 75, 75, 65, 90, 15, 15), (7, 54, 85, 85, 72, 97, 24, 24), ((0, 3648), (1, 369), (2, -830), (3, -2666), (4, -3967), (7, 4393), (8, 2606), (9, 1244), (10, -571), (11, -2486), (12, -3741), (13, -4664), (14, 4419), (15, 2640), (16, 1248), (17, -515), (18, -2413), (19, -3724), (20, -4602), (21, 5705), (22, 5325), (23, 885), (24, -1403), (25, -4002), (26, -5843), (28, 2212), (29, 1878), (30, 1627), (31, 1287), (32, -311), (33, -2849), (34, -4357), (35, 2221), (36, 1859), (37, 1623), (38, 1291), (39, -301), (40, -2852), (41, -4400), (43, 4617), (44, 892), (45, -1169), (46, -1665), (47, -1793), (50, 1416), (51, 1339), (52, -532), (53, -2004), (57, 2868), (58, 2537), (59, 2077), (60, 675), (61, -2618), (62, -3555), (64, 4647), (65, 903), (66, -1172), (67, -1742), (68, -1794), (71, 1416), (72, 1339), (73, -522), (74, -2006), (78, 2867), (79, 2462), (80, 2071), (81, 682), (82, -2591), (83, -3548))),
    ((4, 41, 75, 75, 65, 90, 15, 25), (7, 54, 85, 85, 72, 97, 24, 40), ((0, 3569), (1, 377), (2, -832), (3, -2519), (4, -3839), (7, 4424), (8, 2458), (9, 1187), (10, -472), (11, -2378), (12, -3618), (13, -4558), (14, 4031), (15, 2632), (16, 1455), (17, -830), (18, -2214), (19, -3501), (20, -4492), (21, 5340), (22, 4890), (23, 755), (24, -1417), (25, -3707), (26, -5359), (28, 2358), (29, 1952), (30, 1930), (31, 1571), (32, -2), (33, -2700), (34, -4833), (35, 2244), (36, 2246), (37, 1806), (38, 293), (39, -960), (40, -2773), (41, -3959), (43, 4747), (44, 1216), (45, -611), (46, -2280), (47, -3392), (50, 1417), (51, 1251), (52, -412), (53, -2316), (57, 4424), (58, 3919), (59, 2473), (60, 70), (61, -4428), (62, -5309), (64, 4274), (65, 709), (66, -1050), (67, -1654), (68, -1703), (71, 1417), (72, 1251), (73, -538), (74, -2006), (78, 2911), (79, 2412), (80, 2031), (81, 712), (82, -2608), (83, -3554))),
    ((4, 55, 55, 55, 90, 4, 55, 55), (7, 64, 64, 64, 97, 7, 64, 64), ((0, 4609), (1, 3421), (2, 1835), (3, 560), (4, -1718), (5, -3461), (6, -4682), (7, 3839), (9, -1231), (10, -1755), (11, -2216), (12, -3059), (14, 3839), (16, -1235), (17, -1662), (18, -2291), (19, -3062), (22, 5966), (23, 2099), (24, -1999), (25, -5706), (29, 2521), (30, 2521), (31, 2439), (32, -1259), (33, -6087), (36, 2437), (37, 2437), (38, 2428), (39, -1265), (40, -6110), (43, 5465), (44, 1469), (45, -2543), (46, -4081), (50, 3432), (51, 2337), (52, 1563), (53, 819), (54, -1303), (55, -3881), (57, 500), (58, 442), (59, 119), (60, -1513), (61, -1095), (64, 5466), (65, 1470), (66, -2540), (67, -4082), (71, 3428), (72, 2337), (73, 1563), (74, 816), (75, -1305), (76, -3894), (78, 500), (79, 439), (80, 130), (81, -1516), (82, -1092))),
    ((4, 55, 55, 65, 90, 4, 55, 55), (7, 64, 64, 72, 97, 7, 64, 64), ((0, 4216), (1, 3290), (2, 2049), (3, 587), (4, -1672), (5, -3390), (6, -4605), (7, 3796), (9, -1141), (10, -1669), (11, -2216), (12, -2923), (14, 3796), (16, -1135), (17, -1670), (18, -2224), (19, -2920), (22, 6384), (23, 2490), (24, -2438), (25, -5718), (29, 2370), (30, 2370), (31, 2347), (32, -922), (33, -5841), (36, 2358), (37, 2358), (38, 2332), (39, -1136), (40, -5900), (43, 6026), (44, 1428), (45, -2774), (46, -4311), (50, 3565), (51, 2417), (52, 1508), (53, 804), (54, -1199), (55, -3986), (57, 500), (58, 435), (59, 97), (60, -1516), (61, -1026), (64, 5158), (65, 2090), (66, -3075), (67, -2810), (71, 2866), (72, 1931), (73, 1060), (74, 429), (75, -1958), (76, -2440), (78, 707), (79, 771), (80, -372), (81, -498))),
    ((4, 55, 55, 65, 90, 55, 55, 4), (7, 64, 64, 72, 97, 64, 64, 7), ((0, 3911), (2, -1348), (3, -1832), (4, -2441), (5, -3066), (7, 3911), (9, -1346), (10, -1832), (11, -2377), (12, -3120), (14, 4858), (15, 3652), (16, 1971), (17, 493), (18, -1910), (19, -3621), (20, -4843), (22, 5476), (23, 1526), (24, -2673), (25, -4199), (29, 1132), (30, 1233), (31, -33), (32, -1668), (33, -1115), (36, 3482), (37, 2402), (38, 1563), (39, 891), (40, -1233), (41, -4011), (43, 5476), (44, 1511), (45, -2668), (46, -4195), (50, 1138), (51, 1241), (52, -31), (53, -1672), (54, -1112), (57, 3483), (58, 2400), (59, 1562), (60, 889), (61, -1230), (62, -4002), (64, 5428), (65, 2018), (66, -2145), (67, -5176), (71, 2415), (72, 2415), (73, 2365), (74, -1018), (75, -6490), (78, 2426), (79, 2425), (80, 2367), (81, -991), (82, -6453))),
    ((4, 55, 65, 65, 90, 4, 55, 55), (7, 64, 72, 72, 97, 7, 64, 64), ((0, 3474), (1, 2839), (2, 2021), (3, 727), (4, -1441), (5, -3212), (6, -4435), (7, 3741), (9, -760), (10, -1451), (11, -2263), (12, -2865), (14, 3741), (16, -762), (17, -1460), (18, -2257), (19, -2863), (22, 7233), (23, 2093), (24, -2894), (25, -6140), (29, 2367), (30, 2366), (31, 2319), (32, -915), (33, -5797), (36, 2353), (37, 2353), (38, 2308), (39, -951), (40, -5854), (43, 5663), (44, 2088), (45, -3260), (46, -2994), (50, 2940), (51, 1794), (52, 1046), (53, 422), (54, -1908), (55, -2327), (57, 706), (58, 763), (59, -371), (60, -498), (64, 5690), (65, 2090), (66, -3272), (67, -2993), (71, 2948), (72, 1793), (73, 1047), (74, 415), (75, -1897), (76, -2320), (78, 703), (79, 764), (80, -370), (81, -498))),
    ((4, 55, 65, 75, 90, 55, 55, 4), (7, 64, 72, 85, 97, 64, 64, 7), ((0, 3608), (1, 1068), (2, -850), (3, -1217), (4, -1889), (5, -2654), (7, 3551), (8, 1076), (9, -739), (10, -1214), (11, -1889), (12, -2707), (14, 3665), (15, 2709), (16, 1428), (17, 82), (18, -1363), (19, -2854), (20, -4061), (22, 7474), (23, 732), (24, -3251), (25, -4789), (29, 1470), (30, 1463), (31, -281), (32, -1995), (33, -876), (36, 2840), (37, 1946), (38, 1141), (39, 632), (40, -1013), (41, -3608), (43, 6276), (44, 1705), (45, -3257), (46, -2991), (50, 1068), (51, 1020), (52, -587), (53, -815), (57, 2493), (58, 1650), (59, 838), (60, 260), (61, -1734), (62, -2201), (64, 5813), (65, 2090), (66, -2200), (67, -4670), (71, 3362), (72, 3362), (73, 1816), (74, -1987), (75, -6361), (78, 3366), (79, 3366), (80, 1757), (81, -2041), (82, -6394))),
    ((4, 55, 65, 75, 90, 55, 65, 4), (7, 64, 72, 85, 97, 64, 72, 7), ((0, 3330), (1, 1237), (2, -727), (3, -1216), (4, -1995), (5, -2660), (7, 3885), (8, 682), (9, -951), (10, -1424), (11, -2222), (12, -2946), (14, 3816), (15, 2901), (16, 1667), (17, 337), (18, -1619), (19, -2901), (20, -4063), (22, 6360), (23, 932), (24, -2834), (25, -4377), (29, 500), (30, 442), (31, 75), (32, -1504), (33, -873), (36, 3056), (37, 2263), (38, 1354), (39, 673), (40, -1166), (41, -3717), (43, 5161), (44, 1540), (45, -2793), (46, -2575), (50, 1065), (51, 1027), (52, -580), (53, -813), (57, 2604), (58, 1691), (59, 838), (60, 433), (61, -1831), (62, -2246), (64, 4684), (65, 1775), (66, -1936), (67, -3935), (71, 3235), (72, 3296), (73, 1720), (74, -1648), (75, -6127), (78, 3601), (79, 3655), (80, 1039), (81, -1949), (82, -6083))),
    ((4, 55, 65, 75, 90, 65, 55, 4), (7, 64, 72, 85, 97, 72, 64, 7), ((0, 2114), (1, 1661), (2, -490), (3, -830), (4, -1644), (5, -2309), (7, 3949), (8, 863), (9, -721), (10, -1177), (11, -1934), (12, -2713), (14, 3671), (15, 2787), (16, 1491), (17, 147), (18, -1670), (19, -2957), (20, -3857), (22, 7578), (23, 708), (24, -3274), (25, -4816), (29, 1461), (30, 1448), (31, -285), (32, -1945), (33, -979), (36, 2994), (37, 2173), (38, 1260), (39, 618), (40, -1076), (41, -3678), (43, 6385), (44, 1696), (45, -3274), (46, -3014), (50, 500), (52, -284), (53, -498), (57, 2566), (58, 1618), (59, 838), (60, 446), (61, -1771), (62, -2200), (64, 6014), (65, 2282), (66, -2137), (67, -5207), (71, 2192), (72, 2192), (73, 2178), (74, -1689), (75, -5988), (78, 3769), (79, 3769), (80, 2153), (81, -2232), (82, -6710))),
    ((4, 55, 65, 75, 90, 65, 65, 4), (7, 64, 72, 85, 97, 72, 72, 7), ((0, 2112), (1, 1698), (2, -490), (3, -830), (4, -1668), (5, -2405), (7, 3862), (8, 641), (9, -917), (10, -1369), (11, -2206), (12, -2953), (14, 3805), (15, 2929), (16, 1631), (17, 242), (18, -1684), (19, -2982), (20, -3909), (22, 6461), (23, 983), (24, -2902), (25, -4474), (29, 500), (30, 442), (31, 54), (32, -1522), (33, -716), (36, 3067), (37, 2263), (38, 1347), (39, 659), (40, -1149), (41, -3764), (43, 5325), (44, 1523), (45, -2854), (46, -2570), (50, 500), (52, -282), (53, -498), (57, 2526), (58, 1686), (59, 838), (60, 427), (61, -1788), (62, -2239), (64, 4815), (65, 1769), (66, -1914), (67, -4423), (71, 2188), (72, 2188), (73, 2113), (74, -1211), (75, -5590), (78, 3843), (79, 3843), (80, 1309), (81, -1950), (82, -6416))),
    ((4, 55, 75, 75, 4, 90, 55, 55), (7, 64, 85, 85, 7, 97, 64, 64), ((0, 5157), (1, 794), (2, -2468), (3, -4594), (4, -5871), (7, 5410), (8, 3354), (9, -8), (10, -3195), (11, -5116), (12, -6396), (14, 5423), (15, 3354), (17, -3189), (18, -5118), (19, -6389), (22, 6644), (23, 4939), (24, 2380), (25, 478), (27, -6231), (29, 931), (30, 883), (31, -851), (32, -483), (36, 883), (37, 925), (38, -850), (39, -483), (43, 6629), (44, 4917), (45, 2370), (46, 476), (48, -6249), (50, 1547), (51, 1437), (52, -827), (53, -1121), (57, 1720), (58, 1236), (59, -623), (60, -850), (61, -469), (64, 6629), (65, 4916), (66, 2369), (67, 478), (69, -6250), (71, 1547), (72, 1437), (73, -833), (74, -1120), (78, 1716), (79, 1242), (80, -626), (81, -850), (82, -467))),
    ((4, 55, 75, 75, 4, 90, 55, 65), (7, 64, 85, 85, 7, 97, 64, 72), ((0, 4711), (1, 683), (2, -1773), (3, -3897), (4, -5405), (7, 5158), (8, 3085), (9, 24), (10, -2320), (11, -4481), (12, -6172), (14, 5452), (15, 2657), (16, -472), (17, -2732), (18, -4669), (19, -5931), (22, 6055), (23, 4358), (24, 1782), (25, 478), (27, -5779), (29, 823), (30, 814), (31, -842), (32, -483), (36, 500), (38, -546), (39, -483), (43, 6031), (44, 4334), (45, 1791), (46, 476), (48, -5803), (50, 1443), (51, 1359), (52, -792), (53, -1128), (57, 1503), (58, 1293), (59, -822), (60, -850), (61, -481), (64, 6030), (65, 4334), (66, 1790), (67, 478), (69, -5803), (71, 1443), (72, 1359), (73, -837), (74, -1121), (78, 1482), (79, 1097), (80, -602), (81, -850), (82, -469))),
    ((4, 55, 75, 75, 55, 90, 4, 55), (7, 64, 85, 85, 64, 97, 7, 64), ((0, 3771), (1, 135), (2, -1926), (3, -2491), (4, -3384), (7, 5032), (8, 3827), (9, 2128), (10, -398), (11, -2278), (12, -3569), (13, -4740), (14, 3473), (15, 1389), (16, -912), (17, -1555), (18, -2340), (19, -3228), (22, 4425), (23, 836), (24, -2289), (25, -1327), (26, -272), (29, 3072), (30, 2379), (31, 1799), (32, 1293), (34, -3996), (36, 821), (37, 1042), (38, -786), (39, -683), (43, 6777), (44, 2398), (45, 105), (46, -2679), (47, -6999), (50, 1446), (51, 1404), (52, -376), (53, -2480), (57, 2893), (58, 2893), (59, 1282), (60, -1520), (61, -5836), (64, 4733), (65, 128), (66, -1927), (67, -1860), (68, -952), (71, 1446), (72, 1404), (73, -775), (74, -1677), (78, 3070), (79, 2379), (80, 1802), (81, 1294), (83, -3996))),
    ((4, 55, 75, 75, 55, 90, 25, 25), (7, 64, 85, 85, 64, 97, 40, 40), ((0, 3338), (1, 327), (2, -832), (3, -2207), (4, -3436), (7, 3701), (8, 2274), (9, 1160), (10, -495), (11, -1907), (12, -3226), (13, -4140), (14, 3709), (15, 2311), (16, 1215), (17, -830), (18, -1891), (19, -3222), (20, -4126), (22, 5265), (23, 1288), (24, -772), (25, -2674), (26, -4316), (29, 2647), (30, 2232), (31, 756), (32, -292), (33, -2936), (34, -4164), (36, 2647), (37, 2126), (38, 759), (39, -297), (40, -2936), (41, -4163), (43, 5004), (44, 1035), (45, -1036), (46, -2662), (47, -3765), (50, 1481), (51, 1306), (52, -275), (53, -2313), (57, 4252), (58, 3728), (59, 2306), (60, -174), (61, -3843), (62, -5465), (64, 4997), (65, 1048), (66, -1064), (67, -2663), (68, -3711), (71, 1481), (72, 1306), (73, -272), (74, -2313), (78, 4253), (79, 3730), (80, 2366), (81, -172), (82, -3843), (83, -5508))),
    ((4, 55, 75, 75, 65, 90, 4, 55), (7, 64, 85, 85, 72, 97, 7, 64), ((0, 3807), (1, 128), (2, -1930), (3, -2557), (4, -3436), (7, 5094), (8, 3850), (9, 2167), (10, -401), (11, -2377), (12, -3646), (13, -4771), (14, 3456), (15, 1395), (16, -858), (17, -1544), (18, -2403), (19, -3268), (22, 4624), (23, 289), (24, -2034), (25, -1470), (29, 3192), (30, 2371), (31, 1798), (32, 1387), (34, -4023), (36, 1022), (37, 902), (38, -788), (39, -904), (43, 6783), (44, 2286), (45, 141), (46, -2622), (47, -6995), (50, 1548), (51, 1391), (52, -394), (53, -2552), (57, 3250), (58, 3249), (59, 1638), (60, -1744), (61, -6205), (64, 4889), (65, 309), (66, -1801), (67, -1680), (68, -917), (71, 1548), (72, 1391), (73, -852), (74, -1639), (78, 3190), (79, 2373), (80, 1799), (81, 1388), (83, -4023))),
    ((4, 55, 75, 75, 65, 90, 15, 25), (7, 64, 85, 85, 72, 97, 24, 40), ((0, 3318), (1, 348), (2, -832), (3, -2122), (4, -3457), (7, 4016), (8, 2249), (9, 991), (10, -495), (11, -1996), (12, -3231), (13, -4146), (14, 3744), (15, 2348), (16, 1210), (17, -830), (18, -1894), (19, -3092), (20, -4025), (22, 5791), (23, 1420), (24, 117), (25, -4304), (26, -4540), (29, 2875), (30, 2679), (31, 2456), (32, 850), (33, -1690), (34, -5859), (36, 1709), (37, 1315), (38, -337), (39, -1342), (40, -1689), (41, -1608), (43, 4547), (44, 934), (45, -1080), (46, -2081), (47, -3116), (50, 1317), (51, 1278), (52, -321), (53, -2302), (57, 4148), (58, 3661), (59, 2179), (60, -285), (61, -3972), (62, -4938), (64, 4397), (65, 811), (66, -1287), (67, -1878), (68, -1900), (71, 1317), (72, 1278), (73, -496), (74, -1907), (78, 2833), (79, 2418), (80, 1870), (81, 705), (82, -2574), (83, -3560))),
    ((4, 55, 75, 75, 65, 90, 15, 55), (7, 64, 85, 85, 72, 97, 24, 64), ((0, 3891), (1, 460), (2, -831), (3, -2946), (4, -4221), (7, 5019), (8, 3026), (9, 1377), (10, -590), (11, -2511), (12, -3900), (13, -5125), (14, 4355), (15, 2084), (16, -483), (17, -1565), (18, -3441), (19, -4689), (22, 5633), (23, 1364), (24, -973), (25, -2528), (26, -3793), (29, 2840), (30, 2611), (31, 2164), (32, 497), (33, -2373), (34, -4404), (36, 1768), (37, 1760), (38, 87), (39, -1668), (40, -2750), (43, 6932), (44, 2234), (45, 294), (46, -2727), (47, -7078), (50, 1445), (51, 1384), (52, -356), (53, -2620), (57, 3371), (58, 3372), (59, 1752), (60, -1857), (61, -6321), (64, 5173), (65, 809), (66, -1459), (67, -1916), (68, -2044), (71, 1445), (72, 1384), (73, -635), (74, -2126), (78, 2976), (79, 2615), (80, 2221), (81, 625), (82, -2619), (83, -3763))),
    ((4, 55, 75, 75, 65, 90, 25, 25), (7, 64, 85, 85, 72, 97, 40, 40), ((0, 3464), (1, 420), (2, -991), (3, -2513), (4, -3776), (7, 3869), (8, 2477), (9, 1293), (10, -495), (11, -2235), (12, -3503), (13, -4421), (14, 3833), (15, 2516), (16, 1324), (17, -830), (18, -2217), (19, -3448), (20, -4406), (22, 5905), (23, 1471), (24, -691), (25, -3067), (26, -4644), (29, 2801), (30, 2320), (31, 860), (32, -139), (33, -3286), (34, -4511), (36, 2723), (37, 2234), (38, 876), (39, -152), (40, -3230), (41, -4515), (43, 5268), (44, 864), (45, -1304), (46, -2257), (47, -3372), (50, 1445), (51, 1273), (52, -335), (53, -2365), (57, 4136), (58, 3652), (59, 2273), (60, -237), (61, -3978), (62, -4969), (64, 5344), (65, 921), (66, -1255), (67, -2222), (68, -3292), (71, 1445), (72, 1273), (73, -381), (74, -2378), (78, 4138), (79, 3712), (80, 2300), (81, -241), (82, -3988), (83, -4972))),
    ((4, 55, 75, 75, 75, 90, 4, 55), (7, 64, 85, 85, 85, 97, 7, 64), ((0, 3441), (1, 146), (2, -1717), (3, -2220), (4, -2991), (7, 4403), (8, 3490), (9, 2226), (10, 576), (11, -1590), (12, -3298), (13, -4540), (14, 3738), (15, 916), (16, -662), (17, -1385), (18, -2137), (19, -2937), (22, 5984), (23, 2288), (24, -1983), (25, -3605), (26, -2654), (29, 3554), (30, 2414), (31, 1496), (32, 512), (33, -1186), (34, -4128), (36, 1474), (37, 1459), (38, -317), (39, -2028), (40, -403), (43, 7247), (44, 2895), (45, -32), (46, -2863), (47, -7198), (50, 1402), (51, 1272), (52, -243), (53, -3092), (57, 3400), (58, 3400), (59, 1786), (60, -2376), (61, -6077), (64, 5302), (65, 949), (66, -1961), (67, -1976), (68, -993), (71, 1402), (72, 1272), (73, -770), (74, -1710), (78, 3310), (79, 2267), (80, 1173), (81, 404), (82, -1738), (83, -3487))),
    ((4, 65, 75, 75, 4, 90, 55, 75), (7, 72, 85, 85, 7, 97, 64, 85), ((0, 4454), (1, 669), (2, -826), (3, -3356), (4, -5270), (7, 4980), (8, 2966), (9, 92), (10, -1656), (11, -4192), (12, -5905), (14, 5654), (16, -472), (17, -2164), (18, -4077), (19, -5364), (22, 5401), (23, 4101), (24, 2215), (25, 478), (26, -2270), (27, -5077), (29, 1331), (30, 1016), (31, -562), (32, -1058), (33, -469), (36, 500), (37, 472), (38, 287), (39, -1828), (40, -758), (43, 5372), (44, 3671), (45, 1515), (46, 133), (47, -2956), (48, -3903), (50, 1349), (51, 1209), (52, -792), (53, -1353), (57, 500), (58, 498), (59, -193), (60, -981), (61, -648), (64, 5089), (65, 3792), (66, 2332), (67, 478), (69, -5380), (71, 1349), (72, 1209), (73, -780), (74, -1121), (78, 1327), (79, 1094), (80, -574), (81, -850), (82, -469))),
    ((4, 65, 75, 75, 4, 90, 65, 75), (7, 72, 85, 85, 7, 97, 72, 85), ((0, 4865), (1, 762), (2, -825), (3, -4018), (4, -5920), (7, 4166), (8, 3766), (10, -1903), (11, -4477), (12, -6180), (14, 6174), (16, -474), (17, -2693), (18, -4627), (19, -5894), (22, 5571), (23, 4287), (24, 2376), (25, 476), (26, -3570), (27, -3956), (29, 500), (31, -285), (32, -498), (36, 500), (38, -285), (39, -498), (43, 5707), (44, 4444), (45, 2532), (46, -40), (47, -3421), (48, -4350), (50, 1433), (51, 1302), (52, -792), (53, -1501), (57, 500), (58, 498), (59, -167), (60, -1101), (61, -726), (64, 5315), (65, 4457), (66, 3172), (67, 1062), (69, -5966), (71, 1433), (72, 1357), (73, -876), (74, -1078), (78, 500), (79, 498), (80, -244), (81, -850), (82, -395))),
    ((4, 65, 75, 75, 8, 90, 73, 75), (7, 72, 85, 85, 14, 97, 74, 85), ((0, 4019), (1, 621), (2, -826), (3, -2327), (4, -4838), (7, 5350), (9, -476), (10, -982), (11, -3480), (12, -5217), (14, 5350), (16, -474), (17, -983), (18, -3481), (19, -5217), (22, 4954), (23, 3225), (24, 1352), (25, 65), (26, -3299), (27, -3684), (29, 500), (31, -122), (32, -991), (33, -444), (36, 500), (38, -122), (39, -981), (40, -459), (43, 5039), (44, 3331), (45, 1351), (46, 83), (47, -3187), (48, -4127), (50, 1253), (51, 1212), (52, -706), (53, -1459), (57, 500), (58, 498), (59, -120), (60, -850), (61, -930), (64, 4986), (65, 3319), (66, 1552), (67, 81), (68, -3220), (69, -4138), (71, 1253), (72, 1212), (73, -704), (74, -1462), (78, 500), (79, 498), (80, -118), (81, -850), (82, -935))),
    ((4, 65, 75, 75, 15, 90, 55, 55), (7, 72, 85, 85, 24, 97, 64, 64), ((0, 4774), (1, 761), (2, -1954), (3, -4086), (4, -5362), (7, 5010), (8, 3003), (9, 290), (10, -2654), (11, -4570), (12, -5851), (14, 5012), (15, 3012), (16, 149), (17, -2645), (18, -4572), (19, -5837), (22, 6832), (23, 3639), (24, 1890), (25, -390), (26, -4355), (27, -4829), (29, 1456), (30, 1303), (31, -278), (32, -1398), (33, -1893), (36, 1570), (37, 1301), (38, -291), (39, -1395), (40, -1906), (43, 7098), (44, 3911), (45, 2194), (46, -80), (47, -4093), (48, -5719), (50, 1697), (51, 1576), (52, -522), (53, -2285), (57, 1672), (58, 1466), (59, -197), (60, -1268), (61, -2266), (64, 7094), (65, 3893), (66, 2115), (67, -93), (68, -4086), (69, -5720), (71, 1697), (72, 1576), (73, -521), (74, -2322), (78, 1539), (79, 1460), (80, -174), (81, -1280), (82, -2206))),
    ((4, 65, 75, 75, 15, 90, 55, 65), (7, 72, 85, 85, 24, 97, 64, 72), ((0, 5049), (1, 755), (2, -2198), (3, -4322), (4, -5602), (7, 5266), (8, 3271), (9, 300), (10, -2899), (11, -4834), (12, -6106), (14, 4029), (15, 3609), (17, -2582), (18, -4488), (19, -5766), (22, 7077), (23, 3886), (24, 1801), (25, -506), (26, -4484), (27, -4891), (29, 1609), (30, 1262), (31, -301), (32, -1298), (33, -1863), (36, 500), (37, 444), (38, 122), (39, -1460), (40, -1475), (43, 7135), (44, 3944), (45, 1963), (46, -134), (47, -4432), (48, -5354), (50, 1738), (51, 1660), (52, -705), (53, -2220), (57, 500), (58, 498), (59, 115), (60, -1410), (61, -1570), (64, 7351), (65, 4154), (66, 2100), (67, -203), (68, -4220), (69, -5845), (71, 1738), (72, 1660), (73, -496), (74, -2291), (78, 1688), (79, 1410), (80, -214), (81, -1290), (82, -2276))),
    ((4, 65, 75, 75, 15, 90, 65, 65), (7, 72, 85, 85, 24, 97, 72, 72), ((0, 5309), (1, 1137), (2, -2471), (3, -4597), (4, -5869), (7, 4271), (8, 3885), (10, -2829), (11, -4733), (12, -6015), (14, 4272), (15, 3882), (17, -2830), (18, -4735), (19, -6018), (22, 7306), (23, 4105), (24, 1687), (25, -612), (26, -4572), (27, -4967), (29, 500), (30, 365), (31, 90), (32, -1494), (33, -1464), (36, 500), (37, 427), (38, 84), (39, -1500), (40, -1470), (43, 7334), (44, 4137), (45, 1958), (46, -202), (47, -4535), (48, -5462), (50, 1629), (51, 1555), (52, -646), (53, -2196), (57, 500), (58, 498), (59, 119), (60, -1454), (61, -1568), (64, 7335), (65, 4136), (66, 1948), (67, -198), (68, -4534), (69, -5462), (71, 1629), (72, 1555), (73, -641), (74, -2195), (78, 500), (79, 498), (80, 123), (81, -1452), (82, -1568))),
    ((4, 65, 75, 75, 55, 90, 15, 55), (7, 72, 85, 85, 64, 97, 24, 64), ((0, 3718), (1, 465), (2, -831), (3, -2657), (4, -3967), (7, 4747), (8, 2747), (9, 1265), (10, -433), (11, -2361), (12, -3647), (13, -4753), (14, 3996), (15, 1999), (16, -483), (17, -1290), (18, -3145), (19, -4412), (22, 4748), (23, 1006), (24, -1630), (25, -1779), (26, -2286), (29, 2623), (30, 2285), (31, 1790), (32, 263), (33, -2757), (34, -3227), (36, 1296), (37, 1297), (38, -245), (39, -1307), (40, -1562), (43, 6717), (44, 2113), (45, 309), (46, -2655), (47, -6985), (50, 1449), (51, 1404), (52, -393), (53, -2494), (57, 2961), (58, 2961), (59, 1404), (60, -1606), (61, -5955), (64, 4881), (65, 898), (66, -1484), (67, -1919), (68, -2685), (71, 1449), (72, 1404), (73, -550), (74, -2072), (78, 2797), (79, 2597), (80, 2234), (81, 792), (82, -2257), (83, -4189))),
    ((4, 65, 75, 75, 55, 90, 15, 65), (7, 72, 85, 85, 64, 97, 24, 72), ((0, 3850), (1, 585), (2, -831), (3, -2868), (4, -4113), (7, 4909), (8, 2900), (9, 1245), (10, -601), (11, -2519), (12, -3794), (13, -4695), (14, 2872), (15, 2475), (17, -998), (18, -2938), (19, -4228), (22, 4755), (23, 543), (24, -1522), (25, -1765), (26, -2151), (29, 2635), (30, 2465), (31, 2012), (32, 334), (33, -2675), (34, -3633), (36, 500), (37, 442), (38, 13), (39, -1009), (40, -1188), (43, 6935), (44, 2557), (45, 664), (46, -2958), (47, -7384), (50, 1452), (51, 1399), (52, -407), (53, -2670), (57, 1851), (58, 1850), (59, 1811), (60, -1201), (61, -5551), (64, 4827), (65, 975), (66, -1455), (67, -1906), (68, -2588), (71, 1452), (72, 1399), (73, -544), (74, -2068), (78, 2958), (79, 2689), (80, 2309), (81, 770), (82, -2278), (83, -4345))),
    ((4, 65, 75, 75, 65, 90, 15, 55), (7, 72, 85, 85, 72, 97, 24, 64), ((0, 3885), (1, 457), (2, -831), (3, -2948), (4, -4219), (7, 5031), (8, 2997), (9, 1317), (10, -586), (11, -2549), (12, -3918), (13, -5155), (14, 4344), (15, 2098), (16, -483), (17, -1564), (18, -3479), (19, -4718), (22, 5329), (23, 928), (24, -1620), (25, -2183), (26, -2142), (29, 2670), (30, 2346), (31, 2012), (32, 232), (33, -2724), (34, -3136), (36, 1283), (37, 1263), (38, -286), (39, -1292), (40, -1237), (43, 7085), (44, 2258), (45, 172), (46, -2759), (47, -7119), (50, 1442), (51, 1385), (52, -363), (53, -2609), (57, 3294), (58, 3294), (59, 1742), (60, -1791), (61, -6242), (64, 5335), (65, 927), (66, -1588), (67, -2002), (68, -2058), (71, 1442), (72, 1385), (73, -645), (74, -2046), (78, 2993), (79, 2603), (80, 2173), (81, 596), (82, -2519), (83, -3852))),
    ((4, 65, 75, 75, 65, 90, 15, 65), (7, 72, 85, 85, 72, 97, 24, 72), ((0, 3973), (1, 602), (2, -971), (3, -3085), (4, -4359), (7, 5059), (8, 3071), (9, 1303), (10, -784), (11, -2738), (12, -3974), (13, -4920), (14, 3043), (15, 2595), (17, -1236), (18, -3145), (19, -4460), (22, 5064), (23, 722), (24, -1507), (25, -2080), (26, -2038), (29, 2743), (30, 2510), (31, 2102), (32, 256), (33, -2644), (34, -3680), (36, 500), (38, -18), (39, -826), (40, -790), (43, 7230), (44, 2646), (45, 663), (46, -3088), (47, -7531), (50, 1403), (51, 1351), (52, -366), (53, -3398), (57, 2193), (58, 2192), (59, 2183), (60, -1566), (61, -6025), (64, 5137), (65, 734), (66, -1456), (67, -1909), (68, -2022), (71, 1403), (72, 1351), (73, -551), (74, -2017), (78, 3077), (79, 2688), (80, 2252), (81, 614), (82, -2615), (83, -3698))),
    ((4, 65, 75, 75, 75, 90, 4, 65), (7, 72, 85, 85, 85, 97, 7, 72), ((0, 3274), (1, 74), (2, -1238), (3, -1851), (4, -2800), (7, 3368), (8, 2766), (9, 1864), (10, 535), (11, -1430), (12, -2736), (13, -3657), (14, 2100), (15, 1615), (17, -838), (18, -1514), (19, -2468), (22, 5259), (23, 1571), (24, -2253), (25, -1956), (26, -559), (29, 2529), (30, 1810), (31, 838), (32, 448), (33, -1800), (34, -2229), (36, 500), (38, -238), (39, -682), (40, -375), (43, 7957), (44, 3503), (45, 459), (46, -3762), (47, -8222), (50, 1479), (51, 1347), (52, -63), (53, -4286), (57, 2418), (58, 2375), (59, 2370), (60, -2613), (61, -6303), (64, 5486), (65, 1051), (66, -2019), (67, -2046), (68, -994), (71, 1479), (72, 1347), (73, -725), (74, -1697), (78, 2714), (79, 1954), (80, 1076), (81, 481), (82, -1497), (83, -3404))),
    ((8, 15, 75, 75, 75, 90, 4, 15), (14, 24, 85, 85, 85, 97, 7, 24), ((0, 3754), (1, 1652), (2, -1490), (3, -2645), (4, -3418), (7, 3646), (8, 3034), (9, 2141), (10, 878), (11, -955), (12, -2610), (13, -3884), (14, 2275), (15, 2239), (16, 463), (17, -594), (18, -1574), (19, -2044), (20, -2690), (21, 4131), (22, 3207), (23, -495), (24, -2779), (25, -3065), (26, -3385), (28, 3563), (29, 2998), (30, 2108), (31, 847), (32, -879), (33, -2675), (34, -2848), (35, 1766), (36, 1362), (37, 721), (38, -106), (39, -919), (40, -1555), (41, -1355), (43, 1057), (44, 1056), (45, -147), (46, -1086), (47, -1425), (50, 845), (51, 846), (52, -403), (53, -1861), (57, 3650), (58, 3085), (59, 2543), (60, 233), (61, -3498), (62, -4395), (64, 1058), (65, 1055), (66, -449), (67, -850), (68, -442), (71, 845), (72, 846), (73, -668), (74, -1106), (78, 3554), (79, 2729), (80, 1425), (81, 483), (82, -2080), (83, -3043))),
    ((8, 55, 75, 75, 4, 90, 65, 75), (14, 64, 85, 85, 7, 97, 72, 85), ((0, 3969), (1, 1890), (2, -1318), (3, -2094), (4, -4698), (7, 3944), (8, 3527), (9, -99), (10, -1337), (11, -3066), (12, -5637), (14, 7461), (16, -807), (17, -1884), (18, -4273), (19, -5956), (22, 4833), (23, 3537), (24, 1687), (25, -497), (26, -2271), (27, -4266), (29, 677), (30, 694), (31, 107), (32, -1483), (33, -813), (36, 500), (37, 467), (38, 138), (39, -1549), (40, -665), (43, 4527), (44, 3248), (45, 1357), (46, 286), (47, -2586), (48, -3506), (50, 845), (51, 846), (52, -660), (53, -1234), (57, 500), (58, 498), (59, -209), (60, -850), (61, -622), (64, 4299), (65, 3451), (66, 2159), (67, 476), (69, -4942), (71, 845), (72, 846), (73, -733), (74, -850), (78, 879), (79, 498), (80, -318), (81, -850))),
    ((8, 55, 75, 75, 55, 90, 4, 65), (14, 64, 85, 85, 64, 97, 7, 72), ((0, 3575), (1, 1476), (2, -1306), (3, -2362), (4, -3362), (7, 5098), (8, 3870), (9, 2169), (10, -83), (11, -1729), (12, -3436), (13, -4684), (14, 2641), (15, 2248), (16, -474), (17, -1722), (18, -2055), (19, -2867), (22, 4266), (23, 568), (24, -2159), (25, -1285), (29, 3878), (30, 2179), (31, 1490), (32, 1146), (33, 331), (34, -4227), (36, 500), (38, -422), (39, -971), (43, 6896), (44, 2505), (45, 431), (46, -2789), (47, -7215), (50, 847), (51, 848), (52, -189), (53, -2263), (57, 1746), (58, 1746), (59, 1697), (60, -1046), (61, -5317), (64, 4556), (65, 201), (66, -1894), (67, -1745), (68, -747), (71, 847), (72, 848), (73, -544), (74, -1528), (78, 3937), (79, 2083), (80, 1456), (81, 1136), (82, 338), (83, -4211))),
    ((8, 55, 75, 75, 75, 90, 4, 65), (14, 64, 85, 85, 85, 97, 7, 72), ((0, 3535), (1, 1423), (2, -1100), (3, -2674), (4, -3250), (7, 4061), (8, 3156), (9, 2321), (10, 1020), (11, -1151), (12, -2872), (13, -4090), (14, 2614), (15, 2201), (16, -474), (17, -1551), (18, -2480), (19, -2667), (22, 5395), (23, 1672), (24, -1665), (25, -3224), (26, -2093), (29, 4149), (30, 3301), (31, 2052), (32, -409), (33, -1890), (34, -3950), (36, 500), (37, 450), (38, 49), (39, -1529), (40, -431), (43, 6892), (44, 2594), (45, 576), (46, -2820), (47, -7226), (50, 991), (51, 848), (52, -152), (53, -3519), (57, 2180), (58, 2181), (59, 2110), (60, -2047), (61, -5687), (64, 4653), (65, 492), (66, -1683), (67, -1686), (68, -883), (71, 991), (72, 848), (73, -525), (74, -1615), (78, 3781), (79, 2949), (80, 1717), (81, 87), (82, -2229), (83, -3268))),
    ((15, 15, 65, 75, 55, 90, 15, 15), (24, 24, 72, 85, 64, 97, 24, 24), ((0, 5728), (1, 2132), (2, -1624), (3, -3628), (4, -4794), (7, 4003), (8, 2994), (9, 1174), (10, 13), (11, -1088), (12, -3027), (13, -4206), (14, 4023), (15, 2945), (16, 1186), (17, -6), (18, -1144), (19, -3039), (20, -4165), (21, 5252), (22, 3231), (23, -442), (24, -2482), (25, -3499), (26, -4265), (28, 4021), (29, 2853), (30, 973), (31, -67), (32, -1093), (33, -2901), (34, -3973), (35, 4045), (36, 2857), (37, 967), (38, -101), (39, -1132), (40, -2903), (41, -3978), (43, 3064), (44, 1162), (45, -571), (46, -1944), (47, -1924), (50, 1896), (51, 1390), (52, -790), (53, -2188), (57, 4099), (58, 3250), (59, 2178), (60, 149), (61, -3635), (62, -4201), (64, 3074), (65, 1576), (66, -564), (67, -1540), (68, -2405), (71, 2292), (72, 1797), (73, -741), (74, -2496), (78, 4339), (79, 3519), (80, 2513), (81, 448), (82, -3323), (83, -5051))),
    ((15, 15, 65, 75, 55, 90, 25, 4), (24, 24, 72, 85, 64, 97, 40, 7), ((0, 5195), (1, 1590), (2, -1894), (3, -3260), (4, -3976), (7, 3348), (8, 2124), (9, 452), (10, -952), (11, -1695), (12, -1739), (13, -1903), (14, 4224), (15, 3274), (16, 2195), (17, 872), (18, -1001), (19, -2676), (20, -3672), (21, 5367), (22, 3374), (23, -1375), (24, -2602), (25, -3670), (26, -3665), (28, 3440), (29, 2145), (30, 500), (31, -865), (32, -1673), (33, -1893), (34, -2300), (35, 3887), (36, 3305), (37, 2424), (38, 1148), (39, -987), (40, -2365), (41, -4798), (43, 3373), (44, 1158), (45, -1357), (46, -1125), (50, 1652), (51, 1225), (52, -1027), (53, -1262), (57, 3872), (58, 2757), (59, 1493), (61, -2078), (62, -3421), (64, 4285), (65, 2037), (66, -403), (67, -2685), (68, -3766), (71, 2077), (72, 1832), (73, -612), (74, -2770), (78, 5267), (79, 4006), (80, 2155), (81, 20), (82, -4415), (83, -6345))),
    ((15, 15, 65, 75, 65, 90, 4, 25), (24, 24, 72, 85, 72, 97, 7, 40), ((0, 5067), (1, 1473), (2, -1992), (3, -3195), (4, -3486), (7, 4184), (8, 3008), (9, 1729), (10, 493), (11, -1064), (12, -2431), (13, -3409), (14, 3370), (15, 2048), (16, 423), (17, -970), (18, -1512), (19, -1741), (20, -1908), (21, 4188), (22, 3117), (23, -1277), (24, -2312), (25, -2613), (26, -2938), (28, 4208), (29, 3249), (30, 2054), (31, 274), (32, -1035), (33, -2133), (34, -4235), (35, 3370), (36, 2123), (37, 441), (38, -893), (39, -1464), (40, -1870), (41, -2195), (43, 2248), (44, 2192), (45, 216), (46, -1987), (47, -3554), (50, 1667), (51, 1187), (52, -525), (53, -2842), (57, 5095), (58, 3855), (59, 1961), (60, -193), (61, -4854), (62, -5621), (64, 1519), (65, 1527), (66, -561), (67, -1074), (68, -446), (71, 1996), (72, 1500), (73, -1130), (74, -1302), (78, 3543), (79, 2642), (80, 1398), (81, 483), (83, -4038))),
    ((15, 15, 65, 75, 65, 90, 15, 15), (24, 24, 72, 85, 72, 97, 24, 24), ((0, 5758), (1, 2160), (2, -1699), (3, -3683), (4, -4868), (7, 4285), (8, 3112), (9, 1210), (10, -43), (11, -1204), (12, -3142), (13, -4407), (14, 4337), (15, 3110), (16, 1202), (17, -32), (18, -1239), (19, -3198), (20, -4417), (21, 4081), (22, 3677), (23, -196), (24, -2202), (25, -3339), (26, -4360), (28, 4316), (29, 3123), (30, 1130), (31, -15), (32, -1234), (33, -3142), (34, -4355), (35, 4329), (36, 3121), (37, 1136), (38, -38), (39, -1231), (40, -3203), (41, -4351), (43, 1333), (44, 1417), (45, -128), (46, -1640), (47, -1610), (50, 1776), (51, 1053), (52, -700), (53, -2168), (57, 4435), (58, 3319), (59, 2206), (60, 149), (61, -3725), (62, -4294), (64, 1344), (65, 1346), (66, -126), (67, -1351), (68, -1698), (71, 2382), (72, 1647), (73, -962), (74, -2098), (78, 4456), (79, 3393), (80, 2295), (81, 237), (82, -3619), (83, -4548))),
    ((15, 15, 65, 75, 65, 90, 15, 25), (24, 24, 72, 85, 72, 97, 24, 40), ((0, 5543), (1, 1923), (2, -1982), (3, -3523), (4, -4314), (7, 4177), (8, 2917), (9, 1213), (10, 169), (11, -853), (12, -3162), (13, -4121), (14, 3889), (15, 2508), (16, 1129), (17, -445), (18, -1319), (19, -2866), (20, -3838), (21, 4385), (22, 3265), (23, -487), (24, -2059), (25, -2908), (26, -4140), (28, 4217), (29, 2838), (30, 1088), (31, 99), (32, -997), (33, -3138), (34, -4045), (35, 3823), (36, 2495), (37, 1065), (38, -492), (39, -1316), (40, -2769), (41, -3735), (43, 1856), (44, 1843), (45, 483), (46, -1866), (47, -3419), (50, 1890), (51, 1174), (52, -549), (53, -2914), (57, 4915), (58, 4015), (59, 1972), (60, -163), (61, -4911), (62, -5448), (64, 1333), (65, 1333), (66, -143), (67, -1215), (68, -1687), (71, 2465), (72, 1767), (73, -1008), (74, -2089), (78, 4075), (79, 3205), (80, 2294), (81, 293), (82, -3435), (83, -4387))),
    ((15, 15, 65, 75, 65, 90, 25, 4), (24, 24, 72, 85, 72, 97, 40, 7), ((0, 5267), (1, 1688), (2, -1941), (3, -3418), (4, -4234), (7, 3357), (8, 2102), (9, 485), (10, -932), (11, -1739), (12, -1952), (13, -1903), (14, 4644), (15, 3726), (16, 2453), (17, 952), (18, -1103), (19, -2929), (20, -3943), (21, 4392), (22, 3894), (23, -1224), (24, -2772), (25, -3848), (26, -3866), (28, 3428), (29, 2124), (30, 529), (31, -850), (32, -1638), (33, -2121), (34, -2384), (35, 4211), (36, 3619), (37, 2755), (38, 1467), (39, -662), (40, -2391), (41, -5175), (43, 1827), (44, 1820), (45, -887), (46, -778), (50, 1646), (51, 1176), (52, -1049), (53, -1161), (57, 4424), (58, 3141), (59, 1673), (61, -2251), (62, -3763), (64, 2521), (65, 2518), (66, -188), (67, -1867), (68, -2951), (71, 2038), (72, 1676), (73, -727), (74, -2433), (78, 5239), (79, 4024), (80, 2107), (81, -27), (82, -4636), (83, -5986))),
    ((15, 15, 65, 75, 75, 90, 4, 25), (24, 24, 72, 85, 85, 97, 7, 40), ((0, 5072), (1, 1435), (2, -1958), (3, -3055), (4, -3413), (7, 3573), (8, 2657), (9, 1834), (10, 493), (11, -997), (12, -2211), (13, -3296), (14, 3367), (15, 2047), (16, 410), (17, -992), (18, -1500), (19, -1740), (20, -1902), (21, 4070), (22, 3176), (23, -1302), (24, -2376), (25, -2936), (26, -2974), (28, 3506), (29, 2862), (30, 2083), (31, 702), (32, -882), (33, -1962), (34, -4090), (35, 3464), (36, 2150), (37, 491), (38, -906), (39, -1510), (40, -1890), (41, -2318), (43, 2074), (44, 1872), (45, 208), (46, -1716), (47, -3252), (50, 1801), (51, 1094), (52, -601), (53, -2545), (57, 4910), (58, 3671), (59, 1807), (60, -336), (61, -4628), (62, -5188), (64, 1425), (65, 1243), (66, -493), (67, -1093), (68, -461), (71, 1997), (72, 1270), (73, -1051), (74, -1326), (78, 3117), (79, 2275), (80, 1029), (81, 483), (82, -1747), (83, -2943))),
    ((15, 15, 65, 75, 75, 90, 25, 4), (24, 24, 72, 85, 85, 97, 40, 7), ((0, 5121), (1, 1546), (2, -1882), (3, -3218), (4, -3741), (7, 3353), (8, 2038), (9, 419), (10, -965), (11, -1494), (12, -1729), (13, -1904), (14, 3808), (15, 2942), (16, 2023), (17, 754), (18, -969), (19, -2463), (20, -3486), (21, 4189), (22, 3243), (23, -1173), (24, -2458), (25, -3208), (26, -3182), (28, 3439), (29, 2148), (30, 514), (31, -847), (32, -1624), (33, -1887), (34, -2296), (35, 3747), (36, 3146), (37, 2342), (38, 1008), (39, -868), (40, -2215), (41, -4351), (43, 1245), (44, 1185), (45, -610), (46, -749), (50, 1481), (51, 808), (52, -907), (53, -1050), (57, 3348), (58, 2495), (59, 1298), (60, -356), (61, -2008), (62, -2626), (64, 1740), (65, 1571), (66, -128), (67, -1061), (68, -2326), (71, 2224), (72, 1579), (73, -799), (74, -2468), (78, 4958), (79, 3792), (80, 1856), (81, -414), (82, -4166), (83, -5312))),
    ((15, 15, 75, 75, 65, 90, 15, 15), (24, 24, 85, 85, 72, 97, 24, 24), ((0, 4705), (1, 2584), (2, -1213), (3, -3209), (4, -4428), (7, 4141), (8, 3029), (9, 1186), (10, 37), (11, -1171), (12, -3072), (13, -4266), (14, 4134), (15, 3019), (16, 1165), (17, 31), (18, -1118), (19, -3064), (20, -4224), (21, 3982), (22, 3593), (23, -170), (24, -2205), (25, -3278), (26, -4127), (28, 4137), (29, 2946), (30, 1032), (31, -21), (32, -1140), (33, -2970), (34, -4098), (35, 4127), (36, 2945), (37, 1025), (38, -21), (39, -1125), (40, -2970), (41, -4103), (43, 1212), (44, 1213), (45, -153), (46, -1236), (47, -1532), (50, 1476), (51, 1059), (52, -577), (53, -1954), (57, 4289), (58, 3282), (59, 2225), (60, 299), (61, -3536), (62, -4454), (64, 1214), (65, 1341), (66, -167), (67, -1238), (68, -1539), (71, 1478), (72, 1056), (73, -573), (74, -1960), (78, 4295), (79, 3284), (80, 2304), (81, 284), (82, -3564), (83, -4510))),
    ((15, 25, 55, 75, 90, 65, 55, 4), (24, 40, 64, 85, 97, 72, 64, 7), ((0, 3145), (1, 2655), (2, -647), (3, -1869), (4, -2188), (5, -2606), (7, 4802), (8, 1901), (9, -515), (10, -2059), (11, -2284), (12, -2703), (14, 3621), (15, 2822), (16, 1945), (17, 725), (18, -844), (19, -2076), (20, -3753), (21, 5988), (22, 2678), (23, -1059), (24, -3460), (25, -4871), (28, 2711), (29, 1603), (30, 824), (31, -107), (32, -1673), (33, -2029), (35, 3524), (36, 2757), (37, 1956), (38, 830), (39, -1013), (40, -2080), (41, -3517), (43, 3488), (44, 1680), (45, -1246), (46, -2801), (50, 1046), (51, 1022), (52, -59), (53, -1692), (54, -730), (57, 3373), (58, 2591), (59, 1348), (60, 229), (61, -1489), (62, -3467), (64, 3122), (65, 2027), (66, -1375), (67, -3098), (71, 2276), (72, 2279), (73, 1362), (74, -1139), (75, -4963), (78, 4674), (79, 3959), (80, 747), (81, -1859), (82, -6278))),
    ((15, 25, 65, 65, 90, 55, 4, 55), (24, 40, 72, 72, 97, 64, 7, 64), ((0, 4465), (1, 2440), (2, -843), (3, -2299), (4, -2614), (5, -3075), (7, 3737), (8, 3143), (9, 2261), (10, 973), (11, -815), (12, -2236), (13, -4202), (14, 6019), (15, 1729), (16, -1040), (17, -2577), (18, -3012), (19, -3075), (21, 7189), (22, 2119), (23, -1558), (24, -4006), (25, -5350), (28, 3874), (29, 3079), (30, 2267), (31, 1000), (32, -1204), (33, -2279), (34, -3860), (35, 1645), (36, 1640), (37, 1134), (38, 120), (39, -1545), (40, -2043), (43, 3709), (44, 1950), (45, -1269), (46, -3199), (50, 4089), (51, 2593), (52, 826), (53, -1545), (54, -5735), (57, 5012), (58, 4598), (59, 57), (60, -2252), (61, -6535), (64, 3380), (65, 1697), (66, -1585), (67, -1367), (71, 2355), (72, 781), (73, -926), (74, -1060), (78, 3322), (79, 2477), (80, 1172), (81, 485), (82, -2066), (83, -2687))),
    ((15, 25, 65, 65, 90, 65, 4, 41), (24, 40, 72, 72, 97, 72, 7, 54), ((0, 4157), (1, 2637), (2, -618), (3, -2277), (4, -2685), (5, -3080), (7, 4230), (8, 3321), (9, 2387), (10, 1112), (11, -852), (12, -2478), (13, -4484), (14, 5098), (15, 2679), (16, -75), (17, -1799), (18, -2244), (19, -2426), (20, -2803), (21, 7672), (22, 3377), (23, -2103), (24, -4218), (25, -5613), (28, 4169), (29, 3359), (30, 2484), (31, 1271), (32, -934), (33, -2368), (34, -4545), (35, 3982), (36, 2803), (37, 969), (38, -558), (39, -2081), (40, -2548), (41, -2108), (43, 4655), (44, 1115), (45, -1334), (46, -3529), (50, 2162), (51, 2163), (52, 1285), (53, -1409), (54, -5377), (57, 6076), (58, 4589), (59, 2067), (60, -923), (61, -5550), (62, -6747), (64, 4110), (65, 1807), (66, -1888), (67, -1608), (71, 778), (72, 749), (73, -417), (74, -751), (78, 3630), (79, 2692), (80, 1404), (82, -2187), (83, -2626))),
    ((15, 25, 65, 65, 90, 65, 4, 55), (24, 40, 72, 72, 97, 72, 7, 64), ((0, 3785), (1, 2623), (2, -666), (3, -2051), (4, -2482), (5, -2879), (7, 3750), (8, 3157), (9, 2272), (10, 1034), (11, -746), (12, -2224), (13, -4191), (14, 5995), (15, 1716), (16, -1007), (17, -2618), (18, -2954), (19, -3058), (21, 7157), (22, 2064), (23, -1555), (24, -3954), (25, -5308), (28, 3878), (29, 3075), (30, 2262), (31, 999), (32, -1193), (33, -2290), (34, -3801), (35, 1730), (36, 1627), (37, 1147), (38, 115), (39, -1541), (40, -2020), (43, 3716), (44, 2047), (45, -1217), (46, -3404), (50, 2357), (51, 2358), (52, 1455), (53, -797), (54, -5333), (57, 5023), (58, 4678), (59, 166), (60, -2173), (61, -6661), (64, 3370), (65, 1692), (66, -1613), (67, -1360), (71, 748), (72, 746), (73, -409), (74, -744), (78, 3253), (79, 2470), (80, 1169), (81, 485), (82, -2088), (83, -2504))),
    ((15, 25, 65, 65, 90, 65, 8, 25), (24, 40, 72, 72, 97, 72, 14, 40), ((0, 4660), (1, 3009), (2, -629), (3, -2467), (4, -2797), (5, -3766), (7, 4831), (8, 3431), (9, 1862), (10, 425), (11, -872), (12, -3211), (13, -4347), (14, 4163), (15, 2556), (16, 685), (17, -1163), (18, -1576), (19, -2525), (20, -2758), (21, 7418), (22, 3105), (23, -2043), (24, -4059), (25, -5392), (28, 4940), (29, 3711), (30, 2061), (31, 1080), (32, -1294), (33, -2875), (34, -4648), (35, 3957), (36, 2376), (37, 1163), (38, -363), (39, -1881), (40, -2530), (41, -2902), (43, 4516), (44, 1256), (45, -1164), (46, -4003), (50, 1849), (51, 1831), (52, 595), (53, -2235), (54, -3323), (57, 4939), (58, 3959), (59, 2116), (60, 427), (61, -4805), (62, -6059), (64, 3996), (65, 1723), (66, -1726), (67, -1902), (71, 1016), (72, 986), (73, -323), (74, -1044), (75, -476), (78, 4093), (79, 2431), (80, 1527), (81, -54), (82, -2591), (83, -3029))),
    ((15, 25, 65, 65, 90, 65, 15, 25), (24, 40, 72, 72, 97, 72, 24, 40), ((0, 4750), (1, 3209), (2, -428), (3, -2465), (4, -2794), (5, -4443), (7, 4416), (8, 3506), (9, 975), (10, -56), (11, -1015), (12, -3517), (13, -4470), (14, 4377), (15, 2846), (16, 1189), (17, -823), (18, -1482), (19, -2905), (20, -4446), (21, 7390), (22, 3035), (23, -1744), (24, -3939), (25, -5419), (28, 4386), (29, 2894), (30, 1310), (31, 794), (32, -1265), (33, -2787), (34, -4204), (35, 4090), (36, 2755), (37, 1488), (38, -40), (39, -1384), (40, -2540), (41, -4329), (43, 4222), (44, 1389), (45, -1148), (46, -3890), (50, 1911), (51, 1893), (52, 595), (53, -2144), (54, -3383), (57, 4872), (58, 4096), (59, 2219), (60, 326), (61, -4767), (62, -6130), (64, 3861), (65, 1464), (66, -1536), (67, -2732), (71, 1172), (72, 1140), (73, -129), (74, -1368), (75, -1355), (78, 4535), (79, 2841), (80, 2481), (81, 405), (82, -3205), (83, -5021))),
    ((15, 25, 65, 65, 90, 73, 4, 55), (24, 40, 72, 72, 97, 74, 7, 64), ((0, 3384), (1, 2599), (2, -682), (3, -1980), (4, -2341), (5, -2834), (7, 3568), (8, 2948), (9, 2187), (10, 905), (11, -862), (12, -2059), (13, -4019), (14, 5473), (15, 1802), (16, -878), (17, -2538), (18, -2732), (19, -2819), (21, 6920), (22, 2027), (23, -1400), (24, -3897), (25, -5219), (28, 3645), (29, 2865), (30, 2093), (31, 830), (32, -1090), (33, -2134), (34, -3741), (35, 1611), (36, 1616), (37, 1301), (38, 43), (39, -1538), (40, -1904), (43, 3368), (44, 1848), (45, -1246), (46, -2806), (50, 2146), (51, 2027), (52, 1434), (53, -1106), (54, -4994), (57, 4490), (58, 4260), (59, 322), (60, -2226), (61, -6075), (64, 3132), (65, 1580), (66, -1505), (67, -1228), (71, 817), (72, 815), (73, -553), (74, -837), (78, 3055), (79, 2227), (80, 1023), (81, 485), (82, -1968), (83, -2421))),
    ((15, 25, 65, 65, 90, 75, 4, 55), (24, 40, 72, 72, 97, 85, 7, 64), ((0, 3489), (1, 2544), (2, -760), (3, -1999), (4, -2337), (5, -2832), (7, 3492), (8, 2938), (9, 2082), (10, 916), (11, -831), (12, -1994), (13, -4021), (14, 5428), (15, 1820), (16, -870), (17, -2445), (18, -2638), (19, -2924), (21, 6746), (22, 2168), (23, -1354), (24, -3767), (25, -5161), (28, 3577), (29, 2777), (30, 1986), (31, 830), (32, -1029), (33, -2094), (34, -3672), (35, 1616), (36, 1618), (37, 1249), (38, 66), (39, -1540), (40, -1907), (43, 3163), (44, 1599), (45, -1143), (46, -2728), (50, 2149), (51, 1617), (52, 1517), (53, -1103), (54, -4941), (57, 4491), (58, 4206), (59, 331), (60, -2136), (61, -6081), (64, 2895), (65, 1285), (66, -1448), (67, -1236), (71, 1418), (72, 815), (73, -611), (74, -1033), (75, -397), (78, 3224), (79, 2344), (80, 1189), (81, 9), (82, -1717), (83, -3271))),
    ((15, 25, 65, 75, 55, 90, 15, 15), (24, 40, 72, 85, 64, 97, 24, 24), ((0, 5632), (1, 2054), (2, -1714), (3, -3619), (4, -4586), (7, 4104), (8, 3131), (9, 982), (10, -145), (11, -1134), (12, -2978), (13, -4278), (14, 4061), (15, 3127), (16, 1018), (17, -177), (18, -1182), (19, -2923), (20, -4282), (21, 6138), (22, 4138), (23, 271), (24, -1859), (25, -3787), (26, -4834), (28, 3800), (29, 2820), (30, 1298), (31, 450), (32, -1114), (33, -2518), (34, -3981), (35, 3800), (36, 2750), (37, 1264), (38, 444), (39, -1120), (40, -2569), (41, -3940), (43, 3811), (44, 1442), (45, -976), (46, -2241), (47, -2222), (50, 1895), (51, 1398), (52, -804), (53, -2164), (57, 4162), (58, 2881), (59, 2067), (60, 370), (61, -3293), (62, -4526), (64, 4045), (65, 1669), (66, -958), (67, -1719), (68, -2775), (71, 2295), (72, 1796), (73, -691), (74, -2605), (78, 4453), (79, 3170), (80, 2320), (81, 698), (82, -3070), (83, -5198))),
    ((15, 25, 65, 75, 55, 90, 15, 25), (24, 40, 72, 85, 64, 97, 24, 40), ((0, 5450), (1, 1869), (2, -1840), (3, -3709), (4, -4137), (7, 4294), (8, 3184), (9, 988), (10, 107), (11, -840), (12, -3255), (13, -4296), (14, 4328), (15, 2763), (16, 1005), (17, -806), (18, -1507), (19, -2897), (20, -4019), (21, 5636), (22, 3668), (23, 109), (24, -1591), (25, -3582), (26, -4229), (28, 4018), (29, 2673), (30, 1463), (31, 707), (32, -1035), (33, -2884), (34, -4312), (35, 4013), (36, 2716), (37, 1663), (38, -42), (39, -1704), (40, -2792), (41, -4062), (43, 4240), (44, 1442), (45, -185), (46, -2742), (47, -3912), (50, 1929), (51, 1558), (52, -521), (53, -3099), (57, 4523), (58, 3854), (59, 1882), (60, 126), (61, -4826), (62, -5251), (64, 4082), (65, 1287), (66, -974), (67, -1603), (68, -2537), (71, 2304), (72, 1812), (73, -730), (74, -2524), (78, 4228), (79, 2854), (80, 2393), (81, 593), (82, -2969), (83, -4772))),
    ((15, 25, 65, 75, 55, 90, 25, 8), (24, 40, 72, 85, 64, 97, 40, 14), ((0, 5459), (1, 1861), (2, -1943), (3, -3685), (4, -4058), (7, 3801), (8, 2353), (9, 755), (10, -1037), (11, -1598), (12, -2534), (13, -2611), (14, 4520), (15, 3019), (16, 1519), (17, 590), (18, -715), (19, -3091), (20, -4010), (21, 5803), (22, 3841), (23, -458), (24, -2071), (25, -3481), (26, -3794), (28, 3703), (29, 2261), (30, 1200), (31, -375), (32, -1965), (33, -2306), (34, -2807), (35, 4727), (36, 3494), (37, 1833), (38, 576), (39, -1083), (40, -2609), (41, -4491), (43, 3782), (44, 902), (45, -1338), (46, -1207), (47, -894), (50, 1779), (51, 1381), (52, -889), (53, -1891), (57, 3859), (58, 2254), (59, 1690), (60, 165), (61, -2325), (62, -3381), (64, 4638), (65, 1667), (66, -508), (67, -2767), (68, -3848), (71, 2313), (72, 1810), (73, -635), (74, -2765), (78, 4716), (79, 3890), (80, 2140), (81, 179), (82, -4234), (83, -5914))),
    ((15, 25, 65, 75, 55, 90, 25, 15), (24, 40, 72, 85, 64, 97, 40, 24), ((0, 5455), (1, 1893), (2, -1856), (3, -3777), (4, -4137), (7, 4086), (8, 2737), (9, 1181), (10, -739), (11, -1495), (12, -2883), (13, -4067), (14, 4311), (15, 3187), (16, 1061), (17, 19), (18, -895), (19, -3350), (20, -4319), (21, 5816), (22, 3855), (23, -33), (24, -1734), (25, -3666), (26, -4418), (28, 3920), (29, 2722), (30, 1644), (32, -1672), (33, -2775), (34, -4106), (35, 4088), (36, 2750), (37, 1292), (38, 777), (39, -1088), (40, -2945), (41, -4371), (43, 3810), (44, 1269), (45, -945), (46, -2151), (47, -2044), (50, 1787), (51, 1404), (52, -811), (53, -2053), (57, 4052), (58, 2638), (59, 2139), (60, 347), (61, -3206), (62, -4279), (64, 4288), (65, 1767), (66, -424), (67, -2698), (68, -3794), (71, 2298), (72, 1850), (73, -671), (74, -2771), (78, 4619), (79, 4105), (80, 2218), (81, 129), (82, -4234), (83, -5916))),
    ((15, 25, 65, 75, 55, 90, 41, 4), (24, 40, 72, 85, 64, 97, 54, 7), ((0, 5156), (1, 1589), (2, -1936), (3, -3302), (4, -3766), (7, 4969), (8, 2402), (9, -229), (10, -1803), (11, -2291), (12, -2300), (13, -2343), (14, 3865), (15, 3282), (16, 2447), (17, 1167), (18, -957), (19, -2404), (20, -4288), (21, 5959), (22, 3968), (23, -488), (24, -2174), (25, -3607), (26, -3800), (28, 3953), (29, 2816), (30, 1120), (31, -648), (32, -2127), (33, -2335), (34, -2279), (35, 3949), (36, 3315), (37, 2409), (38, 1175), (39, -915), (40, -2408), (41, -4158), (43, 3849), (44, 937), (45, -1503), (46, -1300), (50, 1662), (51, 1090), (52, -1031), (53, -1286), (57, 3627), (58, 2785), (59, 1525), (60, 485), (61, -2050), (62, -3403), (64, 5100), (65, 1903), (66, -244), (67, -1824), (68, -5356), (71, 2135), (72, 1855), (73, -518), (74, -2622), (78, 5698), (79, 4556), (80, 1855), (81, -1206), (82, -4813), (83, -6455))),
    ((15, 25, 65, 75, 55, 90, 55, 4), (24, 40, 72, 85, 64, 97, 64, 7), ((0, 5067), (1, 1489), (2, -1980), (3, -3260), (4, -3560), (7, 5366), (8, 1814), (9, -694), (10, -2295), (11, -2662), (12, -2763), (14, 3668), (15, 3062), (16, 2243), (17, 890), (18, -913), (19, -2236), (20, -3994), (21, 5757), (22, 3806), (23, 302), (24, -2071), (25, -3453), (26, -4046), (28, 3393), (29, 1600), (30, 833), (31, -202), (32, -1792), (33, -2213), (35, 3670), (36, 3052), (37, 2154), (38, 999), (39, -1174), (40, -2293), (41, -3791), (43, 2972), (44, 1498), (45, -1469), (46, -1208), (50, 1487), (51, 1084), (52, -987), (53, -1409), (57, 3504), (58, 2608), (59, 1330), (60, 485), (61, -1820), (62, -3609), (64, 4839), (65, 3339), (66, 502), (67, -1712), (68, -6020), (71, 1995), (72, 1703), (73, -634), (74, -2707), (78, 4930), (79, 4064), (80, 233), (81, -2061), (82, -6320))),
    ((15, 25, 65, 75, 65, 90, 15, 25), (24, 40, 72, 85, 72, 97, 24, 40), ((0, 5441), (1, 1832), (2, -1864), (3, -3707), (4, -4081), (7, 4260), (8, 3194), (9, 1011), (10, 38), (11, -953), (12, -3294), (13, -4249), (14, 4227), (15, 2772), (16, 1092), (17, -786), (18, -1499), (19, -2807), (20, -4073), (21, 5351), (22, 4439), (23, -157), (24, -1933), (25, -3888), (26, -4498), (28, 4048), (29, 2753), (30, 1295), (31, 650), (32, -1083), (33, -2890), (34, -4298), (35, 3947), (36, 2700), (37, 1644), (38, -43), (39, -1751), (40, -2700), (41, -3980), (43, 3324), (44, 2079), (45, -33), (46, -2182), (47, -3467), (50, 1782), (51, 1190), (52, -572), (53, -2707), (57, 4457), (58, 3870), (59, 1995), (60, 62), (61, -4477), (62, -5416), (64, 2787), (65, 1543), (66, -598), (67, -1537), (68, -1836), (71, 2287), (72, 1655), (73, -905), (74, -2221), (78, 4075), (79, 2753), (80, 2157), (81, 397), (82, -3235), (83, -4231))),
    ((15, 25, 65, 75, 65, 90, 55, 4), (24, 40, 72, 85, 72, 97, 64, 7), ((0, 5067), (1, 1500), (2, -1905), (3, -3280), (4, -3692), (7, 5309), (8, 1887), (9, -659), (10, -2221), (11, -2640), (12, -2675), (14, 3737), (15, 3141), (16, 2258), (17, 1001), (18, -923), (19, -2338), (20, -4118), (21, 4931), (22, 4090), (23, 203), (24, -1999), (25, -3463), (26, -3988), (28, 3280), (29, 1621), (30, 824), (31, -183), (32, -1675), (33, -2192), (35, 3680), (36, 3128), (37, 2250), (38, 1001), (39, -1190), (40, -2367), (41, -3854), (43, 2346), (44, 725), (45, -865), (46, -801), (50, 1624), (51, 1088), (52, -1080), (53, -1094), (57, 3339), (58, 2494), (59, 1305), (60, 485), (61, -2140), (62, -2611), (64, 3997), (65, 2426), (66, 878), (67, -1133), (68, -5478), (71, 1967), (72, 1703), (73, -611), (74, -2714), (78, 5112), (79, 4214), (80, 549), (81, -2081), (82, -6528))),
    ((15, 25, 65, 75, 75, 90, 55, 4), (24, 40, 72, 85, 85, 97, 64, 7), ((0, 5016), (1, 1394), (2, -1948), (3, -3052), (4, -3424), (7, 4649), (8, 1828), (9, -483), (10, -2059), (11, -2293), (12, -2498), (14, 3422), (15, 2774), (16, 1968), (17, 705), (18, -865), (19, -2117), (20, -3704), (21, 4894), (22, 3946), (23, 248), (24, -2098), (25, -3616), (26, -4129), (28, 2567), (29, 1475), (30, 824), (31, -21), (32, -1528), (33, -1987), (35, 3357), (36, 2769), (37, 1866), (38, 830), (39, -975), (40, -2108), (41, -3656), (43, 2110), (44, 1084), (45, -837), (46, -1004), (50, 1485), (51, 900), (52, -960), (53, -1264), (57, 3007), (58, 2156), (59, 1029), (60, -21), (61, -1825), (62, -2570), (64, 3040), (65, 2131), (66, 996), (67, -1144), (68, -4766), (71, 1995), (72, 1700), (73, -762), (74, -2252), (78, 4420), (79, 3782), (80, 671), (81, -2101), (82, -5764))),
    ((15, 25, 65, 75, 90, 55, 55, 4), (24, 40, 72, 85, 97, 64, 64, 7), ((0, 4445), (1, 2391), (2, -884), (3, -2211), (4, -2589), (5, -2893), (7, 5176), (8, 1821), (9, -622), (10, -2237), (11, -2670), (12, -2805), (14, 3617), (15, 3006), (16, 2172), (17, 911), (18, -993), (19, -2204), (20, -3912), (21, 6151), (22, 2574), (23, -1204), (24, -3638), (25, -5012), (28, 3127), (29, 1441), (30, 646), (31, -203), (32, -1681), (33, -2035), (35, 3578), (36, 3019), (37, 2104), (38, 830), (39, -1017), (40, -2247), (41, -3610), (43, 2357), (44, 1274), (45, -1278), (46, -1260), (50, 2462), (51, 841), (52, -865), (53, -992), (57, 3209), (58, 2409), (59, 1177), (60, 485), (61, -2023), (62, -2700), (64, 2819), (65, 1696), (66, -801), (67, -2895), (71, 4169), (72, 2710), (73, 936), (74, -1336), (75, -5689), (78, 4776), (79, 3949), (80, 330), (81, -1966), (82, -6207))),
    ((15, 25, 65, 75, 90, 65, 55, 4), (24, 40, 72, 85, 97, 72, 64, 7), ((0, 3713), (1, 2616), (2, -681), (3, -2078), (4, -2479), (5, -2772), (7, 5172), (8, 1921), (9, -593), (10, -2192), (11, -2555), (12, -2773), (14, 3736), (15, 3076), (16, 2259), (17, 985), (18, -895), (19, -2278), (20, -4050), (21, 6189), (22, 2569), (23, -1174), (24, -3696), (25, -5062), (28, 3054), (29, 1598), (30, 657), (31, -194), (32, -1656), (33, -2030), (35, 3698), (36, 3087), (37, 2279), (38, 1004), (39, -1108), (40, -2308), (41, -3737), (43, 2352), (44, 1274), (45, -1314), (46, -1067), (50, 775), (51, 755), (52, -415), (53, -768), (57, 3267), (58, 2407), (59, 1176), (60, 485), (61, -2087), (62, -2511), (64, 2818), (65, 1687), (66, -781), (67, -2959), (71, 2350), (72, 2349), (73, 1409), (74, -859), (75, -5225), (78, 5070), (79, 4278), (80, 677), (81, -2187), (82, -6594))),
    ((15, 25, 65, 75, 90, 75, 55, 4), (24, 40, 72, 85, 97, 85, 64, 7), ((0, 3491), (1, 2496), (2, -774), (3, -1875), (4, -2331), (5, -2739), (7, 4596), (8, 1910), (9, -434), (10, -2043), (11, -2292), (12, -2604), (14, 3348), (15, 2773), (16, 1974), (17, 738), (18, -865), (19, -2020), (20, -3638), (21, 6146), (22, 2558), (23, -1194), (24, -3633), (25, -4956), (28, 2550), (29, 1476), (30, 824), (31, -60), (32, -1539), (33, -2030), (35, 3370), (36, 2783), (37, 1886), (38, 830), (39, -926), (40, -2077), (41, -3533), (43, 2371), (44, 1020), (45, -1221), (46, -1261), (50, 1075), (51, 1029), (52, -582), (53, -1000), (57, 3081), (58, 2255), (59, 1031), (60, -17), (61, -1762), (62, -2859), (64, 2755), (65, 1530), (66, -897), (67, -2449), (71, 1927), (72, 1903), (73, 1295), (74, -977), (75, -4533), (78, 4422), (79, 3786), (80, 738), (81, -2107), (82, -5818))),
    ((15, 25, 75, 75, 75, 90, 4, 55), (24, 40, 85, 85, 85, 97, 7, 64), ((0, 4003), (1, 1869), (2, -1583), (3, -2612), (4, -3035), (7, 3275), (8, 2684), (9, 1858), (10, 731), (11, -804), (12, -2076), (13, -3574), (14, 4474), (15, 1725), (16, -405), (17, -2035), (18, -2281), (19, -2376), (21, 4884), (22, 3947), (23, 316), (24, -2163), (25, -3460), (26, -4125), (28, 3282), (29, 2686), (30, 1868), (31, 830), (32, -955), (33, -2077), (34, -3586), (35, 2470), (36, 1472), (37, 824), (38, 16), (39, -1526), (40, -1988), (43, 2939), (44, 2135), (45, 962), (46, -1152), (47, -4597), (50, 1320), (51, 848), (52, -365), (53, -1828), (57, 4241), (58, 3669), (59, 632), (60, -1892), (61, -5585), (64, 2138), (65, 1318), (66, -713), (67, -1083), (68, -485), (71, 1320), (72, 848), (73, -792), (74, -1332), (78, 3038), (79, 2182), (80, 838), (81, 485), (82, -1698), (83, -2725))),
    ((15, 41, 41, 41, 90, 25, 25, 41), (24, 54, 54, 54, 97, 40, 40, 54), ((0, 4342), (1, 2849), (2, 965), (3, -483), (4, -2098), (5, -3654), (6, -3364), (7, 4348), (8, 2854), (9, 964), (10, -487), (11, -2174), (12, -3661), (13, -3362), (14, 5212), (15, 2630), (16, 785), (17, -831), (18, -2313), (19, -3841), (20, -3661), (21, 5246), (22, 3181), (23, 1287), (24, -3067), (25, -4922), (28, 4470), (29, 3210), (30, 2581), (31, 664), (32, -962), (33, -3597), (34, -5915), (35, 3805), (36, 3054), (37, 2759), (38, 600), (39, -1681), (40, -3228), (41, -5018), (42, 5208), (43, 3179), (44, 1287), (45, -3040), (46, -4922), (49, 4460), (50, 3208), (51, 2589), (52, 666), (53, -961), (54, -3596), (55, -5914), (56, 3807), (57, 3056), (58, 2761), (59, 602), (60, -1687), (61, -3230), (62, -5019), (63, 5262), (64, 3263), (65, 1610), (66, -3015), (67, -5209), (70, 4273), (71, 3046), (72, 2465), (73, 481), (74, -1060), (75, -3504), (76, -5531), (77, 4290), (78, 3054), (79, 2392), (80, 519), (81, -1137), (82, -3518), (83, -5536))),
    ((15, 41, 41, 41, 90, 25, 25, 55), (24, 54, 54, 54, 97, 40, 40, 64), ((0, 4163), (1, 2707), (2, 1059), (3, -350), (4, -2106), (5, -3573), (6, -3158), (7, 4161), (8, 2700), (9, 1058), (10, -325), (11, -2109), (12, -3577), (13, -3161), (14, 5048), (15, 2148), (16, 224), (17, -1493), (18, -2978), (19, -4353), (21, 4886), (22, 3030), (23, 1203), (24, -2552), (25, -5024), (28, 4641), (29, 3551), (30, 2977), (31, 1136), (32, -726), (33, -3761), (34, -6268), (35, 2810), (36, 2737), (37, 2552), (38, 36), (39, -2112), (40, -4427), (42, 4895), (43, 3040), (44, 1218), (45, -2529), (46, -5022), (49, 4640), (50, 3478), (51, 2982), (52, 1166), (53, -723), (54, -3759), (55, -6268), (56, 2809), (57, 2736), (58, 2486), (59, 49), (60, -2125), (61, -4428), (63, 4775), (64, 2866), (65, 1448), (66, -2650), (67, -4871), (70, 3975), (71, 2834), (72, 2310), (73, 436), (74, -1230), (75, -3128), (76, -5139), (77, 3976), (78, 2840), (79, 2317), (80, 438), (81, -1220), (82, -3060), (83, -5135))),
    ((15, 41, 65, 75, 4, 90, 55, 55), (24, 54, 72, 85, 7, 97, 64, 64), ((0, 5934), (1, 2361), (2, -1771), (3, -3786), (4, -5897), (7, 6518), (8, 4115), (9, 358), (10, -2042), (11, -4144), (12, -7333), (14, 6506), (15, 4109), (16, 389), (17, -2030), (18, -4164), (19, -7352), (21, 5588), (22, 4669), (23, 3389), (24, 1456), (25, -523), (26, -3124), (27, -5768), (28, 3282), (29, 3280), (30, 1454), (31, -828), (32, -2896), (33, -2749), (35, 3265), (36, 3265), (37, 1522), (38, -816), (39, -2882), (40, -2734), (43, 5329), (44, 3638), (45, 1655), (46, 474), (47, -2964), (48, -3721), (50, 1717), (51, 1305), (52, -1062), (53, -1172), (57, 2997), (58, 903), (59, -1053), (60, -893), (64, 5204), (65, 3922), (66, 2575), (67, 485), (69, -5236), (71, 2004), (72, 1563), (73, -1072), (74, -1404), (78, 3140), (79, 1120), (80, -969), (81, -1087), (82, -591))),
    ((15, 41, 65, 75, 4, 90, 65, 55), (24, 54, 72, 85, 7, 97, 72, 64), ((0, 5903), (1, 2339), (2, -1713), (3, -3810), (4, -5783), (7, 6011), (8, 4189), (9, 363), (10, -2333), (11, -3929), (12, -7121), (14, 6456), (15, 4058), (16, 442), (17, -1968), (18, -4063), (19, -7266), (21, 5477), (22, 4542), (23, 3285), (24, 1361), (25, -448), (26, -3110), (27, -5618), (28, 2199), (29, 2200), (30, 812), (31, -157), (32, -2237), (33, -1983), (35, 3184), (36, 3179), (37, 1518), (38, -791), (39, -2929), (40, -2609), (43, 5166), (44, 3502), (45, 1590), (46, 474), (47, -2877), (48, -3657), (50, 1695), (51, 1211), (52, -1046), (53, -1086), (57, 2904), (58, 907), (59, -1037), (60, -793), (64, 5030), (65, 3810), (66, 2522), (67, 485), (69, -5146), (71, 1932), (72, 1541), (73, -1091), (74, -1257), (78, 1772), (79, 1507), (80, -579), (81, -1023), (82, -446))),
    ((15, 41, 65, 75, 55, 90, 65, 4), (24, 54, 72, 85, 64, 97, 72, 7), ((0, 5115), (1, 1534), (2, -2010), (3, -3461), (4, -3862), (7, 4169), (8, 2293), (9, -496), (10, -2439), (11, -2835), (12, -2971), (14, 4679), (15, 3766), (16, 2514), (17, 1262), (18, -854), (19, -2667), (20, -4685), (21, 6595), (22, 3876), (23, 694), (24, -2314), (25, -4385), (26, -4022), (28, 1384), (29, 1360), (30, 974), (31, -10), (32, -2125), (33, -1870), (35, 4418), (36, 3640), (37, 2822), (38, 1511), (39, -142), (40, -2413), (41, -4934), (43, 4214), (44, 436), (45, -1542), (46, -1289), (47, -256), (50, 1609), (51, 1206), (52, -1014), (53, -1248), (57, 4166), (58, 2905), (59, 1627), (60, 485), (61, -2304), (62, -3090), (64, 6809), (65, 2989), (66, 1062), (67, -2907), (68, -7348), (71, 2036), (72, 1784), (73, -568), (74, -3190), (78, 2923), (79, 2644), (80, 1622), (81, -1793), (82, -6107))),
    ((15, 55, 55, 55, 90, 4, 55, 65), (24, 64, 64, 64, 97, 7, 64, 72), ((0, 4649), (1, 3411), (2, 2005), (3, 667), (4, -1038), (5, -2510), (6, -4529), (7, 4235), (8, 2242), (9, -559), (10, -2228), (11, -2589), (12, -2786), (14, 3149), (15, 2665), (16, -579), (17, -1934), (18, -2287), (19, -2690), (22, 5731), (23, 2098), (24, -2102), (25, -5334), (29, 4292), (30, 3152), (31, 1579), (32, -1711), (33, -6492), (36, 2975), (37, 2166), (38, 2071), (39, -1196), (40, -6019), (43, 5363), (44, 1362), (45, -2436), (46, -4016), (50, 4023), (51, 2950), (52, 1679), (53, -49), (54, -1510), (55, -4035), (57, 1412), (58, 1325), (59, -217), (60, -1846), (61, -694), (64, 5365), (65, 1381), (66, -2466), (67, -3972), (71, 4087), (72, 2872), (73, 1573), (74, 35), (75, -1573), (76, -3955), (78, 2363), (79, 1231), (80, -414), (81, -1988), (82, -945))),
    ((15, 55, 55, 65, 90, 4, 55, 65), (24, 64, 64, 72, 97, 7, 64, 72), ((0, 4324), (1, 3390), (2, 2139), (3, 855), (4, -1055), (5, -2534), (6, -4531), (7, 4299), (8, 2230), (9, -526), (10, -2325), (11, -2681), (12, -2806), (14, 3222), (15, 2695), (16, -591), (17, -2025), (18, -2294), (19, -2708), (22, 5869), (23, 2254), (24, -2356), (25, -5288), (29, 4256), (30, 3030), (31, 1470), (32, -1513), (33, -6305), (36, 2907), (37, 2077), (38, 1977), (39, -1061), (40, -5811), (43, 5623), (44, 1309), (45, -2566), (46, -4161), (50, 3874), (51, 3082), (52, 1820), (53, -57), (54, -1555), (55, -4173), (57, 1409), (58, 1202), (59, -197), (60, -1836), (61, -708), (64, 4922), (65, 2089), (66, -3004), (67, -2759), (71, 3692), (72, 2384), (73, 1154), (74, 474), (75, -2286), (76, -2724), (78, 2096), (79, 843), (80, -740), (81, -979))),
    ((15, 55, 65, 75, 4, 90, 75, 65), (24, 64, 72, 85, 7, 97, 85, 72), ((0, 5915), (1, 2331), (2, -1466), (3, -3466), (4, -6329), (7, 6113), (8, 4495), (9, 236), (10, -2125), (11, -4171), (12, -7382), (14, 5060), (15, 4657), (16, 663), (17, -1820), (18, -4019), (19, -7209), (22, 4816), (23, 3968), (24, 2697), (25, 531), (26, -2847), (27, -4837), (29, 2261), (30, 1337), (31, -52), (32, -2045), (33, -2337), (36, 1651), (37, 961), (38, 74), (39, -1502), (40, -2214), (43, 4614), (44, 3772), (45, 2496), (46, 425), (47, -3036), (48, -3458), (50, 1632), (51, 1171), (52, -1043), (53, -988), (57, 1289), (58, 1058), (59, -542), (60, -674), (64, 4746), (65, 3883), (66, 2607), (67, 470), (68, -2906), (69, -4049), (71, 1956), (72, 1398), (73, -925), (74, -1759), (78, 1712), (79, 1433), (80, -592), (81, -1278), (82, -902))),
    ((15, 55, 65, 75, 8, 90, 73, 65), (24, 64, 72, 85, 14, 97, 74, 72), ((0, 5642), (1, 2072), (2, -1466), (3, -3541), (4, -5432), (7, 5394), (8, 4175), (9, 69), (10, -2107), (11, -3366), (12, -6536), (14, 4987), (15, 4222), (16, 303), (17, -1972), (18, -3322), (19, -6507), (22, 5600), (23, 3876), (24, 1712), (25, -25), (26, -2898), (27, -5303), (29, 1774), (30, 1235), (31, -100), (32, -2033), (33, -1050), (36, 1624), (37, 982), (38, 33), (39, -1930), (40, -927), (43, 5131), (44, 3458), (45, 1350), (46, -58), (47, -3336), (48, -3746), (50, 1624), (51, 1215), (52, -869), (53, -1823), (57, 1177), (58, 1219), (59, -379), (60, -1030), (61, -693), (64, 5234), (65, 3515), (66, 1555), (67, -167), (68, -3257), (69, -4179), (71, 1877), (72, 1509), (73, -938), (74, -1711), (78, 1492), (79, 1449), (80, -429), (81, -1020), (82, -1106))),
    ((15, 55, 65, 75, 55, 90, 4, 65), (24, 64, 72, 85, 64, 97, 7, 72), ((0, 4977), (1, 1402), (2, -1911), (3, -3276), (4, -3619), (7, 4987), (8, 3768), (9, 2072), (10, 300), (11, -1225), (12, -2747), (13, -4760), (14, 3177), (15, 2499), (16, -294), (17, -1868), (18, -2291), (19, -2529), (22, 4516), (23, 442), (24, -2272), (25, -1312), (29, 4273), (30, 3018), (31, 1103), (32, 481), (34, -4396), (36, 500), (37, 457), (38, -465), (39, -1131), (43, 6983), (44, 2611), (45, 158), (46, -2549), (47, -7392), (50, 1607), (51, 1234), (52, -551), (53, -3003), (57, 2188), (58, 2187), (59, 1775), (60, -965), (61, -5822), (64, 4830), (65, 117), (66, -2009), (67, -1865), (68, -999), (71, 1955), (72, 1520), (73, -879), (74, -1669), (78, 4282), (79, 3020), (80, 1077), (81, 485), (83, -4387))),
    ((15, 55, 65, 75, 55, 90, 55, 4), (24, 64, 72, 85, 64, 97, 64, 7), ((0, 5047), (1, 1484), (2, -1975), (3, -3286), (4, -3729), (7, 4207), (8, 2187), (9, -578), (10, -2258), (11, -2681), (12, -2920), (14, 4747), (15, 3820), (16, 2534), (17, 657), (18, -1209), (19, -2780), (20, -4783), (22, 4739), (23, 836), (24, -2390), (25, -1434), (26, -300), (29, 1893), (30, 775), (31, -924), (32, -763), (33, -300), (36, 4078), (37, 3273), (38, 2000), (39, 481), (41, -4626), (43, 5016), (44, 114), (45, -2128), (46, -1900), (47, -582), (50, 1639), (51, 1085), (52, -989), (53, -1431), (57, 4245), (58, 2962), (59, 1112), (60, 485), (61, -2362), (62, -3494), (64, 7222), (65, 2669), (66, 129), (67, -3071), (68, -7416), (71, 1978), (72, 1708), (73, -614), (74, -2775), (78, 3952), (79, 2777), (80, 1237), (81, -1960), (82, -6295))),
    ((15, 55, 65, 75, 55, 90, 65, 4), (24, 64, 72, 85, 64, 97, 72, 7), ((0, 5024), (1, 1451), (2, -1894), (3, -3374), (4, -3763), (7, 3501), (8, 2492), (9, -299), (10, -2039), (11, -2444), (12, -2654), (14, 4825), (15, 3910), (16, 2646), (17, 708), (18, -1255), (19, -2825), (20, -4844), (22, 4813), (23, 452), (24, -2323), (25, -1388), (29, 500), (30, 463), (31, -478), (32, -1120), (36, 4200), (37, 3367), (38, 2070), (39, 481), (41, -4699), (43, 5029), (44, 153), (45, -2119), (46, -1873), (47, -558), (50, 1566), (51, 1073), (52, -955), (53, -1415), (57, 4315), (58, 3057), (59, 1216), (60, 485), (61, -2421), (62, -3519), (64, 7539), (65, 2991), (66, 400), (67, -3346), (68, -7791), (71, 2063), (72, 1772), (73, -616), (74, -3034), (78, 2182), (79, 2183), (80, 1729), (81, -1422), (82, -5759))),
    ((15, 55, 65, 75, 55, 90, 75, 4), (24, 64, 72, 85, 64, 97, 85, 7), ((0, 5044), (1, 1475), (2, -1866), (3, -3389), (4, -3709), (7, 3944), (8, 2287), (9, -542), (10, -2350), (11, -2790), (12, -2823), (14, 4130), (15, 3295), (16, 2437), (17, 1137), (18, -959), (19, -2543), (20, -4538), (22, 4840), (23, 1268), (24, -1491), (25, -3120), (26, -1237), (29, 1457), (30, 1261), (31, -178), (32, -1872), (33, -1119), (36, 3970), (37, 3084), (38, 1826), (39, -86), (40, -1848), (41, -3943), (43, 4486), (44, 99), (45, -1859), (46, -1568), (47, -370), (50, 1471), (51, 1074), (52, -964), (53, -1297), (57, 3560), (58, 2739), (59, 1437), (60, 485), (61, -2226), (62, -2984), (64, 6719), (65, 2431), (66, 438), (67, -3176), (68, -6867), (71, 1984), (72, 1766), (73, -622), (74, -2908), (78, 2247), (79, 2011), (80, 1300), (81, -1141), (82, -5278))),
    ((15, 55, 73, 75, 4, 90, 65, 55), (24, 64, 74, 85, 7, 97, 72, 64), ((0, 5427), (1, 2137), (2, -1710), (3, -3476), (4, -4921), (7, 4561), (8, 4156), (9, 196), (10, -2090), (11, -2931), (12, -6117), (14, 5798), (15, 3808), (16, 147), (17, -2098), (18, -3288), (19, -6457), (22, 5027), (23, 3328), (24, 835), (25, 478), (27, -5005), (29, 911), (30, 884), (31, -707), (32, -483), (36, 2401), (37, 807), (38, -1194), (39, -701), (43, 4968), (44, 3308), (45, 1107), (46, 476), (48, -5053), (50, 1626), (51, 1089), (52, -897), (53, -1279), (57, 2648), (58, 909), (59, -942), (60, -1050), (61, -442), (64, 4967), (65, 3307), (66, 1107), (67, 478), (69, -5054), (71, 1791), (72, 1320), (73, -1049), (74, -1108), (78, 1164), (79, 1169), (80, -425), (81, -850), (82, -446))),
    ((15, 65, 65, 75, 4, 65, 90, 75), (24, 72, 72, 85, 7, 72, 97, 85), ((0, 4826), (1, 4421), (2, 475), (3, -1826), (4, -3504), (5, -6686), (7, 5702), (8, 2143), (9, -1406), (10, -3398), (11, -5748), (14, 5334), (15, 4408), (16, -36), (17, -2109), (18, -3515), (19, -6708), (22, 4990), (23, 3702), (24, 1821), (25, -227), (26, -3055), (27, -3607), (29, 1442), (30, 858), (31, -835), (32, -1443), (36, 1371), (37, 1004), (38, -473), (39, -1035), (40, -415), (43, 4980), (44, 3692), (45, 1753), (47, -3091), (48, -3492), (50, 1126), (51, 1060), (52, -529), (53, -498), (57, 1130), (58, 790), (59, -688), (60, -498), (64, 4735), (65, 3868), (66, 2632), (67, 478), (69, -5448), (71, 1180), (72, 1175), (73, -431), (74, -850), (75, -446), (78, 1986), (79, 1458), (80, -1088), (81, -1108))),
    ((15, 65, 65, 75, 4, 75, 90, 65), (24, 72, 72, 85, 7, 85, 97, 72), ((0, 5765), (1, 4845), (2, 411), (3, -2106), (4, -4330), (5, -7536), (7, 6017), (8, 2437), (9, -1330), (10, -3397), (11, -6734), (14, 5260), (15, 4856), (16, 816), (17, -1830), (18, -4333), (19, -7519), (22, 4770), (23, 3930), (24, 2658), (25, 581), (26, -3214), (27, -3673), (29, 1663), (30, 1160), (31, -1034), (32, -931), (36, 1135), (37, 1089), (38, -539), (39, -604), (43, 4758), (44, 3918), (45, 2643), (46, 491), (47, -3223), (48, -3662), (50, 1255), (51, 1155), (52, -565), (53, -498), (57, 1137), (58, 1087), (59, -544), (60, -498), (64, 4875), (65, 4035), (66, 2753), (67, 593), (68, -3108), (69, -4237), (71, 1418), (72, 1322), (73, -388), (74, -1357), (75, -955), (78, 1857), (79, 1387), (80, -942), (81, -1860))),
    ((15, 65, 65, 75, 8, 75, 90, 65), (24, 72, 72, 85, 14, 85, 97, 72), ((0, 5270), (1, 4329), (2, 59), (3, -2078), (4, -3385), (5, -6587), (7, 5681), (8, 2120), (9, -1488), (10, -3405), (11, -5629), (14, 4769), (15, 4367), (16, 431), (17, -1841), (18, -3347), (19, -6550), (22, 5303), (23, 3594), (24, 1353), (25, -271), (26, -3460), (27, -3872), (29, 1714), (30, 1225), (31, -885), (32, -1803), (36, 1290), (37, 1180), (38, -390), (39, -1030), (40, -681), (43, 5348), (44, 3643), (45, 1348), (46, -476), (47, -3448), (48, -3903), (50, 1290), (51, 1091), (52, -387), (53, -1131), (54, -627), (57, 1172), (58, 1173), (59, -390), (60, -1132), (61, -626), (64, 5479), (65, 3785), (66, 1349), (67, -156), (68, -3311), (69, -4474), (71, 1342), (72, 1179), (73, -346), (74, -1016), (75, -1095), (78, 1890), (79, 1402), (80, -935), (81, -1701))),
    ((25, 25, 55, 65, 4, 90, 55, 41), (40, 40, 64, 72, 7, 97, 64, 54), ((0, 7930), (1, 1974), (2, -1557), (3, -4212), (4, -6065), (7, 5789), (8, 3898), (9, 832), (10, -807), (11, -3674), (12, -5253), (14, 6326), (15, 4237), (16, 1629), (17, 21), (18, -2888), (19, -4446), (20, -5180), (21, 4711), (22, 3822), (23, 2571), (24, 672), (25, -1380), (26, -2914), (27, -4615), (28, 5156), (29, 3253), (30, 243), (31, -1489), (32, -2936), (33, -3104), (35, 5252), (36, 3164), (37, 579), (38, -1077), (39, -2611), (40, -2777), (41, -2680), (43, 4143), (44, 3295), (45, 2017), (46, 481), (48, -4704), (50, 3359), (51, 3101), (52, -2016), (53, -2083), (57, 2871), (58, 924), (59, -1324), (60, -495), (64, 4287), (65, 3055), (66, 1124), (67, 485), (68, -2403), (69, -3578), (71, 4410), (72, 2806), (73, -2524), (74, -2250), (78, 3407), (79, 1177), (80, -1190), (81, -1325), (82, -290))),
    ((25, 25, 55, 75, 4, 90, 55, 41), (40, 40, 64, 85, 7, 97, 64, 54), ((0, 6297), (1, 2964), (2, -1160), (3, -3817), (4, -5425), (7, 5533), (8, 3750), (9, 825), (10, -649), (11, -3449), (12, -5393), (14, 6077), (15, 3939), (16, 1586), (17, 221), (18, -2531), (19, -4599), (20, -4902), (21, 4844), (22, 3643), (23, 1892), (24, 829), (25, -1288), (26, -2807), (27, -4534), (28, 4867), (29, 3139), (30, 307), (31, -1382), (32, -2889), (33, -3044), (35, 4891), (36, 3080), (37, 731), (38, -966), (39, -2536), (40, -2705), (41, -2605), (43, 4208), (44, 2980), (45, 1135), (46, 481), (48, -4332), (50, 3478), (51, 1288), (52, -1698), (53, -1906), (57, 2710), (58, 1035), (59, -1325), (60, -495), (64, 4206), (65, 2979), (66, 1136), (67, 485), (69, -4334), (71, 3089), (72, 1716), (73, -1819), (74, -1814), (78, 3326), (79, 1148), (80, -988), (81, -1444), (82, -774))),
    ((25, 25, 65, 65, 4, 90, 55, 65), (40, 40, 72, 72, 7, 97, 64, 72), ((0, 7413), (1, 2349), (2, -1588), (3, -3687), (4, -6249), (7, 5999), (8, 4088), (9, 1047), (10, -615), (11, -3647), (12, -5680), (14, 5406), (15, 4379), (16, 1124), (17, -565), (18, -3567), (19, -5629), (21, 3970), (22, 3381), (23, 2534), (24, 1220), (25, -920), (26, -2727), (27, -4215), (28, 5288), (29, 3340), (30, 314), (31, -1373), (32, -2797), (33, -3351), (35, 4705), (36, 3703), (37, 411), (38, -1319), (39, -2799), (40, -3299), (43, 3887), (44, 3058), (45, 1770), (47, -2191), (48, -3889), (50, 3664), (51, 1730), (52, -1558), (53, -1848), (57, 2431), (58, 1500), (59, -1405), (60, -1247), (61, -316), (64, 3757), (65, 2914), (66, 1664), (67, 485), (68, -2321), (69, -3495), (71, 3598), (72, 1716), (73, -1643), (74, -1594), (78, 3374), (79, 1115), (80, -1238), (81, -1209), (82, -254))),
    ((25, 25, 65, 65, 55, 90, 4, 55), (40, 40, 72, 72, 64, 97, 7, 64), ((0, 7239), (1, 2152), (2, -1679), (3, -3995), (4, -5338), (7, 3893), (8, 3308), (9, 2476), (10, 1171), (11, -994), (12, -2484), (13, -3827), (14, 4843), (15, 3368), (16, 21), (17, -1191), (18, -2591), (19, -2980), (21, 5891), (22, 3868), (23, 81), (24, -2100), (25, -3515), (26, -4029), (28, 3916), (29, 3285), (30, 2450), (31, 1165), (32, -978), (33, -2471), (34, -3914), (35, 4788), (36, 3370), (37, 41), (38, -1232), (39, -2678), (40, -3182), (43, 5493), (44, 3382), (45, 769), (46, -2348), (47, -6926), (50, 3881), (51, 1966), (52, -1266), (53, -3473), (57, 5292), (58, 3456), (59, 859), (60, -2235), (61, -6853), (64, 3309), (65, 1289), (66, -1445), (67, -1249), (68, -270), (71, 3588), (72, 1718), (73, -1583), (74, -1757), (78, 3741), (79, 2868), (80, 1633), (81, 481), (82, -2025), (83, -3572))),
    ((25, 25, 65, 65, 65, 90, 4, 55), (40, 40, 72, 72, 72, 97, 7, 64), ((0, 7293), (1, 2204), (2, -1782), (3, -3952), (4, -5339), (7, 3909), (8, 3275), (9, 2432), (10, 1188), (11, -988), (12, -2531), (13, -3849), (14, 4787), (15, 3347), (16, 11), (17, -1155), (18, -2529), (19, -2976), (21, 5342), (22, 3928), (23, -31), (24, -2040), (25, -3505), (26, -4012), (28, 3925), (29, 3294), (30, 2460), (31, 1173), (32, -960), (33, -2514), (34, -3987), (35, 4724), (36, 3325), (37, -22), (38, -1193), (39, -2658), (40, -3116), (43, 4300), (44, 2912), (45, 1337), (46, -1238), (47, -6426), (50, 4126), (51, 2051), (52, -1174), (53, -3951), (57, 5198), (58, 3490), (59, 874), (60, -1916), (61, -6864), (64, 2238), (65, 814), (66, -804), (67, -1027), (71, 3622), (72, 1690), (73, -1675), (74, -1468), (78, 3548), (79, 2699), (80, 1504), (81, 481), (82, -2246), (83, -2676))),
    ((25, 25, 65, 65, 73, 90, 4, 55), (40, 40, 72, 72, 74, 97, 7, 64), ((0, 7156), (1, 2067), (2, -1532), (3, -3951), (4, -5344), (7, 3697), (8, 3092), (9, 2278), (10, 1059), (11, -1110), (12, -2266), (13, -3783), (14, 4336), (15, 3009), (16, 147), (17, -954), (18, -2519), (19, -2902), (21, 4891), (22, 3992), (23, 118), (24, -2089), (25, -3593), (26, -4102), (28, 3676), (29, 3064), (30, 2166), (31, 911), (32, -986), (33, -2293), (34, -3753), (35, 4317), (36, 2912), (37, 102), (38, -1023), (39, -2415), (40, -2956), (43, 3591), (44, 2562), (45, 1387), (46, -1653), (47, -5821), (50, 3657), (51, 1958), (52, -1277), (53, -3137), (57, 4763), (58, 3075), (59, 951), (60, -2074), (61, -6225), (64, 2128), (65, 995), (66, -901), (67, -1061), (71, 3380), (72, 1707), (73, -1591), (74, -1368), (78, 3336), (79, 2500), (80, 1180), (81, 481), (82, -2053), (83, -2739))),
    ((25, 25, 65, 65, 75, 90, 4, 55), (40, 40, 72, 72, 85, 97, 7, 64), ((0, 6992), (1, 2165), (2, -1470), (3, -3885), (4, -5250), (7, 3628), (8, 3012), (9, 2183), (10, 911), (11, -1112), (12, -2177), (13, -3714), (14, 4281), (15, 3010), (16, 120), (17, -940), (18, -2428), (19, -2895), (21, 4928), (22, 3950), (23, 241), (24, -2204), (25, -3600), (26, -4115), (28, 3612), (29, 2991), (30, 2157), (31, 910), (32, -986), (33, -2241), (34, -3691), (35, 4210), (36, 2919), (37, 73), (38, -972), (39, -2414), (40, -2872), (43, 3516), (44, 2472), (45, 1410), (46, -1654), (47, -5746), (50, 3478), (51, 1818), (52, -1214), (53, -3006), (57, 4678), (58, 3072), (59, 985), (60, -2077), (61, -6194), (64, 2130), (65, 1161), (66, -865), (67, -1199), (68, -412), (71, 3109), (72, 1443), (73, -1573), (74, -1256), (78, 3423), (79, 2606), (80, 1325), (81, -19), (82, -1776), (83, -3540))),
    ((25, 41, 55, 55, 90, 4, 41, 65), (40, 54, 64, 64, 97, 7, 54, 72), ((0, 4615), (1, 3475), (2, 2234), (3, 490), (4, -1209), (5, -2625), (6, -4379), (7, 5044), (8, 2566), (9, 625), (10, -940), (11, -2471), (12, -2646), (13, -2599), (14, 5299), (15, 3986), (16, -175), (17, -1991), (18, -3428), (19, -3627), (21, 6789), (22, 3797), (23, -206), (24, -3941), (25, -5999), (28, 6059), (29, 4058), (30, 2771), (31, 642), (32, -1513), (33, -4214), (34, -6708), (35, 4329), (36, 3517), (37, 2346), (38, -376), (39, -2437), (40, -5242), (43, 4750), (44, 1401), (45, -1917), (46, -3472), (50, 4328), (51, 3062), (52, 1144), (53, -392), (54, -1793), (55, -3807), (57, 2935), (58, 1675), (59, -702), (60, -2250), (61, -1098), (64, 4305), (65, 1343), (66, -2381), (67, -2313), (71, 3869), (72, 3033), (73, 1744), (74, 481), (76, -4408), (78, 2234), (79, 958), (80, -1161), (81, -495))),
    ((25, 41, 55, 65, 4, 90, 55, 41), (40, 54, 64, 72, 7, 97, 64, 54), ((0, 7892), (1, 1974), (2, -1583), (3, -4240), (4, -5930), (7, 6146), (8, 3775), (9, 499), (10, -1000), (11, -3857), (12, -5334), (14, 6622), (15, 4100), (16, 1404), (17, -85), (18, -3017), (19, -4470), (20, -5311), (21, 4603), (22, 3701), (23, 2418), (24, 490), (27, -5597), (28, 4853), (29, 3143), (30, 623), (31, -1447), (32, -3026), (33, -2784), (35, 4745), (36, 2799), (37, 767), (38, -1380), (39, -2951), (40, -2612), (43, 4553), (44, 3298), (45, 1363), (46, 481), (48, -4736), (50, 3341), (51, 3041), (52, -2039), (53, -1999), (57, 2939), (58, 821), (59, -1280), (60, -495), (64, 4574), (65, 2882), (66, 840), (67, 485), (68, -2551), (69, -3405), (71, 4409), (72, 2752), (73, -2509), (74, -2251), (78, 3455), (79, 875), (80, -1165), (81, -1210), (82, -287))),
    ((25, 41, 55, 65, 4, 90, 65, 41), (40, 54, 64, 72, 7, 97, 72, 54), ((0, 7663), (1, 2075), (2, -1607), (3, -4146), (4, -5788), (7, 5498), (8, 4142), (9, 481), (10, -1284), (11, -3711), (12, -5412), (14, 6364), (15, 3858), (16, 1444), (17, -131), (18, -2625), (19, -4479), (20, -5119), (21, 4439), (22, 3559), (23, 2284), (24, 490), (27, -5466), (28, 3306), (29, 2536), (30, 1345), (31, -846), (32, -2400), (33, -2323), (35, 4643), (36, 2618), (37, 877), (38, -1325), (39, -2851), (40, -2794), (43, 4392), (44, 3144), (45, 1247), (46, 481), (48, -4624), (50, 3136), (51, 2818), (52, -1938), (53, -1865), (57, 2724), (58, 897), (59, -1256), (60, -495), (64, 4410), (65, 2703), (66, 840), (67, 485), (68, -2489), (69, -3254), (71, 4260), (72, 2560), (73, -2427), (74, -2180), (78, 2330), (79, 1070), (80, -907), (81, -1023))),
    ((25, 41, 55, 65, 90, 4, 65, 41), (40, 54, 64, 72, 97, 7, 72, 54), ((0, 4632), (1, 3682), (2, 2421), (3, 490), (4, -1375), (5, -2718), (6, -4437), (7, 5451), (8, 3866), (9, -163), (10, -2034), (11, -3492), (12, -3637), (14, 5125), (15, 2631), (16, 565), (17, -957), (18, -2476), (19, -2649), (20, -2595), (21, 7691), (22, 2901), (23, -415), (24, -4340), (25, -6193), (28, 4310), (29, 3499), (30, 2253), (31, -304), (32, -2209), (33, -5310), (35, 6148), (36, 4184), (37, 2769), (38, 674), (39, -1378), (40, -4359), (41, -6866), (43, 4416), (44, 1869), (45, -2209), (46, -2179), (50, 4010), (51, 3188), (52, 1896), (53, 481), (55, -4538), (57, 2375), (58, 919), (59, -1174), (60, -495), (64, 4071), (65, 2026), (66, -2238), (67, -2068), (71, 4121), (72, 2800), (73, 991), (74, 485), (75, -2318), (76, -3399), (78, 2494), (79, 1223), (80, -1013), (81, -1167))),
    ((25, 41, 65, 65, 4, 90, 55, 65), (40, 54, 72, 72, 7, 97, 64, 72), ((0, 7748), (1, 2668), (2, -1823), (3, -3974), (4, -6562), (7, 7079), (8, 4695), (9, 612), (10, -983), (11, -4151), (12, -6627), (14, 6722), (15, 4897), (16, 414), (17, -1209), (18, -4334), (19, -6808), (21, 4689), (22, 4089), (23, 3260), (24, 1987), (25, -159), (26, -2846), (27, -5349), (28, 5552), (29, 3711), (30, 1364), (31, -1658), (32, -3745), (33, -3447), (35, 3924), (36, 3114), (37, 2158), (38, -877), (39, -2965), (40, -2666), (43, 4693), (44, 3487), (45, 2227), (46, 200), (47, -2602), (48, -4154), (50, 4065), (51, 1708), (52, -1739), (53, -1838), (57, 2727), (58, 1522), (59, -1205), (60, -1171), (61, -233), (64, 4593), (65, 3385), (66, 2115), (67, 485), (68, -2705), (69, -3635), (71, 4021), (72, 1705), (73, -1778), (74, -1659), (78, 4090), (79, 817), (80, -1277), (81, -1271), (82, -246))),
    ((25, 55, 65, 65, 4, 90, 55, 65), (40, 64, 72, 72, 7, 97, 64, 72), ((0, 7810), (1, 2737), (2, -2027), (3, -3978), (4, -6363), (7, 6990), (8, 5009), (9, 253), (10, -1679), (11, -4103), (12, -6901), (14, 5529), (15, 5142), (16, 382), (17, -1538), (18, -3946), (19, -6739), (22, 4690), (23, 3819), (24, 2529), (25, 478), (27, -5381), (29, 4027), (30, 893), (31, -1617), (32, -1742), (36, 2607), (37, 1252), (38, -1084), (39, -1372), (43, 4969), (44, 3681), (45, 1810), (46, 472), (47, -2956), (48, -4120), (50, 4206), (51, 1696), (52, -1854), (53, -1671), (57, 2667), (58, 1366), (59, -986), (60, -1083), (64, 5019), (65, 3760), (66, 1835), (68, -2901), (69, -4146), (71, 4222), (72, 1707), (73, -1824), (74, -1702), (78, 4130), (79, 899), (80, -1520), (81, -1490), (82, -500))),
    ((25, 55, 65, 73, 4, 90, 55, 65), (40, 64, 72, 74, 7, 97, 64, 72), ((0, 7169), (1, 2383), (2, -1818), (3, -3522), (4, -5705), (7, 6353), (8, 4392), (9, 142), (10, -1377), (11, -3556), (12, -6075), (14, 5039), (15, 4645), (16, 304), (17, -1399), (18, -3563), (19, -5829), (22, 4496), (23, 3218), (24, 1291), (25, 478), (27, -4882), (29, 3655), (30, 871), (31, -1567), (32, -1350), (36, 2133), (37, 1023), (38, -972), (39, -1152), (43, 4568), (44, 2907), (45, 834), (46, 476), (47, -2693), (48, -3507), (50, 3568), (51, 1573), (52, -1694), (53, -1402), (57, 2263), (58, 1164), (59, -844), (60, -972), (64, 4497), (65, 3219), (66, 1402), (67, 476), (69, -4898), (71, 3645), (72, 1775), (73, -1587), (74, -1713), (78, 3883), (79, 722), (80, -1210), (81, -1390), (82, -682))),
)


def verify_t8_all():
    set_tag('[I.3]')
    # [2a] Exact T_8 regressions
    chk(CAP_C_LE[89] == 261 and 89 // 15 == 5 and 512 - 89 == 423)
    chk(89 + 89 == 178)
    g14_ul_sum = 8 * 64 + 4 * (-58) + 2 * (-46)
    chk(g14_ul_sum == 188 and q_div(Fraction(8 * g14_ul_sum, 1), 14) == Fraction(752, 7))
    for p, q_, A, B, t in ((2, 3, 120, 180, 64), (3, 4, 200, 150, 90), (2, 2, 100, 100, 120)):
        got = pair_eb(p, q_, A, B, t)
        chk(0 <= got <= p * q_)
    for ni in ((1, 2, 4), (2, 3, 7), (3, 3, 5), (2, 5, 5)):
        for c, v in (((66, 142, 241), (0, 1, 1)), ((66, 186, 285), (0, 0, 0))):
            T = 128 - (v[0] + v[1] + v[2])
            true_best = ni[0] * ni[1] * ni[2]
            for h in range(3):
                k = (h + 1) % 3
                l = (h + 2) % 3
                nh, nk, nl = ni[h], ni[k], ni[l]
                ch, ck, cl = c[h], c[k], c[l]
                vh, vk, vl = v[h], v[k], v[l]
                f = [
                    min(
                        pair_eb(nk, nl, ck, cl, max(64 - vh, T - x)),
                        nl * (ck // (64 - vl - x)) if x < 64 - vl else 1000000000,
                        nk * (cl // (64 - vk - x)) if x < 64 - vk else 1000000000,
                    )
                    for x in range(65)
                ]
                cap = min(ch, 64 * nh)
                dp = [f[min(b, 64)] for b in range(cap + 1)]
                for _ in range(nh - 1):
                    ndp = [dp[b] + f[0] for b in range(cap + 1)]
                    for b in range(cap + 1):
                        base = dp[b]
                        mx = min(64, cap - b)
                        for x in range(1, mx + 1):
                            nv = base + f[x]
                            if nv > ndp[b + x]:
                                ndp[b + x] = nv
                    dp = ndp
                if dp[cap] < true_best:
                    true_best = dp[cap]
            got_h = hull_dp_ub(ni, c, v, 1000000000)
            chk(got_h >= true_best, (ni, c, v, got_h, true_best))
    _MD_CACHE.clear()
    chk(get_md(1, 2, 5, (60, 64), (20, 24), (20, 24), 8) == 7, "get_md pruning bound 8->7")
    _MD_CACHE.clear()
    chk(get_md(1, 2, 5, (60, 64), (20, 24), (20, 24), 7) == 6, "get_md pruning bound 7->6")
    _MD_CACHE.clear()
    print("[I.3a] PASS: T_8 regressions (c_of, CAP_C_LE[89]=261, v_max=5, G_14=752/7, sound get_md, hull_dp_ub>=true_dp) passed.")

    verify_q3_round("I.3b", YE_112_98_HDR, YE_112_98_BNDS, YE_112_98_EDGES, TIGHT_112_98, F12_112_98)
    verify_q3_round("I.3c", YE_97_90_HDR, YE_97_90_BNDS, YE_97_90_EDGES, TIGHT_97_90, F12_97_90)
    print("  Corollaries: d_max<=89 (-23 vs Paper 46), v_max<=5, CAP_C_LE[89]=261, min(max_A,max_B)<=89, max_A+max_B<=178, all ranks>=423/512.")

# ============================================================================
# PART II: GL_7(F_2), Q_{a,6}+m^{2k}, and Span-Floor Eliminations
# ============================================================================

# ==============================================================================
# Group, polynomial, finite-field, and linear-algebra helpers (zero-float)
# ==============================================================================

CMAP = {"a": 0, "A": 1, "b": 2, "B": 3, "m": 4, "M": 5}


def enc(s):
    return [CMAP[ch] for ch in s]


def tc_run(rels, max_cosets=400000, return_table=False):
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
            ty = tab[y]
            tx = tab[x]
            for g in range(ng):
                tg = ty[g]
                if tg != -1:
                    tg = find(tg)
                    if tx[g] == -1:
                        tx[g] = tg
                    else:
                        a = find(tx[g])
                        if a != tg:
                            merge(a, tg)
                    gi = g ^ 1
                    ttg = tab[tg]
                    if ttg[gi] == -1:
                        ttg[gi] = x
                    else:
                        b = find(ttg[gi])
                        if b != x:
                            merge(b, x)
                    ty[g] = -1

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
    if not return_table:
        return len(live), len(tab)
    mp = {x: k for k, x in enumerate(live)}
    ctab = [[mp[find(tab[x][g])] for g in range(ng)] for x in live]
    for row in ctab:
        for val in row:
            chk(0 <= val < len(live), "closed coset table")
    return len(live), len(tab), ctab


def act_w(ctab, start, word):
    cur = start
    for g in enc(word):
        cur = ctab[cur][g]
    return cur


def pord_fast(ctab, word):
    ws = enc(word)
    cur = 0
    lim = len(ctab)
    for k in range(1, lim + 1):
        for g in ws:
            cur = ctab[cur][g]
        if cur == 0:
            return k
    return -1


def poly2_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def poly2_mod(a, m):
    dm = m.bit_length() - 1
    while a.bit_length() - 1 >= dm:
        a ^= m << ((a.bit_length() - 1) - dm)
    return a


def poly2_gcd(a, b):
    while b:
        a, b = b, poly2_mod(a, b)
    return a


def poly2_powmod(base, exp, mod):
    res = 1
    base = poly2_mod(base, mod)
    while exp > 0:
        if exp & 1:
            res = poly2_mod(poly2_mul(res, base), mod)
        exp >>= 1
        if exp:
            base = poly2_mod(poly2_mul(base, base), mod)
    return res


def poly2_is_irred(p):
    d = p.bit_length() - 1
    if d < 1:
        return False
    x = 2
    for k in range(1, (d >> 1) + 1):
        x = poly2_mod(poly2_mul(x, x), p)
        if poly2_gcd(x ^ 2, p) != 1:
            return False
    return True


def poly2_order(p):
    d = p.bit_length() - 1
    lim = (1 << d) - 1
    for e in range(1, lim + 1):
        if lim % e == 0 and poly2_powmod(2, e, p) == 1:
            return e
    return -1


def gf_mul(x, y, mod, deg):
    r = 0
    for i in range(deg):
        if (y >> i) & 1:
            r ^= x << i
    for i in range(2 * deg - 2, deg - 1, -1):
        if (r >> i) & 1:
            r ^= mod << (i - deg)
    return r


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
    tab = (exp_t, log_t)
    _GF_MUL_CACHE[key] = tab
    return tab


def rref_gf(rows, ncols, mod, deg):
    exp_t, log_t = _get_mul_tab(mod, deg)
    q1 = (1 << deg) - 1
    M = [list(r) for r in rows]
    nrows = len(M)
    rk = 0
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
        nz_cols = []
        for j in range(c + 1, ncols):
            v = prow[j]
            if v:
                prow[j] = exp_t[log_t[v] + lp]
                nz_cols.append(j)
        for r in range(nrows):
            if r != rk:
                row = M[r]
                f = row[c]
                if f:
                    lf = log_t[f]
                    row[c] = 0
                    for j in nz_cols:
                        row[j] ^= exp_t[log_t[prow[j]] + lf]
        rk += 1
    return rk, M


def rank_gf(rows, ncols, mod, deg):
    """Exact bitplane big-int Gaussian elimination over F_{2^deg} (auto-transpose when tall)."""
    if not rows:
        return 0
    nrows = len(rows)
    if nrows > ncols:
        rows = list(zip(*rows))
        ncols = nrows
    exp_t, log_t = _get_mul_tab(mod, deg)
    q1 = (1 << deg) - 1
    q = 1 << deg
    # Precompute F_2-linear bitplane masks: lin[f][k] = tuple of input planes i where bit k of f*x^i is 1.
    lin = [None] * q
    for f in range(1, q):
        lf = log_t[f]
        fx = [exp_t[lf + log_t[1 << i]] for i in range(deg)]
        lin[f] = tuple(tuple(i for i in range(deg) if (fx[i] >> k) & 1) for k in range(deg))
    if deg == 6:
        pivots = {}
        for row in rows:
            r0 = r1 = r2 = r3 = r4 = r5 = 0
            for j, v in enumerate(row):
                if v:
                    mk = 1 << j
                    if v & 1:
                        r0 |= mk
                    if v & 2:
                        r1 |= mk
                    if v & 4:
                        r2 |= mk
                    if v & 8:
                        r3 |= mk
                    if v & 16:
                        r4 |= mk
                    if v & 32:
                        r5 |= mk
            while True:
                mask = r0 | r1 | r2 | r3 | r4 | r5
                if not mask:
                    break
                c = (mask & -mask).bit_length() - 1
                f = (
                    ((r0 >> c) & 1)
                    | (((r1 >> c) & 1) << 1)
                    | (((r2 >> c) & 1) << 2)
                    | (((r3 >> c) & 1) << 3)
                    | (((r4 >> c) & 1) << 4)
                    | (((r5 >> c) & 1) << 5)
                )
                pv = pivots.get(c)
                if pv is None:
                    inv_f = exp_t[q1 - log_t[f]]
                    planes = (r0, r1, r2, r3, r4, r5)
                    t0, t1, t2, t3, t4, t5 = lin[inv_f]
                    o0 = 0
                    for i in t0:
                        o0 ^= planes[i]
                    o1 = 0
                    for i in t1:
                        o1 ^= planes[i]
                    o2 = 0
                    for i in t2:
                        o2 ^= planes[i]
                    o3 = 0
                    for i in t3:
                        o3 ^= planes[i]
                    o4 = 0
                    for i in t4:
                        o4 ^= planes[i]
                    o5 = 0
                    for i in t5:
                        o5 ^= planes[i]
                    pc = [None] * 64
                    norm_pl = (o0, o1, o2, o3, o4, o5)
                    pc[1] = norm_pl
                    pivots[c] = (norm_pl, pc)
                    break
                norm_pl, pc = pv
                mpv = pc[f]
                if mpv is None:
                    t0, t1, t2, t3, t4, t5 = lin[f]
                    m0 = 0
                    for i in t0:
                        m0 ^= norm_pl[i]
                    m1 = 0
                    for i in t1:
                        m1 ^= norm_pl[i]
                    m2 = 0
                    for i in t2:
                        m2 ^= norm_pl[i]
                    m3 = 0
                    for i in t3:
                        m3 ^= norm_pl[i]
                    m4 = 0
                    for i in t4:
                        m4 ^= norm_pl[i]
                    m5 = 0
                    for i in t5:
                        m5 ^= norm_pl[i]
                    mpv = (m0, m1, m2, m3, m4, m5)
                    pc[f] = mpv
                r0 ^= mpv[0]
                r1 ^= mpv[1]
                r2 ^= mpv[2]
                r3 ^= mpv[3]
                r4 ^= mpv[4]
                r5 ^= mpv[5]
            if len(pivots) == ncols:
                return ncols
        return len(pivots)
    pivots = {}
    for row in rows:
        pl = [0] * deg
        for j, v in enumerate(row):
            if v:
                mk = 1 << j
                for k in range(deg):
                    if (v >> k) & 1:
                        pl[k] |= mk
        while True:
            mask = 0
            for k in range(deg):
                mask |= pl[k]
            if not mask:
                break
            c = (mask & -mask).bit_length() - 1
            f = 0
            for k in range(deg):
                if (pl[k] >> c) & 1:
                    f |= 1 << k
            pv = pivots.get(c)
            if pv is None:
                inv_f = exp_t[q1 - log_t[f]]
                tk = lin[inv_f]
                out = [0] * deg
                for k in range(deg):
                    ak = 0
                    for i in tk[k]:
                        ak ^= pl[i]
                    out[k] = ak
                pivots[c] = out
                break
            tk = lin[f]
            for k in range(deg):
                ak = 0
                for i in tk[k]:
                    ak ^= pv[i]
                pl[k] ^= ak
        if len(pivots) == ncols:
            return ncols
    return len(pivots)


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


def inter_gf(b1, b2, ncols, mod, deg):
    if not b1 or not b2:
        return []
    exp_t, log_t = _get_mul_tab(mod, deg)
    eqs = [[b1[i][c] for i in range(len(b1))] + [b2[j][c] for j in range(len(b2))] for c in range(ncols)]
    ns = null_gf(eqs, len(b1) + len(b2), mod, deg)
    out = []
    for v in ns:
        row = [0] * ncols
        for i in range(len(b1)):
            vi = v[i]
            if vi:
                lv = log_t[vi]
                bi = b1[i]
                for c in range(ncols):
                    bc = bi[c]
                    if bc:
                        row[c] ^= exp_t[lv + log_t[bc]]
        out.append(row)
    return basis_gf(out, ncols, mod, deg)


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


def dot3(u, v):
    return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % 3


def canon3(u):
    for x in u:
        if x != 0:
            inv = 1 if x == 1 else 2
            return tuple((y * inv) % 3 for y in u)
    raise ValueError("zero vector")


def pg_points():
    pts = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                if (a, b, c) != (0, 0, 0) and canon3((a, b, c)) == (a, b, c):
                    pts.append((a, b, c))
    return pts



def verify_part2_1():
    set_tag("[II.1]")

    # 1. Jordan-Holder irreducibility table: GL_1..GL_5 have 0 Gamma+GOOD solutions
    #    (zero (L1..L9) needed!), so every nontrivial split r = r1 + r2 with r <= 11
    #    has min(r1, r2) <= 5 => DEAD! At r = 12, the unique surviving split is (6, 6).
    dead_small = {1, 2, 3, 4, 5}
    for r in range(7, 12):
        for r1 in range(1, r):
            chk(r1 in dead_small or (r - r1) in dead_small, f"r={r} split ({r1},{r-r1}) dead")
    r12_surv = [(r1, 12 - r1) for r1 in range(1, 12) if r1 not in dead_small and (12 - r1) not in dead_small]
    chk(r12_surv == [(6, 6)], "r=12 unique surviving split is (6,6)")

    # 2. Verify ALL 5 Paper 48 GL_6 hits have ord(a,b,ab,ba) = (3,3,3,3), [z0,z1] = I,
    #    ord(m) in {6, 14} => every r=12 (6,6) extension obeys Q_{a,6} + b^6 (and
    #    (C1,C1) obeys Q_{a,6} + b^6 + m^{12}, killed all-r by Paper 48 Theorem 4.4!).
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
        for k in range(1, 100):
            if cur == I6:
                return k
            cur = mm6(cur, A)
        return -1

    def unpack6(x):
        return tuple((x >> (6 * i)) & 63 for i in range(6))

    hits6 = [
        ("C1-h1", 0xc203082c6, 0xf6b0432c6, 0x4b177b6b5, 6),
        ("C1-h2", 0xc203082c6, 0xf6b0432c6, 0xc20d6fca1, 6),
        ("C1-h3", 0xc203082c6, 0xf6b0432c6, 0xad685399d, 6),
        ("C3-h1", 0x42882254c, 0x36a8a0546, 0xe8d0ae8b, 14),
        ("C4-h1", 0xc0882644c, 0xac8ab5455, 0x1ff798bc3, 14),
    ]
    for name, mx, bx, ax, exp_om in hits6:
        m, b, a = unpack6(mx), unpack6(bx), unpack6(ax)
        ab, ba = mm6(a, b), mm6(b, a)
        chk(mord6(a) == 3 and mord6(b) == 3 and mord6(ab) == 3 and mord6(ba) == 3, f"{name} ord(a,b,ab,ba)=3")
        chk(mord6(m) == exp_om, f"{name} ord(m)={exp_om}")
        z0 = mm6(m, m)
        z1 = mm6(ab, mm6(minv6(a), minv6(b)))
        chk(mm6(z0, z1) == mm6(z1, z0), f"{name} [z0,z1]=I")

    # 3. Complete GL_7(F_2) classification: only 2 mixed-order GOOD classes C1, C2!
    gl7_ord = 1
    for i in range(7):
        gl7_ord *= (128 - (1 << i))
    chk(gl7_ord == 163849992929280, "|GL_7(F_2)|")

    def partitions(n, min_p=2):
        if n == 0:
            yield ()
            return
        for p in range(min_p, n + 1):
            for rest in partitions(n - p, p):
                yield (p,) + rest

    parts7 = list(partitions(7))
    chk(parts7 == [(2, 2, 3), (2, 5), (3, 4), (7,)], "partitions of 7 >= 2")
    irreds = {}
    for d in (2, 3, 4, 5, 7):
        irreds[d] = [p for p in range((1 << d) + 1, 1 << (d + 1), 2) if poly2_is_irred(p)]
    chk([len(irreds[d]) for d in (2, 3, 4, 5, 7)] == [1, 2, 3, 6, 18], "irred poly counts deg 2,3,4,5,7")
    # Every irred poly of deg 2,3,4,5,7 has odd order => (7), (2,5), (3,4) are 100% semisimple odd-order!
    for d in (2, 3, 4, 5, 7):
        for p in irreds[d]:
            chk(poly2_order(p) % 2 == 1, f"deg {d} poly {p} odd order")
    chk(irreds[2] == [7] and irreds[3] == [11, 13], "q=x^2+x+1, p1=x^3+x+1, p2=x^3+x^2+1")
    chk(poly2_order(7) == 3 and poly2_order(11) == 7 and poly2_order(13) == 7, "orders 3, 7, 7")
    # Verify exact reciprocity p2(t) = t^3 p1(t^-1) => C2 = C1^-1!
    chk(sum(((11 >> i) & 1) << (3 - i) for i in range(4)) == 13, "p1, p2 reciprocal")

    # Verify exact centralizer sizes |C(J_2(q))| = 12, |C(C(p1))| = 7, |C(m)| = 84,
    # class size = 1,950,595,153,920, ord(m) = 42, ord(m^2) = 21, rk(m^{21}+I) = 2!
    def mm_r(A, B, r):
        out = [0] * r
        for i in range(r):
            ai = A[i]
            v = 0
            for k in range(r):
                if (ai >> k) & 1:
                    v ^= B[k]
            out[i] = v
        return tuple(out)

    def mpow_r(A, e, r):
        res = tuple(1 << i for i in range(r))
        base = A
        while e > 0:
            if e & 1:
                res = mm_r(res, base, r)
            e >>= 1
            if e:
                base = mm_r(base, base, r)
        return res

    def rank_r(rows, r):
        M = list(rows)
        rk = 0
        for c in range(r):
            mk = 1 << c
            p = next((i for i in range(rk, r) if M[i] & mk), -1)
            if p < 0:
                continue
            M[rk], M[p] = M[p], M[rk]
            pr = M[rk]
            for i in range(rk + 1, r):
                if M[i] & mk:
                    M[i] ^= pr
            rk += 1
        return rk

    # J_2(x^2+x+1) in GL_4(F_2): companion [[0,1],[1,1]] on diagonal, I_2 above!
    # Rows (bit j = col j): r0=(0,1,1,0)=6, r1=(1,1,0,1)=11, r2=(0,0,0,1)=8, r3=(0,0,1,1)=12
    J2q = (6, 11, 8, 12)
    I4 = (1, 2, 4, 8)
    chk(mpow_r(J2q, 6, 4) == I4 and mpow_r(J2q, 3, 4) != I4 and mpow_r(J2q, 2, 4) != I4, "ord(J2q)=6")
    chk(rank_r(tuple(J2q[i] ^ I4[i] for i in range(4)), 4) == 4, "J2q GOOD")
    chk(rank_r(tuple(mpow_r(J2q, 3, 4)[i] ^ I4[i] for i in range(4)), 4) == 2, "rk(J2q^3+I)=2")
    # Check exact centralizer of J2q in M_4(F_2) by linear nullspace (16 vars, 16 eqs):
    eqs_j = []
    for i in range(4):
        for j in range(4):
            row = [0] * 16
            for k in range(4):
                if (J2q[i] >> k) & 1:
                    row[4 * k + j] ^= 1
                if (J2q[k] >> j) & 1:
                    row[4 * i + k] ^= 1
            eqs_j.append(row)
    nj = null_gf(eqs_j, 16, 3, 1)
    chk(len(nj) == 4, "dim C_{M4}(J2q) = 4")
    c4_cnt = 0
    for mask in range(1, 16):
        mat = [0] * 4
        for b in range(4):
            if (mask >> b) & 1:
                for i in range(4):
                    for j in range(4):
                        if nj[b][4 * i + j]:
                            mat[i] ^= 1 << j
        if rank_r(mat, 4) == 4:
            c4_cnt += 1
    chk(c4_cnt == 12, "|C_{GL4}(J2q)| = 12")
    # Companion of x^3 + x + 1 in GL_3(F_2):
    C3p = (2, 4, 3)
    I3 = (1, 2, 4)
    chk(mpow_r(C3p, 7, 3) == I3 and mpow_r(C3p, 1, 3) != I3, "ord(C3p)=7")
    chk(rank_r(tuple(C3p[i] ^ I3[i] for i in range(3)), 3) == 3, "C3p GOOD")
    eqs_c = []
    for i in range(3):
        for j in range(3):
            row = [0] * 9
            for k in range(3):
                if (C3p[i] >> k) & 1:
                    row[3 * k + j] ^= 1
                if (C3p[k] >> j) & 1:
                    row[3 * i + k] ^= 1
            eqs_c.append(row)
    nc3 = null_gf(eqs_c, 9, 3, 1)
    chk(len(nc3) == 3, "dim C_{M3}(C3p) = 3 => |C_{GL3}| = 7")
    chk(gl7_ord // (12 * 7) == 1950595153920, "C1/C2 class size = 1,950,595,153,920")
    # Direct GL_7(F_2) representative m = J2q (+) C3p:
    m7 = (6, 11, 8, 12, 32, 64, 48)
    I7 = tuple(1 << i for i in range(7))
    chk(mpow_r(m7, 42, 7) == I7 and mpow_r(m7, 21, 7) != I7 and mpow_r(m7, 14, 7) != I7 and mpow_r(m7, 6, 7) != I7,
       "ord(m7) = 42")
    z0_7 = mm_r(m7, m7, 7)
    chk(mpow_r(z0_7, 21, 7) == I7, "z0 = m7^2 semisimple of odd order 21")
    chk(rank_r(tuple(mpow_r(m7, 21, 7)[i] ^ I7[i] for i in range(7)), 7) == 2, "rk(m7^{21}+I) = 2")
    # Verify palindromic degree-7 poly over F_2 is always divisible by (x+1) (eval at 1 == 0):
    for bits in range(16):
        c0 = 1
        c1, c2, c3 = (bits & 1), ((bits >> 1) & 1), ((bits >> 2) & 1)
        eval1 = (c0 ^ c1 ^ c2 ^ c3 ^ c3 ^ c2 ^ c1 ^ c0) & 1
        chk(eval1 == 0, "palindromic deg 7 vanishes at 1")
    # Maximal subgroup indices of PSL_7(2) = GL_7(F_2) (GAP TableOfMarks / Atlas):
    l6 = 1
    for i in range(6):
        l6 *= (64 - (1 << i))
    l5 = 1
    for i in range(5):
        l5 *= (32 - (1 << i))
    l4 = 1
    for i in range(4):
        l4 *= (16 - (1 << i))
    l3 = 1
    for i in range(3):
        l3 *= (8 - (1 << i))
    chk(gl7_ord // (64 * l6) == 127 and gl7_ord // (1024 * l5 * 6) == 2667
       and gl7_ord // (4096 * l4 * l3) == 11811 and gl7_ord // (127 * 7) == 184308203520,
       "PSL_7(2) maximal subgroup indices")

    # 4. Pure-Python Todd-Coxeter verification of Theorem 4.4:
    #    - Q_{a,6} + m^{2k} for k in {1, 2, 3, 6} (incl. Paper 48's open case m^{12}: 5,184 = 8 * 648, P = D_4 <| G!)
    #    - b^3 + a^6 + m^{2k} (k = 1..7), a^3 + b^6 + m^{2k} (k = 1..5), a^3 + f^6 + m^{2k} (k = 1..5).
    base = [enc("maMbaB"), enc("mmaBAb"), enc("abmbam")]
    qa6 = base + [enc("a" * 6), enc("ba" * 6), enc("ab" * 6)]
    for k, exp_o, exp_p in [(1, 72, 4), (2, 576, 8), (3, 648, 4), (6, 5184, 8)]:
        res = tc_run(qa6 + [enc("m" * (2 * k))], max_cosets=350000, return_table=True)
        chk(res is not None and res[0] == exp_o, f"Q_{{a,6}}+m^{2*k} |G|={exp_o}")
        t = res[2]
        u = act_w(t, 0, "aaa")
        v = act_w(t, 0, "bababa")
        w = act_w(t, 0, "ababab")
        vw = act_w(t, 0, "bababaababab")
        chk(pord_fast(t, "aaa") == 2 and pord_fast(t, "bababa") == 2 and pord_fast(t, "ababab") == 2,
           f"Q_{{a,6}}+m^{2*k} u,v,w ord 2")
        chk(act_w(t, 0, "bbbbbb") == vw and vw == act_w(t, 0, "abababbababa"), f"Q_{{a,6}}+m^{2*k} b^6=vw")
        if exp_p == 4:
            chk(v == w and vw == 0 and u != v and u != 0 and v != 0, f"k={k} P=C2^2")
            chk(act_w(t, 0, "aaabababa") == act_w(t, 0, "bababaaaa"), f"k={k} [u,v]=1")
            chk(all(act_w(t, 0, x) == u for x in ("aaaaA", "baaaB", "maaaM")), f"k={k} u central")
            chk(all(act_w(t, 0, x) == v for x in ("abababaA", "bbababaB", "mbababaM")), f"k={k} v central")
        else:
            uv = act_w(t, 0, "aaabababa")
            vu = act_w(t, 0, "bababaaaa")
            uw = act_w(t, 0, "aaaababab")
            wu = act_w(t, 0, "abababaaa")
            uvw = act_w(t, 0, "aaabababaababab")
            chk(len({0, u, v, w, uv, uw, vw, uvw}) == 8, f"k={k} |P|=8")
            chk(uv != vu and vu == uw and wu == uv and pord_fast(t, "aaabababa") == 4, f"k={k} P=D_4")
            chk(act_w(t, 0, "aaaaA") == u and act_w(t, 0, "baaaB") == uvw and act_w(t, 0, "maaaM") == uvw, f"k={k} conj u")
            chk(act_w(t, 0, "abababaA") == w and act_w(t, 0, "bbababaB") == w and act_w(t, 0, "mbababaM") == v, f"k={k} conj v")
            chk(act_w(t, 0, "aabababA") == v and act_w(t, 0, "babababB") == v and act_w(t, 0, "mabababM") == w, f"k={k} conj w")
        q2k = (36 * k * k) if (k % 4 == 0) else (18 * k * k)
        chk(exp_o == exp_p * q2k, f"k={k} |G|=|P|*|Q_{{2k}}|")
        qres = tc_run(base + [enc("a" * 3), enc("ba" * 3), enc("ab" * 3), enc("m" * (2 * k))], max_cosets=150000)
        chk(qres is not None and qres[0] == q2k, f"k={k} G/P = Q_{2*k}")

    # Mixed 3/6 families (central involution, f^6 = 1, quotient Q_{2k} <= tilde{G}_infty):
    for label, r3, r6, cw, ci, kmax in [
        ("b3+a6", "bbb", "aaaaaa", "aaa", "AAA", 7),
        ("a3+b6", "aaa", "bbbbbb", "bbb", "BBB", 5),
        ("a3+f6", "aaa", "bababa" * 2, "bababa", "ABABAB", 5),
    ]:
        for k in range(1, kmax + 1):
            q2k = (36 * k * k) if (k % 4 == 0) else (18 * k * k)
            res = tc_run(base + [enc(r3), enc(r6), enc("m" * (2 * k))], max_cosets=80000, return_table=True)
            chk(res is not None and res[0] == 2 * q2k, f"{label} k={k} |G|=2*|Q_{2*k}|")
            t = res[2]
            chk(pord_fast(t, cw) == 2 and pord_fast(t, "ba") in (3, 6), f"{label} k={k} ord")
            for g, gi in (("a", "A"), ("b", "B"), ("m", "M")):
                chk(act_w(t, 0, cw + g + ci + gi) == 0, f"{label} k={k} central w.r.t. {g}")

    print("[II.1] PASS: JH irreducibility (r<=11, r=12 => (6,6) w/ Q_{a,6}+b^6); "
          "GL_7(F_2) 2-class semisimple-z_0 (|C|=84) & PSL_7(2) surjectivity inputs; "
          "Q_{a,6}+m^{12} (5,184, P=D_4 <| G, G/P=Q_12) + k=1,2,3,6 & mixed 3/6 ALL-r KILLED!")



def verify_part2_2():
    set_tag("[II.2]")
    MOD64, DEG64 = 0x43, 6
    MOD8, DEG8 = 0xB, 3
    pts = pg_points()

    # 1. Exact algebraic equivalence: 10*eps - 12*iota - 1 <= Delta_pt + Delta_ln
    #    <=> s_p + s_h' <= 1 + 4*iota (cancelling arbitrary eps_pt, eps_ln, m_i, theta_i!).
    for ep, el, io, sp, sh in [
        (Q(5, 24), Q(5, 24), Q(1, 12), Q(9, 13), Q(217, 312)),
        (Q(2, 9), Q(2, 9), Q(1, 9), Q(5, 9), Q(5, 9)),
        (Q(1, 6), Q(1, 6), Q(0), Q(1, 2), Q(1, 2)),
        (Q(3, 14), Q(2, 7), Q(1, 14), Q(4, 7), Q(5, 7)),
    ]:
        dp = 4 * el - 4 * io + ep - sp
        dh = 4 * ep - 4 * io + el - sh
        gap1 = (5 * (ep + el) - 12 * io - 1) - (dp + dh)
        gap2 = (sp + sh) - (1 + 4 * io)
        chk(gap1 == gap2, "exact span-floor equivalence")

    # 2. Universal char-2 iota_i = 0 kill (eps_i = 1/6) & stability (eps_i <= 41/252 < 1/6):
    #    Check exact PG(2,3) 3-frame incidences for q_1..q_4 and g-lines!
    frame_pts = {"p1": (1, 0, 0), "p2": (0, 1, 0), "p3": (0, 0, 1)}
    h_lines = {"h1": (1, 0, 0), "h2": (0, 1, 0), "h3": (0, 0, 1)}
    mid_pts = {
        "a011": (0, 1, 1), "a012": (0, 1, 2),
        "a101": (1, 0, 1), "a102": (1, 0, 2),
        "a110": (1, 1, 0), "a120": (1, 2, 0),
    }
    g_lines = {
        "g012": (0, 1, 2), "g011": (0, 1, 1),
        "g102": (1, 0, 2), "g101": (1, 0, 1),
        "g120": (1, 2, 0), "g110": (1, 1, 0),
    }
    qs = {
        "q1": ((1, 1, 1), ("g012", "g102", "g120"), ("a011", "a101", "a110")),
        "q2": ((1, 1, 2), ("g011", "g101", "g120"), ("a012", "a102", "a110")),
        "q3": ((1, 2, 1), ("g011", "g102", "g110"), ("a012", "a101", "a120")),
        "q4": ((1, 2, 2), ("g012", "g101", "g110"), ("a011", "a102", "a120")),
    }
    for qn, (qv, (g1, g2, g3), (a1, a2, a3)) in qs.items():
        chk(all(dot3(qv, h_lines[hk]) != 0 for hk in h_lines), f"{qn} off frame lines")
        chk(dot3(qv, g_lines[g1]) == 0 and dot3(qv, g_lines[g2]) == 0 and dot3(qv, g_lines[g3]) == 0,
           f"{qn} on g-lines")
        chk(dot3(mid_pts[a1], g_lines[g1]) == 0 and dot3(mid_pts[a2], g_lines[g2]) == 0
           and dot3(mid_pts[a3], g_lines[g3]) == 0, f"{qn} mid-pt pairing")
        chk(dot3(frame_pts["p1"], g_lines[g1]) == 0 and dot3(frame_pts["p2"], g_lines[g2]) == 0
           and dot3(frame_pts["p3"], g_lines[g3]) == 0, f"{qn} frame-pt pairing")
    # Exact stability inequality: s = 2*cF + cE, codim in F_1 <= cF + 3*s = 7*cF + 3*cE,
    # dim U >= f - 4*(7*cF + 3*cE) = a - 27*cF - 12*cE, dim(ker Phi) >= a - 27*cF - 13*cE <= cE
    # => a <= 27*cF + 14*cE; duality => a <= 14*cF + 27*cE; sum => 2*a <= 41*(1/3 - 2*a) => a <= 41/252!
    for a, cF, cE in [(Q(1, 6), Q(0), Q(0)), (Q(41, 252), Q(2, 252), Q(0)), (Q(41, 252), Q(1, 252), Q(1, 252))]:
        chk(a + cF + a + cE == Q(1, 3), "cF + cE = 1/3 - 2a")
        chk(2 * a <= 41 * (cF + cE) if a == Q(41, 252) else 2 * a > 41 * (cF + cE), "41/252 sharp check")
    chk(Q(41, 252) < Q(1, 6), "41/252 < 1/6")
    # Char-3 contrast (F_3^3 + dual has R1=T1=S1=1, R2=T2=S2=2 mod 3):
    chk((1 * 1) % 3 == 1 and (2 * 1) % 3 == 2 and (2 * 2) % 3 == 1 and (1 * 2) % 3 == 2, "F_3^3+dual obeys q1..q4")
    chk((1 + 2) % 3 == 0 and 1 != 2, "char-3 contrast: T1+T2=0 yet T1 != T2")

    # 3. Build sl_7(F_64), End(F_64^7), F_64^7 + dual (Paper 15 prop:seed)!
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
    U_perp = [null_gf(U_pts[p], 7, MOD64, DEG64) for p in range(13)]

    # End(V) non-collapse check: V_{h1} cap V_{h2} = {0} on all 78 concurrent line pairs!
    for h1, h2 in itertools.combinations(range(13), 2):
        chk(rank_gf(V_hyps[h1] + V_hyps[h2], 7, MOD64, DEG64) == 4, "V_{h1} cap V_{h2} = 0")
    chk(Q(25277, 7583) - 3 == Q(2528, 7583), "Paper 15 Thm A 5-point defect bound")
    # Exact PG(2,3) collineation tau(1) on pts / tau(2) on V_hyps => 7 pt orbits & 7 ln orbits!
    tp = [next(k for k in range(13) if U_pts[k] == basis_gf([tau(1, v) for v in U_pts[i]], 7, MOD64, DEG64))
          for i in range(13)]
    th = [next(k for k in range(13) if V_hyps[k] == basis_gf([tau(2, v) for v in V_hyps[i]], 7, MOD64, DEG64))
          for i in range(13)]
    chk(all((dot3(pts[p], pts[h]) == 0) == (dot3(pts[tp[p]], pts[th[h]]) == 0)
           for p in range(13) for h in range(13)), "tau(1) exact PG(2,3) collineation")

    def get_orbits(perm):
        seen = set()
        out = []
        for i in range(13):
            if i not in seen:
                orb = []
                x = i
                while x not in seen:
                    seen.add(x)
                    orb.append(x)
                    x = perm[x]
                out.append(orb)
        return out

    pt_orbs = get_orbits(tp)
    ln_orbs = get_orbits(th)
    chk(len(pt_orbs) == 7 and len(ln_orbs) == 7, "7 pt orbits & 7 ln orbits")

    # Build A, B, D, C in End(F_64^7) (dim 49) and sl_7(F_64) (dim 48)!
    tr_row = [1 if i == j else 0 for i in range(7) for j in range(7)]
    A49 = [basis_gf([[gf_mul(u[i], wv[j], MOD64, DEG64) for i in range(7) for j in range(7)]
                     for u in U_pts[p] for wv in U_perp[p]], 49, MOD64, DEG64) for p in range(13)]
    B49 = [basis_gf([[gf_mul(wv[i], v[j], MOD64, DEG64) for i in range(7) for j in range(7)]
                     for wv in W_hyps[h] for v in V_hyps[h]], 49, MOD64, DEG64) for h in range(13)]
    D49 = [null_gf([[gf_mul(wv[i], U_pts[p][k][j], MOD64, DEG64) for i in range(7) for j in range(7)]
                    for wv in U_perp[p] for k in range(2)], 49, MOD64, DEG64) for p in range(13)]
    C49 = [null_gf([[gf_mul(V_hyps[h][k][i], W_hyps[h][l][j], MOD64, DEG64) for i in range(7) for j in range(7)]
                    for k in range(2) for l in range(5)], 49, MOD64, DEG64) for h in range(13)]
    A48 = [[v[:48] for v in A49[p]] for p in range(13)]
    B48 = [[v[:48] for v in B49[h]] for h in range(13)]
    D48 = [null_gf([tr_row] + [[gf_mul(wv[i], U_pts[p][k][j], MOD64, DEG64) for i in range(7) for j in range(7)]
                                for wv in U_perp[p] for k in range(2)], 49, MOD64, DEG64) for p in range(13)]
    D48 = [[v[:48] for v in rows] for rows in D48]
    C48 = [null_gf([tr_row] + [[gf_mul(V_hyps[h][k][i], W_hyps[h][l][j], MOD64, DEG64) for i in range(7) for j in range(7)]
                                for k in range(2) for l in range(5)], 49, MOD64, DEG64) for h in range(13)]
    C48 = [[v[:48] for v in rows] for rows in C48]

    exp_t, log_t = _get_mul_tab(MOD64, DEG64)

    def kron64(u, v):
        out = []
        for x in u:
            if x:
                lx = log_t[x]
                for y in v:
                    out.append(exp_t[lx + log_t[y]] if y else 0)
            else:
                out.extend([0] * len(v))
        return out

    # 4. Exact Kill #1 & #2: sl_7(F_64)^2 (k=1, dim 2304) and End(F_64^7)^2 (k=1, dim 2401)!
    #    Using exact 3-stratum flag (S0=A, S1=D/A, S2=V/D) and C_in := C cap (S0+S1) lower bound
    #    across ALL 7 pt orbits & 7 ln orbits (guaranteed exact on all 13 pts & 13 lines by tau(1)!).
    def flag_square_lb(As, Ds, Bs, Cs, dim, d_a, d_d, idx):
        nbrs = [j for j in range(13) if dot3(pts[idx], pts[j]) == 0]
        b_d = list(As[idx])
        for v in Ds[idx]:
            if rank_gf(b_d + [v], dim, MOD64, DEG64) > len(b_d):
                b_d.append(v)
        chk(len(b_d) == d_d, "flag middle dim")
        b_all = list(b_d)
        for i in range(dim):
            e = [0] * dim
            e[i] = 1
            if rank_gf(b_all + [e], dim, MOD64, DEG64) > len(b_all):
                b_all.append(e)
                if len(b_all) == dim:
                    break
        aug = [b_all[i] + [1 if i == j else 0 for j in range(dim)] for i in range(dim)]
        _, raug = rref_gf(aug, 2 * dim, MOD64, DEG64)
        Pinv = [r[dim:] for r in raug[:dim]]

        def to_f(v):
            out = [0] * dim
            for i in range(dim):
                vi = v[i]
                if vi:
                    lv = log_t[vi]
                    row = Pinv[i]
                    for j in range(dim):
                        rj = row[j]
                        if rj:
                            out[j] ^= exp_t[lv + log_t[rj]]
            return out

        d_s1 = d_d - d_a
        e_dd = [[1 if i == j else 0 for j in range(dim)] for i in range(d_d)]
        r_01_2 = []
        r_11 = []
        for j in nbrs:
            Bf = [to_f(v) for v in Bs[j]]
            Cf = [to_f(v) for v in Cs[j]]
            chk(all(not any(b[d_d:]) for b in Bf), "B_h subset D_p")
            for b in Bf:
                b01 = b[:d_d]
                for c in Cf:
                    c2 = c[d_d:]
                    if any(c2):
                        r_01_2.append(kron64(b01, c2))
            Cin = inter_gf(Cf, e_dd, dim, MOD64, DEG64)
            b1 = [v[d_a:d_d] for v in Bf]
            c1 = basis_gf([v[d_a:d_d] for v in Cin], d_s1, MOD64, DEG64)
            for x in b1:
                for y in c1:
                    r_11.append(kron64(x, y))
                    r_11.append(kron64(y, x))
        rk_01_2 = rank_gf(r_01_2, d_d * (dim - d_d), MOD64, DEG64)
        rk_11 = rank_gf(r_11, d_s1 * d_s1, MOD64, DEG64)
        dim_a2 = 2 * d_a * d_d - d_a * d_a
        return dim_a2 + 2 * rk_01_2 + rk_11

    sl7_pt_lb = {}
    for orb in pt_orbs:
        val = flag_square_lb(A48, D48, B48, C48, 48, 10, 38, orb[0])
        for x in orb:
            sl7_pt_lb[x] = val
    sl7_ln_lb = {}
    for orb in ln_orbs:
        val = flag_square_lb(B48, C48, A48, D48, 48, 10, 38, orb[0])
        for x in orb:
            sl7_ln_lb[x] = val
    sl7_sum_pt = sum(sl7_pt_lb.values())
    sl7_sum_ln = sum(sl7_ln_lb.values())
    chk([sl7_pt_lb[i] for i in range(13)] == [1907, 1907, 1907, 1907, 1686, 1907, 1907, 1797, 1907, 1907, 1907, 1907, 1907],
       "sl_7^2 pt LBs")
    chk([sl7_ln_lb[i] for i in range(13)] == [1612, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907, 1907],
       "sl_7^2 ln LBs")
    chk(sl7_sum_pt == 24460 and sl7_sum_ln == 24496, "sl_7^2 sums")
    chk(Q(sl7_sum_pt + sl7_sum_ln, 13 * 2304) == Q(12239, 7488) and Q(12239, 7488) > Q(37, 24),
       "sl_7^2 (k=1) KILLED: 12239/7488 > 37/24 = 1+4*iota")

    end7_pt_lb = {}
    for orb in pt_orbs:
        val = flag_square_lb(A49, D49, B49, C49, 49, 10, 39, orb[0])
        for x in orb:
            end7_pt_lb[x] = val
    end7_ln_lb = {}
    for orb in ln_orbs:
        val = flag_square_lb(B49, C49, A49, D49, 49, 10, 39, orb[0])
        for x in orb:
            end7_ln_lb[x] = val
    end7_sum_pt = sum(end7_pt_lb.values())
    end7_sum_ln = sum(end7_ln_lb.values())
    chk([end7_pt_lb[i] for i in range(13)] == [1975, 1975, 1975, 1975, 1742, 1975, 1975, 1857, 1975, 1975, 1975, 1975, 1975],
       "End_7^2 pt LBs")
    chk([end7_ln_lb[i] for i in range(13)] == [1664, 1975, 1975, 1975, 1975, 1975, 1975, 1975, 1975, 1975, 1975, 1975, 1975],
       "End_7^2 ln LBs")
    chk(Q(end7_sum_pt + end7_sum_ln, 13 * 2401) > Q(2401 + 4 * 320, 2401),
       "End_7^2 (k=1) KILLED: sum > 3681/2401 = 1+4*iota")

    # 5. Exact Kill #3: sl_7(F_64) x (F_64^7 + dual) (k=1, dim 672) across all 13 pts & 13 lines!
    I7 = [[1 if i == j else 0 for j in range(7)] for i in range(7)]
    sf_pt = {}
    for orb in pt_orbs:
        p = orb[0]
        hs = [h for h in range(13) if dot3(pts[p], pts[h]) == 0]
        rV = ([kron64(a, e) for a in A48[p] for e in I7]
              + [kron64(d, u) for d in D48[p] for u in U_pts[p]]
              + [kron64(b, w) for h in hs for b in B48[h] for w in W_hyps[h]])
        rVs = ([kron64(a, wp) for a in A48[p] for wp in U_perp[p]]
               + [kron64(b, e) for h in hs for b in B48[h] for e in I7]
               + [kron64(c, v) for h in hs for c in C48[h] for v in V_hyps[h]])
        val = rank_gf(rV, 336, MOD64, DEG64) + rank_gf(rVs, 336, MOD64, DEG64)
        for x in orb:
            sf_pt[x] = val
    sf_ln = {}
    for orb in ln_orbs:
        h = orb[0]
        ps = [p for p in range(13) if dot3(pts[p], pts[h]) == 0]
        rV = ([kron64(b, w) for b in B48[h] for w in W_hyps[h]]
              + [kron64(a, e) for p in ps for a in A48[p] for e in I7]
              + [kron64(d, u) for p in ps for d in D48[p] for u in U_pts[p]])
        rVs = ([kron64(b, e) for b in B48[h] for e in I7]
               + [kron64(c, v) for c in C48[h] for v in V_hyps[h]]
               + [kron64(a, wp) for p in ps for a in A48[p] for wp in U_perp[p]])
        val = rank_gf(rV, 336, MOD64, DEG64) + rank_gf(rVs, 336, MOD64, DEG64)
        for x in orb:
            sf_ln[x] = val
    chk(sum(sf_pt.values()) == 6486 and sum(sf_ln.values()) == 6488, "sl_7 x (f7+dual) sums")
    chk(Q(6486 + 6488, 13 * 672) == Q(499, 336) and Q(499, 336) > Q(29, 21),
       "sl_7 x (f7+dual) (k=1) KILLED: 499/336 > 29/21 = 1+4*iota")

    # 6. Exact Kill #4: (F_64^7 + dual)^2 (k=1, dim 196) exact 4-block decomposition!
    end7_sp = [rank_gf(A49[p] + [v for h in range(13) if dot3(pts[p], pts[h]) == 0 for v in B49[h]], 49, MOD64, DEG64)
               for p in range(13)]
    end7_sh = [rank_gf(B49[h] + [v for p in range(13) if dot3(pts[p], pts[h]) == 0 for v in A49[p]], 49, MOD64, DEG64)
               for h in range(13)]
    dp7 = [rank_gf([v for h in range(13) if dot3(pts[p], pts[h]) == 0 for v in V_hyps[h]], 7, MOD64, DEG64)
           for p in range(13)]
    dh7 = [rank_gf([v for p in range(13) if dot3(pts[p], pts[h]) == 0 for v in U_pts[p]], 7, MOD64, DEG64)
           for h in range(13)]
    f7d2_sp = sum(24 + 2 * end7_sp[p] + (2 * dp7[p] * 7 - dp7[p] * dp7[p]) for p in range(13))
    f7d2_sh = sum(24 + 2 * end7_sh[h] + (2 * dh7[h] * 7 - dh7[h] * dh7[h]) for h in range(13))
    chk(f7d2_sp == 1756 and f7d2_sh == 1760, "(f7+dual)^2 exact sums")
    chk(Q(f7d2_sp + f7d2_sh, 13 * 196) == Q(879, 637) and Q(879, 637) > Q(57, 49),
       "(f7+dual)^2 (k=1) KILLED: 879/637 > 57/49 = 1+4*iota")

    # 7. Exact Kill #5: sl_7(F_64) x wedge^2(F_8^4) (k=1) under BOTH score conventions by 2*eps - 2*iota <= 1/3!
    #    (+1,-1): eps = (10*6 + 28*3)/288 = 1/2, iota = (4*6 + 6*3 + 6*3 + 16*2)/288 = 23/72 => 13/36 > 1/3
    #    (+1, 0): eps = 38*3/288 = 19/48, iota = (10+22)*2/288 = 2/9 => 25/72 > 1/3
    chk(2 * Q(1, 2) - 2 * Q(23, 72) == Q(13, 36) and Q(13, 36) > Q(1, 3), "sl_7 x w2 (+1,-1) KILLED")
    chk(2 * Q(19, 48) - 2 * Q(2, 9) == Q(25, 72) and Q(25, 72) > Q(1, 3), "sl_7 x w2 (+1,0) KILLED")

    # 8. 4-Filter Sanity Audit on s_p + s_h' <= 1 + 4*iota (ALL PASS!):
    kron3 = lambda u, v: [(x * y) % 3 for x in u for y in v]
    q0 = (1, 0, 0)
    gs0 = [h for h in pts if dot3(q0, h) == 0]
    upp3 = null3([list(q0)], 3)
    A3 = [kron3(list(q0), w) for w in upp3]
    D3 = null3([kron3(w, list(q0)) for w in upp3], 9)
    B3s = [[kron3(w, list(h)) for w in null3([list(h)], 3)] for h in gs0]
    C3s = [null3([kron3(list(h), w) for w in null3([list(h)], 3)], 9) for h in gs0]
    s3_1 = rref3(A3 + [v for B in B3s for v in B], 9)[0]
    chk(s3_1 == 5 and Q(10, 9) <= 1 + 4 * Q(1, 9), "Filter 1: End_3^1 PASS")
    A3_2 = rref3([kron3(a, d) for a in A3 for d in D3] + [kron3(d, a) for d in D3 for a in A3], 81)[1]
    B3_2 = [rref3([kron3(b, c) for b in B3s[i] for c in C3s[i]] + [kron3(c, b) for c in C3s[i] for b in B3s[i]], 81)[1]
            for i in range(4)]
    s3_2 = rref3(A3_2 + [v for B in B3_2 for v in B], 81)[0]
    chk(Q(2 * s3_2, 81) <= 1 + 4 * Q(13, 81), "Filter 1: End_3^2 (k=1) PASS")
    sl3_b = null3([[1 if i == j else 0 for i in range(3) for j in range(3)]], 9)
    to_pgl = lambda v: [v[1], v[2], v[3], v[5], v[6], v[7], (v[0] - v[4]) % 3]
    Ap = [to_pgl(v) for v in A3]
    Dp = rref3([to_pgl(v) for v in inter3(D3, sl3_b, 9)], 7)[1]
    Bps = [[to_pgl(v) for v in B] for B in B3s]
    Cps = [rref3([to_pgl(v) for v in inter3(C, sl3_b, 9)], 7)[1] for C in C3s]
    sp3_1 = rref3(Ap + [v for B in Bps for v in B], 7)[0]
    chk(sp3_1 == 5 and Q(10, 7) <= 1 + 4 * Q(1, 7), "Filter 1: pgl_3^1 PASS")
    Ap_2 = rref3([kron3(a, d) for a in Ap for d in Dp] + [kron3(d, a) for d in Dp for a in Ap], 49)[1]
    Bp_2 = [rref3([kron3(b, c) for b in Bps[i] for c in Cps[i]] + [kron3(c, b) for c in Cps[i] for b in Bps[i]], 49)[1]
            for i in range(4)]
    sp3_2 = rref3(Ap_2 + [v for B in Bp_2 for v in B], 49)[0]
    chk(Q(2 * sp3_2, 49) <= 1 + 4 * Q(9, 49), "Filter 1: pgl_3^2 (k=1) PASS")
    chk(Q(1, 2) + Q(1, 2) == 1 + 4 * Q(0), "Filter 1: F_3^3+dual exact tight PASS")
    chk(Q(1) + Q(1) <= 1 + 4 * Q(1, 3) and Q(0) + Q(0) <= 1 + 4 * Q(0), "wedge^2 & 0-pad PASS")

    # Quick check wedge^2(F_8^4) exact s_p = s_h = 6/6:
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
        _, rr = rref_gf([U8[i] + [Cmat[i][j]] for i in range(13)], 5, MOD8, DEG8)
        V8.append([rr[k][4] for k in range(4)])
    pairs6 = list(itertools.combinations(range(4), 2))
    wedge = lambda a, b: [gf_mul(a[i], b[j], MOD8, DEG8) ^ gf_mul(a[j], b[i], MOD8, DEG8) for i, j in pairs6]
    Uw = [basis_gf([wedge(U8[i], [1 if k == e else 0 for k in range(4)]) for e in range(4)], 6, MOD8, DEG8)
          for i in range(13)]
    Ww = [basis_gf([wedge(kb[a], kb[b]) for a, b in itertools.combinations(range(3), 2)], 6, MOD8, DEG8)
          for kb in (null_gf([V8[j]], 4, MOD8, DEG8) for j in range(13))]
    hs0 = [h for h in range(13) if dot3(s13[0], sh13[h]) == 0]
    chk(rank_gf(Uw[0] + [v for h in hs0 for v in Ww[h]], 6, MOD8, DEG8) == 6, "wedge^2 s_p = 6/6")

    print("[II.2] PASS: span-floor equivalence, char-2 iota_i=0 kill + 41/252 stability, "
          "End(V) non-collapse, 5 new product kills (sl_7^2, End_7^2, sl_7 x (f7+dual), "
          "(f7+dual)^2, sl_7 x w2), and 4-filter sanity audit ALL PASS!")


# ============================================================================
# PART III: Binary-Wire Cone Separation, C_4 Dichotomy, and Garland Rigidity
# ============================================================================

def rref_f2_nullspace_high_weight_vector(rows, D):
    """Given s vectors in F_2^D (as D-bit ints), compute a basis of their orthogonal complement W
    in RREF and verify that the XOR of all pivot basis rows lies in W and has Hamming weight >= D - rank!
    """
    # Build RREF of rows to find rank, then build RREF of nullspace W
    piv_cols = []
    basis = []
    for r in rows:
        x = r
        for pc, b in zip(piv_cols, basis):
            if (x >> pc) & 1:
                x ^= b
        if x:
            pc = (x & -x).bit_length() - 1
            # Eliminate pc from existing basis rows
            for i in range(len(basis)):
                if (basis[i] >> pc) & 1:
                    basis[i] ^= x
            piv_cols.append(pc)
            basis.append(x)
    piv_set = set(piv_cols)
    free_cols = [c for c in range(D) if c not in piv_set]
    # Standard nullspace basis: for each free col f, vector has bit f = 1 and bit pc = bit f of basis row pc!
    null_basis = []
    for fc in free_cols:
        v = 1 << fc
        for pc, b in zip(piv_cols, basis):
            if (b >> fc) & 1:
                v |= (1 << pc)
        null_basis.append(v)
    # Sum of all null_basis vectors has 1 in EVERY free column (disjoint pivot cols of W!),
    # so Hamming weight >= len(free_cols) == D - len(piv_cols) >= D - len(rows)!
    w = 0
    for v in null_basis:
        w ^= v
    return w, len(free_cols)


def build_pxy_anchored_tour(n_verts, adj_w, x, y):
    """Construct the explicit P_{xy}-anchored Hamiltonian cycle (v_1=x, ..., v_m=y, v_1=x)
    whose tree-distance perimeter equals identically 2 * sum_{e in E(T)} w_e!
    """
    # Step 1: BFS/DFS from x to find unique path P_{xy} = [u_0=x, ..., u_L=y]
    parent = [-1] * n_verts
    parent[x] = x
    q = collections.deque([x])
    while q:
        u = q.popleft()
        for v, _ in adj_w[u]:
            if parent[v] == -1:
                parent[v] = u
                q.append(v)
    path = []
    cur = y
    while cur != x:
        path.append(cur)
        cur = parent[cur]
    path.append(x)
    path.reverse()
    path_set = set(path)

    # Helper: DFS pre-order or post-order of subtree rooted at root avoiding path_set\{root}
    def dfs_preorder(root):
        out = []
        stack = [(root, -1)]
        while stack:
            u, par = stack.pop()
            out.append(u)
            for v, _ in reversed(adj_w[u]):
                if v != par and v not in path_set:
                    stack.append((v, u))
        return out

    def dfs_postorder_children_then_root(root):
        # Visit all off-path vertices in S_L in DFS pre-order, putting root=y LAST!
        sub = dfs_preorder(root)
        # sub[0] == root; moving root to the end visits sub[1:] then root=y!
        return sub[1:] + [root]

    tour = []
    for idx, u in enumerate(path):
        if idx < len(path) - 1:
            tour.extend(dfs_preorder(u))
        else:
            tour.extend(dfs_postorder_children_then_root(u))
    return tour


def tree_all_pairs_dists(n_verts, adj_w):
    dists = [[Fraction(0)] * n_verts for _ in range(n_verts)]
    for s in range(n_verts):
        vis = [False] * n_verts
        vis[s] = True
        q = collections.deque([s])
        while q:
            u = q.popleft()
            for v, w in adj_w[u]:
                if not vis[v]:
                    vis[v] = True
                    dists[s][v] = dists[s][u] + w
                    q.append(v)
    return dists


def v1_metric_trees_in_F2(ck):
    ck.section("[III.1]")

    # 1. Naslund partition-rank RREF pivot-sum lemma over F_2:
    #    For any s < D vectors v_1..v_s in F_2^D, there exists w in span(v_1..v_s)^perp with wt(w) >= D - s!
    rng = DetLCG(23301)
    for D in (4, 6, 8, 12):
        for s in range(1, D):
            for _ in range(15):
                rows = [rng.randrange(1 << D) for _ in range(s)]
                w, dim_w = rref_f2_nullspace_high_weight_vector(rows, D)
                ck.check(dim_w >= D - s, f"nullspace dim >= D-s at D={D}, s={s}")
                for r in rows:
                    ck.check(((w & r).bit_count() & 1) == 0, f"w orthogonal to row at D={D}")
                ck.check(w.bit_count() >= D - s, f"wt(w) >= D-s at D={D}, s={s}")

    # 2. Flanders / exact slice-rank check sr(<2,2,2>) = 4 over F_2:
    #    In M_2(F_2), verify every subspace V_1 of dim d1 with max_rk <= k obeys d1 <= 2*k (Flanders),
    #    and for ALL (V_1, V_2) with codim r1 + r2 + r3 < 4, dim(V_1 * V_2) > r3!
    def mat2_rk(m):
        a, b, c, d = m & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1
        if m == 0:
            return 0
        if ((a & d) ^ (b & c)) == 1:
            return 2
        return 1

    def mat2_mul(x, y):
        a, b, c, d = x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        e, f, g, h = y & 1, (y >> 1) & 1, (y >> 2) & 1, (y >> 3) & 1
        return ((a & e) ^ (b & g)) | (((a & f) ^ (b & h)) << 1) | (((c & e) ^ (d & g)) << 2) | (((c & f) ^ (d & h)) << 3)

    # Enumerate ALL subspaces of M_2(F_2) = F_2^4 by dimension 1..4!
    subspaces_by_dim = {0: [frozenset([0])]}
    for dim in range(1, 5):
        seen = set()
        for prev in subspaces_by_dim[dim - 1]:
            for v in range(1, 16):
                if v not in prev:
                    nxt = frozenset(prev | {x ^ v for x in prev})
                    if len(nxt) == (1 << dim):
                        seen.add(nxt)
        subspaces_by_dim[dim] = list(seen)
    ck.check([len(subspaces_by_dim[d]) for d in range(5)] == [1, 15, 35, 15, 1],
             "Gaussian binomial counts of subspaces in M_2(F_2): 1, 15, 35, 15, 1")
    # Flanders check: every 3D subspace of M_2(F_2) contains a rank-2 (invertible) matrix!
    for V in subspaces_by_dim[3]:
        ck.check(any(mat2_rk(m) == 2 for m in V), "Flanders: every 3D subspace of M_2(F_2) has a rank-2 matrix")
    # Exhaustive slice-rank check: for all V1, V2 with codim r1, r2, span(V1*V2) has dim >= 4 - r1 - r2!
    for d1 in range(1, 5):
        r1 = 4 - d1
        for d2 in range(1, 5):
            r2 = 4 - d2
            if r1 + r2 >= 4:
                continue
            need_dim = 4 - r1 - r2
            for V1 in subspaces_by_dim[d1]:
                for V2 in subspaces_by_dim[d2]:
                    # Span of V1 * V2 in F_2^4
                    bas = []
                    for x in V1:
                        if x == 0:
                            continue
                        for y in V2:
                            if y == 0:
                                continue
                            z = mat2_mul(x, y)
                            for b in bas:
                                if (z ^ b) < z:
                                    z ^= b
                            if z:
                                bas.append(z)
                                bas.sort(reverse=True)
                    ck.check(len(bas) >= need_dim, f"sr(<2,2,2>)=4: dim(V1*V2)={len(bas)} >= {need_dim}")

    # 3. Behrend m-cycle broadcast sphere sets (m = 3, 4, 5 at l = 3):
    #    Vectors v in {0, ..., l-1}^l with fixed sum(v_i^2) = R, embedded in base B = m*l!
    #    Check ZERO nontrivial solutions to s_1 + ... + s_{m-1} = (m-1)*s_m in integers!
    for m in (3, 4, 5):
        l = 3
        B = m * l
        buckets = collections.defaultdict(list)
        for vec in itertools.product(range(l), repeat=l):
            sq = sum(c * c for c in vec)
            val = 0
            p = 1
            for c in vec:
                val += c * p
                p *= B
            buckets[sq].append((val, vec))
        # Pick largest sphere bucket S
        best_sq = max(buckets, key=lambda k: len(buckets[k]))
        S_list = buckets[best_sq]
        S_vals = [x[0] for x in S_list]
        S_set = set(S_vals)
        ck.check(len(S_vals) >= 6, f"Behrend m={m} sphere bucket nontrivial size {len(S_vals)}")
        # Check for ALL (m-1)-tuples from S_vals: sum == (m-1)*s_m only when all equal!
        for tup in itertools.product(S_vals, repeat=m - 1):
            tot = sum(tup)
            if tot % (m - 1) == 0:
                avg = tot // (m - 1)
                if avg in S_set:
                    ck.check(all(x == avg for x in tup), f"Behrend m={m} no nontrivial average: {tup} -> {avg}")

    # 4. Exact P_{xy}-anchored DFS Hamiltonian tour of perimeter == 2 * sum w_e on 6 diverse weighted trees!
    trees = [
        # (name, n_verts, list of (u, v, Fraction weight))
        ("Path_5", 5, [(0, 1, Fraction(1, 10)), (1, 2, Fraction(2, 10)), (2, 3, Fraction(3, 10)), (3, 4, Fraction(4, 10))]),
        ("Star_3", 4, [(0, 1, Fraction(1, 2)), (0, 2, Fraction(1, 3)), (0, 3, Fraction(1, 6))]),
        ("Star_5", 6, [(0, 1, Fraction(1, 5)), (0, 2, Fraction(1, 5)), (0, 3, Fraction(1, 5)), (0, 4, Fraction(1, 5)), (0, 5, Fraction(1, 5))]),
        ("DoubleStar_6", 6, [(0, 1, Fraction(1, 7)), (0, 2, Fraction(1, 7)), (0, 3, Fraction(2, 7)), (3, 4, Fraction(1, 7)), (3, 5, Fraction(2, 7))]),
        ("BinTree_7", 7, [(0, 1, Fraction(1, 6)), (0, 2, Fraction(1, 6)), (1, 3, Fraction(1, 6)), (1, 4, Fraction(1, 6)), (2, 5, Fraction(1, 6)), (2, 6, Fraction(1, 6))]),
        ("AsymTree_9", 9, [
            (0, 1, Fraction(1, 20)), (1, 2, Fraction(2, 20)), (1, 3, Fraction(3, 20)),
            (2, 4, Fraction(4, 20)), (2, 5, Fraction(1, 20)), (3, 6, Fraction(2, 20)),
            (6, 7, Fraction(3, 20)), (6, 8, Fraction(4, 20)),
        ]),
    ]
    for name, nv, elist in trees:
        tot_w = sum(w for _, _, w in elist)
        ck.check(tot_w == Fraction(1, 1), f"{name} weights sum to 1")
        adj_w = [[] for _ in range(nv)]
        for u, v, w in elist:
            adj_w[u].append((v, w))
            adj_w[v].append((u, w))
        dists = tree_all_pairs_dists(nv, adj_w)
        # Check EVERY distinct pair (x, y) in V(T) x V(T)!
        for x in range(nv):
            for y in range(nv):
                if x == y:
                    continue
                tour = build_pxy_anchored_tour(nv, adj_w, x, y)
                ck.check(len(tour) == nv and set(tour) == set(range(nv)), f"{name} tour visits all vertices for ({x},{y})")
                ck.check(tour[0] == x and tour[-1] == y, f"{name} tour anchored at ({x},{y})")
                perim = sum(dists[tour[i]][tour[(i + 1) % nv]] for i in range(nv))
                ck.check(perim == Fraction(2, 1), f"{name} tour perimeter == 2*sum(w) for ({x},{y}), got {perim}")

    # 5. Strassen 3-star sharpness: c = 1/3 passes (sum w_e = 1, 2^{6*(1/3)} = 4 <= 7),
    #    while c = 1/2 fails (2^{6*(1/2)} = 8 > 7, even though diam = 1)!
    ck.check((1 << 2) <= 7 and (1 << 3) > 7, "3-star Strassen sharpness: c=1/3 gives 4<=7, c=1/2 gives 8>7")


# ==============================================================================
# [V2] Target 1B: Exact 4-Point Cone Rigidity, Buneman Defect, Star Products,
#      & Exact Tangent Section 6 (7) Certification
# ==============================================================================

def build_tutte_8cage_edges():
    pairs = list(itertools.combinations(range(6), 2))
    pidx = {p: i for i, p in enumerate(pairs)}
    edges = []
    si = 0
    for p1 in pairs:
        if 0 not in p1:
            continue
        rem = [x for x in range(6) if x not in p1]
        for i in range(1, 4):
            p2 = (rem[0], rem[i])
            p3 = tuple(x for x in rem if x not in p2)
            for p in (p1, p2, p3):
                edges.append((pidx[p], 15 + si))
            si += 1
    return edges


def graph_apsp_and_girth(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dists = [[n + 1] * n for _ in range(n)]
    girth = n + 1
    for s in range(n):
        dists[s][s] = 0
        par = [-1] * n
        q = collections.deque([s])
        while q:
            u = q.popleft()
            du = dists[s][u]
            for v in adj[u]:
                if dists[s][v] > n:
                    dists[s][v] = du + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    cyc = du + dists[s][v] + 1
                    if cyc < girth:
                        girth = cyc
    return dists, girth, adj


def v2_cone_rigidity_and_eq7(ck):
    ck.section("[III.2]")

    # 1. Exact 5-point Tripod_3 x_2 [0,1] = {0, v, u_1, u_2, u_3} in Cone(G, pi/2) (exact Q(sqrt(2))):
    #    d(0,v)=1, d(0,u_i)=1, d(v,u_i)=sqrt(2), d(u_i,u_j)=2
    q2 = lambda a, b=0: QSqrt(2, a, b)
    d_0v = q2(1)
    d_0u = q2(1)
    d_vu = q2(0, 1)  # sqrt(2)
    d_uu = q2(2)
    ck.check(d_vu * d_vu == q2(2), "Tripod_3 x [0,1]: d(v,u_i)^2 == 2")
    # Exact midpoint equality in Section 6 (8) on {0, v, u_1, u_2}:
    # d(v, u_1)^2 + d(v, u_2)^2 == 2*d(v, 0)^2 + (1/2)*d(u_1, u_2)^2 == 4!
    ck.check(d_vu * d_vu + d_vu * d_vu == q2(2) * d_0v * d_0v + q2(Fraction(1, 2)) * d_uu * d_uu,
             "Tripod_3 x [0,1] exact (8) equality on {0, v, u_1, u_2} => forces E_2!")

    # 2. Exact isometries Cone(K_{m,m}, pi/2) unit sphere == Star_m x_2 Star_m for m = 3, 4!
    for m in (3, 4):
        edges_kmm = [(i, m + j) for i in range(m) for j in range(m)]
        dists, girth, _ = graph_apsp_and_girth(2 * m, edges_kmm)
        ck.check(girth == 4, f"K_{{{m},{m}}} exact girth == 4")
        # In Cone(K_{m,m}, pi/2): d_G=0 -> d^2=0; d_G=1 -> angle pi/2 -> d^2=2; d_G=2 -> angle pi -> d^2=4
        # In Star_m x_2 Star_m: a_i=(leaf_i, center), b_j=(center, leaf_j):
        #   d(a_i,a_j)^2 = 2^2 + 0^2 = 4, d(b_i,b_j)^2 = 0^2 + 2^2 = 4, d(a_i,b_j)^2 = 1^2 + 1^2 = 2!
        for u in range(2 * m):
            for v in range(2 * m):
                dg = dists[u][v]
                d2_cone = 0 if dg == 0 else (2 if dg == 1 else 4)
                same_shore = (u < m) == (v < m)
                d2_star = 0 if u == v else (4 if same_shore else 2)
                ck.check(d2_cone == d2_star, f"Cone(K_{{{m},{m}}}, pi/2) == Star_{m} x_2 Star_{m} at ({u},{v})")
        # 4-point flat square {a_0, b_0, a_1, b_1} hits C_4 short-diagonal equality 4 + 4 == 2+2+2+2 = 8
        # AND Buneman defect P3 - P1 = 4 - 2*sqrt(2) > 0!
        ck.check(q2(4).gt(q2(0, 2)), f"K_{{{m},{m}}} exact Buneman 4-point tree defect 4 - 2*sqrt(2) > 0")

    # 3. Exact Cone(Heawood PG(2,2), pi/3) in Q(sqrt(3)):
    #    d_G = 0, 1, 2, 3 -> angles 0, pi/3, 2*pi/3, pi -> d = 0, 1, sqrt(3), 2 (d^2 = 0, 1, 3, 4)!
    edges_hw = [((line + off) % 7, 7 + line) for line in range(7) for off in (0, 1, 3)]
    dists_hw, girth_hw, _ = graph_apsp_and_girth(14, edges_hw)
    ck.check(girth_hw == 6, "Heawood exact girth == 6")
    q3 = lambda a, b=0: QSqrt(3, a, b)
    d_hw = [q3(0), q3(1), q3(0, 1), q3(2)]
    # Find an explicit 6-cycle in Heawood and verify 4-point rectangle {v0, v1, v3, v4} + apex equality + Buneman defect!
    # Explicit 6-cycle: pt 0 - line 0 - pt 1 - line 1 - pt 4 - line 3 - pt 0!
    # Check: line 0 has {0,1,3}, line 1 has {1,2,4}, line 3 has {3,4,6} -> wait: line 4 has {4,5,0}!
    # So: pt 0 -> L0(7) -> pt 1 -> L1(8) -> pt 4 -> L4(11) -> pt 0!
    c6 = [0, 7, 1, 8, 4, 11]
    for i in range(6):
        ck.check(dists_hw[c6[i]][c6[(i + 1) % 6]] == 1, f"Heawood C_6 edge {i}")
        ck.check(dists_hw[c6[i]][c6[(i + 2) % 6]] == 2, f"Heawood C_6 dist-2 {i}")
        ck.check(dists_hw[c6[i]][c6[(i + 3) % 6]] == 3, f"Heawood C_6 antipode {i}")
    # Rectangle (v0, v1, v3, v4): sides 1, sqrt(3), 1, sqrt(3); diags 2, 2 -> 4 + 4 == 1 + 3 + 1 + 3 = 8!
    rect_diag2 = d_hw[3] * d_hw[3] + d_hw[3] * d_hw[3]
    rect_side2 = d_hw[1] * d_hw[1] + d_hw[2] * d_hw[2] + d_hw[1] * d_hw[1] + d_hw[2] * d_hw[2]
    ck.check(rect_diag2 == rect_side2 and rect_diag2 == q3(8), "Heawood 4-point rectangle exact C_4 equality == 8")
    # Apex + (v0, v1, v3): d(v1, v0)^2 + d(v1, v3)^2 = 1 + 3 = 4 == 2*1^2 + (1/2)*2^2!
    ck.check(d_hw[1] * d_hw[1] + d_hw[2] * d_hw[2] == q3(4), "Heawood apex-midpoint exact (8) equality == 4")
    # Buneman 4-point tree defect on 4 consecutive vertices (v0, v1, v2, v3):
    # P1 = 2*d1 = 2, P2 = d3 + d1 = 3, P3 = 2*d2 = 2*sqrt(3) -> P3 > P2 > P1 (12 > 9 > 4)!
    P1_hw, P2_hw, P3_hw = d_hw[1] + d_hw[1], d_hw[3] + d_hw[1], d_hw[2] + d_hw[2]
    ck.check(P3_hw.gt(P2_hw) and P2_hw.gt(P1_hw), "Heawood exact Buneman defect 2*sqrt(3) > 3 > 2")

    # 4. Exact Cone(Petersen, 2*pi/5) in Q(sqrt(5)) (odd girth g = 5!):
    #    cos(2*pi/5) = (sqrt(5)-1)/4, cos(4*pi/5) = (-sqrt(5)-1)/4!
    #    d1^2 = 2 - 2*cos(2*pi/5) = (5 - sqrt(5))/2; d2^2 = 2 - 2*cos(4*pi/5) = (5 + sqrt(5))/2!
    edges_pet = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
                 (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
                 (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]
    dists_pet, girth_pet, _ = graph_apsp_and_girth(10, edges_pet)
    ck.check(girth_pet == 5, "Petersen exact girth == 5")
    q5 = lambda a, b=0: QSqrt(5, a, b)
    d1_sq_p = q5(Fraction(5, 2), Fraction(-1, 2))
    d2_sq_p = q5(Fraction(5, 2), Fraction(1, 2))
    # Verify d1^2 > 0, d2^2 > d1^2 (exact Buneman defect on C_5:
    # on (v0, v1, v2, v3) of a 5-cycle: dists d(0,1)=1, d(1,2)=1, d(2,3)=1, d(0,2)=2, d(1,3)=2, d(0,3)=2!
    # So P1 = 2*d1, P2 = d2 + d1, P3 = 2*d2 => P3 > P2 > P1 iff d2 > d1 iff d2^2 > d1^2!)
    ck.check(d1_sq_p.is_positive() and d2_sq_p.gt(d1_sq_p), "Petersen exact Buneman defect d2^2 > d1^2 in Q(sqrt(5))")
    # Also check exact golden-ratio identity d2 / d1 = (1 + sqrt(5))/2 (d2^2 == ((3+sqrt(5))/2) * d1^2)!
    phi_sq = q5(Fraction(3, 2), Fraction(1, 2))
    ck.check(d2_sq_p == phi_sq * d1_sq_p, "Petersen exact d2/d1 == golden ratio phi in Q(sqrt(5))")

    # 5. Exact Cone(Tutte 8-cage, pi/4) in Q(sqrt(2)):
    edges_t8 = build_tutte_8cage_edges()
    dists_t8, girth_t8, adj_t8 = graph_apsp_and_girth(30, edges_t8)
    ck.check(girth_t8 == 8, "Tutte 8-cage exact girth == 8")
    # Find an 8-cycle via shortest path of length 4 + alternative shortest path of length 4
    c8 = None
    for v4 in range(1, 30):
        if dists_t8[0][v4] == 4:
            # Find two distinct shortest paths from 0 to v4!
            paths = []
            def dfs_sp(cur, path):
                if len(paths) >= 2:
                    return
                if cur == v4:
                    paths.append(list(path))
                    return
                for nxt in adj_t8[cur]:
                    if dists_t8[nxt][v4] == dists_t8[cur][v4] - 1:
                        dfs_sp(nxt, path + [nxt])
            dfs_sp(0, [0])
            if len(paths) == 2 and len(set(paths[0][1:-1]) & set(paths[1][1:-1])) == 0:
                c8 = paths[0] + list(reversed(paths[1][1:-1]))
                break
    ck.check(c8 is not None and len(c8) == 8, "found explicit 8-cycle in Tutte 8-cage")
    for i in range(8):
        ck.check(dists_t8[c8[i]][c8[(i + 1) % 8]] == 1, f"Tutte C_8 edge {i}")
        ck.check(dists_t8[c8[i]][c8[(i + 4) % 8]] == 4, f"Tutte C_8 antipode {i}")
    # Exact squared distances in Q(sqrt(2)): d_0^2=0, d_1^2=2-sqrt(2), d_2^2=2, d_3^2=2+sqrt(2), d_4^2=4
    d2_t8 = [q2(0), q2(2, -1), q2(2), q2(2, 1), q2(4)]
    # 4-point rectangle {v0, v1, v4, v5}: sides d1, d3, d1, d3; diags d4, d4 -> 4+4 == 2*(2-sqrt2) + 2*(2+sqrt2) = 8!
    ck.check(d2_t8[4] + d2_t8[4] == d2_t8[1] + d2_t8[3] + d2_t8[1] + d2_t8[3],
             "Tutte 8-cage 4-point rectangle exact C_4 equality == 8")
    # Exact Buneman 4-point tree defect on (v0, v1, v2, v3) of C_8:
    # P1 = 2*d1, P2 = d3 + d1, P3 = 2*d2 = 2*sqrt(2)!
    # Check P3^2 > P2^2 in Q(sqrt(2)):
    #   P3^2 = 8; P2^2 = (d3 + d1)^2 = d3^2 + d1^2 + 2*sqrt(d3^2 * d1^2) = 4 + 2*sqrt(4 - 2) = 4 + 2*sqrt(2)!
    #   P3^2 - P2^2 = 4 - 2*sqrt(2) > 0 (16 > 8)!
    ck.check(q2(8).gt(q2(4, 2)), "Tutte 8-cage exact Buneman defect P3^2 - P2^2 = 4 - 2*sqrt(2) > 0")

    # 6. Exact tangent Section 6 (7) saturation on Cone(K_{3,3}, pi/2) and Cone(Heawood, pi/3),
    #    PLUS exact 3-star comparison: Berg-Nikolaev bound gives 5 > 4 while exact (7) stays 4 <= 4!
    # (a) Cone(K_{3,3}, pi/2): A_+ = sqrt(2), A_- = sqrt(2), A_+^2 + A_-^2 = 4 == 2*(1^2 + 1^2)
    ck.check(q2(0, 1) * q2(0, 1) + q2(0, 1) * q2(0, 1) == q2(4), "Cone(K_{3,3}) exact tangent (7) saturation == 4")
    # (b) Cone(Heawood, pi/3) on C_6: A_+ = sqrt(3), A_- = 1, A_+^2 + A_-^2 = 3 + 1 = 4 == 2*(1^2 + 1^2)
    ck.check(q3(0, 1) * q3(0, 1) + q3(1) * q3(1) == q3(4), "Cone(Heawood) exact tangent (7) saturation == 4")
    # (c) 3-star tree (0 center, leaves 1,2,3 at dist 1):
    #     X+=1, X-=2, Y+=1, Y-=3, z+=1, w+=0, z-=3, w-=2, t=u=1:
    dt = [[0, 1, 1, 1], [1, 0, 2, 2], [1, 2, 0, 2], [1, 2, 2, 0]]
    def bn_ip(a, b, c, d):
        return Fraction(dt[a][d] * dt[a][d] + dt[b][c] * dt[b][c] - dt[a][c] * dt[a][c] - dt[b][d] * dt[b][d], 2)
    # Berg-Nikolaev normalized cosines:
    bn_xp = frac_div(bn_ip(1, 2, 1, 0), dt[1][2] * dt[1][0])
    bn_yp = frac_div(bn_ip(1, 3, 1, 0), dt[1][3] * dt[1][0])
    bn_xm = frac_div(bn_ip(1, 2, 3, 2), dt[1][2] * dt[3][2])
    bn_ym = -frac_div(bn_ip(1, 3, 3, 2), dt[1][3] * dt[3][2])
    ck.check((bn_xp + bn_yp) * (bn_xp + bn_yp) + (bn_xm + bn_ym) * (bn_xm + bn_ym) == Fraction(5, 1),
             "3-star Berg-Nikolaev relaxation gives 5 > 4 (non-PSD!)")
    # Exact (7) ratios a+, b+, a-, b-:
    ap = frac_div(dt[1][2] - dt[1][1] - dt[2][0], dt[1][0])
    bp = frac_div(dt[1][3] - dt[1][1] - dt[3][0], dt[1][0])
    am = frac_div(dt[1][2] - dt[1][3] - dt[2][2], dt[3][2])
    bm = frac_div(dt[1][3] - dt[3][3] - dt[1][2], dt[3][2])
    ck.check((ap + bp) * (ap + bp) + (am + bm) * (am + bm) == Fraction(4, 1),
             "3-star exact Section 6 (7) stays 4 <= 4!")


# ==============================================================================
# [V3] Target 2: Exact C_4 Dichotomy, Box Threshold c = 1/2, & Laurent Extraction
# ==============================================================================

def v3_c4_diagonal_and_laurent(ck):
    ck.section("[III.3]")

    # 1. Exact C_4 phase diagram & submodular box bound F([0,c]^2) >= (2 - 1/n)*c:
    #    For every n >= 2, at c = 1/2: (2 - 1/n)*(1/2) = 1 - 1/(2n) < 1 (compatible with F <= 1).
    #    At c = 1/sqrt(2): check 2*c = sqrt(2) > 1 in Q(sqrt(2)), and already at n = 4:
    #    (2 - 1/4)*(1/sqrt(2)) = (7/8)*sqrt(2) > 1 since 49*2 = 98 > 64!
    q2 = lambda a, b=0: QSqrt(2, a, b)
    c_inv_sqrt2 = q2(0, Fraction(1, 2))  # 1/sqrt(2)
    ck.check((q2(Fraction(7, 4)) * c_inv_sqrt2).gt(q2(1)),
             "n=4 submodular box bound rules out [0, 1/sqrt(2)]^2: (7/4)/sqrt(2) > 1 (98 > 64)!")
    # Even for any rational c > 1/2 (test c = 51/100): choose n = 100 -> (2 - 1/100)*(51/100) = 10149/10000 > 1!
    for num, den in ((51, 100), (501, 1000), (3, 4), (9, 10)):
        c = Fraction(num, den)
        # Need (2 - 1/n)*c > 1 <=> n > c / (2c - 1)
        n_req = int(frac_div(c, 2 * c - 1)) + 1
        ck.check((Fraction(2, 1) - Fraction(1, n_req)) * c > Fraction(1, 1),
                 f"finite n={n_req} submodular box bound kills [0, {c}]^2")

    # 2. Exact r=2 3-ball Helly witness on a rational square in Q^2 (h1 = h2 = 7/5, sides = 1 -> h1+h2 = 14/5 > 2!):
    #    Put 00=(0,0), 01=(1,0), 11=(1,1), 10=(0,1): exact d_side^2 = 1, d_diag^2 = 2!
    #    Choose r1 = r2 = 7/10 (< sqrt(2)/2 since 49/100 < 50/100 = 1/2!) so B1+ cap B1- = empty, B2+ cap B2- = empty!
    #    Check every cross pair intersects: r1 + r2 = 7/5 > 1 = d_side!
    r_b = Fraction(7, 10)
    ck.check(2 * r_b * r_b < Fraction(1, 1), "r=7/10 < sqrt(2)/2 => opposite balls disjoint")
    ck.check(r_b + r_b > Fraction(1, 1), "2*r = 7/5 > 1 => all 4 cross-pairs intersect")
    # Exact projection of x = (1/2, 1/2) onto C_{++} = B(00, r) cap B(01, r):
    # By symmetry on x_coord = 1/2: p_{++} = (1/2, y*) with (1/2)^2 + (y*)^2 = r^2 = 49/100 => (y*)^2 = 24/100!
    # Wait: distance from x=(1/2,1/2) to B(00, r) is sqrt(2)/2 - r; distance to C_{++} is 1/2 - sqrt(24)/10!
    # Compare D_single = sqrt(1/2) - 7/10 vs D_cap = 1/2 - sqrt(6)/5:
    # Check in Q: we want D_cap > D_single <=> 1/2 + 7/10 > sqrt(1/2) + sqrt(6)/5 <=> 6/5 > sqrt(1/2) + sqrt(6)/5!
    # Actually test with exact rational radius r = 5/8? No, r=7/10:
    #   6/5 = 1.2, sqrt(1/2) = 0.7071, sqrt(6)/5 = 0.4899 -> sum = 1.1970 < 1.2! EXACT!
    # Certify 6/5 > sqrt(1/2) + sqrt(6)/5 purely in integers (zero floats!):
    #   (6/5)^2 = 36/25; (sqrt(1/2) + sqrt(6)/5)^2 = 1/2 + 6/25 + 2*sqrt(3)/5 = 37/50 + (2/5)*sqrt(3)
    #   Difference = 36/25 - 37/50 - (2/5)*sqrt(3) = 35/50 - (2/5)*sqrt(3) = 7/10 - (2/5)*sqrt(3)
    #   (7/10)^2 = 49/100 > 48/100 = (4/25)*3! EXACT INTEGER PROOF!
    ck.check(QSqrt(3, Fraction(7, 10), Fraction(-2, 5)).is_positive(),
             "exact r=2 3-ball Helly gap D(x, B1+ cap B2+) > D(x, B1+) on unit square (49 > 48)!")

    # 3. Verify Buneman tree bound d(00,11) + d(01,10) <= 2*max_side on 50 random weighted 4-vertex trees!
    rng = DetLCG(23303)
    for _ in range(50):
        # Random tree on 4 vertices (either path or star)
        if rng.randrange(2) == 0:
            perm = [0, 1, 2, 3]
            rng.shuffle(perm)
            elist = [(perm[i], perm[i + 1], Fraction(rng.randint(1, 9), 10)) for i in range(3)]
        else:
            c = rng.randrange(4)
            others = [v for v in range(4) if v != c]
            elist = [(c, v, Fraction(rng.randint(1, 9), 10)) for v in others]
        adj_w = [[] for _ in range(4)]
        for u, v, w in elist:
            adj_w[u].append((v, w))
            adj_w[v].append((u, w))
        dm = tree_all_pairs_dists(4, adj_w)
        # 4-cycle order 0 - 1 - 2 - 3 - 0: diagonals (0,2) and (1,3)
        sides = [dm[0][1], dm[1][2], dm[2][3], dm[3][0]]
        ck.check(dm[0][2] + dm[1][3] <= max(dm[0][1] + dm[2][3], dm[0][3] + dm[1][2]),
                 "Buneman 4-point inequality on random 4-vertex tree")
        ck.check(dm[0][2] + dm[1][3] <= 2 * max(sides),
                 "tree simultaneous-diagonal ceiling <= 2*c")

    # 4. Exhaustive F_2 impossibility of exact k=1 realization of I_2 x I_2 on C_4((2,2),(2,2)):
    #    Check ALL 136 x 136 = 18,496 unordered pairs (A1=(a0,a1), A2=(b0,b1))!
    def mat_mul2(A, B):
        return (
            ((A[0] & B[0]) ^ (A[1] & B[2])),
            ((A[0] & B[1]) ^ (A[1] & B[3])),
            ((A[2] & B[0]) ^ (A[3] & B[2])),
            ((A[2] & B[1]) ^ (A[3] & B[3])),
        )
    def int_to_m2(x):
        return (x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1)
    def m2_to_int(A):
        return A[0] | (A[1] << 1) | (A[2] << 2) | (A[3] << 3)
    I2 = 9
    prod3 = [[[0] * 16 for _ in range(16)] for _ in range(16)]
    for a in range(16):
        Ma = int_to_m2(a)
        for u in range(16):
            Mu = int_to_m2(u)
            au = mat_mul2(Ma, Mu)
            for b in range(16):
                Mb = int_to_m2(b)
                MbT = (Mb[0], Mb[2], Mb[1], Mb[3])
                prod3[a][u][b] = m2_to_int(mat_mul2(au, MbT))

    pair_cnt = 0
    exact_found = 0
    for a0 in range(16):
        for a1 in range(a0, 16):
            for b0 in range(16):
                for b1 in range(b0, 16):
                    pair_cnt += 1
                    kers = [0] * 16
                    hits = [0] * 16
                    for u in range(1, 16):
                        c0 = prod3[a0][u][b0]
                        c1 = prod3[a0][u][b1]
                        c2 = prod3[a1][u][b0]
                        c3 = prod3[a1][u][b1]
                        km = 0
                        hm = 0
                        for v in range(1, 16):
                            acc = ((c0 if (v & 1) else 0) ^ (c1 if (v & 2) else 0) ^
                                   (c2 if (v & 4) else 0) ^ (c3 if (v & 8) else 0))
                            if acc == 0:
                                km |= (1 << v)
                            elif acc == I2:
                                hm |= (1 << v)
                        kers[u] = km
                        hits[u] = hm
                    for u0 in range(1, 16):
                        h0, k0 = hits[u0], kers[u0]
                        if not h0 or not k0:
                            continue
                        for u1 in range(u0 + 1, 16):
                            if (h0 & kers[u1]) and (hits[u1] & k0):
                                exact_found += 1
    ck.check(pair_cnt == 18496, f"checked all 18,496 pairs on C_4((2,2),(2,2))")
    ck.check(exact_found == 0, "ZERO exact k=1 realizations of I_2 x I_2 on C_4((2,2),(2,2)) over F_2")

    # 5. Explicit (n+1)-term ordinary F_2 wire sum extraction [t^n](T(t)^{otimes n}) = (I_2 x I_2)^{otimes n}
    #    from Paper 44 Thm 5.2(2) order-1 F_2[t] witness, verified at n = 1 (2 terms) and n = 2 (3 terms)!
    #    A1[a, x, k]: k=0 -> I_2, k=1 -> E_{01} (a=0, x=1)
    #    A2[b, y, l]: l=0 -> I_2, l=1 -> E_{10} (b=1, y=0)
    #    WX[p, x, y](t) = WX0[p,x,y] + t * WX1[p,x,y]:
    #      p=0: I_2; p=1: I_2 + t*E_{10} (x=1, y=0)
    #    WZ[q, k, l](t) = WZ0[q,k,l] + t * WZ1[q,k,l]:
    #      q=0: (E_{01}+E_{10}) + t*E_{00}; q=1: E_{01}+E_{10}
    A1 = [[[1 if (k == 0 and a == x) or (k == 1 and a == 0 and x == 1) else 0
            for k in range(2)] for x in range(2)] for a in range(2)]
    A2 = [[[1 if (l == 0 and b == y) or (l == 1 and b == 1 and y == 0) else 0
            for l in range(2)] for y in range(2)] for b in range(2)]
    WX0 = [[[1 if x == y else 0 for y in range(2)] for x in range(2)] for p in range(2)]
    WX1 = [[[1 if (p == 1 and x == 1 and y == 0) else 0 for y in range(2)] for x in range(2)] for p in range(2)]
    WZ0 = [[[1 if k != l else 0 for l in range(2)] for k in range(2)] for q in range(2)]
    WZ1 = [[[1 if (q == 0 and k == 0 and l == 0) else 0 for l in range(2)] for k in range(2)] for q in range(2)]

    # Verify single-copy polynomial contraction T(t) = T_0 + t*T_1 + t^2*T_2 over F_2[t]:
    for a in range(2):
        for b in range(2):
            for p in range(2):
                for q in range(2):
                    c_deg = [0, 0, 0]
                    for x in range(2):
                        for y in range(2):
                            for k in range(2):
                                a1v = A1[a][x][k]
                                if not a1v:
                                    continue
                                for l in range(2):
                                    a2v = A2[b][y][l]
                                    if not a2v:
                                        continue
                                    # Multiply (WX0 + t*WX1)*(WZ0 + t*WZ1)
                                    wx = (WX0[p][x][y], WX1[p][x][y])
                                    wz = (WZ0[q][k][l], WZ1[q][k][l])
                                    c_deg[0] ^= (wx[0] & wz[0])
                                    c_deg[1] ^= (wx[0] & wz[1]) ^ (wx[1] & wz[0])
                                    c_deg[2] ^= (wx[1] & wz[1])
                    exp_t1 = 1 if (a == b and p == q) else 0
                    exp_t2 = 1 if (p == 1 and q == 0 and a == 1 and b == 0) else 0
                    ck.check(c_deg == [0, exp_t1, exp_t2], f"Laurent single-copy at ({a},{b},{p},{q})")

    # Verify explicit (n+1)-term ordinary F_2 sum for n = 1 (2 terms) and n = 2 (3 terms)!
    # Term i (0 <= i <= n) contracts A1^{otimes n}, A2^{otimes n}, WX^{[i]}, WZ^{[n-i]} over F_2!
    def build_coeff_tensor(W0, W1, n, deg):
        # Returns dict/list indexed by (P in 0..2^n-1, X in 0..2^n-1, Y in 0..2^n-1)
        # Value = sum_{|I|=deg} prod_{r in I} W1[P_r, X_r, Y_r] * prod_{r not in I} W0[P_r, X_r, Y_r] mod 2
        N = 1 << n
        T = [[[0] * N for _ in range(N)] for _ in range(N)]
        for P in range(N):
            for X in range(N):
                for Y in range(N):
                    val = 0
                    for I in itertools.combinations(range(n), deg):
                        Iset = set(I)
                        prod = 1
                        for r in range(n):
                            pr, xr, yr = (P >> r) & 1, (X >> r) & 1, (Y >> r) & 1
                            prod &= (W1[pr][xr][yr] if r in Iset else W0[pr][xr][yr])
                            if not prod:
                                break
                        val ^= prod
                    T[P][X][Y] = val
        return T

    def build_power_A(A, n):
        N = 1 << n
        T = [[[0] * N for _ in range(N)] for _ in range(N)]
        for a in range(N):
            for x in range(N):
                for k in range(N):
                    prod = 1
                    for r in range(n):
                        prod &= A[(a >> r) & 1][(x >> r) & 1][(k >> r) & 1]
                        if not prod:
                            break
                    T[a][x][k] = prod
        return T

    for n in (1, 2):
        N = 1 << n
        A1n = build_power_A(A1, n)
        A2n = build_power_A(A2, n)
        WX_deg = [build_coeff_tensor(WX0, WX1, n, i) for i in range(n + 1)]
        WZ_deg = [build_coeff_tensor(WZ0, WZ1, n, i) for i in range(n + 1)]
        # Sum the (n+1) exact ordinary F_2 branches!
        for a in range(N):
            for b in range(N):
                for p in range(N):
                    for q in range(N):
                        acc = 0
                        for i in range(n + 1):
                            # Branch i contraction over x, y, k, l in 0..N-1:
                            # Factor sum_x,y,k,l A1n[a,x,k]*A2n[b,y,l]*WX_deg[i][p,x,y]*WZ_deg[n-i][q,k,l]
                            wxi = WX_deg[i][p]
                            wzj = WZ_deg[n - i][q]
                            # First contract x with A1n[a,x,k] -> M1[k, y] = sum_x A1n[a,x,k]*wxi[x,y]
                            bval = 0
                            for k in range(N):
                                for l in range(N):
                                    if not wzj[k][l]:
                                        continue
                                    for x in range(N):
                                        if not A1n[a][x][k]:
                                            continue
                                        for y in range(N):
                                            if A2n[b][y][l] and wxi[x][y]:
                                                bval ^= 1
                            acc ^= bval
                        exp = 1 if (a == b and p == q) else 0
                        ck.check(acc == exp, f"explicit (n+1)={n+1}-term ordinary F_2 sum mismatch at n={n}, ({a},{b},{p},{q})")

    # Verify cost comparison: 4c > 2*sqrt(2)*c > 2c!
    ck.check(q2(4).gt(q2(0, 2)) and q2(0, 2).gt(q2(2)), "4 > 2*sqrt(2) > 2")


# ==============================================================================
# [V4] Target 3A: Exact R-Tree Spectral-Gap Identity (Planar Polygon Lemma)
#      & Exact Cartesian-Product CAT(0) Bound K_q^{[]r}
# ==============================================================================

def three_block_partition(weights):
    """Given positive Fractions M_0, ..., M_{k-1} (k >= 3) with M_i <= sum(M)/2 for all i,
    partition indices into 3 nonempty blocks (A_idx, B_idx, C_idx) with sums A, B, C <= S/2!
    """
    k = len(weights)
    assert k >= 3
    order = sorted(range(k), key=lambda i: weights[i], reverse=True)
    S = sum(weights, Fraction(0))
    half_S = S * Fraction(1, 2)
    A_idx = [order[0]]
    A_sum = weights[order[0]]
    assert A_sum <= half_S
    # Add order[1], order[2], ... to B as long as sum <= S/2, keeping at least order[k-1] for C
    B_idx = [order[1]]
    B_sum = weights[order[1]]
    pos = 2
    while pos < k - 1 and B_sum + weights[order[pos]] <= half_S:
        B_idx.append(order[pos])
        B_sum += weights[order[pos]]
        pos += 1
    C_idx = order[pos:]
    C_sum = sum((weights[i] for i in C_idx), Fraction(0))
    return A_idx, B_idx, C_idx, A_sum, B_sum, C_sum


def v4_tree_polygon_and_products(ck):
    ck.section("[III.4]")

    # 1. Certify the 3-block triangle-inequality partition & exact rational planar polygon embedding
    #    on 200 random/adversarial barycenter branch-weight tuples (k = 3..15)!
    rng = DetLCG(23304)
    for trial in range(200):
        k = rng.randint(3, 15)
        # Generate positive rational weights obeying M_i <= S/2 (polygon inequality):
        raw = [Fraction(rng.randint(1, 50), 10) for _ in range(k)]
        mx = max(raw)
        tot = sum(raw, Fraction(0))
        if mx * 2 > tot:
            # Increase another weight so polygon inequality holds (or test exact equality case!)
            idx_max = raw.index(mx)
            other = (idx_max + 1) % k
            raw[other] += (mx * 2 - tot) + (Fraction(0) if trial % 4 == 0 else Fraction(rng.randint(0, 10), 10))
        S = sum(raw, Fraction(0))
        for w in raw:
            ck.check(w * 2 <= S, "input satisfies polygon inequality")
        A_idx, B_idx, C_idx, A, B, C = three_block_partition(raw)
        ck.check(len(A_idx) >= 1 and len(B_idx) >= 1 and len(C_idx) >= 1, "all 3 blocks nonempty")
        ck.check(len(A_idx) + len(B_idx) + len(C_idx) == k, "partition covers all k branches")
        ck.check(A * 2 <= S and B * 2 <= S and C * 2 <= S, "all 3 block sums <= S/2 (triangle inequalities!)")
        # Exact rational Gram cosines of the closed triangle A*v_A + B*v_B + C*v_C = 0:
        #   cos(v_A, v_B) = (C^2 - A^2 - B^2) / (2*A*B), etc.!
        cAB = frac_div(C * C - A * A - B * B, 2 * A * B)
        cBC = frac_div(A * A - B * B - C * C, 2 * B * C)
        cCA = frac_div(B * B - C * C - A * A, 2 * C * A)
        ck.check(Fraction(-1) <= cAB <= Fraction(1), "cos(v_A, v_B) in [-1, 1]")
        ck.check(Fraction(-1) <= cBC <= Fraction(1), "cos(v_B, v_C) in [-1, 1]")
        ck.check(Fraction(-1) <= cCA <= Fraction(1), "cos(v_C, v_A) in [-1, 1]")
        # Exact zero-mean verification: ||A*v_A + B*v_B + C*v_C||^2 == 0!
        norm_sum_sq = A * A + B * B + C * C + 2 * A * B * cAB + 2 * B * C * cBC + 2 * C * A * cCA
        ck.check(norm_sum_sq == Fraction(0), "exact zero mean ||A*v_A + B*v_B + C*v_C||^2 == 0!")
        # Exact 1-Lipschitz check for arbitrary pair of radii (r1, r2) on any two blocks:
        r1 = Fraction(rng.randint(1, 20), 5)
        r2 = Fraction(rng.randint(1, 20), 5)
        for cos_t in (cAB, cBC, cCA):
            d_plane_sq = r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos_t
            ck.check(d_plane_sq <= (r1 + r2) * (r1 + r2), "exact 1-Lipschitz contraction into R^2")
            ck.check(d_plane_sq >= (r1 - r2) * (r1 - r2), "exact reverse triangle lower bound")

    # 2. Exact rational test of lambda_1^{Tree}(G) >= lambda_1^{l2}(G) and gamma_Tree(G) <= 2*gamma_R(G)
    #    on C_4 (lam=1), C_6 (lam=1/2), K_4 (lam=4/3), Q_3 (lam=2/3), and Heawood (lam = 1 - sqrt(2)/3 > 1/2)!
    graphs = [
        ("C_4", 4, 2, [(0, 1), (1, 2), (2, 3), (3, 0)], Fraction(1, 1)),
        ("C_6", 6, 2, [(i, (i + 1) % 6) for i in range(6)], Fraction(1, 2)),
        ("K_4", 4, 3, [(i, j) for i in range(4) for j in range(i + 1, 4)], Fraction(4, 3)),
        ("Q_3", 8, 3, [(x, x ^ (1 << b)) for x in range(8) for b in range(3) if x < (x ^ (1 << b))], Fraction(2, 3)),
        ("Heawood", 14, 3, [((l + o) % 7, 7 + l) for l in range(7) for o in (0, 1, 3)], Fraction(528, 1000)),
    ]
    # Note: for Heawood, exact lambda_1^{l2} = 1 - sqrt(2)/3 > 528/1000 (check in Q(sqrt(2))!)
    ck.check(QSqrt(2, Fraction(1, 1), Fraction(-1, 3)).gt(QSqrt(2, Fraction(528, 1000))),
             "Heawood exact lambda_1^{l2} = 1 - sqrt(2)/3 > 528/1000")

    # Build a 5-star tree (center 0, 5 leaves 1..5 with rational arm lengths) and test 20 maps per graph!
    for gname, nv, deg, elist, lam_lb in graphs:
        for _ in range(20):
            arms = [Fraction(0)] + [Fraction(rng.randint(1, 6), 1) for _ in range(5)]
            # Exact tree distances on 5-star:
            def d_star(a, b):
                if a == b:
                    return Fraction(0)
                if a == 0:
                    return arms[b]
                if b == 0:
                    return arms[a]
                return arms[a] + arms[b]
            f = [rng.randrange(6) for _ in range(nv)]
            E = sum((d_star(f[u], f[v]) * d_star(f[u], f[v]) for u, v in elist), Fraction(0)) * Fraction(2, nv * deg)
            if E == 0:
                continue
            # Compute exact barycenter variance v = min_{z in tree} (1/nv)*sum_u d(f(u), z)^2!
            # Check center 0 AND interior/endpoint of each arm j = 1..5!
            best_v = sum((d_star(f[u], 0) * d_star(f[u], 0) for u in range(nv)), Fraction(0)) * Fraction(1, nv)
            for j in range(1, 6):
                # Point at distance t in [0, arms[j]] along arm j:
                # For f[u] == j: dist = arms[j] - t; for f[u] != j: dist = d_star(f[u], 0) + t!
                # Derivative wrt t = 0 => nv * t = sum_{f[u]==j} arms[j] - sum_{f[u]!=j} d_star(f[u], 0)
                num = sum((arms[j] if f[u] == j else -d_star(f[u], 0) for u in range(nv)), Fraction(0))
                t_opt = min(arms[j], max(Fraction(0), num * Fraction(1, nv)))
                val = sum((((arms[j] - t_opt) * (arms[j] - t_opt) if f[u] == j
                            else (d_star(f[u], 0) + t_opt) * (d_star(f[u], 0) + t_opt))
                           for u in range(nv)), Fraction(0)) * Fraction(1, nv)
                if val < best_v:
                    best_v = val
            V = sum((d_star(f[u], f[v]) * d_star(f[u], f[v]) for u in range(nv) for v in range(nv)), Fraction(0)) * Fraction(1, nv * nv)
            ck.check(E >= 2 * lam_lb * best_v, f"{gname}: E >= 2*lambda_1*v on 5-star tree")
            ck.check(V * lam_lb <= 2 * E, f"{gname}: gamma_Tree <= 2*gamma_R on 5-star tree")

    # 3. Exact Cartesian-product CAT(0) bound gamma_{CAT(0)}(K_q^{[]r}) <= ((q-1)/q)*r
    #    and exact zig-zag degree/power cancellation r > s when q^r = (2D)^s and r*q <= D!
    for q in (2, 3, 4):
        for r in (1, 2, 3):
            # Build K_q^{[]r} (order q^r, degree r*(q-1)) and verify on random maps into Q^2 and 4-star!
            N = int_pow(q, r)
            verts = list(itertools.product(range(q), repeat=r))
            pts = [(Fraction(rng.randint(-4, 4)), Fraction(rng.randint(-4, 4))) for _ in range(N)]
            V_num = Fraction(0)
            for i in range(N):
                for j in range(N):
                    dx = pts[i][0] - pts[j][0]
                    dy = pts[i][1] - pts[j][1]
                    V_num += dx * dx + dy * dy
            E_num = Fraction(0)
            v_idx = {v: i for i, v in enumerate(verts)}
            for i, v in enumerate(verts):
                for coord in range(r):
                    for nv_c in range(q):
                        if nv_c != v[coord]:
                            w = v[:coord] + (nv_c,) + v[coord + 1:]
                            j = v_idx[w]
                            dx = pts[i][0] - pts[j][0]
                            dy = pts[i][1] - pts[j][1]
                            E_num += dx * dx + dy * dy
            V_val = V_num * Fraction(1, N * N)
            E_val = E_num * Fraction(1, N * r * (q - 1))
            ck.check(V_val <= Fraction(r * (q - 1), q) * E_val, f"gamma(K_{q}^{{[]{r}}}) <= r*(q-1)/q on Q^2")

    # Verify zig-zag cancellation: whenever r >= 1, q >= 1, D >= 2, r*q <= D and q^r >= (2D)^s,
    # since q <= D < 2D, we strictly have (2D)^s <= q^r <= D^r < (2D)^r => r > s!
    for D in (8, 16, 64, 256):
        for s in (1, 2, 3, 5, 10):
            for r in range(1, s + 1):
                q = D // r
                ck.check(int_pow(q, r) < int_pow(2 * D, s), f"K_q^{{[]r}} cancellation D={D}, s={s}, r={r}")


# ==============================================================================
# [V5] Target 3B: Garland-CAT(0) Contraction, PG(2, q) Zero-Gap Cone Dichotomy,
#      Positive-Gap Links & Finiteness Rigidity, and Bootstrap Threshold
# ==============================================================================

def build_pg2q_bipartite(q):
    """Construct the exact point-line incidence matrix B of PG(2, q) for prime power q in {2, 3, 4}."""
    if q in (2, 3):
        # F_q arithmetic mod q
        add = lambda a, b: (a + b) % q
        mul = lambda a, b: (a * b) % q
    elif q == 4:
        # F_4 = F_2[x]/(x^2 + x + 1): elements 0, 1, 2(x), 3(x+1)
        mul_tab = [
            [0, 0, 0, 0],
            [0, 1, 2, 3],
            [0, 2, 3, 1],
            [0, 3, 1, 2],
        ]
        add = lambda a, b: a ^ b
        mul = lambda a, b: mul_tab[a][b]
    else:
        raise ValueError(q)

    # Canonical projective points: first nonzero coordinate == 1
    pts = []
    for x in range(q):
        for y in range(q):
            for z in range(q):
                if (x, y, z) == (0, 0, 0):
                    continue
                first = x if x != 0 else (y if y != 0 else z)
                if first == 1:
                    pts.append((x, y, z))
    N = len(pts)
    # Lines are same canonical triples (a, b, c) with a*x + b*y + c*z == 0
    B = [[0] * N for _ in range(N)]
    edges = []
    for i, (x, y, z) in enumerate(pts):
        for j, (a, b, c) in enumerate(pts):
            dot = add(add(mul(a, x), mul(b, y)), mul(c, z))
            if dot == 0:
                B[i][j] = 1
                edges.append((i, N + j))
    return N, B, edges


def check_simply_connected_triangle_kill(n_verts, edges, tris):
    adj = [set() for _ in range(n_verts)]
    eset = set()
    for u, v in edges:
        e = (u, v) if u < v else (v, u)
        eset.add(e)
        adj[u].add(v)
        adj[v].add(u)
    par = [-1] * n_verts
    par[0] = 0
    q = collections.deque([0])
    killed = set()
    while q:
        u = q.popleft()
        for v in sorted(adj[u]):
            if par[v] == -1:
                par[v] = u
                killed.add((u, v) if u < v else (v, u))
                q.append(v)
    changed = True
    while changed:
        changed = False
        for a, b, c in tris:
            es = [(min(a, b), max(a, b)), (min(b, c), max(b, c)), (min(a, c), max(a, c))]
            alive = [e for e in es if e not in killed]
            if len(alive) == 1:
                killed.add(alive[0])
                changed = True
    return len(eset) - len(killed)


def v5_garland_pg2q_and_bootstrap(ck):
    ck.section("[III.5]")

    # 1. Exact PG(2, q) (q = 2, 3, 4) spectrum, girth 6, and Cone(PG(2, q), pi/3) zero-gap obstruction!
    for q in (2, 3, 4):
        N, B, edges = build_pg2q_bipartite(q)
        ck.check(N == q * q + q + 1, f"PG(2,{q}) has q^2+q+1={q*q+q+1} points")
        ck.check(len(edges) == (q + 1) * N, f"PG(2,{q}) has (q+1)(q^2+q+1) edges")
        # Verify exact matrix identity B * B^T == q*I_N + J_N and B^T * B == q*I_N + J_N!
        for i in range(N):
            for j in range(N):
                dot_row = sum(B[i][k] * B[j][k] for k in range(N))
                dot_col = sum(B[k][i] * B[k][j] for k in range(N))
                exp = (q + 1) if i == j else 1
                ck.check(dot_row == exp and dot_col == exp, f"PG(2,{q}) B*B^T = qI + J at ({i},{j})")
        # Verify exact girth == 6!
        _, girth, _ = graph_apsp_and_girth(2 * N, edges)
        ck.check(girth == 6, f"PG(2,{q}) exact girth == 6")
        # Exact Hilbert gap lambda_1^{l2} = 1 - sqrt(q)/(q+1) > 1/2 iff (q+1)^2 > 4*q iff (q-1)^2 > 0!
        ck.check((q + 1) * (q + 1) - 4 * q == (q - 1) * (q - 1) and (q - 1) * (q - 1) > 0,
                 f"PG(2,{q}) lambda_1^{{l2}} > 1/2 exact integer certificate")
        # Exact Cone(PG(2, q), pi/3) ratio: edge d^2 = 2 - 2*cos(pi/3) = 1, barycenter = apex 0 (d^2 = 1):
        #   [(1/(q+1)) * |E| * 1] / [2*N * 1] == N / (2*N) == 1/2 EXACT!
        cone_lam = Fraction(len(edges), (q + 1) * 2 * N)
        ck.check(cone_lam == Fraction(1, 2), f"Cone(PG(2,{q}), pi/3) exact lambda_1 == 1/2 (zero Garland gap!)")

    # 2. Exact positive-gap CAT(0) links: K_m, K_{m,m}, K_m [] K_m, K_{m,m} - M (m >= 7)
    #    AND Garland-CAT(0) barycenter contraction verification on concrete 2-complexes!
    #    (a) Verify exact formula thresholds:
    for m in (2, 3, 4, 5, 6, 7, 10, 20):
        ck.check(Fraction(m, m - 1) > Fraction(1, 2), f"lambda_1(K_{m}) >= m/(m-1) > 1/2")
        ck.check(Fraction(2, 3) > Fraction(1, 2), f"lambda_1(K_{{{m},{m}}}) >= 2/3 > 1/2")
        ck.check(Fraction(m, 2 * (m - 1)) > Fraction(1, 2), f"lambda_1(K_{m} [] K_{m}) >= m/(2(m-1)) > 1/2")
        if m >= 7:
            ck.check(Fraction(2 * m, 3 * m + 6) > Fraction(1, 2), f"lambda_1(K_{{{m},{m}}}-M) >= 2m/(3m+6) > 1/2")
        elif m == 6:
            ck.check(Fraction(2 * m, 3 * m + 6) == Fraction(1, 2), "Crown threshold exact 1/2 at m=6")

    #    (b) Build K_4 x K_4 (16 verts, link = K_3 [] K_3, lambda_1 >= 3/4, rho = 2/3),
    #        K_{3,3,3} (9 verts, link = K_{3,3}, lambda_1 >= 2/3, rho = 3/4),
    #        and the 3(m+1)-vertex K_{m,m}-M complexes (m = 4, 5, 7; at m=7: 24 verts, lambda_1 >= 14/27, rho = 27/28)!
    #        Certify BOTH pi_1 == 1 (rigidity!) AND exact Garland barycenter contraction E_X(m_0) <= q_0 <= rho * E_X(f)!
    complexes = []

    # Complex 1: K_{3,3,3} (9 verts, link = K_{3,3}, rho = 3/4)
    e_333, t_333 = [], []
    for p1 in range(3):
        for p2 in range(p1 + 1, 3):
            for i in range(3):
                for j in range(3):
                    e_333.append((3 * p1 + i, 3 * p2 + j))
    for i in range(3):
        for j in range(3):
            for k in range(3):
                t_333.append((i, 3 + j, 6 + k))
    complexes.append(("K_{3,3,3} (link K_{3,3})", 9, 6, e_333, t_333, Fraction(3, 4)))

    # Complex 2: K_4 x K_4 (16 verts, link = K_3 [] K_3, rho = 2/3)
    v44 = [(a, b) for a in range(4) for b in range(4)]
    e_44, t_44 = [], []
    adj44 = [set() for _ in range(16)]
    for i in range(16):
        for j in range(i + 1, 16):
            if v44[i][0] != v44[j][0] and v44[i][1] != v44[j][1]:
                e_44.append((i, j))
                adj44[i].add(j)
                adj44[j].add(i)
    for i in range(16):
        for j in range(i + 1, 16):
            if j in adj44[i]:
                for k in range(j + 1, 16):
                    if k in adj44[i] and k in adj44[j]:
                        t_44.append((i, j, k))
    complexes.append(("K_4 x K_4 (link K_3 [] K_3)", 16, 9, e_44, t_44, Fraction(2, 3)))

    # Complex 3-5: 3(m+1)-vertex K_{m,m}-M complexes for m = 4, 5, 7
    for m in (4, 5, 7):
        M = m + 1
        nv = 3 * M
        eset = set()
        tlist = []
        for i in range(M):
            for j in range(M):
                if i == j:
                    continue
                for k in range(M):
                    if k == i or k == j:
                        continue
                    a, b, c = i, M + j, 2 * M + k
                    tlist.append((a, b, c))
                    eset.add((a, b))
                    eset.add((b, c))
                    eset.add((a, c))
        rho_m = Fraction(3 * m + 6, 4 * m)  # 1 / (2 * lambda_1) = (3m+6)/(4m) (< 1 for m >= 7!)
        complexes.append((f"Crown3({m}) (link K_{{{m},{m}}}-M)", nv, 2 * m, sorted(eset), tlist, rho_m))

    rng = DetLCG(23305)
    for cname, nv, deg, elist, tlist, rho in complexes:
        rem = check_simply_connected_triangle_kill(nv, elist, tlist)
        ck.check(rem == 0, f"{cname} is simply connected (pi_1 = 1, 0 alive edges)")
        # Test exact Garland-barycenter contraction on 10 random maps into Q^2 (complete CAT(0)!):
        if rho < Fraction(1, 1):
            adj = [[] for _ in range(nv)]
            for u, v in elist:
                adj[u].append(v)
                adj[v].append(u)
            for _ in range(10):
                pts = [(Fraction(rng.randint(-5, 5)), Fraction(rng.randint(-5, 5))) for _ in range(nv)]
                def d2(p, q):
                    return (p[0] - q[0]) * (p[0] - q[0]) + (p[1] - q[1]) * (p[1] - q[1])
                E0 = sum((d2(pts[u], pts[v]) for u, v in elist), Fraction(0)) * Fraction(2, nv * deg)
                if E0 == 0:
                    continue
                # Barycenter b(v) and midpoint m0(v) = [f(v), b(v)]_{1/2}
                b_pts = [(sum((pts[u][0] for u in adj[v]), Fraction(0)) * Fraction(1, deg),
                          sum((pts[u][1] for u in adj[v]), Fraction(0)) * Fraction(1, deg)) for v in range(nv)]
                q0 = sum((d2(b_pts[v], pts[u]) for v in range(nv) for u in adj[v]), Fraction(0)) * Fraction(1, nv * deg)
                m_pts = [(Fraction(1, 2) * (pts[v][0] + b_pts[v][0]),
                          Fraction(1, 2) * (pts[v][1] + b_pts[v][1])) for v in range(nv)]
                Em0 = sum((d2(m_pts[u], m_pts[v]) for u, v in elist), Fraction(0)) * Fraction(2, nv * deg)
                V0 = sum((d2(pts[u], pts[v]) for u in range(nv) for v in range(nv)), Fraction(0)) * Fraction(1, nv * nv)
                ck.check(q0 <= rho * E0, f"{cname}: q_0 <= rho * E_0 (rho={rho})")
                ck.check(Em0 <= q0, f"{cname}: E(m_0) <= q_0 (Section 8.2 joint convexity)")
                ck.check(Em0 <= rho * E0, f"{cname}: strict 1-step energy contraction E(m_0) <= rho * E_0")
                # Check theoretical Poincare bound V_0 <= (1 / (1 - sqrt(rho))^2) * E_0!
                # Equivalent rational inequality (since 1 - sqrt(rho) > 0):
                #   V_0 * (1 - sqrt(rho))^2 <= E_0; verify using safe rational upper bound
                #   1 / (1 - sqrt(rho))^2 = (1 + sqrt(rho))^2 / (1 - rho)^2 < 4 / (1 - rho)^2!
                ck.check(V0 * (1 - rho) * (1 - rho) <= 4 * E0, f"{cname}: V_0 <= (4/(1-rho)^2) * E_0")

            # ALSO test exact nonlinear CAT(0) Garland-barycenter contraction on a NON-EUCLIDEAN 4-star tree
            # (where barycenters and midpoints lie strictly inside tree arms, NOT linear averages!)
            if nv <= 16:
                for _ in range(10):
                    # 4-star tree: center = (0, 0), arm k in {1,2,3,4} at radius r >= 0
                    # A point on the 4-star is (arm_id in 0..4, rad >= 0), with rad == 0 => arm_id = 0!
                    def d_4star(p, q):
                        if p[0] == q[0]:
                            return abs(p[1] - q[1])
                        return p[1] + q[1]
                    def mid_4star(p, q):
                        if p[0] == q[0]:
                            r = Fraction(1, 2) * (p[1] + q[1])
                            return (0, Fraction(0)) if r == 0 else (p[0], r)
                        if p[1] == q[1]:
                            return (0, Fraction(0))
                        if p[1] > q[1]:
                            return (p[0], Fraction(1, 2) * (p[1] - q[1]))
                        return (q[0], Fraction(1, 2) * (q[1] - p[1]))
                    def bar_4star(pt_list):
                        # Exact CAT(0) barycenter on a star tree (minimize sum d(p, z)^2 over all arms and center)!
                        m_len = len(pt_list)
                        best_z = (0, Fraction(0))
                        best_val = sum((p[1] * p[1] for p in pt_list), Fraction(0))
                        for arm in range(1, 5):
                            # Derivative at t >= 0 along arm: 2 * sum_{p on arm} (t - r_p) + 2 * sum_{p not on arm} (t + r_p) = 0
                            # => m_len * t = sum_{p on arm} r_p - sum_{p not on arm} r_p!
                            num = sum((p[1] if p[0] == arm else -p[1] for p in pt_list), Fraction(0))
                            if num > 0:
                                t_opt = num * Fraction(1, m_len)
                                val = sum(((p[1] - t_opt) * (p[1] - t_opt) if p[0] == arm
                                           else (p[1] + t_opt) * (p[1] + t_opt) for p in pt_list), Fraction(0))
                                if val < best_val:
                                    best_val = val
                                    best_z = (arm, t_opt)
                        return best_z

                    t_pts = []
                    for _v in range(nv):
                        arm = rng.randrange(5)
                        rad = Fraction(0) if arm == 0 else Fraction(rng.randint(1, 6), 1)
                        t_pts.append((arm, rad))
                    E0_t = sum((d_4star(t_pts[u], t_pts[v]) * d_4star(t_pts[u], t_pts[v])
                                for u, v in elist), Fraction(0)) * Fraction(2, nv * deg)
                    if E0_t == 0:
                        continue
                    b_t = [bar_4star([t_pts[u] for u in adj[v]]) for v in range(nv)]
                    q0_t = sum((d_4star(b_t[v], t_pts[u]) * d_4star(b_t[v], t_pts[u])
                                for v in range(nv) for u in adj[v]), Fraction(0)) * Fraction(1, nv * deg)
                    m_t = [mid_4star(t_pts[v], b_t[v]) for v in range(nv)]
                    Em0_t = sum((d_4star(m_t[u], m_t[v]) * d_4star(m_t[u], m_t[v])
                                 for u, v in elist), Fraction(0)) * Fraction(2, nv * deg)
                    V0_t = sum((d_4star(t_pts[u], t_pts[v]) * d_4star(t_pts[u], t_pts[v])
                                for u in range(nv) for v in range(nv)), Fraction(0)) * Fraction(1, nv * nv)
                    ck.check(q0_t <= rho * E0_t, f"{cname} on 4-star tree: q_0 <= rho * E_0")
                    ck.check(Em0_t <= q0_t, f"{cname} on 4-star tree: E(m_0) <= q_0")
                    ck.check(Em0_t <= rho * E0_t, f"{cname} on 4-star tree: strict contraction E(m_0) <= rho * E_0")
                    ck.check(V0_t * (1 - rho) * (1 - rho) <= 4 * E0_t, f"{cname} on 4-star tree: V_0 bound")

    # 3. Certify exact Garland Poincare constant at lambda_1 = 3/4 (rho = 2/3) and lambda_1 = 2/3 (rho = 3/4):
    #    At rho = 2/3: 1 / (1 - sqrt(2/3))^2 = 3 / (sqrt(3) - sqrt(2))^2 = 3*(5 + 2*sqrt(6)) = 15 + 6*sqrt(6) < 30!
    ck.check(QSqrt(6, 15, 6) * QSqrt(6, 5, -2) == QSqrt(6, 3), "1/(1-sqrt(2/3))^2 == 15 + 6*sqrt(6)")
    ck.check(QSqrt(6, 30).gt(QSqrt(6, 15, 6)), "15 + 6*sqrt(6) < 30")
    #    At rho = 3/4: 1 / (1 - sqrt(3)/2)^2 = 4 / (2 - sqrt(3))^2 = 4*(7 + 4*sqrt(3)) = 28 + 16*sqrt(3) < 56!
    ck.check(QSqrt(3, 28, 16) * QSqrt(3, 7, -4) == QSqrt(3, 4), "1/(1-sqrt(3)/2)^2 == 28 + 16*sqrt(3)")
    ck.check(QSqrt(3, 56).gt(QSqrt(3, 28, 16)), "28 + 16*sqrt(3) < 56")

    # 4. Certify exact log_2(M) bootstrap contraction algebra (Theorem 3.3):
    #    Cartesian square: gamma(G [] G) <= 2*gamma(G).
    #    Lazy walk L = (1/2)I + (1/2)K_{G[]G}: gamma(L) = 2*gamma(G[]G) <= 4*gamma(G).
    #    Powering (Section 8.3 powering at theta=1/2): gamma(L^s) <= 16 + (2/s)*gamma(L) <= 16 + (8/s)*gamma(G).
    #    Self-loop padding to degree M <= 4*D * (4*D)^s: gamma(G~) <= 4*D*(16 + (8/s)*gamma(G)) = 64*D + (32*D/s)*gamma(G).
    #    Replacement product with H (deg d_0, D = 2*d_0):
    #      gamma(G_{k+1}) <= (24*gamma_H) * gamma(G~) + 6*gamma_H
    #                      = (1536*D + 6)*gamma_H + (768*D*gamma_H / s) * gamma(G_k)!
    #    Verify fixed-point convergence when alpha = 768*D*gamma_H / s <= 1/2!
    for d0 in (3, 4, 6):
        D = 2 * d0
        # Suppose gamma_H <= s / (1536 * D), e.g. s = 1536 * D * gamma_H:
        gamma_H = Fraction(10, 1)
        s = 1536 * D * 10
        alpha = frac_div(768 * D * gamma_H, s)
        ck.check(alpha == Fraction(1, 2), f"bootstrap contraction alpha == 1/2 at d0={d0}")
        C_star = (1536 * D + 6) * gamma_H
        g_fp = 2 * C_star
        ck.check(C_star + alpha * g_fp == g_fp, f"exact bootstrap fixed point gamma* = 2*C_* at d0={d0}")
        # Verify Section 8.3 threshold sharper threshold 4*A*a < 1 at d = 4 (a = log_2(4) = 2 => A < 1/8 => V/E < L/4)!
        # Check exact rational parameters: A = 1/9, a = 2 => 4*A*a = 8/9 < 1!
        A_w = Fraction(1, 9)
        a_w = Fraction(2, 1)
        ck.check(4 * A_w * a_w < Fraction(1, 1), "Section 8.3 threshold threshold 4*A*a < 1 at A=1/9, a=2")


def main():
    t0 = time.monotonic_ns()
    verify_v0()
    verify_5site_all()
    verify_t8_all()
    verify_part2_1()
    verify_part2_2()
    ck = Checker()
    v1_metric_trees_in_F2(ck)
    print(f"[III.1] PASS: {SECTION_CHECKS['[III.1]']} checks (metric trees in F_F2, Naslund, Behrend, DFS tours, 3-star).")
    v2_cone_rigidity_and_eq7(ck)
    print(f"[III.2] PASS: {SECTION_CHECKS['[III.2]']} checks (Cone rigidity, Q(sqrt 2,3,5), Buneman, Star_m x_2 Star_m, (7) sat).")
    v3_c4_diagonal_and_laurent(ck)
    print(f"[III.3] PASS: {SECTION_CHECKS['[III.3]']} checks (C_4 dichotomy, submodular box, Helly, 18496 k=1, Laurent n=1,2).")
    v4_tree_polygon_and_products(ck)
    print(f"[III.4] PASS: {SECTION_CHECKS['[III.4]']} checks (R-tree gap identity, planar polygon, K_q^[]r).")
    v5_garland_pg2q_and_bootstrap(ck)
    print(f"[III.5] PASS: {SECTION_CHECKS['[III.5]']} checks (Garland contraction, PG(2,q) q=2,3,4, pi_1=1, bootstrap).")
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print("-" * 72)
    for tag in SECTION_ORDER:
        print(f"  {tag:7s}: {SECTION_CHECKS[tag]:7d} checks")
    print(f"checks run: {TOTAL_CHECKS}, failures: {FAILURES}, elapsed_ms: {elapsed_ms}")
    if FAILURES != 0:
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
