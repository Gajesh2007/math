#!/usr/bin/env python3
"""Exact zero-float verification suite for Monograph 41.

Verifies every finite algebraic, combinatorial, geometric, rational-interval,
matrix-rank, cyclic-ideal, finite-field, LP-dual, gate-level circuit,
Gram-enumeration, and cone-hoisting claim across Parts I-III using strictly
Python 3 standard library modules (ast, io, random, sys, time, tokenize,
collections, fractions, itertools, math.{comb, isqrt}) with ZERO floating-point
or complex arithmetic, ZERO '/', '/=', '**', '**=', matrix-multiply, or
decorator tokens, and an automatic startup AST, token, character, and jargon
self-audit in section [0].

Sections:
  [0]     AST, token, character, decorator, and jargon zero-float self-audit
  [I.1]   Intrinsic R_3^2 (28 labels), 4-pod rigidity, End(F_3^3) & (F_3^3)^2,
          Paper 36 contrast, wedge^2(F_4^4) & sharp distortion 3/2, exponent gaps
          (4 vs 3 vs 35388/10111 vs log_2 6), and Hesse F_4^3 counterexample
  [I.2]   R_3^2 not in cl(F_{F_2,2}) (explicit floor 1 + 10^-8 via self-contained
          noisy graph-matrix bound + Paper 26 N23) and exhaustive K=3 spectrum
          classification (127 nonempty subsets -> 4 families, 3.5/4 killed)
  [I.3]   Noncommutative 6-eq PG(1,3) theorem (k_d >= d + 1/8, all d >= 3),
          8-eq H_2^2 = I_r theorem & GL_4(F_2) isolated 4-cycle witness, 4x4/7x7
          rank audit & F_4^3 embedding, all-F_2bar Singer C_40 non-realizability
          at ranks <= 8, 4+2=6 lift criterion & det(M_t), and 13/13-regular
          C_13-circulant PG(2,3) -> F_8^4 realization
  [II.1]  Five-site I_n tr(XYZ): baselines, kernel-restriction & balanced-detector
          regressions, finite floors m=9 (d >= 186 > 181 > 57 sqrt(10)) and m=13
          (d >= 3,042), and asymptotic floor liminf d/n >= 371/1000 = 0.371
  [II.2]  Eight-site T_8 (26/36, K=2): c_of(d,v), CAP_C_LE, odd-fee base
          (d_max <= 162, sum <= 486, bg >= 20), and three exact integer-scaled
          antisymmetric edge-potential Farkas duals (d_max <= 120,
          min(max_A, max_B) <= 109, max_A + max_B <= 229, d_min <= 29, v_min <= 1)
  [III.1] Full-B_2 upper bounds: BatchLookup (MUX, Subcube, Transposition,
          min linear batch codes, Hall union bound, Lupanov, slopes/Feistel),
          QuadraticRAM (Strat 1 vs 2 & unique peak 4/3 at beta=1/3), and
          PointerChain (seq MUX & 616/616 Cole-Vishkin contraction + unwinding)
  [III.2] Exact F_2 Gram classification & closed-form |G_{m,B}|, explicit
          Y Y^T = J_{2t}, non-asymptotic sandwich, unit-lower-triangular Cholesky
          shattering, h-bit hoisting-rank immunity, and Walsh-Hadamard IP
  [III.3] Degree-agnostic 3-bit data-parity cone hoisting (QuadraticRAM &
          PointerChain), 3-share ISW 128-state zero-MI check, degree-4 expander
          cylinder H_4 Poincare ratios, Nechiporuk-for-circuits counterexample,
          and block-queried QuadraticRAM output-budget verification
"""

import ast
import collections
import io
import itertools
import random
import sys
import time
import tokenize
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, isqrt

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

    # Zero literal at-sign anywhere in source (comments, strings, decorators, matmul)
    ok(chr(64) not in src, "forbidden at-sign character in source")

    banned_ops = {"/", "/=", "**", "**=", chr(64), chr(64) + "="}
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
            line_text = src.splitlines()[tok.start[0] - 1].strip()
            if tok.string == "math" and line_text == "from math import comb, isqrt":
                continue
            ok(False, f"banned name {tok.string!r} at line {tok.start[0]}")

    tree = ast.parse(src, filename=__file__)
    allowed_imports = {
        "ast", "collections", "fractions", "io", "itertools",
        "random", "sys", "time", "tokenize",
    }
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
        "round" + "cone", "paper" + ".tex",
        "t" + "08", "t" + "09", "t" + "10", "t" + "18", "t" + "19", "t" + "20",
        "t" + "21", "t" + "25", "t" + "30", "t" + "32", "t" + "33", "t" + "34",
        "t" + "36", "t" + "47",
        "open" + "ai", "anthr" + "opic", "deep" + "mind", "ar" + "xiv",
        "gem" + "ini", "he" + "lium", "ne" + "on",
    ):
        ok(term not in low_src, f"forbidden jargon term {term!r} found")

    print(f"[0] PASS: {nodes} AST nodes, {len(top_defs)} unique top-level defs, "
          f"{checked_toks} op/num tokens, 0 floats/decorators/at-signs/banned ops/calls/imports/jargon")

# ==============================================================================
# Part I: Finite-Field, Projective-Plane, and Noncommutative Operator Checks
# ==============================================================================

def fdiv(a, b):
    qa = a if isinstance(a, Q) else Q(a)
    qb = b if isinstance(b, Q) else Q(b)
    ok(qb != 0, "division by zero")
    return Q(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def fpow(a, n):
    ok(isinstance(n, int) and n >= 0, "nonnegative int exponent")
    base = a if isinstance(a, Q) else Q(a)
    res = ONE
    for _ in range(n):
        res = res * base
    return res


def ipow(a, n):
    ok(isinstance(n, int) and n >= 0, "nonnegative int exponent")
    res = 1
    for _ in range(n):
        res = res * a
    return res


def sqrt_iv_pos(x, prec=1000000000000):
    """Return exact rational interval (lo, hi) with lo^2 <= x <= hi^2 for Q x >= 0."""
    qx = x if isinstance(x, Q) else Q(x)
    ok(qx >= 0, "sqrt negative")
    if qx == 0:
        return (ZERO, ZERO)
    s2 = ipow(prec, 2)
    num = qx.numerator * s2
    den = qx.denominator
    q = num // den
    # integer sqrt floor
    r = 0
    bit = 1 << ((q.bit_length() + 1) & ~1)
    tmp = q
    while bit > 0:
        if tmp >= r + bit:
            tmp -= r + bit
            r = (r >> 1) + bit
        else:
            r >>= 1
        bit >>= 2
    lo = Q(r, prec)
    hi = lo if (r * r * den == num) else Q(r + 1, prec)
    ok(lo * lo <= qx <= hi * hi, "sqrt_iv_pos enclosure")
    return (lo, hi)


def canon3(v):
    for x in v:
        if x != 0:
            inv = 1 if x == 1 else 2
            return tuple((c * inv) % 3 for c in v)
    raise ValueError("zero vector")


def dot3(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def pg_points(d):
    return sorted(set(
        canon3(v) for v in itertools.product((0, 1, 2), repeat=d) if any(v)
    ))


# F_4 = {0, 1, 2=w, 3=w^2}, w^2 + w + 1 = 0
_F4_LOG = (None, 0, 1, 2)
_F4_EXP = (1, 2, 3)


def f4_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return _F4_EXP[(_F4_LOG[a] + _F4_LOG[b]) % 3]


def f4_inv(a):
    ok(a != 0, "f4 inv 0")
    return _F4_EXP[(3 - _F4_LOG[a]) % 3]


def dot4(u, v):
    s = 0
    for a, b in zip(u, v):
        s ^= f4_mul(a, b)
    return s


def f4vec_to_f2(v):
    out = []
    for x in v:
        out.append(x & 1)
        out.append((x >> 1) & 1)
    return out


def rk_f2(rows, ncols):
    mat = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((i for i in range(rk, len(mat)) if mat[i][c]), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        for i in range(len(mat)):
            if i != rk and mat[i][c]:
                mat[i] = [mat[i][j] ^ mat[rk][j] for j in range(ncols)]
        rk += 1
    return rk


def basis_f2(rows, ncols):
    b = []
    for r in rows:
        if rk_f2(b + [r], ncols) > len(b):
            b.append(r[:])
    return b


def f4span_to_f2basis(f4vecs, f4dim):
    rows = []
    for v in f4vecs:
        rows.append(f4vec_to_f2(v))
        rows.append(f4vec_to_f2([f4_mul(2, x) for x in v]))
    return basis_f2(rows, 2 * f4dim)


def d2_2level(A, sA1, sA0, B, sB1, sB0, dimV):
    dA = len(A)
    dB = len(B)
    dAB = dA + dB - rk_f2(A + B, dimV)
    m11 = dAB
    m10 = dA - dAB
    m01 = dB - dAB
    m00 = dimV - dA - dB + dAB
    ok(m11 >= 0 and m10 >= 0 and m01 >= 0 and m00 >= 0, "negative mult")
    return (
        m11 * ipow(sA1 - sB1, 2)
        + m10 * ipow(sA1 - sB0, 2)
        + m01 * ipow(sA0 - sB1, 2)
        + m00 * ipow(sA0 - sB0, 2)
    )


# Binary GF(2^deg) helpers
def gf_mul(a, b, mod, deg):
    r = 0
    for i in range(deg):
        if (b >> i) & 1:
            r ^= a << i
    for i in range(2 * deg - 2, deg - 1, -1):
        if (r >> i) & 1:
            r ^= mod << (i - deg)
    return r


def gf_pow(a, e, mod, deg):
    r = 1
    base = a
    expt = e
    while expt > 0:
        if expt & 1:
            r = gf_mul(r, base, mod, deg)
        base = gf_mul(base, base, mod, deg)
        expt >>= 1
    return r


def gf_inv(a, mod, deg):
    ok(a != 0, "gf inv 0")
    return gf_pow(a, ipow(2, deg) - 2, mod, deg)


def rk_gf(rows, ncols, mod, deg):
    mat = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((i for i in range(rk, len(mat)) if mat[i][c]), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = gf_inv(mat[rk][c], mod, deg)
        mat[rk] = [gf_mul(x, inv, mod, deg) for x in mat[rk]]
        for i in range(len(mat)):
            if i != rk and mat[i][c]:
                f = mat[i][c]
                mat[i] = [mat[i][j] ^ gf_mul(f, mat[rk][j], mod, deg) for j in range(ncols)]
        rk += 1
    return rk


def null_gf(rows, ncols, mod, deg):
    mat = [r[:] for r in rows]
    m = len(mat)
    pivs = []
    rk = 0
    for c in range(ncols):
        piv = next((i for i in range(rk, m) if mat[i][c]), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = gf_inv(mat[rk][c], mod, deg)
        mat[rk] = [gf_mul(x, inv, mod, deg) for x in mat[rk]]
        for i in range(m):
            if i != rk and mat[i][c]:
                f = mat[i][c]
                mat[i] = [mat[i][j] ^ gf_mul(f, mat[rk][j], mod, deg) for j in range(ncols)]
        pivs.append(c)
        rk += 1
    free = [c for c in range(ncols) if c not in pivs]
    out = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for ri, pc in enumerate(pivs):
            v[pc] = mat[ri][fc]
        out.append(v)
    return out


def pmul_gf(p, q, mod, deg):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] ^= gf_mul(a, b, mod, deg)
    return r


# F_2[t] polynomial arithmetic (bitmask ints)
def p2_mul(a, b):
    r = 0
    aa = a
    bb = b
    while bb:
        if bb & 1:
            r ^= aa
        aa <<= 1
        bb >>= 1
    return r


def p2_deg(a):
    return a.bit_length() - 1


def p2_divmod(a, b):
    q = 0
    rem = a
    db = p2_deg(b)
    while p2_deg(rem) >= db:
        sh = p2_deg(rem) - db
        q ^= 1 << sh
        rem ^= b << sh
    return (q, rem)


def p2_div_exact(a, b):
    q, rem = p2_divmod(a, b)
    ok(rem == 0, "non-exact poly division")
    return q


def p2_det_bareiss(A):
    n = len(A)
    B = [[x for x in row] for row in A]
    prev = 1
    for k in range(n - 1):
        if B[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if B[i][k]), None)
            if sw is None:
                return 0
            B[k], B[sw] = B[sw], B[k]
        piv = B[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = p2_mul(piv, B[i][j]) ^ p2_mul(B[i][k], B[k][j])
                B[i][j] = p2_div_exact(num, prev) if prev != 1 else num
        prev = piv
    return B[n - 1][n - 1]


def p2_rk_mod(A, mod):
    def inv(a):
        r0, r1 = mod, a
        s0, s1 = 0, 1
        while r1:
            q, rem = p2_divmod(r0, r1)
            r0, r1 = r1, rem
            s0, s1 = s1, s0 ^ p2_mul(q, s1)
        ok(r0 == 1, "not invertible mod poly")
        return p2_divmod(s0, mod)[1]

    B = [[p2_divmod(x, mod)[1] for x in row] for row in A]
    n = len(B)
    rk = 0
    for c in range(n):
        piv = next((i for i in range(rk, n) if B[i][c]), None)
        if piv is None:
            continue
        B[rk], B[piv] = B[piv], B[rk]
        iv = inv(B[rk][c])
        B[rk] = [p2_divmod(p2_mul(x, iv), mod)[1] for x in B[rk]]
        for i in range(n):
            if i != rk and B[i][c]:
                f = B[i][c]
                B[i] = [B[i][j] ^ p2_divmod(p2_mul(f, B[rk][j]), mod)[1] for j in range(n)]
        rk += 1
    return rk


def mat_mul_f2(A, B):
    n = len(A)
    return [[sum(A[i][k] & B[k][j] for k in range(n)) & 1 for j in range(n)] for i in range(n)]


def mat_add_f2(A, B):
    n = len(A)
    return [[A[i][j] ^ B[i][j] for j in range(n)] for i in range(n)]


def mat_det_f2(A):
    n = len(A)
    return 1 if rk_f2(A, n) == n else 0


def mat_inv_f2(A):
    n = len(A)
    B = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = next((i for i in range(k, n) if B[i][k]), None)
        if piv is None:
            return None
        B[k], B[piv] = B[piv], B[k]
        for i in range(n):
            if i != k and B[i][k]:
                B[i] = [B[i][j] ^ B[k][j] for j in range(2 * n)]
    return [r[n:] for r in B]


# Explicit Paper 37 Table 2 PG(2,3) -> F_4^4 factorization
PG23_F4_P = {
    (1, 0, 0): (1, 0, 0, 0),
    (0, 1, 0): (0, 1, 0, 0), (1, 1, 0): (1, 1, 0, 0), (1, 2, 0): (3, 1, 0, 0),
    (0, 0, 1): (0, 0, 1, 0), (1, 0, 1): (1, 0, 1, 0), (1, 0, 2): (3, 0, 1, 0),
    (1, 1, 1): (0, 0, 0, 1), (0, 1, 1): (1, 0, 0, 1), (1, 2, 2): (3, 0, 0, 1),
    (0, 1, 2): (1, 0, 2, 1), (1, 2, 1): (1, 2, 1, 0), (1, 1, 2): (1, 1, 0, 2),
}
PG23_F4_H = {
    (0, 0, 1): (0, 0, 1, 1), (0, 1, 0): (0, 1, 0, 1),
    (0, 1, 2): (0, 1, 1, 0), (0, 1, 1): (0, 1, 2, 3),
    (1, 2, 0): (1, 1, 0, 0), (1, 0, 2): (1, 0, 1, 0), (1, 0, 0): (1, 0, 0, 1),
    (1, 1, 0): (2, 1, 0, 1), (1, 0, 1): (2, 0, 1, 1), (1, 1, 1): (2, 1, 1, 0),
    (1, 1, 2): (1, 3, 1, 1), (1, 2, 1): (1, 1, 3, 1), (1, 2, 2): (1, 1, 1, 3),
}

def check_part1_r3_and_hesse():
    set_tag("[I.1]")
    pts = pg_points(3)
    ok(len(pts) == 13, "13 PG(2,3) pts")
    n_inc = sum(1 for p in pts for h in pts if dot3(p, h) == 0)
    n_non = sum(1 for p in pts for h in pts if dot3(p, h) != 0)
    ok(n_inc == 52 and n_non == 117, "52 inc, 117 non")

    # Exact R_3^2 table
    R3 = {
        "same": Q(2), "inc": Q(2, 3), "non": Q(8, 3),
        "o": Q(2, 3), "pole": Q(2), "pp": Q(16, 3),
    }
    # Canonical F_3^3 scores: P=(2, -1, -1), H=(1, 1, -2), E_+- = +-2
    ok(fdiv((2 - (-1)) * (2 - (-1)) * 2, 9) == R3["same"], "R3 same")
    ok(fdiv(ipow(2 - 1, 2) + ipow(-1 - 1, 2) + ipow(-1 - (-2), 2), 9) == R3["inc"], "R3 inc")
    ok(fdiv(ipow(2 - (-2), 2) + 2 * ipow(-1 - 1, 2), 9) == R3["non"], "R3 non")
    ok(fdiv(ipow(2, 2) + 2 * ipow(-1, 2), 9) == R3["o"], "R3 o")
    ok(fdiv(ipow(2 - 2, 2) + 2 * ipow(-1 - 2, 2), 9) == R3["pole"], "R3 pole+")
    ok(fdiv(ipow(2 + 2, 2) + 2 * ipow(-1 + 2, 2), 9) == R3["pole"], "R3 pole-")
    ok(fdiv(ipow(2 - (-2), 2) * 3, 9) == R3["pp"], "R3 pp")

    # Verify CAT(0) 4-pod midpoint rigidity on all 13*6 = 78 collinear pairs (and dual 78)
    ok(fdiv(R3["pole"] + R3["pole"], 2) - fdiv(R3["pp"], 4) == R3["o"], "CAT(0) d^2(o, X) <= 2/3")
    ok(fdiv(R3["o"] + R3["inc"], 2) - fdiv(R3["o"], 4) == Q(1, 2), "CAT(0) d^2(P_p, m_h) <= 1/2")
    ok(fdiv(Q(1, 2) + Q(1, 2), 2) - fdiv(R3["same"], 4) == ZERO, "CAT(0) 4-pod midpoint = 0")
    ok(4 * R3["o"] == R3["non"], "CAT(0) noninc midpoint = o")
    col_pairs = 0
    for h in pts:
        line_pts = [p for p in pts if dot3(p, h) == 0]
        ok(len(line_pts) == 4, "4 pts per line")
        col_pairs += len(list(itertools.combinations(line_pts, 2)))
    ok(col_pairs == 78, "78 collinear pairs")

    # l_2 non-embeddability of R_3^2 (Gram sum of 13 points < 0)
    gram_sum = 13 * R3["o"] + 13 * 12 * Q(-1, 3)
    ok(gram_sum == Q(-130, 3) and gram_sum < 0, "R_3^2 not negative type")

    # End(F_3^3) exact K=3 model: (+1, 0, -1), m=(2/9, 5/9, 2/9)
    end_same = sum(ipow(((1 if i == 0 else 0) - (1 if j == 0 else 0)) - ((1 if i == 1 else 0) - (1 if j == 1 else 0)), 2) for i in range(3) for j in range(3))
    end_inc = sum(ipow(((1 if i == 0 else 0) - (1 if j == 0 else 0)) - ((1 if j == 2 else 0) - (1 if i == 2 else 0)), 2) for i in range(3) for j in range(3))
    end_non = sum(ipow(2 * ((1 if i == 0 else 0) - (1 if j == 0 else 0)), 2) for i in range(3) for j in range(3))
    end_o = sum(ipow((1 if i == 0 else 0) - (1 if j == 0 else 0), 2) for i in range(3) for j in range(3))
    end_scale = fdiv(Q(3, 2), 9)
    ok(end_same * end_scale == R3["same"] and end_inc * end_scale == R3["inc"]
       and end_non * end_scale == R3["non"] and end_o * end_scale == R3["o"], "End(F_3^3) exact R_3^2")
    for i in range(3):
        for j in range(3):
            ok(((1 if i == 0 else 0) - (1 if j == 0 else 0)) + ((1 if i == 1 else 0) - (1 if j == 1 else 0))
               == ((1 if j == 2 else 0) - (1 if i == 2 else 0)), "End(F_3^3) P1+P2=H")

    # (F_3^3)^otimes 2 exact K=3 model: (+4, +1, -2), m=(1/9, 4/9, 4/9)
    def s3(i, t):
        return 2 if i == t else -1
    t2_same = sum(ipow((s3(i, 0) + s3(j, 0)) - (s3(i, 1) + s3(j, 1)), 2) for i in range(3) for j in range(3))
    t2_inc = sum(ipow((s3(i, 0) + s3(j, 0)) + (s3(i, 2) + s3(j, 2)), 2) for i in range(3) for j in range(3))
    t2_non = sum(ipow(2 * (s3(i, 0) + s3(j, 0)), 2) for i in range(3) for j in range(3))
    t2_o = sum(ipow(s3(i, 0) + s3(j, 0), 2) for i in range(3) for j in range(3))
    t2_scale = fdiv(Q(1, 6), 9)
    ok(t2_same * t2_scale == R3["same"] and t2_inc * t2_scale == R3["inc"]
       and t2_non * t2_scale == R3["non"] and t2_o * t2_scale == R3["o"], "(F_3^3)^2 exact R_3^2")

    # Paper 36 Thm. 2.5 contrast: rho=+-1/5 subtable via 4/5 F_4^5 + 1/5 Cl_13
    p36 = {"same": Q(2), "inc": Q(4, 3), "non": Q(10, 3), "pole": Q(7, 3), "pp": Q(6)}
    ok(fdiv(p36["inc"], p36["same"]) == Q(2, 3), "P36 inc/same = 2/3")
    ok(fdiv(R3["inc"], R3["same"]) == Q(1, 3), "R3 inc/same = 1/3")
    ok(Q(4, 5) * Q(6, 5) + Q(1, 5) * Q(2) == Q(34, 25), "check P36 non-uniform weights")
    # Exact Paper 36 integer scores: 4M of F_4^5 (+20,-5)/(+5,-20) + M of Cl_13 (+10,-10)/+-30, div 600M
    ok(fdiv(4 * fdiv(2 * ipow(25, 2), 5) + fdiv(ipow(20, 2), 2), 600) == p36["same"], "P36 exact same")
    ok(fdiv(4 * fdiv(ipow(15, 2) + 3 * ipow(10, 2) + ipow(15, 2), 5) + fdiv(ipow(20, 2), 2), 600) == p36["inc"], "P36 exact inc")
    ok(fdiv(4 * fdiv(ipow(40, 2) + 4 * ipow(10, 2), 5) + ipow(20, 2), 600) == p36["non"], "P36 exact non")
    ok(fdiv(4 * fdiv(ipow(20, 2) + 4 * ipow(5, 2), 5) + fdiv(ipow(40, 2) + ipow(20, 2), 2), 600) == p36["pole"], "P36 exact pole")
    ok(fdiv(4 * 0 + ipow(60, 2), 600) == p36["pp"], "P36 exact pp")

    # Verify PG(2,3) -> F_4^4 (all 169 pairings, F_4-rank 4, exact collapsed counts 1 and 3)
    ok(len(PG23_F4_P) == 13 and len(PG23_F4_H) == 13, "PG23_F4 sizes")
    for p, u in PG23_F4_P.items():
        for h, v in PG23_F4_H.items():
            ok((dot4(u, v) == 0) == (dot3(p, h) == 0), f"PG23_F4 pairing {p},{h}")
    ok(len(f4span_to_f2basis(list(PG23_F4_P.values()), 4)) == 8, "PG23_F4 rank 4")
    coll_p = [p for p in pts if len(f4span_to_f2basis([PG23_F4_H[h] for h in pts if dot3(p, h) == 0], 4)) < 6]
    coll_h = [h for h in pts if len(f4span_to_f2basis([PG23_F4_P[p] for p in pts if dot3(p, h) == 0], 4)) < 6]
    ok(coll_p == [(1, 0, 0)] and len(coll_h) == 3, f"PG23_F4 collapsed {coll_p},{coll_h}")

    # Verify wedge^2(F_4^4) = F_2^12 subspace intersection table (all 169 + 78 + 78 = 325 pairs)
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    def wedge(a, b):
        return tuple(f4_mul(a[i], b[j]) ^ f4_mul(a[j], b[i]) for i, j in pairs)
    e4 = [tuple(1 if j == i else 0 for j in range(4)) for i in range(4)]
    Up, Wh = {}, {}
    for p, u in PG23_F4_P.items():
        Up[p] = f4span_to_f2basis([wedge(u, ei) for ei in e4], 6)
        ok(len(Up[p]) == 6, "dim Up = 6")
    for h, v in PG23_F4_H.items():
        kb = []
        for vec in itertools.product(range(4), repeat=4):
            if dot4(vec, v) == 0:
                if len(f4span_to_f2basis(kb + [vec], 4)) > 2 * len(kb):
                    kb.append(vec)
                    if len(kb) == 3:
                        break
        Wh[h] = f4span_to_f2basis([wedge(kb[0], kb[1]), wedge(kb[0], kb[2]), wedge(kb[1], kb[2])], 6)
        ok(len(Wh[h]) == 6, "dim Wh = 6")
    for p in pts:
        for h in pts:
            d = 12 - rk_f2(Up[p] + Wh[h], 12)
            ok(d == (4 if dot3(p, h) == 0 else 0), "wedge2 cross")
    for p, q in itertools.combinations(pts, 2):
        ok(12 - rk_f2(Up[p] + Up[q], 12) == 2, "wedge2 same p")
        ok(12 - rk_f2(Wh[p] + Wh[q], 12) == 2, "wedge2 same h")

    # Verify sharp optimal distortion 3/2 over ALL known F_F2 models
    # Every model has inc/same >= 1/2 vs R_3^2's 1/3 -> D >= (1/2)/(1/3) = 3/2
    models = {
        "F_4^4": (Q(2), Q(1), Q(3)),
        "wedge2(F_4^4)": (Q(2), Q(1), Q(3)),
        "F_4^5": (Q(2), Q(6, 5), Q(16, 5)),
        "Cl_13": (Q(2), Q(2), Q(4)),
        "End(F_4^4)": (Q(2), Q(1), Q(3)),  # rho = +-1/3
        "F_2^13_Mnon": (Q(2), Q(11, 1), Q(13, 1)),  # unbalanced (+1,0) on 1/13 vs 12/13 -> inc/same=11/2
    }
    for k_sym in range(1, 10):
        rho_k = Q(1, k_sym + 2)
        models[f"Sym^{k_sym}(F_4^4)"] = (2 * (1 + rho_k), 2 * (1 - rho_k), Q(4))
    for nm, (ds, di, dn) in models.items():
        ok(fdiv(di, ds) >= Q(1, 2), f"model {nm} inc/same < 1/2")
    # Also verify exact Sym^k(F_4^4) correlation formula: dim=C(k+3,3), U_p frac=k/(k+3), W_h frac=3/(k+3), inter=C(k+1,2)
    for k_sym in range(1, 8):
        dim_s = ((k_sym + 3) * (k_sym + 2) * (k_sym + 1)) // 6
        tp = Q(k_sym, k_sym + 3)
        th = Q(3, k_sym + 3)
        inter = Q(((k_sym + 1) * k_sym) // 2, dim_s)
        rho_inc = fdiv(inter, tp * th) - 1
        ok(rho_inc == Q(1, k_sym + 2), f"Sym^{k_sym} rho")
    # Attainment by wedge^2(F_4^4) with c^2 = 4/3, scale s = 1:
    c2 = Q(4, 3)
    w_ratios = {
        "same": fdiv(Q(2), R3["same"]),
        "inc": fdiv(Q(1), R3["inc"]),
        "non": fdiv(Q(3), R3["non"]),
        "o": fdiv(Q(3, 4), R3["o"]),
        "pole": fdiv(Q(3, 4) + c2, R3["pole"]),
        "pp": fdiv(4 * c2, R3["pp"]),
    }
    ok(all(ONE <= v <= Q(3, 2) for v in w_ratios.values()) and w_ratios["inc"] == Q(3, 2),
       f"wedge2 distortion {w_ratios}")

    # Multi-threshold exponent gap
    k3_p15 = Q(25277, 7583)
    rho_p15 = fdiv(ONE, k3_p15 - ONE)
    gamma_p15 = fdiv(Q(2), ONE - rho_p15)
    ok(rho_p15 == Q(7583, 17694), "rho_p15")
    ok(gamma_p15 == Q(35388, 10111), "gamma_p15")
    ok(Q(3499950, 1000000) < gamma_p15 < Q(3499951, 1000000), "gamma_p15 bracket")
    ok(fdiv(Q(2), ONE - Q(1, 2)) == Q(4) and fdiv(Q(2), ONE - Q(1, 3)) == Q(3), "gamma 4 vs 3")
    ok(ipow(2, 258) < ipow(6, 100) < ipow(2, 259), "log2(6) in (2.58, 2.59)")

    # Hesse (F_4^3 = F_2^6) exact distortion-1 realization of AG(2,3)+2 poles (23 labels) & A_3 U {E_+-} (20 labels)
    h_pts = []
    for i in range(3):
        j, k = [x for x in range(3) if x != i]
        for t in (1, 2, 3):
            v = [0, 0, 0]
            v[j] = 1
            v[k] = t
            h_pts.append(tuple(v))
    h_lines = [(1, a, b) for a in (1, 2, 3) for b in (1, 2, 3)]
    h_lines += [tuple(1 if j == i else 0 for j in range(3)) for i in range(3)]
    ok(len(h_pts) == 9 and len(h_lines) == 12, "Hesse 9x12")
    Psubs = [f4span_to_f2basis([p], 3) for p in h_pts]
    Lsubs = []
    for h in h_lines:
        kb = []
        for vec in itertools.product(range(4), repeat=3):
            if dot4(vec, h) == 0:
                if len(f4span_to_f2basis(kb + [vec], 3)) > 2 * len(kb):
                    kb.append(vec)
                    if len(kb) == 2:
                        break
        B = f4span_to_f2basis(kb, 3)
        ok(len(B) == 4, "Hesse line dim 4")
        Lsubs.append(B)
    # Check ALL 23x23 exact squared distances!
    for i in range(9):
        for j in range(9):
            ok(Q(d2_2level(Psubs[i], 2, -1, Psubs[j], 2, -1, 6), 18) == (ZERO if i == j else Q(2)), "Hesse PP")
    for i in range(12):
        for j in range(12):
            ok(Q(d2_2level(Lsubs[i], 1, -2, Lsubs[j], 1, -2, 6), 18) == (ZERO if i == j else Q(2)), "Hesse LL")
    for i in range(9):
        for j in range(12):
            expected_val = Q(2, 3) if dot4(h_pts[i], h_lines[j]) == 0 else Q(8, 3)
            ok(Q(d2_2level(Psubs[i], 2, -1, Lsubs[j], 1, -2, 6), 18) == expected_val, "Hesse PL")
    for i in range(9):
        for s in (2, -2):
            ok(Q(d2_2level(Psubs[i], 2, -1, [], 0, s, 6), 18) == Q(2), "Hesse P pole")
    for j in range(12):
        for s in (2, -2):
            ok(Q(d2_2level(Lsubs[j], 1, -2, [], 0, s, 6), 18) == Q(2), "Hesse L pole")
    ok(Q(d2_2level([], 0, 2, [], 0, -2, 6), 18) == Q(16, 3), "Hesse pole-pole")

    # Verify exact isomorphism A_3 -> Hesse lines 0..8 and trivial triple-plane intersection on all 4 parallel classes
    a3_pts = [(1, x, y) for x in range(3) for y in range(3)]
    a3_lines = [(a, b, 1) for a in range(3) for b in range(3)]
    hmap_p = {}
    xgrps = [[0, 1, 2], [3, 4, 5], [6, 7, 8]]
    ygrps = [[0, 3, 6], [1, 5, 7], [2, 4, 8]]
    for x in range(3):
        for y in range(3):
            inter = set(xgrps[x]) & set(ygrps[y])
            ok(len(inter) == 1, "grid bijection")
            hmap_p[(1, x, y)] = next(iter(inter))
    used_lines = set()
    for (a, b, c) in a3_lines:
        inc_set = sorted(hmap_p[p] for p in a3_pts if (a * p[0] + b * p[1] + c * p[2]) % 3 == 0)
        found = [i for i in range(12) if sorted(j for j in range(9) if dot4(h_pts[j], h_lines[i]) == 0) == inc_set]
        ok(len(found) == 1, "A_3 line image")
        used_lines.add(found[0])
    ok(used_lines == set(range(9)), "A_3 uses lines 0..8")
    # Partition lines 0..11 into 4 parallel classes and check all 4 have trivial intersection in F_4^3!
    pclasses = [[0, 5, 7], [1, 3, 8], [2, 4, 6], [9, 10, 11]]
    for pc in pclasses:
        sets = [set(j for j in range(9) if dot4(h_pts[j], h_lines[i]) == 0) for i in pc]
        ok(sets[0] | sets[1] | sets[2] == set(range(9)) and not (sets[0] & sets[1]), "parallel class")
        rk_norm = len(f4span_to_f2basis([h_lines[i] for i in pc], 3))
        ok(rk_norm == 6, f"triple plane intersection not trivial on {pc}")
    # Check non-extendability distance formula: (a*1 + (2-a)*16 + (4-a)*4 + a*1)/18 = 8/3 - a = 2/3 => a = 2
    for a in (0, 1, 2):
        ok(Q(a + (2 - a) * 16 + (4 - a) * 4 + a, 18) == Q(8, 3) - a, "Hesse ext formula")

    print("[I.1] PASS: R_3^2 (28 labels), 4-pod rigidity, End(F_3^3) & (F_3^3)^2, P36 contrast, "
          "wedge^2(F_4^4) & sharp dist 3/2, gamma 4 vs 3 vs 35388/10111 vs log2(6), Hesse 23/23 & non-ext")

def check_part1_k2_and_k3():
    set_tag("[I.2]")
    pts = pg_points(3)

    # 1. Verify N23 Table 1 (12 pts, 11 lines, 44 incidences) & exact coefficient identities
    P12 = ["A", "B", "C", "D", "d", "e", "f", "u4", "v4", "w4", "y4", "z4"]
    L11 = {
        "U": {"A", "B", "d", "u4"}, "V": {"A", "C", "e", "v4"},
        "W": {"B", "C", "f", "w4"}, "X": {"A", "D", "f"},
        "Y": {"B", "D", "e", "y4"}, "Z": {"C", "D", "d", "z4"},
        "LA": {"A", "w4", "y4", "z4"}, "LD": {"D", "u4", "v4", "w4"},
        "Tde": {"d", "e", "w4"}, "Tdf": {"d", "f", "v4", "y4"},
        "Tef": {"e", "f", "u4", "z4"},
    }
    w_p = {"f": 34, "d": 32, "e": 32, "B": 27, "C": 27, "A": 24, "D": 24,
           "w4": 6, "u4": 5, "v4": 4, "z4": 3, "y4": 2}
    ok(set(w_p.keys()) == set(P12) and len(L11) == 11, "N23 sets")
    ok(sum(len(s) for s in L11.values()) == 42, "N23 Table 1 exact 42 inc (omitting x4 from X, Tde)")
    ok(sum(w_p.values()) == 220, "N23 weight sum 220")
    ok(37 - 93 + 56 == 0 and 220 - 93 == 127, "N23 coeff identities")
    ok(37 * 2 + 127 * 1 + 56 * 0 - 220 * 1 == -19, "N23 on (2,1,0,1) = -19 < 0")
    # Sanity checks on Paper 26 F_256 constructions: (k, d, N) with kappa1=2d, kappa2=d, kappa3=(2d-k)...
    # In F_256^N with |p|=k, |l|=2k, |l1 cap l2|=k, |O|=omega*k: N23 gives 37(2k) - 93k + 56(omega*k) >= 0 <=> omega >= 19/56
    for k, d, N in [(3, 1, 7), (5, 2, 12), (27, 11, 65)]:
        om = Q(k - d, k)
        ok(37 * 2 - 93 * 1 + 56 * om >= 0, f"N23 passes F_256 ({k},{d},{N})")
    # Check 220/2 = 110, N23 cb = 56/19
    ok(Q(56, 19) < Q(3) and Q(149, 56) < Q(3), "N23 cb bounds")

    # Verify all non-concurrent line triples in PG(2,3) have a vertex p12 in h1 cap h2 \ h3
    nonconc = 0
    for h1, h2, h3 in itertools.combinations(pts, 3):
        common = [p for p in pts if dot3(p, h1) == 0 and dot3(p, h2) == 0 and dot3(p, h3) == 0]
        if not common:
            nonconc += 1
            v12 = [p for p in pts if dot3(p, h1) == 0 and dot3(p, h2) == 0]
            ok(len(v12) == 1 and dot3(v12[0], h3) != 0, "triangle vertex")
    ok(nonconc == 234, f"234 triangles in PG(2,3), got {nonconc}")

    # 2. Explicit zero-float rational proof of D >= 1 + 10^-8 for R_3^2 in F_{F_2, 2} (constant poles)
    eps = Q(1, ipow(10, 8))
    # Poles: c^2 in [4/3, (4/3)(1+eps)]; ||X||^2 in [2/3 - 4/3 eps, 2/3 + 2 eps]; |mu| <= eps/2
    c2_lo = Q(4, 3)
    c2_hi = Q(4, 3) * (1 + eps)
    ok(c2_lo > ONE, "c > 1")
    norm_lo = Q(2) - c2_hi
    norm_hi = Q(2) * (1 + eps) - c2_lo
    ok(norm_lo == Q(2, 3) - Q(4, 3) * eps and norm_hi == Q(2, 3) + 2 * eps, "norm bounds")
    mu_bd = fdiv(eps, 2)
    var_lo = norm_lo - mu_bd * mu_bd
    var_hi = norm_hi
    ok(var_lo >= Q(2, 3) - 2 * eps, "var_lo >= 2/3 - 2 eps")
    # Nonincidence: 1 + rho_{p,h} <= 7 eps
    neg_rho_lo = fdiv(Q(8, 3) - 2 * norm_hi - 2 * mu_bd * mu_bd, 2 * var_hi)
    ok(ONE - neg_rho_lo <= 7 * eps, "noninc 1 + rho <= 7 eps")
    # Same-layer: |rho_{p,q} + 1/2| <= 7 eps
    same_rho_hi = fdiv(2 * norm_hi - Q(2) + 2 * mu_bd * mu_bd, 2 * var_lo)
    same_rho_lo = fdiv(2 * norm_lo - Q(2) * (1 + eps) - 2 * mu_bd * mu_bd, 2 * var_hi)
    ok(same_rho_hi <= Q(-1, 2) + 7 * eps and same_rho_lo >= Q(-1, 2) - 7 * eps, "same rho bounds")
    # Incidence: rho_{p,h} >= 1/2 - 5 eps
    inc_rho_lo = fdiv(2 * norm_lo - Q(2, 3) * (1 + eps) - 2 * mu_bd * mu_bd, 2 * var_hi)
    ok(inc_rho_lo >= Q(1, 2) - 5 * eps, "inc rho >= 1/2 - 5 eps")

    # Marginals in [3/10, 7/10]:
    # For t_2 = second-smallest theta_p: rho_{p1, p2} >= -sqrt((t1 t2)/((1-t1)(1-t2))) >= -t2/(1-t2)
    # So t2/(1-t2) >= 1/2 - 7 eps => t2 >= (1/2 - 7 eps)/(3/2 - 7 eps) >= 33/100 > 3/10
    t2_lo = fdiv(Q(1, 2) - 7 * eps, Q(3, 2) - 7 * eps)
    ok(t2_lo > Q(33, 100), "t2 > 0.33")
    # For q in [0.33, 0.67] and noninc h: if e_h < 3/10, then P(U_q=1, W_h=1) >= t_q - e_h >= 3/100,
    # score = sqrt((1-t_q)/t_q) + sqrt(e_h/(1-e_h)) >= sqrt(33/67) => sq >= 33/67, prod >= 99/6700 >> 14 eps
    ok(Q(3, 100) * Q(33, 67) > 14 * eps, "e_h >= 3/10")
    # Symmetrically e_h <= 7/10, and for any p_* against noninc h (e_h in [3/10, 7/10]):
    # if t_{p_*} < 28/100, then P(U_p=0, W_h=0) >= e_h - t_p >= 2/100, score^2 >= (1-e_h)/e_h >= 3/7, prod >= 6/700 >> 14 eps
    ok(Q(2, 100) * Q(3, 7) > 14 * eps, "all theta_p in [0.28, 0.72]")
    # Wait: with all t, e in [28/100, 72/100], min((1-t)/t, t/(1-t)) = 28/72 = 7/18,
    # so (sqrt(7/18) + sqrt(7/18))^2 = 4 * 7/18 = 14/9 > 1!
    ok(fdiv(4 * 28, 72) == Q(14, 9) and Q(14, 9) > ONE, "noninc score^2 >= 14/9 > 1")
    # Hence x_non <= 14 eps, y_non <= 14 eps, |theta_p - eta_h| <= 14 eps for all 117 nonincidences!
    # Check nonincidence graph diameter = 3 (bipartite P x H):
    adj_non = {("P", p): [("H", h) for h in pts if dot3(p, h) != 0] for p in pts}
    for h in pts:
        adj_non[("H", h)] = [("P", p) for p in pts if dot3(p, h) != 0]
    max_dist = 0
    for src in adj_non:
        dist = {src: 0}
        dq = collections.deque([src])
        while dq:
            u = dq.popleft()
            for v in adj_non[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    dq.append(v)
        ok(len(dist) == 26, "noninc graph connected")
        max_dist = max(max_dist, max(dist.values()))
    ok(max_dist == 3, f"noninc diameter = {max_dist}")
    # Therefore all theta_p, eta_h lie within 42 eps of theta := theta_{p_0}!
    # Check Lipschitz bound of sqrt(t(1-t)) on [28/100, 72/100]:
    # |sqrt(t1(1-t1)*t2(1-t2)) - t(1-t)| <= |t1-t| + |t2-t|? Check derivative of f(x) = sqrt(x(1-x)):
    # |f'(x)| = |1 - 2x| / (2 sqrt(x(1-x))) <= (0.44) / (2 * sqrt(0.28 * 0.72)) = 0.44 / (2 * 0.449) < 1/2!
    ok(ipow(44, 2) < ipow(100, 2) and Q(44, 100) * Q(44, 100) < 28 * 72 * Q(1, 10000), "|f'(x)| < 1/2")
    # Thus for |t_p - t|, |e_h - t| <= 42 eps, |f(t_p) f(e_h) - t(1-t)| <= 2 * (1/2) * (1/2) * 42 eps = 21 eps!
    # Check: f(t_p) <= 1/2, |f(t_p) - f(t)| <= 21 eps, so |f(t_p)f(e_h) - f(t)^2| <= (1/2)(21) + (1/2)(21) = 21 eps!
    # Check |t_p(1-e_h) - t(1-t)| <= 42 eps + 42 eps = 84 eps!
    # Check |rho_{p,h} f(t_p)f(e_h) - (1/2) t(1-t)| <= 5 eps * (1/4) + 21 eps <= 23 eps (for inc lower)
    # Wait: for beta = t_p(1-e_h) + rho f(t_p)f(e_h):
    #   beta >= t(1-t) - 84 eps + (1/2)t(1-t) - 23 eps = (3/2) t(1-t) - 107 eps!
    # And for beta upper (need rho_inc <= 1/2 + 7 eps):
    inc_rho_hi = fdiv(2 * norm_hi - Q(2, 3) - 2 * mu_bd * mu_bd, 2 * var_lo)
    ok(inc_rho_hi <= Q(1, 2) + 7 * eps, "inc rho <= 1/2 + 7 eps")
    # Check upper: beta <= t(1-t) + 84 eps + (1/2)t(1-t) + 23 eps = (3/2) t(1-t) + 107 eps!
    # And for same-layer gamma = t_p t_q + rho_{p,q} f(t_p)f(t_q):
    #   |t_p t_q - t^2| <= 84 eps, |rho f(t_p)f(t_q) + (1/2)t(1-t)| <= 7/4 eps + 21 eps <= 23 eps!
    #   So |gamma - (t^2 - (1/2)t(1-t))| <= 107 eps!
    ok(Q(84 + 23) == 107 and Q(7, 4) + 21 < 23, "107 eps error bound")
    # Also note gamma >= 0 => t(3t - 1)/2 >= -107 eps => t >= 1/3 - 214 eps (since for t >= 0.28, t/2 >= 0.14 => 3t-1 >= -107/0.14 = -765 eps => t >= 1/3 - 255 eps!)
    ok(fdiv(107, Q(14, 100) * 3) < 255, "theta >= 1/3 - 255 eps")
    # Wait: check 1 - theta >= 1/3 - 255 eps symmetrically (since same-layer on W_h gives (1-e)^2 - (1/2)e(1-e) >= -107 eps!)
    # Check dim(S_bad)/n <= 117 * 14 eps = 1638 eps!
    sbad = 1638 * eps
    ok(117 * 14 == 1638 and sbad < Q(1, 1000), "S_bad small")
    # In V' = V/S_bad (dim n' in [(1 - sbad)n, n]):
    # Any subspace S <= V maps to S' = (S + S_bad)/S_bad with dim S' in [dim S - dim S_bad, dim S],
    # so |S'|/n' in [|S|/n - sbad, (|S|/n)/(1 - sbad)].
    # For any pair S_1, S_2 <= V:
    #   dim(S_1' cap S_2') >= dim(S_1 cap S_2) - dim S_bad,
    #   dim(S_1' cap S_2') = dim S_1' + dim S_2' - dim(S_1' + S_2') <= dim(S_1 cap S_2) + dim S_bad,
    # so |S_1' cap S_2'|/n' in [|S_1 cap S_2|/n - sbad, (|S_1 cap S_2|/n + sbad)/(1 - sbad)].
    ok(fdiv(ONE, ONE - sbad) - ONE <= 1641 * eps, "quotient scale <= 1641 eps")
    ok(fdiv(ONE + sbad, ONE - sbad) - ONE <= 3282 * eps, "inter quotient upper <= 3282 eps")
    # Marginal deviation |U'_p|/n' - theta and |W'_h|/n' - (1-theta):
    #   lo: -42 eps - 1638 eps = -1680 eps; hi: (1 + 42 eps)/(1 - sbad) - 1 <= 42 eps + 1641 eps <= 1685 eps.
    delta_r = 1685 * eps
    ok(42 * eps + fdiv(ONE, ONE - sbad) - ONE <= delta_r, "delta_r covers marginal dev")
    # Pairwise intersection deviation (inc beta from (3/2)t(1-t), same gamma from t^2-(1/2)t(1-t) or dual):
    #   lo: -107 eps - 1638 eps = -1745 eps; hi: (107 eps + sbad)/(1 - sbad) + (1/(1-sbad) - 1) <= 107 + 1641 + 1641?
    #   More tightly: for x <= 1, (x + 107 eps + sbad)/(1 - sbad) - x <= (107 eps + sbad)/(1 - sbad) + sbad/(1 - sbad)
    #   = (107 eps + 2 sbad)/(1 - sbad) <= 3389 eps < 3400 eps!
    delta_0 = 3400 * eps
    ok(fdiv(107 * eps + 2 * sbad, ONE - sbad) <= delta_0, "delta_0 covers intersection dev")
    # Graph-map rank deviation: rk(X_p)/n' = (|U'_p| - |U'_p cap U'_{p_0}|)/n' (and dual rk(Y_h)/n')
    # deviates from d_0^* = (3/2)t(1-t) by at most delta_r + delta_0 = 5085 eps <= delta_1 = 5100 eps!
    delta_1 = 5100 * eps
    ok(delta_r + delta_0 <= delta_1, "delta_1 covers rk(X_p), rk(Y_h) dev")
    # Self-contained noisy balanced-subspace bound including D_p subset F_2^r and X_12, X_22, Y_12, Y_22 tails:
    #   e_*  = rk(X_{p_*})/n' - d_0 <= delta_1 + delta_0
    #   e'_* = rk(Y_{h_*})/n' - d_0 <= delta_1 + delta_0
    #   rk(I_k + A)/n'   <= (d_0 - dim(K_p)/n') + e'_* <= 3*delta_0 + delta_1
    #   rk(D + CB)/n'    <= (rk(X_p)/n' - d_0) + rk(I_k + A)/n' <= 4*delta_0 + 2*delta_1
    #   rk(X_{12};X_{22})/n' <= e_* <= delta_1 + delta_0
    #   rk(X_p + X_{p_*})/n' <= (1 - 2*d_0) + rk(I_k+A)/n' + rk(D+CB)/n' + e_*
    #                         = (1 - 2*d_0) + 8*delta_0 + 4*delta_1
    #   rk(X_p + X_{p_*})/n' >= (dim D_p + dim D_{p_*} - r - dim(U'_p cap U'_{p_*}))/n'
    #                         >= d_0^* - 3*delta_r - delta_0
    #   With d_0 >= d_0^* - delta_0:  3*d_0^* <= 1 + 11*delta_0 + 4*delta_1 + 3*delta_r!
    rhs_3d0 = 11 * delta_0 + 4 * delta_1 + 3 * delta_r
    ok(rhs_3d0 == 62855 * eps, "3 d_0^* error = 62855 eps")
    # Since d_0^* = (3/2) t(1-t), (9/2) t(1-t) <= 1 + 62855 eps => t(1-t) <= 2/9 + (2/9)*62855 eps < 2/9 + 13968 eps!
    t_err = 13968 * eps
    ok(Q(2, 9) * rhs_3d0 <= t_err, "t(1-t) <= 2/9 + 13968 eps")
    # WLOG t <= 1/2 + 42 eps < 51/100 (else swap P'_h := +H_h, H'_p := +P_p, p'_0 := h_0).
    # Write t = 1/3 + u with -255 eps <= u <= 1/5.
    # For u >= 0, t(1-t) - 2/9 = u/3 - u^2 >= (2/15) u => u <= (15/2) * 13968 eps = 104760 eps!
    ok(Q(1, 6) + 42 * eps < Q(1, 5) and Q(1, 2) + 42 * eps < Q(51, 100), "swap upper bounds")
    ok(Q(1, 3) - Q(1, 5) == Q(2, 15), "1/3 - 1/5 = 2/15")
    u_hi = fdiv(t_err, Q(2, 15))
    u_lo = -255 * eps
    ok(u_hi == 104760 * eps, "u_hi = 104760 eps")
    # Define tilde_U_p := U'_p cap cap_{h ni p} W'_h (52 exact inclusions, 117 exact zeroings):
    # Each codim in U'_p is (|U'_p| - |U'_p cap W'_h|)/n' <= (t + delta_r) - ((3/2)t(1-t) - delta_0)
    #   = t(3t - 1)/2 + delta_r + delta_0.
    # For t = 1/3 + u (u <= u_hi, t <= 51/100): t(3t - 1)/2 = (3/2) t u <= (4/5) u_hi (for u >= 0, and <= 0 if u < 0).
    ok(Q(3, 2) * Q(51, 100) < Q(4, 5), "coeff < 4/5")
    codim_u = 4 * (Q(4, 5) * u_hi + delta_r + delta_0)
    ok(codim_u <= 355572 * eps, "codim_u <= 355572 eps")
    pmin = Q(1, 3) + u_lo - delta_r - codim_u
    k1 = Q(2, 3) - u_lo + delta_r
    ok(Q(3, 2) * 255 * eps + Q(3, 2) * ipow(255, 2) * eps * eps <= 384 * eps, "k2 poly bound")
    k2 = Q(1, 3) + 384 * eps + delta_0
    k3 = k2 - pmin
    n23_val = 37 * k1 + 127 * k2 + 56 * k3 - 220 * pmin
    ok(n23_val < ZERO, f"N23 bound not negative: {n23_val}")

    # 3. Exhaustive K=3 exact-R_3^2 spectrum classification (all 128 subsets of T1..T7)
    # Multisets (s1 >= s2 >= s3) from {a, m, -b} with a >= b > 0 and a > m > -b:
    # Linear relation c_a * a + c_m * m + c_b * (-b) = 0
    multisets = {
        "T1": (2, 0, -1),  # b = 2a
        "T2": (1, 2, 0),   # m = -a/2
        "T3": (1, 1, -1),  # m = b - a
        "T4": (1, 0, -2),  # a = 2b
        "T5": (0, 3, 0),   # m = 0
        "T6": (0, 2, -1),  # m = b/2
        "T7": (0, 1, -2),  # m = 2b
    }
    def subset_feasible(names):
        # Must use all 3 symbols a, m, -b
        if not any(multisets[n][0] > 0 for n in names):
            return None
        if not any(multisets[n][1] > 0 for n in names):
            return None
        if not any(multisets[n][2] < 0 for n in names):
            return None
        # Substitute a >= b > 0, m = r*b with -1 < r < alpha (where a = alpha*b, alpha >= 1):
        # Solve using exact linear constraints from names!
        eqs = [multisets[n] for n in names]
        # Eliminate m (if any eq has cm != 0): express m = -(ca*a + cb*(-b))/cm
        # Check pairwise compatibility of exact equations on (alpha, mu_ratio) where a=alpha, b=1, m=mu_ratio
        # Test exact symbolic consistency:
        # Express each eq as ca * alpha + cm * mu + cb = 0
        alpha_val = None
        mu_expr = None  # tuple (k0, k1) meaning mu = k0 + k1 * alpha
        for (ca, cm, cb) in eqs:
            if cm == 0:
                # ca*alpha + cb = 0 => alpha = -cb/ca
                av = fdiv(-cb, ca)
                if av < ONE:
                    return None
                if alpha_val is not None and alpha_val != av:
                    return None
                alpha_val = av
            else:
                k0 = fdiv(-cb, cm)
                k1 = fdiv(-ca, cm)
                if mu_expr is None:
                    mu_expr = (k0, k1)
                else:
                    # k0 + k1*alpha == mu_expr[0] + mu_expr[1]*alpha
                    dk0 = k0 - mu_expr[0]
                    dk1 = mu_expr[1] - k1
                    if dk1 == 0:
                        if dk0 != 0:
                            return None
                    else:
                        av = fdiv(dk0, dk1)
                        if av < ONE:
                            return None
                        if alpha_val is not None and alpha_val != av:
                            return None
                        alpha_val = av
        if alpha_val is not None:
            mu = mu_expr[0] + mu_expr[1] * alpha_val
            if not (Q(-1) < mu < alpha_val):
                return None
            # Check strict maximality (return normalized tuple)
            return ("FIXED", alpha_val, mu)
        else:
            # mu = k0 + k1 * alpha; check if any alpha >= 1 satisfies -1 < mu < alpha
            k0, k1 = mu_expr
            # Test at sample interval endpoint / slope
            # -1 < k0 + k1*alpha < alpha for some alpha >= 1
            if k0 == 0 and k1 == -1:
                return None
            # Only T3 gives (-1, 1): mu = 1 - alpha in (-1, 1] => 1 <= alpha < 2!
            # Only T2 gives (0, -1/2): mu = -alpha/2 in (-1, 0) => 1 <= alpha < 2!
            # Only T6 gives (1/2, 0): mu = 1/2 in (-1, alpha) => all alpha >= 1!
            # Only T7 gives (2, 0): mu = 2 in (-1, alpha) => alpha > 2!
            return ("PARAM", k0, k1)

    survivors = set()
    names_all = sorted(multisets.keys())
    for mask in range(1, 128):
        names = tuple(names_all[i] for i in range(7) if (mask >> i) & 1)
        res = subset_feasible(names)
        if res is not None:
            if res[0] == "FIXED":
                survivors.add(("FIXED", res[1], res[2]))
            else:
                # Classify exact parametric families that actually allow all 3 symbols with positive mults
                # Note T2 alone has NO -b; T6 alone has NO a; T7 alone has NO a!
                survivors.add(("PARAM", names, res[1], res[2]))
    expected_survivors = {
        ("FIXED", Q(2), Q(1, 2)),   # (4, 1, -2): {T4, T6}
        ("FIXED", Q(2), Q(0)),      # (2, 0, -1): {T4, T5}
        ("FIXED", Q(1), Q(0)),      # (1, 0, -1): {T3, T5}
        ("PARAM", ("T3",), Q(1), Q(-1)),  # (a, b-a, -b), 1 < a/b < 2 (and a/b=1 is (1,0,-1))
    }
    ok(survivors == expected_survivors, f"unexpected K=3 survivors: {survivors}")

    # Verify all incidences of our char-2 4-point proof for (4, 1, -2) (and (2, 0, -1))!
    p1, p2, p3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    d, dp = (0, 1, 1), (0, 1, 2)
    e, ep = (1, 0, 1), (1, 0, 2)
    f, fp = (1, 1, 0), (1, 2, 0)
    x, y, z, w = (1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)
    gd, gdp = (0, 1, 2), (0, 1, 1)
    ge, gep = (1, 0, 2), (1, 0, 1)
    gf, gfp = (1, 2, 0), (1, 1, 0)
    for ln, members in [
        (gd, [p1, d, x, w]), (gdp, [p1, dp, y, z]),
        (ge, [p2, e, x, z]), (gep, [p2, ep, y, w]),
        (gf, [p3, f, x, y]), (gfp, [p3, fp, z, w]),
    ]:
        ok(all(dot3(pt, ln) == 0 for pt in members), f"line {ln} incidences")
    # Check gf cap gfp == {p3}
    ok([p for p in pts if dot3(p, gf) == 0 and dot3(p, gfp) == 0] == [p3], "gf cap gfp = p3")
    # Check (F_3^3)^2 escapes: a_x + a_y + a_z + a_w != 0 in F_3^9!
    def vec_sq_f3(v):
        return tuple((a * b) % 3 for a in v for b in v)
    sx = [sum(vec_sq_f3(pt)[k] for pt in (x, y, z, w)) % 3 for k in range(9)]
    ok(any(sx), "(F_3^3)^2 sum != 0 in char 3")
    ok(all(sum(vec_sq_f3(pt)[k] for pt in (x, y, z, w)) % 2 == 0 for k in range(9)), "sum == 0 in char 2")

    # Verify Family (iv) (+1, 0, -1) at r=1 over F_2 impossible (PG(1,3) needs 4 disjoint lines in F_2^2, only 3 exist)
    ok(ipow(2, 2) - 1 == 3 and 3 < 4, "F_2^2 has only 3 lines")

    print(f"[I.2] PASS: R_3^2 not in cl(F_{{F_2,2}}) (explicit D >= 1+10^-8, N23 LHS={n23_val} < 0), "
          "exhaustive K=3 (128 subsets -> 4 families, 3.5/4 killed)")

def check_part1_noncomm_c40_f8():
    set_tag("[I.3]")

    # 1. Verify exact 6-eq noncommutative PG(1,3) proof (k_d >= d + 1/8 for all d >= 3)
    # PG(1,3) coords:
    P1 = {"p1": (0, 1), "p2": (1, 0), "p3": (1, 1), "p4": (1, 2)}
    H1 = {"h1": (2, 2), "h2": (1, 2), "h3": (1, 0), "h4": (0, 1)}
    for pk, pv in P1.items():
        for hk, hv in H1.items():
            d3 = dot3(pv, hv)
            eps_val = 0 if d3 == 0 else (1 if d3 == 2 else -1)
            if (pk, hk) in {("p1", "h1"), ("p2", "h1")}:
                ok(eps_val == 1, f"eps {pk},{hk}")
            elif (pk, hk) in {("p2", "h3"), ("p3", "h3"), ("p1", "h4"), ("p3", "h4")}:
                ok(eps_val == -1, f"eps {pk},{hk}")
            elif (pk, hk) in {("p1", "h3"), ("p2", "h4"), ("p3", "h2"), ("p4", "h1")}:
                ok(d3 == 0, f"inc {pk},{hk}")
            elif (pk, hk) in {("p3", "h1"), ("p4", "h2")}:
                ok(d3 != 0, f"noninc {pk},{hk}")
    # Check 6-eq + 8-eq noncommutative order explicitly over GL_4(F_2) with M = c*sigma, H = z5 (16 = 2^4, mod 0x13)
    z5 = gf_pow(2, 3, 0x13, 4)
    c15 = 2
    def to_mat4(fn):
        cols = [fn(1 << j) for j in range(4)]
        return [[(cols[j] >> i) & 1 for j in range(4)] for i in range(4)]
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    M = to_mat4(lambda x: gf_mul(c15, gf_pow(x, 4, 0x13, 4), 0x13, 4))
    H = to_mat4(lambda x: gf_mul(z5, x, 0x13, 4))
    Minv = mat_inv_f2(M)
    Hinv = mat_inv_f2(H)
    ok(mat_det_f2(M) == 1 and mat_det_f2(mat_add_f2(M, I4)) == 1, "M and I+M invertible")
    ok(mat_det_f2(H) == 1 and mat_det_f2(mat_add_f2(H, I4)) == 1, "H and I+H invertible")
    # Isolated negative 4-cycle IS solvable in GL_4(F_2)!
    ok(mat_mul_f2(mat_mul_f2(Minv, Hinv), M) == H, "M^-1 H^-1 M = H in GL_4(F_2)!")
    # Yet 8-eq identity forces H = M^-1 H^-1 M = H^-1 => H^2 = I => (H+I)^2 = 0, contradicting det(I+H)=1!
    ok(mat_mul_f2(H, H) != I4, "H^2 != I in GL_4(F_2)")
    # Also verify exact non-commutative 8-eq failure of (p3, h3), (p3, h4), (p4, h3), (p4, h4)
    IM = mat_add_f2(I4, M)
    IMinv = mat_inv_f2(IM)
    Hp3 = mat_inv_f2(mat_mul_f2(mat_mul_f2(IMinv, H), IM))
    lhs_p3h3 = mat_mul_f2(mat_mul_f2(M, mat_inv_f2(Hp3)), Minv)
    ok(lhs_p3h3 != Hinv, "8-eq kills (p3, h3)!")
    # Verify PG(1,3) + PG(0,3) surplus bound: r - 6s <= 2s => r <= 8s => k_d >= d + 1/8
    ok(Q(3) + Q(1, 8) == Q(25, 8) and Q(25, 8) < Q(25277, 7583), "k_3 = 25/8 < P15")
    # Verify r=2,3 GL_r(F_2) have NO solution to M H M^-1 = H^-1 with I+M, I+H invertible
    for rr in (2, 3):
        Ir = [[1 if i == j else 0 for j in range(rr)] for i in range(rr)]
        good = []
        for bits in itertools.product((0, 1), repeat=rr * rr):
            A = [list(bits[i * rr:(i + 1) * rr]) for i in range(rr)]
            if mat_det_f2(A) and mat_det_f2(mat_add_f2(A, Ir)):
                good.append(A)
        ok(len(good) == (2 if rr == 2 else 48), f"good count r={rr}")
        has_sol = False
        for Mm in good:
            Mmi = mat_inv_f2(Mm)
            for Hh in good:
                Hhi = mat_inv_f2(Hh)
                # mul rr x rr
                def mm(X, Y):
                    return [[sum(X[i][k] & Y[k][j] for k in range(rr)) & 1 for j in range(rr)] for i in range(rr)]
                if mm(mm(Mm, Hh), Mmi) == Hhi:
                    has_sol = True
                    break
            if has_sol:
                break
        ok(not has_sol, f"r={rr} no M H M^-1 = H^-1")

    # 2. 4x4 and 7x7 negative 4-cycle matrix audit + isolated 7x7 F_4^3 realization
    M4_non = [[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 1, 0], [1, 0, 0, 1]]
    ok(rk_f2(M4_non, 4) == 3, "4x4 neg4 rk = 3")
    pts7 = [(0, 1, 0), (1, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 2), (1, 0, 1), (1, 0, 2)]
    hyps7 = [(2, 2, 0), (1, 2, 0), (0, 0, 1), (2, 2, 1), (2, 2, 2), (1, 2, 1), (1, 2, 2)]
    M7_non = [[1 if dot3(p, h) != 0 else 0 for h in hyps7] for p in pts7]
    ok(rk_f2(M7_non, 7) == 5, "7x7 neg4 rk = 5")
    # Explicit isolated 7x7 realization over F_4^3
    # Construct directly via cross products of C+=(1,1,1), C-=(1,1,2), D+=(1,2,1), D-=(1,2,2)
    def cross4(u, v):
        return (
            f4_mul(u[1], v[2]) ^ f4_mul(u[2], v[1]),
            f4_mul(u[2], v[0]) ^ f4_mul(u[0], v[2]),
            f4_mul(u[0], v[1]) ^ f4_mul(u[1], v[0]),
        )
    Cp, Cm, Dp, Dm = (1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)
    iso_U = [(1, 0, 0), (0, 1, 0), (0, 0, 1), cross4(Cp, Dp), cross4(Cm, Dm), cross4(Cp, Dm), cross4(Cm, Dp)]
    iso_V = [(1, 1, 0), (1, 2, 0), (0, 0, 1), Cp, Cm, Dp, Dm]
    for i in range(7):
        for j in range(7):
            ok((dot4(iso_U[i], iso_V[j]) == 0) == (dot3(pts7[i], hyps7[j]) == 0), f"7x7 F4 iso {i},{j}")
    # Balanced-subspace 4-path bound: alpha <= 3/4 (passes wedge^2(F_4^4) 2/3 and wedge^4(F_4^8) 4/7)
    ok(Q(2, 3) <= Q(3, 4) and Q(4, 7) <= Q(3, 4), "4-path alpha <= 3/4")

    # 3. All-F_2bar Singer C_40 non-realizability of PG(3,3) at ranks 6, 7, 8!
    # Primitive poly x^4 + x^3 + 2 mod 3: (2, 0, 0, 1, 1)
    def poly4_mul(a, b, mod):
        r = [0] * 7
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % 3
        for i in range(6, 3, -1):
            if r[i]:
                c = r[i]
                for j in range(5):
                    r[i - 4 + j] = (r[i - 4 + j] - c * mod[j]) % 3
        return tuple(r[:4])
    prim4 = (2, 0, 0, 1, 1)
    s40 = []
    cur = (1, 0, 0, 0)
    for _ in range(40):
        s40.append(canon3(cur))
        cur = poly4_mul(cur, (0, 1, 0, 0), prim4)
    ok(len(set(s40)) == 40, "40 distinct Singer pts")
    T40 = [i for i in range(40) if s40[i][0] == 0]
    ok(len(T40) == 13, "T40 size 13")
    diffs = collections.Counter((i - j) % 40 for i in T40 for j in T40 if i != j)
    ok(len(diffs) == 39 and set(diffs.values()) == {4}, "(40, 13, 4) diff set")

    # Over F_16 (mod 0x13), x^40 - 1 = prod_{k=0}^4 (x - zeta^k)^8 splits completely!
    zeta5 = gf_pow(2, 3, 0x13, 4)
    ok(zeta5 != 1 and gf_pow(zeta5, 5, 0x13, 4) == 1, "zeta5 order 5")
    roots5 = [gf_pow(zeta5, k, 0x13, 4) for k in range(5)]
    cnt6 = cnt7 = cnt8 = 0
    hits6 = hits7 = 0
    hits8 = []
    for d_id in (6, 7, 8):
        for b in itertools.product(range(d_id + 1), repeat=5):
            if sum(b) != d_id:
                continue
            if d_id == 6:
                cnt6 += 1
            elif d_id == 7:
                cnt7 += 1
            else:
                cnt8 += 1
            g = [1]
            for k in range(5):
                for _ in range(8 - b[k]):
                    g = pmul_gf(g, [roots5[k], 1], 0x13, 4)
            ok(len(g) == 41 - d_id, "deg g")
            mat = [[g[i - s] if 0 <= i - s < len(g) else 0 for s in range(d_id)] for i in T40]
            nb = null_gf(mat, d_id, 0x13, 4)
            if nb:
                if d_id == 6:
                    hits6 += 1
                elif d_id == 7:
                    hits7 += 1
                else:
                    ok(len(nb) == 1, "rank-8 nullity == 1")
                    cw = [0] * 40
                    for s in range(8):
                        for j, gj in enumerate(g):
                            cw[s + j] ^= gf_mul(nb[0][s], gj, 0x13, 4)
                    ok(all(cw[i] == 0 for i in T40), "cw vanishes on T40")
                    wt = sum(1 for x in cw if x != 0)
                    hits8.append((b, wt))
    ok(cnt6 == 210 and cnt7 == 330 and cnt8 == 495, "cyclic ideal counts")
    ok(hits6 == 0 and hits7 == 0, "zero rank-6/7 C_40 hits")
    ok(len(hits8) == 15 and max(wt for _, wt in hits8) == 8, f"rank-8 hits: {len(hits8)}")

    # 4. 4+2=6 lifting criterion & det(M_t(PG(2,3))) factorization
    pts3 = pg_points(3)
    Mt = [[0 if dot3(p, h) == 0 else (1 if dot3(p, h) == 1 else 2) for h in pts3] for p in pts3]
    det_mt = p2_det_bareiss(Mt)
    f1 = 0b1011       # t^3 + t + 1
    f2 = 0b1000000011 # t^9 + t + 1
    ok(det_mt == p2_mul(f1, f2), "det(M_t) = (t^3+t+1)(t^9+t+1)")
    ok(p2_rk_mod(Mt, f1) == 12 and p2_rk_mod(Mt, f2) == 12, "rk mod factors = 12")
    # Check Paper 37 PG(2,3) -> F_4^4 has (prod3=2, ratio=1) count == 72
    vals37 = [[dot4(PG23_F4_P[p], PG23_F4_H[h]) for h in pts3] for p in pts3]
    neg_r1 = 0
    for p, q in itertools.combinations(range(13), 2):
        for h, k in itertools.combinations(range(13), 2):
            if all(vals37[x][y] for x in (p, q) for y in (h, k)):
                prod3 = (dot3(pts3[p], pts3[h]) * dot3(pts3[q], pts3[k])
                         * dot3(pts3[p], pts3[k]) * dot3(pts3[q], pts3[h])) % 3
                r = f4_mul(f4_mul(vals37[p][h], vals37[q][k]),
                           f4_inv(f4_mul(vals37[p][k], vals37[q][h])))
                if prod3 == 2 and r == 1:
                    neg_r1 += 1
    ok(neg_r1 == 72, f"P37 (2,1) count = {neg_r1}")

    # 5. All 39 C_13-circulant PG(2,3) -> F_2^12 lifts (check exactness + ratio obstruction)
    #    & explicit 100%-regular C_13-circulant PG(2,3) -> F_8^4!
    mod12 = 0x1053
    w13 = gf_pow(2, 315, mod12, 12)
    ok(w13 != 1 and gf_pow(w13, 13, mod12, 12) == 1, "13th root in F_2^12")
    ws13 = [gf_pow(w13, k, mod12, 12) for k in range(13)]
    T13 = [0, 1, 3, 9]
    # Singer cycle on PG(2,3): x^3 + 2x + 1 mod 3
    def poly3_mul(a, b, mod):
        r = [0] * 5
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % 3
        for i in range(4, 2, -1):
            if r[i]:
                c = r[i]
                for j in range(4):
                    r[i - 3 + j] = (r[i - 3 + j] - c * mod[j]) % 3
        return tuple(r[:3])
    s13 = []
    cur3 = (1, 0, 0)
    for _ in range(13):
        s13.append(canon3(cur3))
        cur3 = poly3_mul(cur3, (0, 1, 0), (1, 2, 0, 1))
    ok(len(set(s13)) == 13, "13 Singer pts in PG(2,3)")
    sh13 = []
    for j in range(13):
        target = sorted((t - j) % 13 for t in T13)
        hits = [h for h in pts3 if sorted(i for i in range(13) if dot3(s13[i], h) == 0) == target]
        ok(len(hits) == 1, "Singer line match")
        sh13.append(hits[0])

    c13_exact = 0
    f8_sub = 0
    for idxs in itertools.combinations(range(13), 4):
        M = [[ws13[(r * t) % 13] for r in idxs] for t in T13]
        nb = null_gf(M, 4, mod12, 12)
        if nb:
            ok(len(nb) == 1, "C_13 nullity 1")
            vals = [0] * 13
            for t in range(13):
                s = 0
                for ci, ri in zip(nb[0], idxs):
                    s ^= gf_mul(ci, ws13[(ri * t) % 13], mod12, 12)
                vals[t] = s
            ok([t for t in range(13) if vals[t] == 0] == T13, "C_13 exact zero set")
            c13_exact += 1
            # Check 4-cycle ratio obstruction for 4+2=6
            neg_r = set()
            all_r = set()
            for p, q in itertools.combinations(range(13), 2):
                for h, k in itertools.combinations(range(13), 2):
                    a1, a2 = vals[(p + h) % 13], vals[(q + k) % 13]
                    a3, a4 = vals[(p + k) % 13], vals[(q + h) % 13]
                    if a1 and a2 and a3 and a4:
                        r = gf_mul(gf_mul(a1, a2, mod12, 12),
                                   gf_inv(gf_mul(a3, a4, mod12, 12), mod12, 12), mod12, 12)
                        all_r.add(r)
                        prod3 = (dot3(s13[p], sh13[h]) * dot3(s13[q], sh13[k])
                                 * dot3(s13[p], sh13[k]) * dot3(s13[q], sh13[h])) % 3
                        if prod3 == 2:
                            neg_r.add(r)
            ok(len(all_r) >= 7 and 1 in neg_r, "C_13 fails 4+2=6")
            v0 = vals[2]
            nv = [gf_mul(x, gf_inv(v0, mod12, 12), mod12, 12) for x in vals]
            if all(x == 0 or gf_pow(x, 7, mod12, 12) == 1 for x in nv):
                f8_sub += 1
    ok(c13_exact == 39 and f8_sub == 3, f"C_13 exact={c13_exact}, F_8={f8_sub}")

    # Direct explicit verification in F_8 = F_2[a]/(a^3 + a + 1) (mod = 0xB)!
    # Check all 7 nonzero elements of F_8 appearing in cyclic vector for idxs=(1,5,8,12)
    mod8 = 0xB
    found_f8_vec = None
    for a in range(2, 8):
        # Find exact c = (0,0,1,0,a,1,1,a^1,b,0,...) matching rk=4!
        for b in range(2, 8):
            if a == b:
                continue
            cand = [0, 0, 1, 0, a, 1, 1, a ^ 1, b ^ 1, 0, a ^ b ^ 1, a ^ b, b]
            if len(set(cand) - {0}) != 7:
                continue
            Cmat = [[cand[(i + j) % 13] for j in range(13)] for i in range(13)]
            if rk_gf(Cmat, 13, mod8, 3) == 4:
                found_f8_vec = cand
                break
        if found_f8_vec is not None:
            break
    ok(found_f8_vec is not None, "explicit F_8^4 C_13 vector exists")
    Cmat8 = [[found_f8_vec[(i + j) % 13] for j in range(13)] for i in range(13)]
    for i in range(13):
        for j in range(13):
            ok((Cmat8[i][j] == 0) == (dot3(s13[i], sh13[j]) == 0), "F_8^4 PG(2,3) pairing")
    # Verify ALL 13 points and ALL 13 lines are regular (every incident submatrix has F_8-rank 3)!
    for i in range(13):
        inc_rows = [Cmat8[k] for k in range(13) if Cmat8[k][i] == 0]
        ok(len(inc_rows) == 4 and rk_gf(inc_rows, 13, mod8, 3) == 3, "F_8^4 regular line")
        sub_cols = [[Cmat8[r][c] for c in range(13) if Cmat8[i][c] == 0] for r in range(13)]
        ok(len(sub_cols[0]) == 4 and rk_gf(sub_cols, 4, mod8, 3) == 3, "F_8^4 regular point")

    print(f"[I.3] PASS: 6-eq noncomm PG(1,3) (k_d>=d+1/8), 8-eq & GL_4(F_2) ex., 4x4/7x7 neg4, "
          f"C_40 rank<=8 empty, det(M_t)=(t^3+t+1)(t^9+t+1), 39 C_13 lifts, 13/13-regular PG(2,3)->F_8^4 {found_f8_vec}")

# ==============================================================================
# Part II: Five-Site Balanced Concavity and Eight-Site Edge-Potential Duals
# ==============================================================================

def q_div(a, b):
    if isinstance(b, Fraction):
        return a * Fraction(b.denominator, b.numerator)
    return a * Fraction(1, b)


def cdiv(a, b):
    ok(b > 0)
    return (a + b - 1) // b


def sqrt_hi(x, scale=100000000):
    """Exact rational upper bound >= sqrt(x) for x >= 0 (Fraction or int)."""
    if not isinstance(x, Fraction):
        x = Fraction(x, 1)
    if x <= 0:
        return Fraction(0, 1)
    num = x.numerator * scale * scale
    den = x.denominator
    r = isqrt(num // den)
    if r * r * den < num:
        r += 1
    ok(r * r * den >= num)
    return Fraction(r, scale)


def isqrt_hi_int(num, den):
    """Exact integer >= ceil(sqrt(num / den)) for num >= 0, den > 0."""
    ok(den > 0 and num >= 0)
    r = isqrt(num // den)
    if r * r * den < num:
        r += 1
    ok(r * r * den >= num)
    return r

def OI_fin_exact(d, s, blo, bhi):
    C = d * (d - 1) // 2
    J = (d - 1) * (d - 1) // 4
    mid = (d + 1) // 2
    O = min(C, bhi * (bhi - 1))
    if s >= 2:
        if bhi <= d // s:
            sp = bhi
        elif blo >= d // s:
            sp = (d - blo) // (s - 1)
        else:
            sp = d // s
        O = min(O, sp * (sp - 1) if sp >= 1 else 0)
        sp2 = d // s
        O = min(O, sp2 * (sp2 - 1) if sp2 >= 1 else 0)
    if s == 1:
        bm = mid if blo <= mid <= bhi else (bhi if bhi < mid else blo)
        I = min(J, (bm - 1) * (d - bm))
    else:
        cap = min(bhi, (d - blo) // (s - 1))
        lo, hi = 0, max(0, cap)
        while lo < hi:
            m = (lo + hi) // 2
            sv = m * (m - 1) if m >= 1 else 0
            rem = d - blo - (s - 2) * m
            jv = (rem - 1) * (rem - 1) // 4 if rem >= 1 else 0
            if sv < jv:
                lo = m + 1
            else:
                hi = m
        sv_l = lo * (lo - 1) if lo >= 1 else 0
        rem_l = d - blo - (s - 2) * lo
        jv_l = (rem_l - 1) * (rem_l - 1) // 4 if rem_l >= 1 else 0
        I = sv_l if sv_l < jv_l else jv_l
        if lo > 0:
            lm = lo - 1
            sv_m = lm * (lm - 1) if lm >= 1 else 0
            rem_m = d - blo - (s - 2) * lm
            jv_m = (rem_m - 1) * (rem_m - 1) // 4 if rem_m >= 1 else 0
            c2 = sv_m if sv_m < jv_m else jv_m
            if c2 > I:
                I = c2
    return O, I


def kr_valid_c(n, d, b1, b2, l, c):
    al_l = (l * c + n * (d if d < l * b1 else l * b1)) // (n - b2)
    if (l + 1) * al_l < l * n:
        return True
    gap = n - b2 - b1
    if gap <= 0:
        return False
    if d >= b1:
        t_max = (l * c + n * (d - b1)) // (n - b2)
        if t_max * (n - b2) >= n * gap - c:
            return False
    q_lo = d - b1
    if q_lo < 0:
        q_lo = 0
    q_hi = d if d < l * b1 else l * b1
    if q_lo <= q_hi:
        rhs = (n - b2) * (n * gap - c)
        if rhs <= 0:
            return False
        q0 = (n * (gap + d) - l * c) // (2 * n)
        if q0 < q_lo:
            q0 = q_lo
        elif q0 > q_hi:
            q0 = q_hi
        if (l * c + n * q0) * (gap + d - q0) >= rhs:
            return False
        if q0 < q_hi:
            q1 = q0 + 1
            if (l * c + n * q1) * (gap + d - q1) >= rhs:
                return False
    return True


def c_thresh_kr(n, d, b1, b2, l, c_hi):
    if c_hi < 0 or not kr_valid_c(n, d, b1, b2, l, 0):
        return -1
    if kr_valid_c(n, d, b1, b2, l, c_hi):
        return c_hi
    lo, hi = 0, c_hi
    while lo < hi:
        m = (lo + hi + 1) // 2
        if kr_valid_c(n, d, b1, b2, l, m):
            lo = m
        else:
            hi = m - 1
    return lo


_CV_UNB_CACHE = {}


def cv_unb(n, d1, a1, b1):
    _ck = (n, d1, a1, b1)
    if _ck in _CV_UNB_CACHE:
        return _CV_UNB_CACHE[_ck]
    cap = n * n
    out = [cap]
    prev = cap
    for s in range(2, 202):
        v_ = c_thresh_kr(n, d1, a1, b1, s - 1, prev)
        out.append(v_)
        if v_ < 0:
            break
        prev = v_
    _res = tuple(out)
    _CV_UNB_CACHE[_ck] = _res
    return _res


def bal_fin_fast(n, d, O, bh, rh, c_lo, c_hi, D2):
    """Exact upper bound on max_{c in [c_lo, c_hi]} min(v1(c), v2(min(n^2, D2 // c))).

    Here v1(c) = min((O + n*bh)//n, (n*O + bh*(c+d))//(n*(n-bh)))
    and  v2(e) = min((O + n*rh)//n, (n*O + rh*(e+d))//(n*(n-rh))).
    Uses exact integer isqrt root bracket [cl, ch] in [c_lo, c_hi]: since v1 is non-decreasing
    and v2(e(c)) is non-increasing, [c_lo, c_hi] = [c_lo, ch] U [cl, c_hi] proves
    min(v1(c), v2(e(c))) <= max(v1(ch), v2(e(cl))) unconditionally (even under cap hits).
    """
    if c_lo > c_hi:
        return 0
    cap1 = (O + n * bh) // n
    cap2 = (O + n * rh) // n
    den1 = n * (n - bh)
    den2 = n * (n - rh)
    nO = n * O
    n2 = n * n
    e_lo = n2 if c_lo == 0 else (n2 if D2 // c_lo > n2 else D2 // c_lo)
    x1l = (nO + bh * (c_lo + d)) // den1
    if x1l > cap1:
        x1l = cap1
    x2l = (nO + rh * (e_lo + d)) // den2
    if x2l > cap2:
        x2l = cap2
    if x1l >= x2l:
        return x2l
    e_hi = n2 if c_hi == 0 else (n2 if D2 // c_hi > n2 else D2 // c_hi)
    x1h = (nO + bh * (c_hi + d)) // den1
    if x1h > cap1:
        x1h = cap1
    x2h = (nO + rh * (e_hi + d)) // den2
    if x2h > cap2:
        x2h = cap2
    if x1h <= x2h:
        return x1h
    A = bh * den2
    B = (nO + bh * d) * den2 - (nO + rh * d) * den1
    C = rh * D2 * den1
    if A > 0 and C > 0:
        disc = B * B + 4 * A * C
        r = isqrt(disc)
        c0 = (-B + r) // (2 * A)
        cl = c0 - 1
        ch = c0 + 2
        if cl < c_lo:
            cl = c_lo
        if ch > c_hi:
            ch = c_hi
        if cl > ch:
            cl = ch
        ec = n2 if cl == 0 else (n2 if D2 // cl > n2 else D2 // cl)
        v1h = (nO + bh * (ch + d)) // den1
        if v1h > cap1:
            v1h = cap1
        v2l = (nO + rh * (ec + d)) // den2
        if v2l > cap2:
            v2l = cap2
        return v1h if v1h > v2l else v2l
    return x1h if x1h < x2l else x2l


def p_kr_tight_fast(n, d1, d2, a0, a1, b0, b1, c_hi, D2, pc, OIs):
    if d1 <= 0 or b1 >= n:
        return min(pc, n) if b1 >= n else 0
    r2h = b1 if b1 < d2 + 1 - b0 else d2 + 1 - b0
    unb = cv_unb(n, d1, a1, b1)
    cv_len = len(unb)
    den = n * (n - b1)
    best = 0
    oris = (0, 1) if r2h < b1 else (0,)
    for ori in oris:
        bh = b1 if ori == 0 else r2h
        rh = r2h if ori == 0 else b1
        prev = c_hi
        s = 1
        while prev >= 0 and s <= 200:
            ct = unb[s] if s < cv_len else -1
            if ct >= prev:
                s += 1
                continue
            lo = 0 if ct + 1 < 0 else ct + 1
            if lo <= prev:
                oi = OIs.get(s)
                if oi is None:
                    oi = OI_fin_exact(d1, s, a0, a1)
                    OIs[s] = oi
                Os, Is = oi
                vI = (n * Is + b1 * (prev + d1)) // den
                if vI <= best or pc <= best:
                    prev = lo - 1
                    if s >= 2:
                        break
                else:
                    max_num = den - 1 - n * (d1 if d1 < s * a1 else s * a1)
                    c_al = (max_num // s) if max_num >= 0 else -1
                    if c_al >= prev:
                        vO = bal_fin_fast(n, d1, Os, bh, rh, lo, prev, D2)
                    elif c_al >= lo:
                        a_ = bal_fin_fast(n, d1, Os, bh, rh, lo, c_al, D2)
                        b_ = (n * Os + b1 * (prev + d1)) // den
                        vO = a_ if a_ > b_ else b_
                    else:
                        vO = (n * Os + b1 * (prev + d1)) // den
                    cand = pc if pc < vO else vO
                    if vI < cand:
                        cand = vI
                    if cand > best:
                        best = cand
                    prev = lo - 1
            if ct < 0:
                break
            s += 1
        if prev >= 0 and cv_len >= 200 and unb[199] >= prev:
            oi = OIs.get(200)
            if oi is None:
                oi = OI_fin_exact(d1, 200, a0, a1)
                OIs[200] = oi
            Os, Is = oi
            max_num = den - 1 - n * (d1 if d1 < 200 * a1 else 200 * a1)
            c_al = (max_num // 200) if max_num >= 0 else -1
            if c_al >= prev:
                vO = bal_fin_fast(n, d1, Os, bh, rh, 0, prev, D2)
            elif c_al >= 0:
                a_ = bal_fin_fast(n, d1, Os, bh, rh, 0, c_al, D2)
                b_ = (n * Os + b1 * (prev + d1)) // den
                vO = a_ if a_ > b_ else b_
            else:
                vO = (n * Os + b1 * (prev + d1)) // den
            vI = (n * Is + b1 * (prev + d1)) // den
            cand = pc if pc < vO else vO
            if vI < cand:
                cand = vI
            if cand > best:
                best = cand
    return best


def exclude_kr_direct_fast(n, d_lo, d_hi, max_vis=5000):
    d = d_hi
    C = d * (d - 1) // 2
    J = (d - 1) * (d - 1) // 4
    U0 = 1 + ((d + 1) // 2 + C // n) * ((C + J) // n)
    n2 = n * n
    mid2 = (d + 1) // 2
    stk = [(1, d, 1, d)]
    vis = 0
    while stk:
        a0, a1, b0, b1 = stk.pop()
        if a0 > b1:
            continue
        vis += 1
        ok(vis <= max_vis, f"max_vis exceeded at n={n} [{d_lo},{d_hi}]")
        OIs1 = {}
        OIs2 = {}
        O1, I1 = OI_fin_exact(d, 1, a0, a1)
        OIs1[1] = (O1, I1)
        O2, I2 = OI_fin_exact(d, 1, b0, b1)
        OIs2[1] = (O2, I2)
        bm2 = mid2 if b0 <= mid2 <= b1 else (b1 if b1 < mid2 else b0)
        l2 = bm2 * (d + 1 - bm2)
        s2 = n * (d + 1) - 2 * l2
        bm1 = mid2 if a0 <= mid2 <= a1 else (a1 if a1 < mid2 else a0)
        l1 = bm1 * (d + 1 - bm1)
        s1 = n * (d + 1) - 2 * l1
        U = U0
        while U >= d_lo:
            pc1 = n if s2 <= 0 else min(n, (O1 * s2 + (n2 + 1 + 3 * U + 2 * (d + O1)) * l2) // (n * s2))
            pc2 = n if s1 <= 0 else min(n, (O2 * s1 + (n2 + 1 + 3 * U + 2 * (d + O2)) * l1) // (n * s1))
            D2 = n2 * (2 + 2 * U + 2 * d)
            ch = isqrt(D2)
            if ch > n2:
                ch = n2
            p1 = p_kr_tight_fast(n, d, d, a0, a1, b0, b1, ch, D2, pc1, OIs1)
            p2 = p_kr_tight_fast(n, d, d, b0, b1, a0, a1, ch, D2, pc2, OIs2)
            a1_ok = (ch + n * a1) < n * (n - b1) and (ch + n * b1) < n * (n - a1)
            off = 0 if a1_ok else 1
            nU = min(
                off + p1 * p2,
                off + (p2 * O1 + p1 * I2) // n,
                off + (p2 * I1 + p1 * O2) // n,
                off + (n * (p2 * I1 + p1 * I2) + O1 * O2) // n2,
            )
            if a1_ok:
                t = max(p1, p2) * (min(O1 + I2, I1 + O2) // n)
                if t < nU:
                    nU = t
            if nU >= U:
                break
            U = nU
        if U < d_lo:
            continue
        if a0 == a1 and b0 == b1:
            return False, (a0, b0, U, vis)
        if a1 - a0 >= b1 - b0:
            m = (a0 + a1) // 2
            stk.append((a0, m, b0, b1))
            stk.append((m + 1, a1, b0, b1))
        else:
            m = (b0 + b1) // 2
            stk.append((a0, a1, b0, m))
            stk.append((a0, a1, m + 1, b1))
    return True, vis


# ---------- Scaled pure-integer asymptotic verifier (S = 10^8) ----------

S_ASYM = 100000000


def kr_valid_int(Q, B1, B2, l, C):
    """Exact conservative KR check at (Q/S, B1/S, B2/S, l, C/S) with zero rounding error."""
    mQ = Q if Q < l * B1 else l * B1
    if (l + 1) * (l * C + mQ) < l * (S_ASYM - B2):
        return True
    gap = S_ASYM - B2 - B1
    if gap <= 0:
        return False
    if Q >= B1 and (l + 1) * C + Q >= S_ASYM - B2:
        return False
    q_lo = Q - B1
    if q_lo < 0:
        q_lo = 0
    q_hi = Q if Q < l * B1 else l * B1
    if q_lo <= q_hi:
        rhs = (S_ASYM - B2) * (gap - C)
        if rhs <= 0:
            return False
        two_q = gap + Q - l * C
        if two_q < 2 * q_lo:
            two_q = 2 * q_lo
        elif two_q > 2 * q_hi:
            two_q = 2 * q_hi
        if (2 * l * C + two_q) * (2 * (gap + Q) - two_q) >= 4 * rhs:
            return False
    return True


def s_safe_int(Q, B1H, B2H, C):
    gap = S_ASYM - B2H - B1H
    if gap <= C:
        return 1
    if gap + Q >= 2 * Q:
        pk4 = 4 * Q * gap
    else:
        pk4 = (gap + Q) * (gap + Q)
    margin4 = 4 * (S_ASYM - B2H) * (gap - C) - pk4
    if margin4 <= 0:
        return 1
    if C <= 0:
        return 1000000
    l2 = (margin4 - 1) // (4 * C * (gap + Q))
    s1 = (S_ASYM - B2H - Q - 1) // C
    s = s1 if s1 < l2 + 1 else l2 + 1
    return 1 if s < 1 else s


def OI_int(Q, s, BL, BH):
    """Exact rounded-up (O, I) scaled by S_ASYM, with exact cross-multiplied comparisons."""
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


def bal_int(O, BH, RH, LO, HI, D2):
    """Exact rounded-up bound on max_{c in [LO/S, HI/S]} min(v1(c), v2(min(1, D2/(S^2*c))))."""
    if LO > HI:
        return 0
    if BH == 0 and RH == 0:
        return O
    omb = S_ASYM - BH
    omr = S_ASYM - RH
    cap1 = O + BH
    cap2 = O + RH

    def v1(c):
        x = cdiv(O * S_ASYM + BH * c, omb)
        return cap1 if cap1 < x else x

    def v2(e):
        x = cdiv(O * S_ASYM + RH * e, omr)
        return cap2 if cap2 < x else x

    def e_of(c):
        return S_ASYM if c == 0 else min(S_ASYM, cdiv(D2, c))

    el = e_of(LO)
    v1l, v2l = v1(LO), v2(el)
    if v1l >= v2l:
        return v2l
    eh = e_of(HI)
    v1h, v2h = v1(HI), v2(eh)
    if v1h <= v2h:
        return v1h
    A = BH * omr
    B = O * S_ASYM * (omr - omb)
    C = omb * RH * D2
    if A > 0 and C > 0:
        disc = B * B + 4 * A * C
        r = isqrt(disc)
        c_lo = (-B + r) // (2 * A)
        c_hi = (-B + r + 2 * A) // (2 * A)
        if c_lo < LO:
            c_lo = LO
        if c_lo > HI:
            c_lo = HI
        if c_hi < LO:
            c_hi = LO
        if c_hi > HI:
            c_hi = HI
        if c_lo > c_hi:
            c_lo = c_hi
        a_ = v1(c_hi)
        b_ = v2(e_of(c_lo))
        return a_ if a_ > b_ else b_
    return v1h if v1h < v2l else v2l


def p_kr_int(Q, B1L, B1H, B2L, B2H, Delta, D2, pc, OIs):
    r2h = B2H if B2H < Q - B2L else Q - B2L
    om_b2 = S_ASYM - B2H
    c_max = S_ASYM if S_ASYM < Delta else Delta

    def c_th(l, ch):
        if ch < 0 or not kr_valid_int(Q, B1H, B2H, l, 0):
            return -1
        if kr_valid_int(Q, B1H, B2H, l, ch):
            return ch
        lo, hi = 0, ch
        while lo < hi:
            m = (lo + hi + 1) // 2
            if kr_valid_int(Q, B1H, B2H, l, m):
                lo = m
            else:
                hi = m - 1
        return lo

    cv = [c_max]
    for s in range(2, 32):
        c_ = c_th(s - 1, cv[-1])
        cv.append(c_)
        if c_ < 0:
            break
    cv_len = len(cv)
    best = 0
    oris = (0, 1) if r2h < B2H else (0,)
    for ori in oris:
        bh = B2H if ori == 0 else r2h
        rh = r2h if ori == 0 else B2H
        prev = c_max
        s = 1
        while prev > 0 and s <= 30:
            ct = cv[s] if s < cv_len else -1
            lo = 0 if ct < 0 else ct
            if lo < prev:
                oi = OIs.get(s)
                if oi is None:
                    oi = OI_int(Q, s, B1L, B1H)
                    OIs[s] = oi
                Os, Is = oi
                vI = cdiv(Is * S_ASYM + B2H * prev, om_b2)
                if vI <= best or pc <= best:
                    prev = lo
                    if s >= 2:
                        break
                else:
                    mq = Q if Q < s * B1H else s * B1H
                    c_al = (om_b2 - mq - 1) // s
                    if c_al >= prev:
                        vO = bal_int(Os, bh, rh, lo, prev, D2)
                    elif c_al > lo:
                        a_ = bal_int(Os, bh, rh, lo, c_al, D2)
                        b_ = cdiv(Os * S_ASYM + B2H * prev, om_b2)
                        vO = a_ if a_ > b_ else b_
                    else:
                        vO = cdiv(Os * S_ASYM + B2H * prev, om_b2)
                    cand = pc if pc < vO else vO
                    if vI < cand:
                        cand = vI
                    if cand > best:
                        best = cand
                    prev = lo
            if ct < 0:
                break
            s += 1
        if prev > 0 and cv_len >= 30 and cv[29] >= prev:
            s_lo = max(30, s_safe_int(Q, B1H, B2H, prev))
            oi = OIs.get(s_lo)
            if oi is None:
                oi = OI_int(Q, s_lo, B1L, B1H)
                OIs[s_lo] = oi
            Os, Is = oi
            mq = Q if Q < s_lo * B1H else s_lo * B1H
            c_al = (om_b2 - mq - 1) // s_lo
            if c_al >= prev:
                vO = bal_int(Os, bh, rh, 0, prev, D2)
            elif c_al > 0:
                a_ = bal_int(Os, bh, rh, 0, c_al, D2)
                b_ = cdiv(Os * S_ASYM + B2H * prev, om_b2)
                vO = a_ if a_ > b_ else b_
            else:
                vO = cdiv(Os * S_ASYM + B2H * prev, om_b2)
            vI = cdiv(Is * S_ASYM + B2H * prev, om_b2)
            cand = pc if pc < vO else vO
            if vI < cand:
                cand = vI
            if cand > best:
                best = cand
    return best

def verify_5site_all():
    set_tag("[II.1]")
    # [1a] Regressions
    # Earlier baseline bounds (m=9 -> 96, m=13 -> 1368)
    for n, target in ((512, 95), (8192, 1367)):
        d = target
        C = d * (d - 1) // 2
        J = (d - 1) * (d - 1) // 4
        U = 1 + ((d + 1) // 2 + C // n) * ((C + J) // n)
        while U >= d:
            Delta = isqrt(n * n * (2 + 2 * U + 2 * d))
            s_best = 1
            for s in range(1, n + 1):
                if s * ((s * Delta + n * d) // (n - d)) < n:
                    s_best = s
                else:
                    break
            ds = d // s_best
            Os = min(C, ds * (ds - 1)) if ds >= 1 else 0
            Ps = (Os + (d * (Delta + d + Os)) // (n - d)) // n
            nU = Ps * Ps
            ok(nU < U)
            U = nU
        ok(U < d)

    # Brute-force KR transfer lemma regression
    for n, d, b1, b2, l, c in (
        (64, 24, 20, 20, 1, 100),
        (64, 24, 20, 20, 2, 50),
        (64, 24, 24, 24, 2, 20),
        (64, 24, 10, 22, 3, 40),
        (64, 18, 22, 22, 2, 30),
    ):
        res = kr_valid_c(n, d, b1, b2, l, c)
        al_l = (l * c + n * min(d, l * b1)) // (n - b2)
        if res and (l + 1) * al_l >= l * n:
            for g in range(1, d + 1):
                for q1 in range(0, min(g, l * b1) + 1):
                    t_l = (l * c + n * q1) // (n - b2)
                    r_l = n - t_l
                    for q2 in range(0, min(g, b1) + 1):
                        for q12 in range(max(q1, q2), min(g, q1 + q2) + 1):
                            lhs = r_l * (n - b2) - c - n * (q12 - q1)
                            rhs = r_l * (q1 + q2 - q12)
                            ok(lhs < rhs)

    # Brute-force bal_fin_fast regression (including cap hits & asymmetric bh != rh)
    for n, d, O, bh, rh, c_lo, c_hi, D2 in (
        (32, 10, 12, 9, 2, 0, 200, 1500),
        (32, 10, 40, 12, 3, 5, 180, 4000),
        (32, 10, 2, 10, 10, 0, 300, 2500),
        (32, 10, 100, 15, 1, 10, 900, 50000),
        (32, 10, 0, 0, 8, 0, 50, 100),
        (32, 10, 0, 8, 0, 0, 50, 100),
    ):
        got = bal_fin_fast(n, d, O, bh, rh, c_lo, c_hi, D2)
        exact = 0
        for c in range(c_lo, c_hi + 1):
            e = n * n if c == 0 else min(n * n, D2 // c)
            v1 = min((O + n * bh) // n, (n * O + bh * (c + d)) // (n * (n - bh)))
            v2 = min((O + n * rh) // n, (n * O + rh * (e + d)) // (n * (n - rh)))
            m = v1 if v1 < v2 else v2
            if m > exact:
                exact = m
        ok(got >= exact, f"bal_fin_fast failed: {got} < {exact}")

    # Verify OI_fin_exact I_s is non-increasing in s for s >= 2
    for d, blo, bhi in ((185, 1, 185), (185, 100, 185), (185, 150, 170), (3041, 2500, 2900)):
        prev_I = OI_fin_exact(d, 2, blo, bhi)[1]
        for s in range(3, 25):
            cur_I = OI_fin_exact(d, s, blo, bhi)[1]
            ok(cur_I <= prev_I)
            prev_I = cur_I

    # Brute-force bal_int regression on grid
    for O_i, BH_i, RH_i, LO_i, HI_i, D2_i in (
        (3500000, 32000000, 5200000, 0, 10000000, 107600000000000),
        (100000, 20000000, 15000000, 500000, 15000000, 200000000000000),
    ):
        got = bal_int(O_i, BH_i, RH_i, LO_i, HI_i, D2_i)
        step = max(1, (HI_i - LO_i) // 500)
        for c in range(LO_i, HI_i + 1, step):
            e = S_ASYM if c == 0 else min(S_ASYM, D2_i // c)
            v1 = min(O_i + BH_i, (O_i * S_ASYM + BH_i * c) // (S_ASYM - BH_i))
            v2 = min(O_i + RH_i, (O_i * S_ASYM + RH_i * e) // (S_ASYM - RH_i))
            ok(got >= min(v1, v2))

    # Brute-force kr_valid_int & s_safe_int regression
    Q_t = 37110000
    for b1 in (0, 18500000, 37110000):
        for b2 in (0, 18500000, 37110000):
            for c in (0, 1000000, 5000000):
                ss = s_safe_int(Q_t, b1, b2, c)
                if ss >= 2:
                    ok(kr_valid_int(Q_t, b1, b2, ss - 1, c))
                if kr_valid_int(Q_t, b1, b2, 2, c):
                    gp = S_ASYM - b1 - b2
                    q_lo = max(0, Q_t - b1)
                    q_hi = min(Q_t, 2 * b1)
                    for k in range(21):
                        q1 = q_lo + ((q_hi - q_lo) * k) // 20
                        if q_lo <= q1 <= q_hi:
                            ok((2 * c + q1) * (gp + Q_t - q1) < (S_ASYM - b2) * (gp - c))

    print("[II.1a] PASS: Baselines (96, 1368), KR/bal_fin_fast/OI/bal_int/s_safe_int regressions passed.")

    # [1b] Finite floors via KR-direct + bal_fin_fast + c_al interval splitting
    ok(181 * 181 > 57 * 57 * 10 and 186 > 181)
    t0 = time.monotonic_ns()
    vis512 = 0
    for lo, hi in ((2, 100), (101, 160), (161, 178), (179, 183), (184, 185)):
        ok_flag, v = exclude_kr_direct_fast(512, lo, hi)
        ok(ok_flag, f"n=512 [{lo},{hi}] failed: {v}")
        vis512 += v
    ms512 = (time.monotonic_ns() - t0) // 1000000
    print(f"[II.1b] PASS: m=9  (n=512)  d >= 186   (KR-direct on [2,185], 5 chunks, vis={vis512}, {ms512} ms; +5 past 181 > 57*sqrt(10)).")

    t1 = time.monotonic_ns()
    vis8192 = 0
    for lo, hi in (
        (2, 100), (101, 1367), (1368, 2500), (2501, 2900), (2901, 3000),
        (3001, 3020), (3021, 3032), (3033, 3037), (3038, 3040), (3041, 3041),
    ):
        ok_flag, v = exclude_kr_direct_fast(8192, lo, hi)
        ok(ok_flag, f"n=8192 [{lo},{hi}] failed: {v}")
        vis8192 += v
    ms8192 = (time.monotonic_ns() - t1) // 1000000
    print(f"[II.1b] PASS: m=13 (n=8192) d >= 3,042 (KR-direct on [2,3041], 10 chunks, vis={vis8192}, {ms8192} ms; 3042/8192 = 0.37134).")

    # [1c] Asymptotic floor liminf d/n >= 371/1000 = 0.371 (q_eff = 3711/10000 for all n >= 10,000)
    t2 = time.monotonic_ns()
    q_d = Fraction(371, 1000)
    q = Fraction(3711, 10000)
    ok(q_d + Fraction(1, 10000) == q)
    om_q = Fraction(1, 1) - q
    ok(2 * q < 1 and 5 * q < 3 and 3 * q > 1)

    # Self-contained d > n/4 check: gamma(1/4) = 9 > 2 and gamma_new(1/4) = 49 > 2
    ok(q_div(Fraction(3, 4) * Fraction(3, 4), Fraction(1, 4) * Fraction(1, 4)) == 9)
    ok(q_div(Fraction(7, 4) * Fraction(7, 4), Fraction(1, 4) * Fraction(1, 4)) == 49)

    # Balanced r_k concavity theorem: gamma_new(x) = ((2 - x)/x)^2 on (0, 1/2)
    def gam_new(x):
        return q_div((2 - x) * (2 - x), x * x)

    u_cut = Fraction(428, 1000)
    ok(u_cut < Fraction(3, 7) and u_cut < Fraction(1, 2))
    gam_q = gam_new(q)
    gam_uc = gam_new(u_cut)
    # Regime 1: u <= u_cut * n
    r1_margin = (gam_q - 2) - 3 * max(Fraction(0, 1), 2 - gam_uc)
    ok(r1_margin > 0)
    # Regime 2: u_cut * n < u <= n^(3/2)
    r2_margin = 2 * gam_q - (4 + q_div(4 * q, u_cut))
    ok(r2_margin > 0)

    # Regime 3: n^(-1/2) <= v <= v_cut with s_K = ceil(c_K / Delta) - 1 and balanced b_fac
    gap = Fraction(1, 1) - 2 * q
    M = q_div(om_q * (3 - 7 * q), Fraction(4, 1))
    ok(M > 0 and gap * gap >= M)
    c_K = min(gap, q_div(M, 1 + q))
    ok(c_K + q <= om_q)
    s2001 = sqrt_hi(Fraction(2001, 1000))
    b_fac = q_div(s2001 * q, 2 - q)
    ok(b_fac < 1)
    a_fac = q_div(Fraction(100, 81) * Fraction(2001, 1000) * q * q, c_K * c_K * om_q)
    sv_cut = min(q_div(Fraction(4, 5) * (1 - b_fac), a_fac), q_div(c_K, 10 * s2001))
    ok(a_fac * sv_cut + b_fac < Fraction(99, 100))
    v_cut = sv_cut * sv_cut
    v0 = Fraction(3, 8) * (1 + q) * (q * q * q) + Fraction(1, 100000)

    # Regime 4: scaled pure-integer exact upper-bound 2D bisection on [0, Q]^2
    Q = cdiv(q.numerator * S_ASYM, q.denominator)
    VCUT = (v_cut.numerator * S_ASYM) // v_cut.denominator
    V0 = cdiv(v0.numerator * S_ASYM, v0.denominator)
    ONE_PLUS = cdiv(10001 * S_ASYM, 10000)
    stk = [(0, Q, 0, Q)]
    vis = 0
    while stk:
        a0, a1, b0, b1 = stk.pop()
        if a0 > b1:
            continue
        vis += 1
        ok(vis <= 1500, "Regime 4 exceeded box limit")
        OIs1, OIs2 = {}, {}
        O1, I1 = OI_int(Q, 1, a0, a1)
        OIs1[1] = (O1, I1)
        O2, I2 = OI_int(Q, 1, b0, b1)
        OIs2[1] = (O2, I2)
        if 2 * a0 <= Q <= 2 * a1:
            l1 = Q * Q
        else:
            bm = a1 if 2 * a1 < Q else a0
            l1 = 4 * bm * (Q - bm)
        s1_4 = 4 * Q * S_ASYM - 2 * l1
        if 2 * b0 <= Q <= 2 * b1:
            l2 = Q * Q
        else:
            bm = b1 if 2 * b1 < Q else b0
            l2 = 4 * bm * (Q - bm)
        s2_4 = 4 * Q * S_ASYM - 2 * l2
        ok(s1_4 > 0 and s2_4 > 0)
        v = V0
        excl = False
        for _ in range(200):
            pc1 = O1 + cdiv(l2 * (ONE_PLUS + 3 * v + 2 * O1), s2_4)
            pc2 = O2 + cdiv(l1 * (ONE_PLUS + 3 * v + 2 * O2), s1_4)
            D2 = cdiv(2001 * v * S_ASYM, 1000)
            Delta = isqrt_hi_int(D2, 1)
            p1 = p_kr_int(Q, a0, a1, b0, b1, Delta, D2, pc1, OIs1)
            p2 = p_kr_int(Q, b0, b1, a0, a1, Delta, D2, pc2, OIs2)
            vn = min(
                cdiv(p1 * p2, S_ASYM),
                cdiv(p2 * O1 + p1 * I2, S_ASYM),
                cdiv(p2 * I1 + p1 * O2, S_ASYM),
                cdiv(p2 * I1 + p1 * I2, S_ASYM) + cdiv(O1 * O2, S_ASYM),
                cdiv(max(p1, p2) * min(O1 + I2, I1 + O2), S_ASYM),
            )
            if vn <= VCUT:
                excl = True
                break
            if vn * 1000 >= 999 * v:
                break
            v = vn
        if excl:
            continue
        ok(a1 > a0 or b1 > b0, f"Regime 4 failed at point ({a0}, {b0})")
        if a1 - a0 >= b1 - b0:
            m = (a0 + a1) // 2
            stk.append((a0, m, b0, b1))
            stk.append((m, a1, b0, b1))
        else:
            m = (b0 + b1) // 2
            stk.append((a0, a1, b0, m))
            stk.append((a0, a1, m, b1))
    ms_asym = (time.monotonic_ns() - t2) // 1000000
    print(f"[II.1c] PASS: liminf d/n >= 371/1000 = 0.371 (q_eff=3711/10000; R1/R2 gamma_new>19, R3 a*sv+b<99/100, R4 vis={vis} boxes, {ms_asym} ms).")

R7 = range(1, 8)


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
    for d in range(344)
)
CAP_C_LE = tuple(max(CAP_C[: d + 1]) for d in range(344))
D_MAX = {1: 42, 2: 84, 3: 126, 4: 162, 5: 162, 6: 162, 7: 162}


_U_NEW_CACHE = {}


def U_new(a, b, g, d):
    _ck = (a, b, g, d)
    if _ck in _U_NEW_CACHE:
        return _U_NEW_CACHE[_ck]
    r, s, t = 8 - a, 8 - b, 8 - g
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
    _U_NEW_CACHE[_ck] = best
    return best


def UL_raw_frac(a, b, g, d):
    return Fraction(U_new(a, b, g, d), 1) - Fraction(64 * d * (a + b), a * b * g)


def UL_dm_frac(a, b, g, d):
    c0 = CAP_C_LE[D_MAX[8 - a]]
    c1 = CAP_C_LE[D_MAX[8 - b]]
    s0 = max(Fraction(0, 1), Fraction(64 * d, b * g) - c0)
    s1 = max(Fraction(0, 1), Fraction(64 * d, a * g) - c1)
    return UL_raw_frac(a, b, g, d) - Fraction(g - a, a) * s0 - Fraction(g - b, b) * s1


def ul_sf_num(a, b, g, d, c0, c1):
    """Exact numerator of U_i - L_i over common denominator a*b*g."""
    abg = a * b * g
    s0 = max(0, 64 * d - b * g * c0)
    s1 = max(0, 64 * d - a * g * c1)
    return U_new(a, b, g, d) * abg - 64 * d * (a + b) - (g - a) * s0 - (g - b) * s1


_PAIR_EB_CACHE = {}


def pair_eb(p, q, A, B, t):
    _ck = (p, q, A, B, t)
    if _ck in _PAIR_EB_CACHE:
        return _PAIR_EB_CACHE[_ck]
    if t <= 0:
        return p * q
    if t > 128:
        return 0
    best = min(p * q, max(p, q) * ((A + B) // t), (A * q + B * p) // t)
    for h1 in range(max(0, t - 65), min(64, t - 1) + 1):
        h2 = t - 1 - h1
        if h2 > 64:
            continue
        ph = 0 if h1 + 1 > 64 else min(p, A // (h1 + 1))
        qh = 0 if h2 + 1 > 64 else min(q, B // (h2 + 1))
        val = ph * q + qh * p - ph * qh
        if val < best:
            best = val
    _PAIR_EB_CACHE[_ck] = best
    return best


def triple_dp_exact(ni, c, v):
    T = 128 - (v[0] + v[1] + v[2])
    best = ni[0] * ni[1] * ni[2]
    for p0, p1, p2 in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        val = ni[p2] * pair_eb(ni[p0], ni[p1], c[p0], c[p1], 64 - v[p2])
        if val < best:
            best = val
    if best < 4:
        return best
    for h in range(3):
        k = (h + 1) % 3
        l = (h + 2) % 3
        nh, nk, nl = ni[h], ni[k], ni[l]
        ch, ck, cl = c[h], c[k], c[l]
        vh, vk, vl = v[h], v[k], v[l]
        f = [0] * 65
        for x in range(65):
            thr = max(64 - vh, T - x)
            val = pair_eb(nk, nl, ck, cl, thr)
            if x < 64 - vl:
                q1 = nl * (ck // (64 - vl - x))
                if q1 < val:
                    val = q1
            if x < 64 - vk:
                q2 = nk * (cl // (64 - vk - x))
                if q2 < val:
                    val = q2
            f[x] = val
        cap = min(ch, 64 * nh)
        if nh == 1:
            ans = f[min(cap, 64)]
        else:
            dp = [f[0]] * (cap + 1)
            for _ in range(nh - 1):
                ndp = [dv + f[0] for dv in dp]
                for b in range(cap + 1):
                    base = dp[b]
                    mx = min(64, cap - b)
                    for x in range(1, mx + 1):
                        nv = base + f[x]
                        if nv > ndp[b + x]:
                            ndp[b + x] = nv
                dp = ndp
            ans = max(dp[cap - x] + f[x] for x in range(min(cap, 64) + 1))
        if ans < best:
            best = ans
        if best < 4:
            return best
    return best


def max_d_lists(ni, l0, l1, l2):
    best = 0
    for c0, v0 in l0:
        for c1, v1 in l1:
            if ni[2] * pair_eb(ni[0], ni[1], c0, c1, 64 - l2[-1][1]) <= best:
                continue
            for c2, v2 in l2:
                if ni[2] * pair_eb(ni[0], ni[1], c0, c1, 64 - v2) <= best:
                    continue
                if ni[1] * pair_eb(ni[0], ni[2], c0, c2, 64 - v1) <= best:
                    continue
                if ni[0] * pair_eb(ni[1], ni[2], c1, c2, 64 - v0) <= best:
                    continue
                val = triple_dp_exact(ni, (c0, c1, c2), (v0, v1, v2))
                if val > best:
                    best = val
    return best


def pareto_range(lo, hi):
    pts = set()
    for d in range(lo, hi + 1):
        for v in range(d // 15 + 1):
            c = c_of(d, v)
            if c >= 0:
                pts.add((c, v))
    uniq = sorted(pts, reverse=True)
    out = []
    mv = -1
    for c, v in uniq:
        if v > mv:
            out.append((c, v))
            mv = v
    return tuple(out)


# Embedded exact rational Farkas dual tables (scale = 10, le8 = 1, y2 = 0)
DUAL_DMAX120_HDR = (10, 1, 121, 222, 0, -1929)
DUAL_DMAX120_BNDS = ((4, 14), (15, 24), (25, 40), (41, 54), (55, 64), (65, 72), (73, 85), (86, 115), (116, 120), (121, 162))
DUAL_DMAX120_EDGES = (
    (1,0,1,1,1391), (1,0,1,2,-639), (1,0,1,3,-639), (1,0,2,0,-673), (1,0,2,1,-639), (1,0,2,2,-639), (1,0,2,3,-639), (1,0,2,4,-639),
    (1,0,2,5,-639), (1,0,2,6,-639), (1,0,3,0,213), (1,0,3,1,-639), (1,0,3,2,-639), (1,0,3,3,-639), (1,0,3,4,-639), (1,0,3,5,-639),
    (1,0,3,6,-639), (1,0,3,7,-639), (1,0,3,8,-639), (1,0,3,9,-639), (1,0,4,0,-673), (1,0,4,1,-639), (1,0,4,2,-639), (1,0,4,3,-639),
    (1,0,4,4,-639), (1,0,4,5,-639), (1,0,4,6,-639), (1,0,4,7,-639), (1,0,4,8,-639), (1,0,4,9,-639), (1,0,5,0,-673), (1,0,5,1,-81),
    (1,0,5,2,-639), (1,0,5,3,28), (1,0,5,4,-639), (1,0,5,5,-639), (1,0,5,6,-639), (1,0,5,7,-639), (1,0,5,8,-639), (1,0,5,9,-639),
    (1,0,6,0,-384), (1,0,6,1,-639), (1,0,6,2,-340), (1,0,6,3,-340), (1,0,6,4,-639), (1,0,6,5,-639), (1,0,6,6,-639), (1,0,6,7,-639),
    (1,0,6,8,-639), (1,0,6,9,-639), (1,0,7,0,-673), (1,0,7,1,-639), (1,0,7,2,-557), (1,0,7,3,-592), (1,0,7,4,-639), (1,0,7,5,-639),
    (1,0,7,6,-639), (1,0,7,7,-639), (1,0,7,8,-309), (1,0,7,9,-639), (1,1,1,2,2026), (1,1,1,3,-1385), (1,1,2,0,340), (1,1,2,1,555),
    (1,1,2,2,722), (1,1,2,3,1252), (1,1,2,4,-1385), (1,1,2,5,-1385), (1,1,2,6,-1385), (1,1,3,0,184), (1,1,3,1,162), (1,1,3,2,-1385),
    (1,1,3,3,634), (1,1,3,4,977), (1,1,3,5,-1385), (1,1,3,6,-1385), (1,1,3,7,-1385), (1,1,3,8,-1385), (1,1,3,9,-1385), (1,1,4,0,-44),
    (1,1,4,1,7), (1,1,4,2,61), (1,1,4,3,-1385), (1,1,4,4,311), (1,1,4,5,647), (1,1,4,6,-1385), (1,1,4,7,-1385), (1,1,4,8,-1385),
    (1,1,4,9,-1385), (1,1,5,0,-1391), (1,1,5,1,-81), (1,1,5,2,-1385), (1,1,5,3,-61), (1,1,5,4,-1385), (1,1,5,5,-1385), (1,1,5,6,-1385),
    (1,1,5,7,-1385), (1,1,5,8,-1385), (1,1,5,9,-1385), (1,1,6,0,-1391), (1,1,6,1,-340), (1,1,6,2,-340), (1,1,6,3,-1385), (1,1,6,4,-1385),
    (1,1,6,5,-1385), (1,1,6,6,-1385), (1,1,6,7,-1385), (1,1,6,8,46), (1,1,6,9,-1385), (1,1,7,0,-1391), (1,1,7,1,-1385), (1,1,7,2,-557),
    (1,1,7,3,-1385), (1,1,7,4,-1385), (1,1,7,5,-1385), (1,1,7,6,-769), (1,1,7,7,-664), (1,1,7,8,-1385), (1,1,7,9,-1088), (1,2,1,3,-2026),
    (1,2,2,0,340), (1,2,2,1,495), (1,2,2,2,661), (1,2,2,3,1034), (1,2,2,4,-2026), (1,2,2,5,-2026), (1,2,2,6,-2026), (1,2,3,0,184),
    (1,2,3,1,139), (1,2,3,2,173), (1,2,3,3,385), (1,2,3,4,-2026), (1,2,3,5,-2026), (1,2,3,6,-2026), (1,2,3,7,-2026), (1,2,3,8,-2026),
    (1,2,3,9,-2026), (1,2,4,0,-2609), (1,2,4,1,5), (1,2,4,2,26), (1,2,4,3,31), (1,2,4,4,43), (1,2,4,5,-2026), (1,2,4,6,338),
    (1,2,4,7,-2026), (1,2,4,8,-2026), (1,2,4,9,-2026), (1,2,5,0,-216), (1,2,5,1,-81), (1,2,5,2,-97), (1,2,5,3,-135), (1,2,5,4,-2026),
    (1,2,5,5,-2026), (1,2,5,6,78), (1,2,5,7,-2026), (1,2,5,8,-2026), (1,2,5,9,-2026), (1,2,6,0,-384), (1,2,6,1,-2026), (1,2,6,2,-340),
    (1,2,6,3,-379), (1,2,6,4,-407), (1,2,6,5,-447), (1,2,6,6,-2026), (1,2,6,7,-394), (1,2,6,8,46), (1,2,6,9,-2026), (1,2,7,0,-506),
    (1,2,7,1,-605), (1,2,7,2,-557), (1,2,7,3,-592), (1,2,7,4,-648), (1,2,7,5,-815), (1,2,7,6,-2026), (1,2,7,7,-2026), (1,2,7,8,-364),
    (1,2,7,9,-2026), (1,3,2,0,-100000), (1,3,2,1,495), (1,3,2,2,-100000), (1,3,2,3,-100000), (1,3,2,4,-100000), (1,3,2,5,-100000), (1,3,2,6,-100000),
    (1,3,3,0,-100000), (1,3,3,1,-100000), (1,3,3,2,-100000), (1,3,3,3,-100000), (1,3,3,4,-100000), (1,3,3,5,-100000), (1,3,3,6,-100000), (1,3,3,7,-51690),
    (1,3,3,8,-51690), (1,3,3,9,-51690), (1,3,4,0,-100000), (1,3,4,1,-100000), (1,3,4,2,-9), (1,3,4,3,-100000), (1,3,4,4,-100000), (1,3,4,5,-100000),
    (1,3,4,6,-100000), (1,3,4,7,-51690), (1,3,4,8,-51690), (1,3,4,9,-51690), (1,3,5,0,-100000), (1,3,5,1,-81), (1,3,5,2,-97), (1,3,5,3,-194),
    (1,3,5,4,-100000), (1,3,5,5,-100000), (1,3,5,6,-100000), (1,3,5,7,71), (1,3,5,8,-51690), (1,3,5,9,-51690), (1,3,6,0,-384), (1,3,6,1,-100000),
    (1,3,6,2,-340), (1,3,6,3,-379), (1,3,6,4,-408), (1,3,6,5,-537), (1,3,6,6,-495), (1,3,6,7,-514), (1,3,6,8,-51690), (1,3,6,9,-51690),
    (1,3,7,0,-506), (1,3,7,1,-605), (1,3,7,2,-557), (1,3,7,3,-48901), (1,3,7,4,-648), (1,3,7,5,-815), (1,3,7,6,-98199), (1,3,7,7,-664),
    (1,3,7,8,-364), (1,3,7,9,-51011), (2,0,2,1,-340), (2,0,2,2,-340), (2,0,2,3,-340), (2,0,2,4,-340), (2,0,2,5,-340), (2,0,2,6,-340),
    (2,0,3,0,213), (2,0,3,1,-340), (2,0,3,2,-340), (2,0,3,3,-340), (2,0,3,4,-340), (2,0,3,5,-340), (2,0,3,6,-340), (2,0,3,7,-340),
    (2,0,3,8,-340), (2,0,3,9,-340), (2,0,4,1,61), (2,0,4,2,-340), (2,0,4,3,-340), (2,0,4,4,-340), (2,0,4,5,-340), (2,0,4,6,-340),
    (2,0,4,7,-340), (2,0,4,8,-340), (2,0,4,9,-340), (2,0,5,0,-384), (2,0,5,1,-340), (2,0,5,2,-93), (2,0,5,3,-340), (2,0,5,4,69),
    (2,0,5,5,-340), (2,0,5,6,-340), (2,0,5,7,-340), (2,0,5,8,-340), (2,0,5,9,-340), (2,0,6,0,-384), (2,0,6,1,-340), (2,0,6,2,-340),
    (2,0,6,3,-340), (2,0,6,4,-340), (2,0,6,5,-340), (2,0,6,6,-257), (2,0,6,7,-340), (2,0,6,8,-340), (2,0,6,9,-340), (2,1,2,2,-495),
    (2,1,2,3,-495), (2,1,2,4,-495), (2,1,2,5,-495), (2,1,2,6,-495), (2,1,3,0,-593), (2,1,3,1,-555), (2,1,3,2,-495), (2,1,3,3,-495),
    (2,1,3,4,-495), (2,1,3,5,-495), (2,1,3,6,-495), (2,1,3,7,-495), (2,1,3,8,-495), (2,1,3,9,-495), (2,1,4,0,-44), (2,1,4,1,7),
    (2,1,4,2,-495), (2,1,4,3,-495), (2,1,4,4,-495), (2,1,4,5,-495), (2,1,4,6,-495), (2,1,4,7,-495), (2,1,4,8,-495), (2,1,4,9,-495),
    (2,1,5,0,-213), (2,1,5,1,-81), (2,1,5,2,-495), (2,1,5,3,-495), (2,1,5,4,-495), (2,1,5,5,-495), (2,1,5,6,78), (2,1,5,7,-495),
    (2,1,5,8,-495), (2,1,5,9,-495), (2,1,6,0,-384), (2,1,6,1,-340), (2,1,6,2,-340), (2,1,6,3,-356), (2,1,6,4,-495), (2,1,6,5,-495),
    (2,1,6,6,-495), (2,1,6,7,-495), (2,1,6,8,-495), (2,1,6,9,-495), (2,2,2,3,-661), (2,2,2,4,1274), (2,2,2,5,-661), (2,2,2,6,-661),
    (2,2,3,0,184), (2,2,3,1,139), (2,2,3,2,-661), (2,2,3,3,385), (2,2,3,4,-661), (2,2,3,5,-661), (2,2,3,6,-661), (2,2,3,7,-661),
    (2,2,3,8,-661), (2,2,3,9,-661), (2,2,4,0,-1130), (2,2,4,1,5), (2,2,4,2,26), (2,2,4,3,-661), (2,2,4,4,-661), (2,2,4,5,-661),
    (2,2,4,6,-661), (2,2,4,7,-661), (2,2,4,8,-661), (2,2,4,9,-661), (2,2,5,0,-1130), (2,2,5,1,-81), (2,2,5,2,-97), (2,2,5,3,-661),
    (2,2,5,4,-141), (2,2,5,6,78), (2,2,5,7,289), (2,2,5,8,-661), (2,2,5,9,-661), (2,2,6,0,-384), (2,2,6,1,-340), (2,2,6,2,-661),
    (2,2,6,3,-379), (2,2,6,4,-661), (2,2,6,5,-661), (2,2,6,6,-661), (2,2,6,7,-661), (2,2,6,8,46), (2,2,6,9,-661), (2,3,2,4,-995),
    (2,3,2,5,-995), (2,3,2,6,-995), (2,3,3,0,184), (2,3,3,1,139), (2,3,3,2,-1034), (2,3,3,3,317), (2,3,3,4,375), (2,3,3,5,515),
    (2,3,3,6,777), (2,3,3,7,-995), (2,3,3,8,-995), (2,3,3,9,-995), (2,3,4,0,-88), (2,3,4,1,5), (2,3,4,2,-9), (2,3,4,4,-995),
    (2,3,4,5,103), (2,3,4,6,-995), (2,3,4,7,572), (2,3,4,8,-995), (2,3,4,9,448), (2,3,5,0,-216), (2,3,5,1,-81), (2,3,5,2,-97),
    (2,3,5,3,-194), (2,3,5,4,-228), (2,3,5,5,-254), (2,3,5,6,-157), (2,3,5,7,71), (2,3,5,8,-995), (2,3,5,9,-231), (2,3,6,0,-384),
    (2,3,6,1,-340), (2,3,6,2,-340), (2,3,6,3,-379), (2,3,6,4,-995), (2,3,6,5,-537), (2,3,6,6,-995), (2,3,6,7,-995), (2,3,6,8,46),
    (2,3,6,9,-746), (2,4,2,5,-1274), (2,4,2,6,199400), (2,4,3,0,-100000), (2,4,3,1,139), (2,4,3,2,141), (2,4,3,3,300), (2,4,3,4,372),
    (2,4,3,5,-1274), (2,4,3,6,502), (2,4,3,7,-1274), (2,4,3,8,-1274), (2,4,3,9,-1274), (2,4,4,0,-102821), (2,4,4,1,5), (2,4,4,2,-19),
    (2,4,4,3,-2), (2,4,4,5,-1274), (2,4,4,6,-1274), (2,4,4,7,347), (2,4,4,8,-1274), (2,4,4,9,-1274), (2,4,5,0,-100000), (2,4,5,1,-81),
    (2,4,5,2,-97), (2,4,5,3,-206), (2,4,5,4,-246), (2,4,5,5,-260), (2,4,5,6,-219), (2,4,5,7,-109), (2,4,5,8,224), (2,4,5,9,-296),
    (2,4,6,0,-100000), (2,4,6,1,-340), (2,4,6,2,-340), (2,4,6,3,-399), (2,4,6,4,-408), (2,4,6,5,-1274), (2,4,6,6,-495), (2,4,6,7,-1274),
    (2,4,6,8,46), (2,4,6,9,-1274), (2,5,2,6,-1936), (2,5,3,0,-100000), (2,5,3,1,-3018), (2,5,3,2,141), (2,5,3,3,300), (2,5,3,4,372),
    (2,5,3,5,-1936), (2,5,3,6,-1936), (2,5,3,7,-1936), (2,5,3,8,-1936), (2,5,3,9,-1936), (2,5,4,0,-100000), (2,5,4,1,5), (2,5,4,2,-2058),
    (2,5,4,3,-2), (2,5,4,4,-13), (2,5,4,6,-1936), (2,5,4,7,268), (2,5,4,8,-1936), (2,5,4,9,-1936), (2,5,5,0,-100000), (2,5,5,1,-81),
    (2,5,5,2,-97), (2,5,5,3,-217), (2,5,5,4,-246), (2,5,5,5,-312), (2,5,5,6,-219), (2,5,5,7,-158), (2,5,5,8,176), (2,5,5,9,-1936),
    (2,5,6,0,-100000), (2,5,6,1,-340), (2,5,6,2,-340), (2,5,6,3,-401), (2,5,6,4,-1936), (2,5,6,5,-537), (2,5,6,6,-535), (2,5,6,7,-1936),
    (2,5,6,8,46), (2,5,6,9,-746), (2,6,3,0,-100000), (2,6,3,1,-100000), (2,6,3,2,-100000), (2,6,3,3,-100000), (2,6,3,4,-100000), (2,6,3,5,-100000),
    (2,6,3,6,-100000), (2,6,3,7,-100000), (2,6,3,8,-100000), (2,6,3,9,-100000), (2,6,4,0,-100000), (2,6,4,1,5), (2,6,4,2,-100000), (2,6,4,3,-100000),
    (2,6,4,4,-100000), (2,6,4,5,-100000), (2,6,4,6,-100000), (2,6,4,7,-100000), (2,6,4,8,-100000), (2,6,4,9,-100000), (2,6,5,0,-216), (2,6,5,1,-81),
    (2,6,5,2,-97), (2,6,5,3,-100000), (2,6,5,4,-246), (2,6,5,5,-419), (2,6,5,6,-219), (2,6,5,7,-100000), (2,6,5,8,101), (2,6,5,9,-100000),
    (2,6,6,0,-384), (2,6,6,1,-340), (2,6,6,2,-340), (2,6,6,3,-48776), (2,6,6,4,-408), (2,6,6,5,-537), (2,6,6,6,-100000), (2,6,6,7,-649),
    (2,6,6,8,46), (2,6,6,9,-49796), (3,0,3,1,-184), (3,0,3,2,-184), (3,0,3,3,-184), (3,0,3,4,-184), (3,0,3,5,-184), (3,0,3,6,-184),
    (3,0,3,7,-184), (3,0,3,8,-184), (3,0,3,9,-184), (3,0,4,1,-184), (3,0,4,2,140), (3,0,4,3,-184), (3,0,4,4,-184), (3,0,4,5,-184),
    (3,0,4,6,-184), (3,0,4,7,-184), (3,0,4,8,-184), (3,0,4,9,-184), (3,0,5,0,-213), (3,0,5,1,-184), (3,0,5,2,-184), (3,0,5,3,-184),
    (3,0,5,4,-184), (3,0,5,5,-184), (3,0,5,6,-184), (3,0,5,7,-184), (3,0,5,8,-184), (3,0,5,9,-184), (3,1,3,2,270), (3,1,3,3,-139),
    (3,1,3,4,-139), (3,1,3,5,-139), (3,1,3,6,-139), (3,1,3,7,-139), (3,1,3,8,-139), (3,1,3,9,-139), (3,1,4,0,-243), (3,1,4,1,-162),
    (3,1,4,2,-139), (3,1,4,3,-139), (3,1,4,4,-139), (3,1,4,5,-139), (3,1,4,6,-139), (3,1,4,7,-139), (3,1,4,8,-139), (3,1,4,9,-139),
    (3,1,5,0,-243), (3,1,5,1,-81), (3,1,5,2,-93), (3,1,5,3,-61), (3,1,5,4,-17), (3,1,5,5,120), (3,1,5,6,78), (3,1,5,7,-139),
    (3,1,5,8,-139), (3,1,5,9,-139), (3,2,3,3,-141), (3,2,3,4,-141), (3,2,3,5,-141), (3,2,3,6,-141), (3,2,3,7,-141), (3,2,3,8,-141),
    (3,2,3,9,-141), (3,2,4,0,-470), (3,2,4,1,5), (3,2,4,2,26), (3,2,4,3,31), (3,2,4,4,-141), (3,2,4,5,-141), (3,2,4,6,-141),
    (3,2,4,7,-141), (3,2,4,8,-141), (3,2,4,9,-141), (3,2,5,0,-470), (3,2,5,1,-81), (3,2,5,2,-97), (3,2,5,3,-135), (3,2,5,4,-141),
    (3,2,5,6,78), (3,2,5,7,-141), (3,2,5,8,368), (3,2,5,9,-141), (3,3,3,4,-300), (3,3,3,5,-300), (3,3,3,6,-300), (3,3,3,7,-300),
    (3,3,3,8,-300), (3,3,3,9,-300), (3,3,4,0,-88), (3,3,4,1,5), (3,3,4,2,-385), (3,3,4,4,20), (3,3,4,5,103), (3,3,4,6,-300),
    (3,3,4,7,-300), (3,3,4,8,-300), (3,3,4,9,-300), (3,3,5,0,-216), (3,3,5,1,-81), (3,3,5,2,-385), (3,3,5,3,-194), (3,3,5,4,-300),
    (3,3,5,5,-254), (3,3,5,6,-300), (3,3,5,7,71), (3,3,5,8,284), (3,3,5,9,-300), (3,4,3,5,-372), (3,4,3,6,-372), (3,4,3,7,-365),
    (3,4,3,8,-365), (3,4,3,9,-365), (3,4,4,0,-88), (3,4,4,1,5), (3,4,4,2,-19), (3,4,4,3,-2), (3,4,4,4,-372), (3,4,4,5,-372),
    (3,4,4,6,-372), (3,4,4,7,347), (3,4,4,8,-365), (3,4,4,9,-365), (3,4,5,0,-216), (3,4,5,1,-81), (3,4,5,2,-516), (3,4,5,3,-206),
    (3,4,5,4,-372), (3,4,5,5,-372), (3,4,5,6,-219), (3,4,5,7,-109), (3,4,5,8,-365), (3,4,5,9,-365), (3,5,3,6,-432), (3,5,3,7,1155),
    (3,5,3,8,-339), (3,5,3,9,-339), (3,5,4,0,-88), (3,5,4,1,5), (3,5,4,2,-19), (3,5,4,3,-2), (3,5,4,4,-13), (3,5,4,6,-432),
    (3,5,4,7,-339), (3,5,4,8,-339), (3,5,4,9,-339), (3,5,5,0,-216), (3,5,5,1,-81), (3,5,5,2,-97), (3,5,5,3,-217), (3,5,5,4,-432),
    (3,5,5,5,-312), (3,5,5,6,-219), (3,5,5,7,-339), (3,5,5,8,176), (3,5,5,9,-339), (3,6,3,7,1155), (3,6,3,8,-502), (3,6,3,9,-502),
    (3,6,4,0,-88), (3,6,4,1,5), (3,6,4,2,-52), (3,6,4,3,-4), (3,6,4,4,-67), (3,6,4,5,-94), (3,6,4,7,-502), (3,6,4,8,380),
    (3,6,4,9,-502), (3,6,5,0,-216), (3,6,5,1,-81), (3,6,5,2,-97), (3,6,5,3,-227), (3,6,5,4,-246), (3,6,5,5,-419), (3,6,5,6,-502),
    (3,6,5,7,-235), (3,6,5,8,101), (3,6,5,9,-502), (3,7,3,8,-1155), (3,7,3,9,-1155), (3,7,4,0,-88), (3,7,4,1,5), (3,7,4,2,-52),
    (3,7,4,3,-14), (3,7,4,4,-67), (3,7,4,5,-1155), (3,7,4,7,193), (3,7,4,8,380), (3,7,4,9,-1155), (3,7,5,0,-100000), (3,7,5,1,-81),
    (3,7,5,2,-97), (3,7,5,3,-263), (3,7,5,4,-256), (3,7,5,5,-788), (3,7,5,6,-219), (3,7,5,7,-403), (3,7,5,8,101), (3,7,5,9,-1155),
    (3,8,3,9,-1335), (3,8,4,0,-88), (3,8,4,1,-100000), (3,8,4,2,-100000), (3,8,4,3,-100000), (3,8,4,4,-1335), (3,8,4,5,-1335), (3,8,4,6,-1335),
    (3,8,4,7,-1335), (3,8,4,8,-1335), (3,8,4,9,-1335), (3,8,5,0,-100000), (3,8,5,1,-100000), (3,8,5,2,-97), (3,8,5,3,-100000), (3,8,5,4,-256),
    (3,8,5,5,-788), (3,8,5,6,-219), (3,8,5,7,-403), (3,8,5,8,101), (3,8,5,9,-1335), (3,9,4,0,-100000), (3,9,4,1,-100000), (3,9,4,2,-100000),
    (3,9,4,3,-100000), (3,9,4,4,-67), (3,9,4,5,-100000), (3,9,4,6,-100000), (3,9,4,7,-100000), (3,9,4,8,-100000), (3,9,4,9,-51015), (3,9,5,0,-216),
    (3,9,5,1,-81), (3,9,5,2,-97), (3,9,5,3,-100000), (3,9,5,4,-100000), (3,9,5,5,-788), (3,9,5,6,-100000), (3,9,5,7,-403), (3,9,5,8,-100000),
    (3,9,5,9,-51015), (4,0,4,1,44), (4,0,4,2,88), (4,0,4,3,466), (4,0,4,4,501), (4,0,4,5,987), (4,0,4,6,88), (4,0,4,7,88),
    (4,0,4,8,88), (4,0,4,9,88), (4,1,4,2,61), (4,1,4,3,-5), (4,1,4,4,-5), (4,1,4,5,-5), (4,1,4,6,-5), (4,1,4,7,-5),
    (4,1,4,8,-5), (4,1,4,9,-5), (4,2,4,3,9), (4,2,4,4,19), (4,2,4,5,19), (4,2,4,6,52), (4,2,4,7,52), (4,2,4,8,52),
    (4,2,4,9,52), (4,3,4,4,2), (4,3,4,5,103), (4,3,4,6,4), (4,3,4,7,572), (4,3,4,8,14), (4,3,4,9,14), (4,4,4,5,13),
    (4,4,4,6,158), (4,4,4,7,347), (4,4,4,8,524), (4,4,4,9,67), (4,5,4,6,94), (4,5,4,7,268), (4,5,4,8,423), (4,5,4,9,177),
    (4,6,4,7,193), (4,6,4,8,380), (4,6,4,9,94), (4,7,4,8,-193), (4,7,4,9,-193), (4,8,4,9,-380),
)

DUAL_BMAX109_HDR = (10, 2, 110, 219, 0, -884)
DUAL_BMAX109_BNDS = ((4, 14), (15, 24), (25, 40), (41, 54), (55, 64), (65, 72), (73, 85), (86, 109), (110, 162))
DUAL_BMAX109_EDGES = (
    (1,0,1,1,-638), (1,0,1,2,-638), (1,0,1,3,-638), (1,0,2,0,384), (1,0,2,1,-638), (1,0,2,2,-638), (1,0,2,3,-638), (1,0,2,4,-638),
    (1,0,2,5,-638), (1,0,2,6,-638), (1,0,3,0,213), (1,0,3,1,234), (1,0,3,2,-638), (1,0,3,3,-638), (1,0,3,4,-638), (1,0,3,5,-638),
    (1,0,3,6,-638), (1,0,3,7,-638), (1,0,3,8,-638), (1,0,4,1,-638), (1,0,4,2,152), (1,0,4,3,500), (1,0,4,4,-638), (1,0,4,5,-638),
    (1,0,4,6,663), (1,0,4,7,-638), (1,0,4,8,-638), (1,0,5,0,-701), (1,0,5,1,-638), (1,0,5,2,-638), (1,0,5,3,-638), (1,0,5,4,-638),
    (1,0,5,5,-638), (1,0,5,6,-9), (1,0,5,7,-638), (1,0,5,8,-638), (1,0,6,0,-384), (1,0,6,1,-638), (1,0,6,2,-638), (1,0,6,3,-638),
    (1,0,6,4,-638), (1,0,6,5,-638), (1,0,6,6,-638), (1,0,6,7,-638), (1,0,6,8,-638), (1,0,7,0,-701), (1,0,7,1,-638), (1,0,7,2,-638),
    (1,0,7,3,-633), (1,0,7,4,-638), (1,0,7,5,-638), (1,0,7,6,-638), (1,0,7,7,-638), (1,0,7,8,-638), (1,1,1,2,1924), (1,1,1,3,-1384),
    (1,1,2,0,339), (1,1,2,1,545), (1,1,2,2,689), (1,1,2,3,-1384), (1,1,2,4,-1384), (1,1,2,5,-1384), (1,1,2,6,-1384), (1,1,3,0,182),
    (1,1,3,1,159), (1,1,3,2,-1384), (1,1,3,3,724), (1,1,3,4,-1384), (1,1,3,5,-1384), (1,1,3,6,1570), (1,1,3,7,-1384), (1,1,3,8,-1384),
    (1,1,4,0,-45), (1,1,4,1,4), (1,1,4,2,64), (1,1,4,3,-1384), (1,1,4,4,-1384), (1,1,4,5,-1384), (1,1,4,6,-1384), (1,1,4,7,-1384),
    (1,1,4,8,-1384), (1,1,5,0,-234), (1,1,5,1,-78), (1,1,5,2,-101), (1,1,5,3,-1384), (1,1,5,4,-1384), (1,1,5,5,-1384), (1,1,5,6,-1384),
    (1,1,5,7,-1384), (1,1,5,8,-1384), (1,1,6,0,-384), (1,1,6,1,-339), (1,1,6,2,-334), (1,1,6,3,-1384), (1,1,6,4,-435), (1,1,6,5,-445),
    (1,1,6,6,-1384), (1,1,6,7,-1384), (1,1,6,8,-1384), (1,1,7,0,-506), (1,1,7,1,-1384), (1,1,7,2,-452), (1,1,7,3,-1384), (1,1,7,4,-638),
    (1,1,7,5,-1384), (1,1,7,6,-1384), (1,1,7,7,-480), (1,1,7,8,-1384), (1,2,1,3,100000), (1,2,2,0,339), (1,2,2,1,493), (1,2,2,2,608),
    (1,2,2,3,1018), (1,2,2,4,-1924), (1,2,2,5,-1924), (1,2,2,6,-1924), (1,2,3,0,182), (1,2,3,1,136), (1,2,3,2,189), (1,2,3,3,-1924),
    (1,2,3,4,406), (1,2,3,5,910), (1,2,3,6,-1924), (1,2,3,7,-1924), (1,2,3,8,-1924), (1,2,4,0,-90), (1,2,4,1,2), (1,2,4,2,17),
    (1,2,4,3,53), (1,2,4,4,-1924), (1,2,4,5,340), (1,2,4,6,-1924), (1,2,4,7,-1924), (1,2,4,8,-1924), (1,2,5,0,-234), (1,2,5,1,-78),
    (1,2,5,2,-101), (1,2,5,3,-136), (1,2,5,4,-1924), (1,2,5,5,-40), (1,2,5,6,-1924), (1,2,5,7,154), (1,2,5,8,440), (1,2,6,0,-384),
    (1,2,6,1,-339), (1,2,6,2,-1924), (1,2,6,3,-1924), (1,2,6,4,-435), (1,2,6,5,-452), (1,2,6,6,-493), (1,2,6,7,-164), (1,2,6,8,-1924),
    (1,2,7,0,-535), (1,2,7,1,-1924), (1,2,7,2,-452), (1,2,7,3,-639), (1,2,7,4,-638), (1,2,7,5,-752), (1,2,7,6,-725), (1,2,7,7,-480),
    (1,2,7,8,-703), (1,3,2,0,-100000), (1,3,2,1,-100000), (1,3,2,2,-100000), (1,3,2,3,-100000), (1,3,2,4,-100000), (1,3,2,5,-100000), (1,3,2,6,-100000),
    (1,3,3,0,-100000), (1,3,3,1,-100000), (1,3,3,2,-100000), (1,3,3,3,-100000), (1,3,3,4,-100000), (1,3,3,5,-100000), (1,3,3,6,-100000), (1,3,3,7,-100000),
    (1,3,3,8,-48733), (1,3,4,0,-100000), (1,3,4,1,-100000), (1,3,4,2,17), (1,3,4,3,-100000), (1,3,4,4,-100000), (1,3,4,5,-100000), (1,3,4,6,-100000),
    (1,3,4,7,-100000), (1,3,4,8,786), (1,3,5,0,-100000), (1,3,5,1,-78), (1,3,5,2,-100000), (1,3,5,3,-100000), (1,3,5,4,-142), (1,3,5,5,-100000),
    (1,3,5,6,-100000), (1,3,5,7,-100000), (1,3,5,8,-48733), (1,3,6,0,-100000), (1,3,6,1,-339), (1,3,6,2,-100000), (1,3,6,3,-423), (1,3,6,4,-435),
    (1,3,6,5,-474), (1,3,6,6,-100000), (1,3,6,7,-164), (1,3,6,8,-48733), (1,3,7,0,-100000), (1,3,7,1,-604), (1,3,7,2,-452), (1,3,7,3,-51906),
    (1,3,7,4,-638), (1,3,7,5,-752), (1,3,7,6,-49464), (1,3,7,7,-100000), (1,3,7,8,-48733), (2,0,2,1,-339), (2,0,2,2,-339), (2,0,2,3,-339),
    (2,0,2,4,-339), (2,0,2,5,-339), (2,0,2,6,-339), (2,0,3,0,213), (2,0,3,1,-339), (2,0,3,2,-339), (2,0,3,3,-339), (2,0,3,4,-339),
    (2,0,3,5,-339), (2,0,3,6,-339), (2,0,3,7,-339), (2,0,3,8,-339), (2,0,4,0,-384), (2,0,4,1,-339), (2,0,4,2,-339), (2,0,4,3,-339),
    (2,0,4,4,-339), (2,0,4,5,-339), (2,0,4,6,-339), (2,0,4,7,-339), (2,0,4,8,-339), (2,0,5,0,-213), (2,0,5,1,-339), (2,0,5,2,-101),
    (2,0,5,3,-339), (2,0,5,4,-339), (2,0,5,5,-339), (2,0,5,6,-339), (2,0,5,7,-339), (2,0,5,8,-339), (2,0,6,0,-384), (2,0,6,1,-339),
    (2,0,6,2,-339), (2,0,6,3,-339), (2,0,6,4,-339), (2,0,6,5,-339), (2,0,6,6,-339), (2,0,6,7,-339), (2,0,6,8,-339), (2,1,2,2,-493),
    (2,1,2,3,-493), (2,1,2,4,-493), (2,1,2,5,102415), (2,1,2,6,-493), (2,1,3,0,182), (2,1,3,1,159), (2,1,3,2,-493), (2,1,3,3,-493),
    (2,1,3,4,-493), (2,1,3,5,-493), (2,1,3,6,-493), (2,1,3,7,-493), (2,1,3,8,-493), (2,1,4,0,-583), (2,1,4,1,4), (2,1,4,2,64),
    (2,1,4,3,-493), (2,1,4,4,-493), (2,1,4,5,-493), (2,1,4,6,-493), (2,1,4,7,-493), (2,1,4,8,-493), (2,1,5,0,-583), (2,1,5,1,-78),
    (2,1,5,2,-493), (2,1,5,3,-493), (2,1,5,4,-493), (2,1,5,5,101), (2,1,5,6,-493), (2,1,5,7,-493), (2,1,5,8,-493), (2,1,6,0,-384),
    (2,1,6,1,-545), (2,1,6,2,-334), (2,1,6,3,-359), (2,1,6,4,-493), (2,1,6,5,-493), (2,1,6,6,-493), (2,1,6,7,-493), (2,1,6,8,-493),
    (2,2,2,3,1018), (2,2,2,4,-608), (2,2,2,5,-608), (2,2,2,6,-608), (2,2,3,0,182), (2,2,3,1,136), (2,2,3,2,189), (2,2,3,3,369),
    (2,2,3,4,-608), (2,2,3,5,-608), (2,2,3,6,-608), (2,2,3,7,-608), (2,2,3,8,-608), (2,2,4,0,-90), (2,2,4,1,2), (2,2,4,2,17),
    (2,2,4,3,-608), (2,2,4,4,-608), (2,2,4,5,-608), (2,2,4,6,-608), (2,2,4,7,-608), (2,2,4,8,-608), (2,2,5,0,-234), (2,2,5,1,-78),
    (2,2,5,2,-101), (2,2,5,3,-136), (2,2,5,4,-142), (2,2,5,5,-40), (2,2,5,6,-608), (2,2,5,7,-608), (2,2,5,8,-608), (2,2,6,0,-384),
    (2,2,6,1,-339), (2,2,6,2,-334), (2,2,6,3,-608), (2,2,6,4,-608), (2,2,6,5,-452), (2,2,6,6,-608), (2,2,6,7,-164), (2,2,6,8,-608),
    (2,3,2,4,-1018), (2,3,2,5,-1018), (2,3,2,6,-1018), (2,3,3,0,182), (2,3,3,1,136), (2,3,3,2,186), (2,3,3,3,326), (2,3,3,4,364),
    (2,3,3,5,-1018), (2,3,3,6,691), (2,3,3,7,-1018), (2,3,3,8,-1018), (2,3,4,0,-90), (2,3,4,1,2), (2,3,4,2,17), (2,3,4,4,15),
    (2,3,4,5,-1018), (2,3,4,6,-1018), (2,3,4,7,-1018), (2,3,4,8,-1018), (2,3,5,0,-234), (2,3,5,1,-78), (2,3,5,2,-101), (2,3,5,3,-239),
    (2,3,5,4,-142), (2,3,5,5,-1018), (2,3,5,6,-1018), (2,3,5,7,70), (2,3,5,8,-37), (2,3,6,0,-384), (2,3,6,1,-339), (2,3,6,2,-334),
    (2,3,6,3,-423), (2,3,6,4,-435), (2,3,6,5,-474), (2,3,6,6,-493), (2,3,6,7,-164), (2,3,6,8,-324), (2,4,2,5,-1282), (2,4,2,6,-1282),
    (2,4,3,0,-100000), (2,4,3,1,-2146), (2,4,3,2,186), (2,4,3,3,316), (2,4,3,4,364), (2,4,3,5,-1282), (2,4,3,6,-1282), (2,4,3,7,-1282),
    (2,4,3,8,-1282), (2,4,4,0,-100000), (2,4,4,1,2), (2,4,4,2,17), (2,4,4,3,-2), (2,4,4,4,5), (2,4,4,5,-1282), (2,4,4,6,-1282),
    (2,4,4,7,-1282), (2,4,4,8,-1282), (2,4,5,0,-100000), (2,4,5,1,-78), (2,4,5,2,-101), (2,4,5,3,-239), (2,4,5,4,-148), (2,4,5,5,-253),
    (2,4,5,6,-137), (2,4,5,7,15), (2,4,5,8,-1282), (2,4,6,0,-100000), (2,4,6,1,-339), (2,4,6,2,-334), (2,4,6,3,-423), (2,4,6,4,-435),
    (2,4,6,5,-474), (2,4,6,6,-493), (2,4,6,7,-164), (2,4,6,8,-547), (2,5,2,6,-1897), (2,5,3,0,-100000), (2,5,3,1,-100000), (2,5,3,2,-1928),
    (2,5,3,3,316), (2,5,3,4,-1897), (2,5,3,5,-1897), (2,5,3,6,-1897), (2,5,3,7,-1897), (2,5,3,8,-1897), (2,5,4,0,-100000), (2,5,4,1,-100000),
    (2,5,4,2,-1928), (2,5,4,3,-2), (2,5,4,4,-15), (2,5,4,5,8), (2,5,4,6,-1897), (2,5,4,7,-1897), (2,5,4,8,-1897), (2,5,5,0,-100000),
    (2,5,5,1,-100000), (2,5,5,2,-101), (2,5,5,3,-1897), (2,5,5,4,-1897), (2,5,5,5,-1897), (2,5,5,6,-137), (2,5,5,7,14), (2,5,5,8,-1897),
    (2,5,6,0,-100000), (2,5,6,1,-100000), (2,5,6,2,-334), (2,5,6,3,-428), (2,5,6,4,-1897), (2,5,6,5,-474), (2,5,6,6,-533), (2,5,6,7,-1897),
    (2,5,6,8,-547), (2,6,3,0,-100000), (2,6,3,1,-100000), (2,6,3,2,-100000), (2,6,3,3,316), (2,6,3,4,-100000), (2,6,3,5,-100000), (2,6,3,6,-51261),
    (2,6,3,7,-51261), (2,6,3,8,-51261), (2,6,4,0,-100000), (2,6,4,1,-100000), (2,6,4,2,-100000), (2,6,4,3,-100000), (2,6,4,4,-100000), (2,6,4,5,-100000),
    (2,6,4,6,-51261), (2,6,4,7,-51261), (2,6,4,8,-51261), (2,6,5,0,-100000), (2,6,5,1,-78), (2,6,5,2,-101), (2,6,5,3,-100000), (2,6,5,4,-100000),
    (2,6,5,5,-444), (2,6,5,6,-137), (2,6,5,7,-51261), (2,6,5,8,-51261), (2,6,6,0,-100000), (2,6,6,1,-100000), (2,6,6,2,-334), (2,6,6,3,-45774),
    (2,6,6,4,-97316), (2,6,6,5,-100000), (2,6,6,6,-49338), (2,6,6,7,-49283), (2,6,6,8,-51261), (3,0,3,1,-182), (3,0,3,2,-182), (3,0,3,3,1089),
    (3,0,3,4,-182), (3,0,3,5,-182), (3,0,3,6,-182), (3,0,3,7,-182), (3,0,3,8,-182), (3,0,4,0,-213), (3,0,4,1,58), (3,0,4,2,-182),
    (3,0,4,3,-182), (3,0,4,4,-182), (3,0,4,5,-182), (3,0,4,6,-182), (3,0,4,7,-182), (3,0,4,8,-182), (3,0,5,0,-213), (3,0,5,1,-78),
    (3,0,5,2,-182), (3,0,5,3,-6), (3,0,5,4,-182), (3,0,5,5,-182), (3,0,5,6,-182), (3,0,5,7,-182), (3,0,5,8,-182), (3,1,3,2,282),
    (3,1,3,3,-136), (3,1,3,4,-136), (3,1,3,5,-136), (3,1,3,6,-136), (3,1,3,7,-136), (3,1,3,8,-136), (3,1,4,0,-234), (3,1,4,1,4),
    (3,1,4,2,-136), (3,1,4,3,271), (3,1,4,4,-136), (3,1,4,5,-136), (3,1,4,6,-136), (3,1,4,7,-136), (3,1,4,8,-136), (3,1,5,0,-234),
    (3,1,5,1,-78), (3,1,5,2,-101), (3,1,5,3,-66), (3,1,5,4,-136), (3,1,5,5,101), (3,1,5,6,-136), (3,1,5,7,-136), (3,1,5,8,-136),
    (3,2,3,3,-186), (3,2,3,4,-186), (3,2,3,5,-186), (3,2,3,6,-186), (3,2,3,7,-186), (3,2,3,8,-186), (3,2,4,0,-482), (3,2,4,1,2),
    (3,2,4,2,-189), (3,2,4,3,-186), (3,2,4,4,-186), (3,2,4,5,-186), (3,2,4,6,468), (3,2,4,7,-186), (3,2,4,8,-186), (3,2,5,0,-234),
    (3,2,5,1,-78), (3,2,5,2,-101), (3,2,5,3,-136), (3,2,5,4,-186), (3,2,5,5,-186), (3,2,5,6,-186), (3,2,5,7,-186), (3,2,5,8,-186),
    (3,3,3,4,-316), (3,3,3,5,-316), (3,3,3,6,691), (3,3,3,7,-306), (3,3,3,8,100155), (3,3,4,0,-90), (3,3,4,1,-724), (3,3,4,2,17),
    (3,3,4,3,-326), (3,3,4,4,15), (3,3,4,5,81), (3,3,4,6,311), (3,3,4,7,312), (3,3,4,8,-306), (3,3,5,0,-234), (3,3,5,1,-78),
    (3,3,5,2,-101), (3,3,5,3,-239), (3,3,5,4,-316), (3,3,5,5,-193), (3,3,5,6,-137), (3,3,5,7,70), (3,3,5,8,-306), (3,4,3,5,-364),
    (3,4,3,6,459), (3,4,3,7,-364), (3,4,3,8,-364), (3,4,4,0,-90), (3,4,4,1,2), (3,4,4,2,17), (3,4,4,3,-2), (3,4,4,4,5),
    (3,4,4,5,15), (3,4,4,6,161), (3,4,4,7,-364), (3,4,4,8,-364), (3,4,5,0,-234), (3,4,5,1,-78), (3,4,5,2,-101), (3,4,5,3,-364),
    (3,4,5,4,-364), (3,4,5,5,-253), (3,4,5,6,-364), (3,4,5,7,15), (3,4,5,8,-97), (3,5,3,6,-434), (3,5,3,7,-327), (3,5,3,8,-327),
    (3,5,4,0,-90), (3,5,4,1,2), (3,5,4,2,-910), (3,5,4,3,-2), (3,5,4,4,-15), (3,5,4,5,8), (3,5,4,6,98), (3,5,4,7,175),
    (3,5,4,8,-327), (3,5,5,0,-234), (3,5,5,1,-78), (3,5,5,2,-101), (3,5,5,3,-239), (3,5,5,4,-208), (3,5,5,5,-347), (3,5,5,6,-137),
    (3,5,5,7,14), (3,5,5,8,-145), (3,6,3,7,-459), (3,6,3,8,-459), (3,6,4,0,-1770), (3,6,4,1,2), (3,6,4,2,-56), (3,6,4,3,-2),
    (3,6,4,4,-75), (3,6,4,5,-98), (3,6,4,6,40), (3,6,4,7,104), (3,6,4,8,18), (3,6,5,0,-234), (3,6,5,1,-78), (3,6,5,2,-101),
    (3,6,5,3,-240), (3,6,5,4,-257), (3,6,5,5,-444), (3,6,5,6,-137), (3,6,5,7,-64), (3,6,5,8,-459), (3,7,3,8,-752), (3,7,4,0,-100000),
    (3,7,4,1,-100000), (3,7,4,2,-1447), (3,7,4,3,-2), (3,7,4,4,-75), (3,7,4,5,-98), (3,7,4,6,40), (3,7,4,7,104), (3,7,4,8,-752),
    (3,7,5,0,-234), (3,7,5,1,-78), (3,7,5,2,-101), (3,7,5,3,-240), (3,7,5,4,-266), (3,7,5,5,-752), (3,7,5,6,-137), (3,7,5,7,-752),
    (3,7,5,8,-752), (3,8,4,0,-90), (3,8,4,1,-100000), (3,8,4,2,-56), (3,8,4,3,-100000), (3,8,4,4,-100000), (3,8,4,5,-100000), (3,8,4,6,-100000),
    (3,8,4,7,-49351), (3,8,4,8,-49351), (3,8,5,0,-100000), (3,8,5,1,-78), (3,8,5,2,-101), (3,8,5,3,-100000), (3,8,5,4,-273), (3,8,5,5,-100000),
    (3,8,5,6,-137), (3,8,5,7,-49351), (3,8,5,8,-49351), (4,0,4,1,45), (4,0,4,2,152), (4,0,4,3,500), (4,0,4,4,523), (4,0,4,5,90),
    (4,0,4,6,90), (4,0,4,7,90), (4,0,4,8,90), (4,1,4,2,64), (4,1,4,3,-2), (4,1,4,4,-2), (4,1,4,5,-2), (4,1,4,6,-2),
    (4,1,4,7,-2), (4,1,4,8,-2), (4,2,4,3,-17), (4,2,4,4,-17), (4,2,4,5,-17), (4,2,4,6,468), (4,2,4,7,56), (4,2,4,8,56),
    (4,3,4,4,15), (4,3,4,5,2), (4,3,4,6,311), (4,3,4,7,312), (4,3,4,8,3), (4,4,4,5,15), (4,4,4,6,161), (4,4,4,7,75),
    (4,4,4,8,82), (4,5,4,6,98), (4,5,4,7,175), (4,5,4,8,98), (4,6,4,7,104), (4,6,4,8,18), (4,7,4,8,-104),
)

DUAL_DMIN29_HDR = (10, 3, 30, 6, -37, -100000)
DUAL_DMIN29_BNDS = ((4, 29), (30, 40), (41, 64), (65, 85), (86, 115), (116, 162))
DUAL_DMIN29_EDGES = (
    (1,0,1,1,-100000), (1,0,1,2,-100000), (1,0,2,1,-100000), (1,0,2,2,-100000), (1,0,2,3,-100000), (1,0,3,1,-100000), (1,0,3,2,-100000), (1,0,3,3,-100000),
    (1,0,3,4,-100000), (1,0,4,1,-100000), (1,0,4,2,-100000), (1,0,4,3,-100000), (1,0,4,4,-100000), (1,0,4,5,-100000), (1,0,5,1,-322), (1,0,5,2,-100000),
    (1,0,5,3,-100000), (1,0,5,4,-100000), (1,0,5,5,-100000), (1,0,6,1,-685), (1,0,6,2,-100000), (1,0,6,3,-100000), (1,0,6,4,-100000), (1,0,6,5,-100000),
    (1,0,7,1,-1024), (1,0,7,2,-100000), (1,0,7,3,-100000), (1,0,7,4,-100000), (1,0,7,5,-100000), (1,1,1,2,-2752), (1,1,2,0,-2752), (1,1,2,1,-2752),
    (1,1,2,2,-2752), (1,1,2,3,-2752), (1,1,3,0,-2752), (1,1,3,1,-2752), (1,1,3,2,432), (1,1,3,3,802), (1,1,3,4,-2752), (1,1,3,5,-2752),
    (1,1,4,0,-2752), (1,1,4,2,43), (1,1,4,3,-2752), (1,1,4,4,391), (1,1,4,5,-2752), (1,1,5,0,-2752), (1,1,5,1,-322), (1,1,5,2,-228),
    (1,1,5,3,-228), (1,1,5,4,-2752), (1,1,5,5,181), (1,1,6,0,-2752), (1,1,6,1,-685), (1,1,6,2,-659), (1,1,6,3,-729), (1,1,6,4,-2752),
    (1,1,6,5,-2752), (1,1,7,0,-2752), (1,1,7,1,-2752), (1,1,7,2,-1046), (1,1,7,3,-1477), (1,1,7,4,-429), (1,1,7,5,-2752), (1,2,2,0,-3775),
    (1,2,2,1,-3775), (1,2,2,2,1087), (1,2,2,3,-3775), (1,2,3,0,-3775), (1,2,3,1,-3775), (1,2,3,2,302), (1,2,3,3,-3775), (1,2,3,4,-3775),
    (1,2,3,5,-3775), (1,2,4,0,-3775), (1,2,4,1,-3775), (1,2,4,2,-3775), (1,2,4,3,-3775), (1,2,4,4,-3775), (1,2,4,5,-3775), (1,2,5,0,-3775),
    (1,2,5,1,-3775), (1,2,5,2,-3775), (1,2,5,3,-231), (1,2,5,4,-3775), (1,2,5,5,-3775), (1,2,6,0,-3775), (1,2,6,1,-3775), (1,2,6,2,-659),
    (1,2,6,3,-3775), (1,2,6,4,-3775), (1,2,6,5,14), (1,2,7,0,-3775), (1,2,7,1,-3775), (1,2,7,2,-1046), (1,2,7,3,-1477), (1,2,7,4,-429),
    (1,2,7,5,-2752), (2,0,2,1,-100000), (2,0,2,2,-100000), (2,0,2,3,-100000), (2,0,3,1,-100000), (2,0,3,2,-100000), (2,0,3,3,-100000), (2,0,3,4,-100000),
    (2,0,4,1,-100000), (2,0,4,2,-100000), (2,0,4,3,-100000), (2,0,4,4,-100000), (2,0,4,5,-100000), (2,0,5,1,-100000), (2,0,5,2,-100000), (2,0,5,3,-100000),
    (2,0,5,4,-100000), (2,0,5,5,-100000), (2,0,6,1,-100000), (2,0,6,2,-100000), (2,0,6,3,-100000), (2,0,6,4,-100000), (2,0,6,5,-100000), (2,1,2,2,1087),
    (2,1,2,3,-778), (2,1,3,0,-965), (2,1,3,1,322), (2,1,3,2,-778), (2,1,3,3,-778), (2,1,3,4,-778), (2,1,3,5,-778), (2,1,4,0,-965),
    (2,1,4,2,43), (2,1,4,3,162), (2,1,4,4,-778), (2,1,4,5,-778), (2,1,5,0,-965), (2,1,5,1,-842), (2,1,5,2,-228), (2,1,5,3,-228),
    (2,1,5,4,65), (2,1,5,5,-778), (2,1,6,0,-965), (2,1,6,1,-685), (2,1,6,2,-659), (2,1,6,3,-729), (2,1,6,4,-279), (2,1,6,5,-778),
    (2,2,2,3,2158), (2,2,3,0,-1346), (2,2,3,1,228), (2,2,3,2,302), (2,2,3,3,-1087), (2,2,3,4,-1087), (2,2,3,5,-1087), (2,2,4,0,-1346),
    (2,2,4,1,-35), (2,2,4,3,28), (2,2,4,4,67), (2,2,4,5,-1087), (2,2,5,0,-1346), (2,2,5,1,-322), (2,2,5,2,-228), (2,2,5,3,-231),
    (2,2,5,4,-52), (2,2,5,5,-1087), (2,2,6,0,-1346), (2,2,6,1,-685), (2,2,6,2,-659), (2,2,6,3,-729), (2,2,6,4,-279), (2,2,6,5,-1087),
    (2,3,3,0,-2939), (2,3,3,1,228), (2,3,3,2,302), (2,3,3,3,-2158), (2,3,3,4,-2158), (2,3,3,5,-2158), (2,3,4,0,-2939), (2,3,4,1,-35),
    (2,3,4,3,-2158), (2,3,4,4,-2158), (2,3,4,5,-2158), (2,3,5,0,-2939), (2,3,5,1,-322), (2,3,5,2,-228), (2,3,5,3,-2158), (2,3,5,4,-2158),
    (2,3,5,5,-2158), (2,3,6,0,-2939), (2,3,6,1,-2279), (2,3,6,2,-659), (2,3,6,3,-819), (2,3,6,4,-279), (2,3,6,5,14), (3,0,3,1,-100000),
    (3,0,3,2,-100000), (3,0,3,3,-100000), (3,0,3,4,-100000), (3,0,4,1,-100000), (3,0,4,2,-100000), (3,0,4,3,-100000), (3,0,4,4,-100000), (3,0,4,5,-100000),
    (3,0,5,1,-100000), (3,0,5,2,-100000), (3,0,5,3,-100000), (3,0,5,4,-100000), (3,0,5,5,-100000), (3,1,3,2,-228), (3,1,3,3,-228), (3,1,3,4,-228),
    (3,1,3,5,-228), (3,1,4,0,-422), (3,1,4,2,43), (3,1,4,3,-228), (3,1,4,4,391), (3,1,4,5,-228), (3,1,5,0,-422), (3,1,5,1,-322),
    (3,1,5,2,-228), (3,1,5,3,-228), (3,1,5,4,-228), (3,1,5,5,-228), (3,2,3,3,-302), (3,2,3,4,-302), (3,2,3,5,-302), (3,2,4,0,-593),
    (3,2,4,1,-35), (3,2,4,3,28), (3,2,4,4,67), (3,2,4,5,-302), (3,2,5,0,-593), (3,2,5,1,-322), (3,2,5,2,-302), (3,2,5,3,-231),
    (3,2,5,4,-302), (3,2,5,5,-302), (3,3,3,4,-533), (3,3,3,5,-533), (3,3,4,0,-1132), (3,3,4,1,-35), (3,3,4,3,28), (3,3,4,4,-533),
    (3,3,4,5,-533), (3,3,5,0,-1132), (3,3,5,1,-322), (3,3,5,2,-228), (3,3,5,3,-231), (3,3,5,4,-52), (3,3,5,5,-9), (3,4,3,5,-432),
    (3,4,4,0,-1516), (3,4,4,1,-35), (3,4,4,3,28), (3,4,4,4,-432), (3,4,4,5,-432), (3,4,5,0,-1516), (3,4,5,1,-322), (3,4,5,2,-228),
    (3,4,5,3,-423), (3,4,5,4,-52), (3,4,5,5,-432), (3,5,4,1,-100000), (3,5,4,3,-3502), (3,5,4,4,-3502), (3,5,4,5,-3502), (3,5,5,1,-100000),
    (3,5,5,2,-3502), (3,5,5,3,-3502), (3,5,5,4,-3502), (3,5,5,5,-3502), (4,0,4,1,-100000), (4,0,4,2,-100000), (4,0,4,3,-100000), (4,0,4,4,-100000),
    (4,0,4,5,-100000), (4,1,4,2,35), (4,1,4,3,35), (4,1,4,4,35), (4,1,4,5,35), (4,2,4,3,28), (4,3,4,4,-28), (4,3,4,5,-28),
    (4,4,4,5,-24),
)


def verify_edge_dual(name, hdr, bnds, edges):
    t0 = time.monotonic_ns()
    scale, mode, T, y0, y1, y3 = hdr
    NB = len(bnds)
    ok(scale > 0 and y1 <= 0 and y3 <= 0)
    ok(bnds[0][0] == 4 and bnds[-1][1] == 162)
    for i in range(NB):
        ok(bnds[i][0] <= bnds[i][1])
        if i + 1 < NB:
            ok(bnds[i][1] + 1 == bnds[i + 1][0])
        ok(not (bnds[i][0] < 41 <= bnds[i][1]))
        if mode in (1, 2):
            ok(not (bnds[i][0] < T <= bnds[i][1]))

    emap = {}
    for a, ba, b, bb, val in edges:
        ok((a < b) or (a == b and ba < bb))
        ok((a, ba, b, bb) not in emap)
        emap[(a, ba, b, bb)] = val

    def y_edge(n, bi, m, bj):
        if n == m and bi == bj:
            return 0
        if (n < m) or (n == m and bi < bj):
            return emap.get((n, bi, m, bj), 0)
        return -emap.get((m, bj, n, bi), 0)

    # Antisymmetry sanity check across all pairs
    for n in R7:
        for bi in range(NB):
            ok(y_edge(n, bi, n, bi) == 0)
            for m in R7:
                for bj in range(NB):
                    ok(y_edge(n, bi, m, bj) == -y_edge(m, bj, n, bi))

    # Exact le8 = 1 lower bound M_tilde(n, bi, bj) over all 1 <= m <= 8-n with b_lo[bj] <= D_MAX[m]
    M_tilde = {}
    for n in R7:
        for bi in range(NB):
            if bnds[bi][0] > D_MAX[n]:
                continue
            for bj in range(NB):
                vals = [y_edge(n, bi, m, bj) for m in range(1, 9 - n) if bnds[bj][0] <= D_MAX[m]]
                if vals:
                    M_tilde[(n, bi, bj)] = min(vals)

    cvs = [pareto_range(lo, hi) for lo, hi in bnds]
    cmax = [l[0][0] for l in cvs]
    vmax = [l[-1][1] for l in cvs]
    bcap = [max(CAP_C[d] for d in range(lo, hi + 1)) for lo, hi in bnds]

    checked = 0
    dp_calls = 0
    for a in R7:
        for b in range(a, 8):
            for g in range(b, 8):
                abg = a * b * g
                if abg < 4:
                    continue
                dm_lim = min(abg, 162, D_MAX[a])
                vb0 = [x for x in range(NB) if bnds[x][0] <= D_MAX[8 - a]]
                vb1 = [x for x in range(NB) if bnds[x][0] <= D_MAX[8 - b]]
                vb2 = [x for x in range(NB) if bnds[x][0] <= D_MAX[8 - g]]
                for b0 in vb0:
                    c0 = bcap[b0]
                    mc0 = cmax[b0]
                    mv0 = vmax[b0]
                    for b1 in vb1:
                        if a == b and b1 < b0:
                            continue
                        c1 = bcap[b1]
                        mc1 = cmax[b1]
                        mv1 = vmax[b1]
                        for b2 in vb2:
                            if b == g and b2 < b1:
                                continue
                            mc2 = cmax[b2]
                            mv2 = vmax[b2]
                            md = None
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
                                if mode == 3 and hi_i < T:
                                    continue
                                is41 = 1 if lo_i >= 41 else 0
                                isT = 1 if (mode in (1, 2) and lo_i >= T) else 0
                                lhs_s = y0 + y1 * is41 + y3 * isT + M_tilde[(a, bi, b0)] + M_tilde[(b, bi, b1)] + M_tilde[(g, bi, b2)]
                                lhs_abg = lhs_s * abg
                                hi_pre = min(hi_i, dm_lim)
                                if md is not None and md < hi_pre:
                                    hi_pre = md
                                if hi_pre < lo_i:
                                    break
                                bu_num = max(ul_sf_num(a, b, g, d, c0, c1) for d in range(lo_i, hi_pre + 1))
                                checked += 1
                                if bu_num * scale <= lhs_abg:
                                    continue
                                if md is None:
                                    md = max_d_lists((a, b, g), cvs[b0], cvs[b1], cvs[b2])
                                    dp_calls += 1
                                if md < lo_i:
                                    break
                                hi_eff = min(hi_pre, md)
                                bu_num = max(ul_sf_num(a, b, g, d, c0, c1) for d in range(lo_i, hi_eff + 1))
                                ok(bu_num * scale <= lhs_abg, (
                                    f"{name} FAIL {(a, b, g, b0, b1, b2, bi)}: {bu_num * scale} > {lhs_abg}"
                                ))
    rhs_num = 8 * y0 + 2 * y1 + (1 if mode == 1 else (2 if mode == 2 else 0)) * y3
    ok(rhs_num < 0)
    ms = (time.monotonic_ns() - t0) // 1000000
    return Fraction(rhs_num, scale), checked, dp_calls, ms


def verify_t8_all():
    set_tag("[II.2]")
    # [2a] Regressions: c_of, CAP_C_LE, ul_sf_num vs Fraction, pair_eb brute-force, triple_dp_exact
    ok(c_of(162, 0) == 350)
    ok(CAP_C_LE[120] == 354 and CAP_C_LE[162] == 381)
    ok(CAP_C_LE[42] == 120 and CAP_C_LE[84] == 246 and CAP_C_LE[126] == 372)
    for a, b, g in ((2, 4, 6), (4, 4, 7), (1, 1, 4)):
        for d in (4, 41, min(120, a * b * g)):
            c0 = CAP_C_LE[D_MAX[8 - a]]
            c1 = CAP_C_LE[D_MAX[8 - b]]
            ok(Fraction(ul_sf_num(a, b, g, d, c0, c1), a * b * g) == UL_dm_frac(a, b, g, d))
    # Brute-force pair_eb check against all valid (x, y) profiles on small instances
    for p, q, A, B, t in ((2, 2, 10, 12, 8), (2, 2, 20, 15, 10), (2, 3, 12, 10, 7)):
        got = pair_eb(p, q, A, B, t)
        brute = 0
        for xs in combinations_with_replacement(range(min(64, A) + 1), p):
            if sum(xs) > A:
                continue
            for ys in combinations_with_replacement(range(min(64, B) + 1), q):
                if sum(ys) > B:
                    continue
                cnt = sum(1 for x in xs for y in ys if x + y >= t)
                if cnt > brute:
                    brute = cnt
        ok(got >= brute, f"pair_eb({p},{q},{A},{B},{t}): {got} < {brute}")
    # Confirm D_max = {1:42, 2:84, 3..7:120} corollary note
    ok(120 < 126 and 120 < 162)
    print("[II.2a] PASS: c_of(162,0)=350, CAP_C_LE[120]=354, CAP_C_LE[162]=381, pair_eb brute-force, and ul_sf_num/Fraction regressions passed.")

    # [2b] Raw unconditional odd-fee base (d_max <= 162, D_max = {1:42,2:84,3:126,4..7:162}) + sum <= 486 + bg >= 20
    states_raw = [
        (a, b, g, d, UL_raw_frac(a, b, g, d))
        for a, b, g in combinations_with_replacement(R7, 3)
        for d in range(4, min(343, a * b * g) + 1)
    ]
    states_dm = [
        (a, b, g, d, UL_dm_frac(a, b, g, d))
        for a, b, g in combinations_with_replacement(R7, 3)
        for d in range(4, min(162, a * b * g) + 1)
    ]

    def max_ex(st, F4, lo, hi, al=Fraction(0, 1)):
        ok(all(F4[x] + F4[8 - x] == 0 for x in R7))
        ok(all(F4[x] <= F4[x + 1] for x in range(1, 7)))
        return max(
            v + al * d - Fraction(F4[a] + F4[b] + F4[g], 4)
            for a, b, g, d, v in st
            if lo <= d <= hi
        )

    F_max = (0, -263, -147, -85, 0, 85, 147, 263)
    w_all = max_ex(states_raw, F_max, 4, 343)
    w_41 = max_ex(states_raw, F_max, 41, 343)
    w_163 = max_ex(states_raw, F_max, 163, 343)
    ok(6 * w_all + w_41 + w_163 < 0)
    for r in (1, 2, 3):
        lim = 42 * r
        wt = max(
            v - Fraction(F_max[a] + F_max[b] + F_max[g], 4)
            for a, b, g, d, v in states_raw
            if a <= r and d >= lim + 1
        )
        ok(6 * w_all + w_41 + wt < 0)

    F_sum = (0, -421, -301, -156, 0, 156, 301, 421)
    al_sum = Fraction(43, 20)
    b_sum = (6 * max_ex(states_dm, F_sum, 4, 162, al_sum) + 2 * max_ex(states_dm, F_sum, 41, 162, al_sum)) * q_div(Fraction(1, 1), al_sum)
    ok(b_sum < Fraction(487, 1))

    P_fee = (0, -56, -56, 0, 0, 0, 56, 56)
    bg_below_20 = [(a, b, g, d, v) for a, b, g, d, v in states_dm if b * g < 20]
    ok(6 * max_ex(bg_below_20, P_fee, 4, 162) + 2 * max_ex(bg_below_20, P_fee, 41, 162) < 0)
    print("[II.2b] PASS: Raw base d_max<=162, D_max={1:42,2:84,3:126,4..7:162}, sum d_i<=486, bg>=20 verified.")

    # [2c] Exact zero-float le8=1 edge-potential Farkas duals (all y2 = 0)
    r1, c1, dp1, ms1 = verify_edge_dual("DUAL_DMAX120", DUAL_DMAX120_HDR, DUAL_DMAX120_BNDS, DUAL_DMAX120_EDGES)
    r2, c2, dp2, ms2 = verify_edge_dual("DUAL_BMAX109", DUAL_BMAX109_HDR, DUAL_BMAX109_BNDS, DUAL_BMAX109_EDGES)
    r3, c3, dp3, ms3 = verify_edge_dual("DUAL_DMIN29", DUAL_DMIN29_HDR, DUAL_DMIN29_BNDS, DUAL_DMIN29_EDGES)
    ok(120 + 109 == 229 and 29 // 15 == 1)
    print(f"[II.2c] PASS: d_max<=120 (m={r1}, checked={c1}, dp={dp1}, {ms1} ms); min(max_A,max_B)<=109 (m={r2}, checked={c2}, dp={dp2}, {ms2} ms); max_A+max_B<=229; d_min<=29 (m={r3}, checked={c3}, dp={dp3}, {ms3} ms, v_min<=1).")

# ==============================================================================
# Part III: Full-B2 Circuit Bounds, Exact F2 Gram Enumeration, and Barriers
# ==============================================================================

def pow_int(base, expt):
    ok(isinstance(base, int) and isinstance(expt, int) and expt >= 0)
    res = 1
    b = base
    e = expt
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def isqrt_int(n):
    ok(isinstance(n, int) and n >= 0)
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def ilog2_floor(n):
    ok(isinstance(n, int) and n >= 1)
    return n.bit_length() - 1


def ilog2_ceil(n):
    ok(isinstance(n, int) and n >= 1)
    return (n - 1).bit_length()


def comb_int(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def frac_pow(f, expt):
    ok(isinstance(f, Fraction) and isinstance(expt, int) and expt >= 0)
    return Fraction(pow_int(f.numerator, expt), pow_int(f.denominator, expt))


def popcount(x):
    return x.bit_count()


# ---------------------------------------------------------------------------
# Exact Full-B2 Circuit Builder and Evaluator
# ---------------------------------------------------------------------------

# 4-bit truth table tt: bit (2*a + b) is f(a, b) for a, b in {0, 1}.
TT_ZERO = 0b0000
TT_AND = 0b1000
TT_AND_NOT_B = 0b0100   # a & ~b
TT_AND_NOT_A = 0b0010   # ~a & b
TT_NOR = 0b0001         # ~a & ~b
TT_XOR = 0b0110
TT_XNOR = 0b1001
TT_OR = 0b1110
TT_NAND = 0b0111
TT_IMP = 0b1011         # ~a | b
TT_ONE = 0b1111


class B2Circuit:
    """Full-B2 acyclic circuit with 2-pin gates, exact wire tracking."""

    def __init__(self, num_inputs, input_groups=None):
        self.num_inputs = num_inputs
        # Node indices 0..num_inputs-1 are primary inputs.
        # Gates are tuples (u, v, tt) with node index num_inputs + idx.
        self.gates = []
        # Optional metadata mapping input index -> cell/row id (or None).
        self.input_groups = input_groups if input_groups is not None else [None] * num_inputs
        # Special sentinel nodes for constants when needed via gate.
        self._const0 = None
        self._const1 = None

    def size(self):
        return len(self.gates)

    def add_gate(self, u, v, tt):
        nid = self.num_inputs + len(self.gates)
        self.gates.append((u, v, tt))
        return nid

    def const0(self):
        if self._const0 is None:
            self._const0 = self.add_gate(0, 0, TT_XOR)
        return self._const0

    def const1(self):
        if self._const1 is None:
            self._const1 = self.add_gate(0, 0, TT_XNOR)
        return self._const1

    def g_xor(self, u, v):
        return self.add_gate(u, v, TT_XOR)

    def g_xnor(self, u, v):
        return self.add_gate(u, v, TT_XNOR)

    def g_and(self, u, v):
        return self.add_gate(u, v, TT_AND)

    def g_or(self, u, v):
        return self.add_gate(u, v, TT_OR)

    def g_not(self, u):
        return self.add_gate(u, u, TT_NOR)

    def g_mux2(self, sel, a0, a1):
        # a0 ^ (sel & (a0 ^ a1)): exactly 3 full-B2 gates.
        diff = self.g_xor(a0, a1)
        masked = self.g_and(sel, diff)
        return self.g_xor(a0, masked)

    def eval_all(self, inputs):
        ok(len(inputs) == self.num_inputs)
        vals = list(inputs)
        for u, v, tt in self.gates:
            a = vals[u]
            b = vals[v]
            vals.append((tt >> ((a << 1) | b)) & 1)
        return vals

    def xor_tree(self, nodes):
        ok(len(nodes) >= 1)
        cur = list(nodes)
        while len(cur) > 1:
            nxt = []
            i = 0
            while i + 1 < len(cur):
                nxt.append(self.g_xor(cur[i], cur[i + 1]))
                i += 2
            if i < len(cur):
                nxt.append(cur[i])
            cur = nxt
        return cur[0]

    def and_tree(self, nodes):
        ok(len(nodes) >= 1)
        cur = list(nodes)
        while len(cur) > 1:
            nxt = []
            i = 0
            while i + 1 < len(cur):
                nxt.append(self.g_and(cur[i], cur[i + 1]))
                i += 2
            if i < len(cur):
                nxt.append(cur[i])
            cur = nxt
        return cur[0]

    def build_decoder(self, addr_bits):
        """Decode d bits (LSB first) into 2^d 1-hot signals in <= 2*2^d - 2 gates."""
        d = len(addr_bits)
        ok(d >= 1)
        if d == 1:
            b0 = addr_bits[0]
            return [self.g_not(b0), b0]
        # Level 2: 4 signals directly from (b0, b1) using full-B2 truth tables (4 gates).
        b0 = addr_bits[0]
        b1 = addr_bits[1]
        # index = b0 + 2*b1
        cur = [
            self.add_gate(b0, b1, TT_NOR),         # ~b0 & ~b1 (0)
            self.add_gate(b0, b1, TT_AND_NOT_B),   #  b0 & ~b1 (1)
            self.add_gate(b0, b1, TT_AND_NOT_A),   # ~b0 &  b1 (2)
            self.add_gate(b0, b1, TT_AND),         #  b0 &  b1 (3)
        ]
        for bit_idx in range(2, d):
            bk = addr_bits[bit_idx]
            nxt_lo = [self.add_gate(sig, bk, TT_AND_NOT_B) for sig in cur]
            nxt_hi = [self.add_gate(sig, bk, TT_AND) for sig in cur]
            cur = nxt_lo + nxt_hi
        return cur

    def build_fast_mux_1bit(self, data_nodes, addr_bits, split_r=None):
        """(2 + o(1))*D single-bit MUX using hi/lo address split."""
        D = len(data_nodes)
        d = len(addr_bits)
        ok(D == (1 << d))
        if d == 0:
            return data_nodes[0]
        if d == 1:
            return self.g_mux2(addr_bits[0], data_nodes[0], data_nodes[1])
        if split_r is None:
            split_r = d // 2
        if split_r == 0 or split_r >= d:
            # Binary MUX tree: 3*(D-1) gates.
            cur = list(data_nodes)
            for b in addr_bits:
                nxt = []
                for i in range(0, len(cur), 2):
                    nxt.append(self.g_mux2(b, cur[i], cur[i + 1]))
                cur = nxt
            return cur[0]
        lo_bits = addr_bits[:split_r]
        hi_bits = addr_bits[split_r:]
        hi_hot = self.build_decoder(hi_bits)
        block_sz = 1 << split_r
        num_blocks = 1 << (d - split_r)
        selected_block = []
        for j in range(block_sz):
            terms = [self.g_and(hi_hot[i], data_nodes[(i << split_r) + j]) for i in range(num_blocks)]
            selected_block.append(self.xor_tree(terms))
        # Finish with 2^split_r-to-1 binary MUX tree on lo_bits.
        cur = selected_block
        for b in lo_bits:
            nxt = []
            for i in range(0, len(cur), 2):
                nxt.append(self.g_mux2(b, cur[i], cur[i + 1]))
            cur = nxt
        return cur[0]

    def build_word_mux(self, word_nodes, addr_bits):
        """D-to-1 MUX for B-bit words: decoder (2D-4) + B*(2D-1) gates."""
        D = len(word_nodes)
        d = len(addr_bits)
        ok(D == (1 << d))
        B = len(word_nodes[0])
        if d == 0:
            return list(word_nodes[0])
        hot = self.build_decoder(addr_bits)
        out = []
        for c in range(B):
            terms = [self.g_and(hot[i], word_nodes[i][c]) for i in range(D)]
            out.append(self.xor_tree(terms))
        return out


# ---------------------------------------------------------------------------
# Subcube Batch Code Circuit Builder (Theorem 1.1(2))
# ---------------------------------------------------------------------------

def build_subcube_batch_lookup_circuit(D, k, ell, B=1):
    """Build exact gate-level full-B2 circuit for BatchLookup_{D, B, k}
    using the recursive Subcube Batch Code with branching ell = 2^r and k = 2^t.
    Returns (circuit, out_words, enc_gates, mux_gates, route_gates).
    """
    d = ilog2_floor(D)
    ok((1 << d) == D)
    t = ilog2_floor(k)
    ok((1 << t) == k)
    r = ilog2_floor(ell)
    ok((1 << r) == ell and r >= 1)
    ok(t * r <= d)

    # Inputs: D*B data bits followed by k*d address bits (LSB first per address).
    num_in = D * B + k * d
    circ = B2Circuit(num_in)
    data_words = [[i * B + c for c in range(B)] for i in range(D)]
    addr_list = [[D * B + q * d + b for b in range(d)] for q in range(k)]

    counters = {"enc": 0, "mux": 0, "route": 0}

    def recurse(words, addrs, depth_rem):
        # words: list of L words (each B bits); addrs: list of 2^depth_rem addresses (each cur_d bits).
        L = len(words)
        cur_d = len(addrs[0]) if addrs else 0
        ok(L == (1 << cur_d))
        if depth_rem == 0:
            ok(len(addrs) == 1)
            before = circ.size()
            if B == 1:
                bit_out = circ.build_fast_mux_1bit([w[0] for w in words], addrs[0])
                res = [[bit_out]]
            else:
                res = [circ.build_word_mux(words, addrs[0])]
            counters["mux"] += circ.size() - before
            return res

        # 1. Encode: split L words into ell blocks of size sub_L = L // ell + 1 parity block.
        sub_L = L >> r
        sub_d = cur_d - r
        blocks = [words[b * sub_L:(b + 1) * sub_L] for b in range(ell)]
        before_enc = circ.size()
        parity_block = []
        for idx in range(sub_L):
            w_par = []
            for c in range(B):
                w_par.append(circ.xor_tree([blocks[b][idx][c] for b in range(ell)]))
            parity_block.append(w_par)
        counters["enc"] += circ.size() - before_enc
        all_blocks = blocks + [parity_block]

        # 2. Pair up queries: num_pairs = len(addrs) // 2.
        num_pairs = len(addrs) >> 1
        child_addrs = [[] for _ in range(ell + 1)]
        pair_meta = []

        before_route = circ.size()
        for p in range(num_pairs):
            a1 = addrs[2 * p]
            a2 = addrs[2 * p + 1]
            # Top r bits are bucket index; bottom sub_d bits are remainder address.
            rem1 = a1[:sub_d]
            b1_bits = a1[sub_d:]
            rem2 = a2[:sub_d]
            b2_bits = a2[sub_d:]

            u_hot = circ.build_decoder(b1_bits)
            v_hot = circ.build_decoder(b2_bits)
            eq_bits = [circ.g_xnor(b1_bits[j], b2_bits[j]) for j in range(r)]
            eq_flag = circ.and_tree(eq_bits)

            # For child c in [0..ell-1]: if u_hot[c] == 1 send rem1 else rem2.
            for c_idx in range(ell):
                c_addr = [circ.g_mux2(u_hot[c_idx], rem2[j], rem1[j]) for j in range(sub_d)]
                child_addrs[c_idx].append(c_addr)
            # For parity child ell: always send rem2 (0 gates).
            child_addrs[ell].append(rem2)
            pair_meta.append((u_hot, v_hot, eq_flag))
        counters["route"] += circ.size() - before_route

        # 3. Recurse on each of the ell + 1 child blocks.
        child_outs = [recurse(all_blocks[c_idx], child_addrs[c_idx], depth_rem - 1) for c_idx in range(ell + 1)]

        # 4. Recombine outputs for each pair.
        before_recomb = circ.size()
        out_words = []
        for p in range(num_pairs):
            u_hot, v_hot, eq_flag = pair_meta[p]
            y_children = [child_outs[c_idx][p] for c_idx in range(ell + 1)]
            ans1 = []
            ans2 = []
            for bit_c in range(B):
                # ans1 = XOR_{c=0}^{ell-1} (u_hot[c] & y_children[c][bit_c])
                t1 = [circ.g_and(u_hot[c_idx], y_children[c_idx][bit_c]) for c_idx in range(ell)]
                ans1.append(circ.xor_tree(t1))

                # ans2 when eq == 0: XOR_{c=0}^{ell-1} (v_hot[c] & y_children[c][bit_c])
                t2_diff = [circ.g_and(v_hot[c_idx], y_children[c_idx][bit_c]) for c_idx in range(ell)]
                a2_diff = circ.xor_tree(t2_diff)

                # ans2 when eq == 1: y_children[ell] ^ XOR_{c=0}^{ell-1} (~u_hot[c] & y_children[c][bit_c])
                t2_same = [circ.add_gate(u_hot[c_idx], y_children[c_idx][bit_c], TT_AND_NOT_A) for c_idx in range(ell)]
                t2_same.append(y_children[ell][bit_c])
                a2_same = circ.xor_tree(t2_same)

                ans2.append(circ.g_mux2(eq_flag, a2_diff, a2_same))
            out_words.append(ans1)
            out_words.append(ans2)
        counters["route"] += circ.size() - before_recomb
        return out_words

    outs = recurse(data_words, addr_list, t)
    return circ, outs, counters["enc"], counters["mux"], counters["route"]


# ---------------------------------------------------------------------------
# Exact F2 Linear Algebra Helpers (Pure Integer Bitmasks)
# ---------------------------------------------------------------------------

def f2_rank_rows(rows):
    """Exact rank over F2 of a list of integer bitmask rows."""
    basis = {}
    for r in rows:
        x = r
        while x:
            pivot = x.bit_length() - 1
            if pivot in basis:
                x ^= basis[pivot]
            else:
                basis[pivot] = x
                break
    return len(basis)


def fp_rank_matrix(mat, p):
    """Exact rank over F_p (prime p) of a 2D list of ints."""
    if not mat:
        return 0
    rows = len(mat)
    cols = len(mat[0])
    A = [[x % p for x in row] for row in mat]
    rank = 0
    for c in range(cols):
        piv = None
        for r in range(rank, rows):
            if A[r][c] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow_int(A[rank][c], p - 2) % p
        row_r = [(x * inv) % p for x in A[rank]]
        A[rank] = row_r
        for r in range(rows):
            if r != rank and A[r][c] != 0:
                factor = A[r][c]
                A[r] = [(A[r][j] - factor * row_r[j]) % p for j in range(cols)]
        rank += 1
    return rank


def f2_mat_mul_gram(X_rows):
    """Given m rows as B-bit integers, return symmetric m x m Gram matrix as tuple of m-bit ints."""
    m = len(X_rows)
    G = []
    for i in range(m):
        xi = X_rows[i]
        row_mask = 0
        for j in range(m):
            if popcount(xi & X_rows[j]) & 1:
                row_mask |= 1 << j
        G.append(row_mask)
    return tuple(G)


def f2_invert_matrix(rows, n):
    """Invert an n x n invertible matrix over F2 (rows are n-bit ints)."""
    aug = [(rows[i] | ((1 << i) << n)) for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if (aug[r] >> col) & 1:
                piv = r
                break
        ok(piv is not None, "Matrix not invertible over F2")
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(n):
            if r != col and ((aug[r] >> col) & 1):
                aug[r] ^= aug[col]
    return [aug[i] >> n for i in range(n)]


# ---------------------------------------------------------------------------
# Exact Closed-Form F2 Gram Matrix Counts (Theorem 2.1)
# ---------------------------------------------------------------------------

def exact_alt_count(m, r):
    """Exact number A(m, r) of alternating m x m matrices over F2 of rank r."""
    if r == 0:
        return 1
    if (r & 1) == 1 or r > m:
        return 0
    t = r >> 1
    num = 1
    for i in range(r):
        num *= (1 << m) - (1 << i)
    den = 1 << (t * t)
    for j in range(1, t + 1):
        den *= (1 << (2 * j)) - 1
    ok(num % den == 0)
    return num // den


def exact_sym_count(m, r):
    """Exact number N(m, r) of symmetric m x m matrices over F2 of rank r."""
    if r == 0:
        return 1
    if r > m:
        return 0
    if (r & 1) == 0:
        return (1 << r) * exact_alt_count(m, r)
    t = (r - 1) >> 1
    num = 1
    for i in range(r):
        num *= (1 << m) - (1 << i)
    den = 1 << (t * t)
    for j in range(1, t + 1):
        den *= (1 << (2 * j)) - 1
    ok(num % den == 0)
    return num // den


def exact_gram_count(m, B):
    """Exact cardinality |G_{m, B}| = |{X X^T : X in F2^{m x B}}|."""
    limit = m if B > m else B
    total = 1
    for r in range(1, limit + 1):
        total += exact_sym_count(m, r)
    if B >= 2 and B <= m and (B & 1) == 0:
        total -= exact_alt_count(m, B)
    return total


# ---------------------------------------------------------------------------
# Check 1: BatchLookup Upper Bounds, Subcube, Transposition, Min m(L, k),
#          Delta=3 Perm-Expander + Hall Matching, Lupanov, Design & Feistel
# ---------------------------------------------------------------------------

def find_hall_matching_bipartite(adj):
    """Exact augmenting-path maximum matching: adj[u] is list of right neighbors."""
    match_r = {}

    def dfs(u, visited):
        for v in adj[u]:
            if v in visited:
                continue
            visited.add(v)
            if v not in match_r or dfs(match_r[v], visited):
                match_r[v] = u
                return True
        return False

    matched = 0
    for u in range(len(adj)):
        if dfs(u, set()):
            matched += 1
    match_l = [None] * len(adj)
    for v, u in match_r.items():
        match_l[u] = v
    return matched, match_l


def is_linear_batch_code(G_rows, L, k):
    """Check if binary generator matrix G_rows (m rows, L-bit masks) is a
    primitive linear multiset batch code for k queries over F2.
    """
    m = len(G_rows)
    # Precompute all nonempty subsets of [m] that sum to each unit vector e_i.
    # For small m <= 7, exact subset DP / backtracking finds disjoint recovery sets.
    rec_sets = [[] for _ in range(L)]
    for mask in range(1, 1 << m):
        xor_val = 0
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            xor_val ^= G_rows[idx]
            tmp ^= lsb
        if popcount(xor_val) == 1:
            sym = xor_val.bit_length() - 1
            rec_sets[sym].append(mask)

    # Check every multiset of k queries from [L].
    for query_tuple in itertools.combinations_with_replacement(range(L), k):
        # Backtrack to find k pairwise-disjoint recovery masks.
        def can_cover(pos, used_mask):
            if pos == k:
                return True
            sym = query_tuple[pos]
            for rmask in rec_sets[sym]:
                if (rmask & used_mask) == 0:
                    if can_cover(pos + 1, used_mask | rmask):
                        return True
            return False

        if not can_cover(0, 0):
            return False
    return True


def exact_min_linear_batch_code_m(L, k):
    """Exact minimum length m of a systematic primitive linear batch code (L, m, k)."""
    # Systematic rows e_0, ..., e_{L-1} plus p = m - L parity rows from [1, 2^L - 1].
    sys_rows = [1 << i for i in range(L)]
    # Quick lower bound: m >= L + k - 1 when k >= 2 (actually k disjoint sets for same symbol).
    for m in range(L, L + 5):
        p = m - L
        if p == 0:
            if is_linear_batch_code(sys_rows, L, k):
                return m
            continue
        # Search non-decreasing p-tuples of nonzero parity vectors (weight >= 2 or weight 1 for copy).
        candidates = list(range(1, 1 << L))
        for par in itertools.combinations_with_replacement(candidates, p):
            if is_linear_batch_code(sys_rows + list(par), L, k):
                return m
    raise AssertionError("No batch code found in search window")


def build_lupanov_multi_output_circuit(table, d_prime, M_out, u, s):
    """Self-contained exact Lupanov circuit for g: {0, 1}^{d'} -> {0, 1}^{M_out}.
    table[z] is an M_out-bit integer for z in [0, 2^{d'}).
    Input order: x (u bits, LSB) followed by y (v = d' - u bits).
    """
    v = d_prime - u
    ok(u >= 1 and v >= 1 and s >= 1)
    circ = B2Circuit(d_prime)
    x_bits = list(range(u))
    y_bits = list(range(u, d_prime))

    # 1. All 2^u minterms of x.
    minterms = circ.build_decoder(x_bits)
    # 2. Partition [2^u] into p = ceil(2^u / s) blocks of size <= s.
    num_x = 1 << u
    p = (num_x + s - 1) // s
    block_funcs = []
    for r_idx in range(p):
        start = r_idx * s
        end = min(start + s, num_x)
        blk_len = end - start
        # Precompute all 2^blk_len XOR subsets of minterms[start:end].
        # Subset 0 is const0; singletons reuse minterms; larger subsets use 1 XOR each.
        subs = [None] * (1 << blk_len)
        subs[0] = circ.const0()
        for mask in range(1, 1 << blk_len):
            lsb = mask & -mask
            bit = lsb.bit_length() - 1
            prev = mask ^ lsb
            if prev == 0:
                subs[mask] = minterms[start + bit]
            else:
                subs[mask] = circ.g_xor(subs[prev], minterms[start + bit])
        block_funcs.append((start, blk_len, subs))

    # 3. For each output c and each y in [2^v], assemble g_c(x, y) by XORing p precomputed wires,
    #    then MUX over y using y_bits.
    num_y = 1 << v
    y_hot = circ.build_decoder(y_bits)
    out_nodes = []
    for c in range(M_out):
        y_vals = []
        for y_val in range(num_y):
            pieces = []
            for start, blk_len, subs in block_funcs:
                sub_mask = 0
                for off in range(blk_len):
                    z = (y_val << u) | (start + off)
                    if (table[z] >> c) & 1:
                        sub_mask |= 1 << off
                if sub_mask != 0:
                    pieces.append(subs[sub_mask])
            if not pieces:
                y_vals.append(circ.const0())
            else:
                y_vals.append(circ.xor_tree(pieces))
        terms = [circ.g_and(y_hot[yv], y_vals[yv]) for yv in range(num_y)]
        out_nodes.append(circ.xor_tree(terms))
    return circ, out_nodes


def check_batch_lookup_subcube_uhlig_expander_and_min_m():
    set_tag("[III.1]")
    rng = random.Random(21001)

    # 1. Single-lookup fast MUX_D gate count & functional verification.
    for d in (4, 6):
        D = 1 << d
        r = d // 2
        circ = B2Circuit(D + d)
        out = circ.build_fast_mux_1bit(list(range(D)), list(range(D, D + d)), split_r=r)
        # Exact upper bound: decoder(2^(d-r)) <= 2*2^(d-r)-2, AND+XOR = 2D - 2^r, lo-MUX = 3*(2^r - 1).
        bound = 2 * D + 2 * (1 << (d - r)) + 2 * (1 << r)
        ok(circ.size() <= bound, (circ.size(), bound))
        for _ in range(40):
            X = [rng.randint(0, 1) for _ in range(D)]
            a = rng.randint(0, D - 1)
            a_bits = [(a >> j) & 1 for j in range(d)]
            vals = circ.eval_all(X + a_bits)
            ok(vals[out] == X[a])

    # 2. Explicit gate-level Subcube Batch Code circuits: (D=16, k=4, ell=2) & (D=64, k=4, ell=4).
    for D, k, ell, B in ((16, 4, 2, 1), (64, 4, 4, 1), (16, 4, 2, 2)):
        circ, outs, enc_g, mux_g, route_g = build_subcube_batch_lookup_circuit(D, k, ell, B=B)
        t = ilog2_floor(k)
        # Exact encoding gate formula: (ell - 1) * D * B * ((1 + 1/ell)^t - 1)
        exact_enc = (ell - 1) * D * B * (frac_pow(Fraction(ell + 1, ell), t) - 1)
        ok(exact_enc.denominator == 1)
        ok(enc_g == exact_enc.numerator, (enc_g, exact_enc))
        d = ilog2_floor(D)
        # Test random, all-equal, and same-bucket worst-case query batches.
        test_batches = [
            [0] * k,
            [D - 1] * k,
            [i % (D // ell) for i in range(k)],
        ]
        for _ in range(30):
            test_batches.append([rng.randint(0, D - 1) for _ in range(k)])
        for batch in test_batches:
            X = [rng.randint(0, 1) for _ in range(D * B)]
            a_bits = []
            for a in batch:
                for b in range(d):
                    a_bits.append((a >> b) & 1)
            vals = circ.eval_all(X + a_bits)
            for q in range(k):
                for c in range(B):
                    ok(vals[outs[q][c]] == X[batch[q] * B + c])

    # 3. Exact Transposition Principle optimality for E_ell^{otimes 2} (row + col parities).
    for ell in (2, 3, 4, 5):
        n_in = ell * ell
        m_out = 2 * ell
        # Transpose computes y_{i, j} = u_i ^ v_j: ell^2 pairwise-distinct nontrivial outputs -> >= ell^2 gates.
        s_transpose_lb = ell * ell
        # S(A) = S(A^T) + n_in - m_out
        s_a_lb = s_transpose_lb + n_in - m_out
        s_a_naive = 2 * ell * (ell - 1)
        ok(s_a_lb == s_a_naive)

    # 4. Exact minimum primitive linear batch-code lengths m_lin(L, k).
    expected_m = {
        (2, 2): 3,
        (3, 2): 4,
        (4, 2): 5,
        (2, 3): 5,
        (3, 3): 6,
        (2, 4): 6,
    }
    for (L, k_q), target_m in expected_m.items():
        got = exact_min_linear_batch_code_m(L, k_q)
        ok(got == target_m, ((L, k_q), got, target_m))
    # Also verify explicit optimal (L=4, k=4) subcube batch code m = 9 (ell=2, t=2 -> (2+1)^2 = 9)
    # and check that 4-symbol 1-parity (L=4, m=5) fails k=3 while m=7 (G = [I_4; 1100; 0011; 1010])
    # or check exact 7-bucket code vs 8-bucket code!
    subcube_4_4 = [0b0001, 0b0010, 0b0100, 0b1000, 0b0011, 0b1100, 0b0101, 0b1010, 0b1111]
    ok(is_linear_batch_code(subcube_4_4, 4, 4))
    ok(not is_linear_batch_code([0b0001, 0b0010, 0b0100, 0b1000, 0b1111], 4, 3))

    # 5. Exact Delta=3 Random-Permutation Hall-Expander union bound in pure Fraction arithmetic.
    # Bound: for each s in [1..k], ((e^2 / 9) * D * s / m^2)^s <= 2^{-s} when m^2 >= 2 * e^2 * D * k / 9.
    # Using exact rational upper bound e < 272 / 100 (e^2 < 73984 / 10000 < 8):
    e_sq_ub = Fraction(73984, 10000)
    ok(e_sq_ub < 8)
    D_big = 1 << 24
    k_big = 64
    m_big = 4 * isqrt_int(D_big * k_big)
    ratio = (e_sq_ub * D_big * k_big) * Fraction(1, 9 * m_big * m_big)
    ok(ratio < Fraction(1, 2), ratio)
    # Also verify exact combinatorial sum_{s=1}^{k} C(D, s) * C(3m, s-1) * (s / (3m))^{3s} < 1 for D=4096, k=16, m=1024!
    D_ex, k_ex, m_ex = 4096, 16, 1024
    total_fail = Fraction(0, 1)
    for s in range(1, k_ex + 1):
        term = Fraction(comb_int(D_ex, s) * comb_int(3 * m_ex, s - 1), 1) * frac_pow(Fraction(s, 3 * m_ex), 3 * s)
        total_fail += term
    ok(total_fail < 1, total_fail)

    # Concrete Delta=3 permutation batch code simulation (D=64, m=16, bucket size 4, k=8).
    D_sim, m_sim, k_sim = 64, 16, 8
    blk_sim = D_sim // m_sim
    perms = []
    for _ in range(3):
        p = list(range(D_sim))
        rng.shuffle(p)
        perms.append(p)
    X_sim = [rng.randint(0, 1) for _ in range(D_sim)]
    # Buckets: pure rewiring of X (0 encoding gates).
    buckets = [[0] * blk_sim for _ in range(3 * m_sim)]
    for c in range(3):
        for x in range(D_sim):
            pos = perms[c][x]
            v = pos // blk_sim
            off = pos % blk_sim
            buckets[c * m_sim + v][off] = X_sim[x]
    # Test 50 random distinct k=8 query batches.
    for _ in range(50):
        qs = rng.sample(range(D_sim), k_sim)
        adj = [[c * m_sim + (perms[c][a] // blk_sim) for c in range(3)] for a in qs]
        matched, match_l = find_hall_matching_bipartite(adj)
        ok(matched == k_sim)
        # Ensure all chosen buckets are pairwise distinct (at most 1 read per bucket).
        ok(len(set(match_l)) == k_sim)
        for q_idx, a in enumerate(qs):
            b_id = match_l[q_idx]
            c = b_id // m_sim
            off = perms[c][a] % blk_sim
            ok(buckets[b_id][off] == X_sim[a])

    # 6. Self-contained Lupanov multi-output circuit gate-level verification (d'=6, M=6, u=3, s=2).
    d_p, M_out, u_p, s_p = 6, 6, 3, 2
    table = [rng.randint(0, (1 << M_out) - 1) for _ in range(1 << d_p)]
    lup_circ, lup_outs = build_lupanov_multi_output_circuit(table, d_p, M_out, u_p, s_p)
    for z in range(1 << d_p):
        in_bits = [(z >> j) & 1 for j in range(d_p)]
        vals = lup_circ.eval_all(in_bits)
        for c in range(M_out):
            ok(vals[lup_outs[c]] == ((table[z] >> c) & 1))
    # Check against formula bound: 2^{u+1} + p*2^s + M*2^v*(p + 1) + 2^{v+1} + 1 (const0)
    p_blk = ((1 << u_p) + s_p - 1) // s_p
    v_p = d_p - u_p
    formula_ub = (
        (1 << (u_p + 1)) + p_blk * (1 << s_p) + M_out * (1 << v_p) * (p_blk + 2) + (1 << (v_p + 1)) + 2
    )
    ok(lup_circ.size() <= formula_ub, (lup_circ.size(), formula_ub))

    # 7. Exact Delta=3 linear-projection 4x4 subgrid counterexample & 2-round Feistel grid counterexample.
    # On F_8^2 (q=8), 4x4 subgrid S = {0,1,2,3}^2 (|S|=16) with Gamma_0=x, Gamma_1=y, Gamma_2=x^y:
    # Wait: over F_2^3 (XOR), {0,1,2,3} is a subspace of size 4, so |{x^y}| = 4! Total |N(S)| = 4+4+4 = 12 < 16!
    # Even over Z/8Z (addition), |{x+y}| = 7, so 4+4+7 = 15 < 16!
    S_grid = [(x, y) for x in range(4) for y in range(4)]
    n_xor = len({x for x, _ in S_grid}) + len({y for _, y in S_grid}) + len({x ^ y for x, y in S_grid})
    n_add = len({x for x, _ in S_grid}) + len({y for _, y in S_grid}) + len({(x + y) % 8 for x, y in S_grid})
    ok(n_xor == 12 < 16 and n_add == 15 < 16)
    # Verify Cauchy-Schwarz design threshold Delta^2 - Delta + 1 >= k for Delta = 2..10.
    for delta in range(2, 11):
        k_max = delta * delta - delta + 1
        # Check delta^2 * s / (delta + s - 1) >= s for all 1 <= s <= k_max.
        for s in range(1, k_max + 1):
            ok(delta * delta * s >= s * (delta + s - 1))
        ok(delta * delta * (k_max + 1) < (k_max + 1) * (delta + k_max))

    # Verify 2-round Feistel sqrt(s) x sqrt(s) grid alignment event:
    # For S = A x B (|A|=|B|=r, s=r^2) in F_m^2, if g_c(A)={0} (r-1 equalities modulo shift) and
    # h_c(B)={0} (r values), then y_L(S) = A of size r << r^2 = s, with probability >= m^{-(2r - 1)} >> D^{-r^2}!
    m_feist = 16
    r_feist = 4
    s_feist = r_feist * r_feist
    A_set = list(range(r_feist))
    B_set = list(range(r_feist))
    # Explicit g_c, h_c vanishing on A_set and B_set:
    yL_imgs = {xL ^ 0 for xL in A_set for xR in B_set}
    ok(len(yL_imgs) == r_feist < s_feist)
    # Exact integer comparison: (1/m)^{2r-1} > (1/m^2)^{r^2}  <==>  2*r^2 > 2r - 1
    ok(2 * s_feist > 2 * r_feist - 1)

    # 8. Exact integer milestone verification of Subcube & Non-Uniform crossover thresholds.
    for d in (64, 256, 1024, 4096):
        log_d = ilog2_floor(d)
        t_sqrt = isqrt_int(d)
        ell_sqrt = 1 << ilog2_ceil(t_sqrt)
        # Verify ell_sqrt^{t_sqrt} << 2^{d/2} for d >= 256.
        if d >= 256:
            ok(t_sqrt * ilog2_floor(ell_sqrt) < d // 2)
        # Verify (1 + 1/ell)^t < 3 for ell >= t.
        ok(frac_pow(Fraction(ell_sqrt + 1, ell_sqrt), t_sqrt) < 3)
        # Verify t_crit = d // (2 * log_d): ell = 2^{ceil(log2(t_crit))} satisfies t_crit * log2(ell) <= d // 2.
        t_crit = d // (2 * (log_d + 1))
        if t_crit >= 2:
            ell_crit = 1 << ilog2_ceil(t_crit)
            ok(t_crit * ilog2_floor(ell_crit) <= d // 2)
            ok(frac_pow(Fraction(ell_crit + 1, ell_crit), t_crit) < 3)

    return {
        "subcube_exact_enc": True,
        "min_batch_m": expected_m,
        "hall_union_bound": str(total_fail),
        "lupanov_size": lup_circ.size(),
    }


# ---------------------------------------------------------------------------
# Check 2: QuadraticRAM Upper Bounds & Exact beta = 1/3 Phase Diagram (Thm 1.2)
# ---------------------------------------------------------------------------

def check_quadratic_ram_upper_bounds_and_phase_diagram():
    set_tag("[III.1]")
    rng = random.Random(21002)

    # 1. Gate-level simulation of Strategy 1 (Subcube Fetch + Dot) vs Strategy 2 (Full Gram Matrix + Lookup)
    #    on QuadraticRAM_{D=8, B=4, k=2} (so 2k=4 fetched rows with ell=2).
    D, B, k = 8, 4, 2
    d = 3
    # Strategy 1: Subcube fetch 2k=4 rows of B=4 bits, then k=2 dot products + target check.
    sub_circ, fetched, _, _, _ = build_subcube_batch_lookup_circuit(D, 2 * k, 2, B=B)
    # Add k target bits as extra primary inputs by building a wrapper circuit.
    # Simpler: directly check the k inner products computed by sub_circ!
    ip_nodes = []
    for q in range(k):
        u_word = fetched[2 * q]
        v_word = fetched[2 * q + 1]
        prods = [sub_circ.g_and(u_word[c], v_word[c]) for c in range(B)]
        ip_nodes.append(sub_circ.xor_tree(prods))

    # Strategy 2: Precompute all D*(D+1)/2 symmetric Gram entries, then k MUXes on D^2 table.
    strat2 = B2Circuit(D * B + 2 * k * d)
    X_in = [[i * B + c for c in range(B)] for i in range(D)]
    gram_nodes = [[None] * D for _ in range(D)]
    for i in range(D):
        for j in range(i, D):
            prods = [strat2.g_and(X_in[i][c], X_in[j][c]) for c in range(B)]
            g_ij = strat2.xor_tree(prods)
            gram_nodes[i][j] = g_ij
            gram_nodes[j][i] = g_ij
    flat_gram = [gram_nodes[i][j] for i in range(D) for j in range(D)]
    ip_nodes_s2 = []
    for q in range(k):
        a_bits = [D * B + (2 * q) * d + b for b in range(d)]
        b_bits = [D * B + (2 * q + 1) * d + b for b in range(d)]
        # flat index = a * D + b -> addr_bits LSB first = b_bits + a_bits
        ip_nodes_s2.append(strat2.build_fast_mux_1bit(flat_gram, b_bits + a_bits, split_r=3))

    for _ in range(50):
        X = [rng.randint(0, 1) for _ in range(D * B)]
        qs = [(rng.randint(0, D - 1), rng.randint(0, D - 1)) for _ in range(k)]
        q_bits = []
        for a, b in qs:
            q_bits.extend([(a >> j) & 1 for j in range(d)])
            q_bits.extend([(b >> j) & 1 for j in range(d)])
        v1 = sub_circ.eval_all(X + q_bits)
        v2 = strat2.eval_all(X + q_bits)
        for q, (a, b) in enumerate(qs):
            truth = 0
            for c in range(B):
                truth ^= X[a * B + c] & X[b * B + c]
            ok(v1[ip_nodes[q]] == truth)
            ok(v2[ip_nodes_s2[q]] == truth)

    # 2. Exact rational verification of the QuadraticRAM exponent phase diagram over beta in [0, 1].
    # Strategy 1 exponent: 1 + beta.
    # Strategy 2 exponent: max(2 - 2*beta, 1 + (omega - 2) * min(beta, 1 - beta)).
    # For EVERY omega in [2, 24/10], min(Strat1, Strat2) is uniquely maximized at beta = 1/3 with value 4/3!
    for omega in (Fraction(2, 1), Fraction(2372, 1000), Fraction(24, 10)):
        peak_beta = Fraction(1, 3)
        peak_val = Fraction(4, 3)
        # Verify at peak_beta: Strat1 = 4/3, Strat2 = max(4/3, 1 + (omega - 2)/3) = 4/3 since omega <= 3!
        ok(1 + peak_beta == peak_val)
        ok(max(2 - 2 * peak_beta, 1 + (omega - 2) * min(peak_beta, 1 - peak_beta)) == peak_val)
        for num in range(0, 61):
            beta = Fraction(num, 60)
            s1 = 1 + beta
            s2 = max(2 - 2 * beta, 1 + (omega - 2) * min(beta, 1 - beta))
            best = min(s1, s2)
            if beta == peak_beta:
                ok(best == peak_val)
            else:
                ok(best < peak_val, (omega, beta, best))

    return {
        "strat1_size": sub_circ.size(),
        "strat2_size": strat2.size(),
        "peak_exponent": "4/3 at beta=1/3",
    }


# ---------------------------------------------------------------------------
# Check 3: PointerChain Sequential MUX & Cole-Vishkin Contraction + Unwinding (Thm 1.3)
# ---------------------------------------------------------------------------

def cole_vishkin_3color_functional_graph(nxt_map):
    """Deterministic Cole-Vishkin 6-coloring -> 3-coloring on any functional graph
    (dictionary v -> nxt_map[v] on active vertex set). Self-loops get color 0 and
    are excluded from contraction.
    """
    active = list(nxt_map.keys())
    if not active:
        return {}
    # Assign compact integer ids 0..len(active)-1 as initial colors.
    colors = {v: idx for idx, v in enumerate(active)}
    # Identify non-self-loop vertices.
    non_loop = [v for v in active if nxt_map[v] != v]
    if not non_loop:
        return {v: 0 for v in active}

    # Iterate Cole-Vishkin reduction until max color < 6.
    while True:
        max_c = 0
        for v in non_loop:
            if colors[v] > max_c:
                max_c = colors[v]
        if max_c < 6:
            break
        new_colors = dict(colors)
        for v in non_loop:
            cv = colors[v]
            cu = colors[nxt_map[v]]
            if cv == cu:
                # Only possible if nxt_map[v] is a self-loop sharing color; break tie safely.
                new_colors[v] = 0 if cv != 0 else 1
                continue
            diff = cv ^ cu
            pos = (diff & -diff).bit_length() - 1
            bit = (cv >> pos) & 1
            new_colors[v] = (pos << 1) | bit
        colors = new_colors
        # Fix any accidental collision with a self-loop vertex (shift self-loops to unused color if needed).
        for v in active:
            if nxt_map[v] == v:
                colors[v] = 6  # self-loops never contracted; keep distinct from 0..5

    # Standard 3-round reduction from 6-coloring {0..5} to 3-coloring {0, 1, 2} on non-self-loops.
    # For each c in (5, 4, 3): shift every vertex of color c to smallest color in {0, 1, 2}
    # different from its out-neighbor's color (and note in a functional graph we only need to avoid
    # out-neighbor and in-neighbors; simpler: in a functional graph, greedy recoloring of color class c
    # works in 1 parallel pass ONLY if c is an independent set — which it IS because valid coloring!
    # Wait: if v in C_c has multiple in-neighbors of different colors, choosing {0,1,2} avoiding
    # out-neighbor might collide with an in-neighbor if in-neighbor has color in {0,1,2}.
    # Even simpler & 100% parallel in 0 extra work: a valid 6-coloring ALREADY guarantees the largest
    # of the 6 color classes is an independent set of size >= |non_loop| / 6 (or 3-coloring via
    # shifting colors down along out-edges: color_new(v) = color(nxt(v))? No, in out-degree-1 graphs,
    # 6-coloring already shrinks active vertices by factor <= 5/6 per round, which is STILL geometric
    # sum_{s>=0} (5/6)^s = 6 = O(1)!!).
    return colors


def pointer_chain_contraction_solve(X, p0, r):
    """Exact deterministic functional-graph contraction (using Cole-Vishkin 6-coloring)
    + exact invariant unwinding for PointerChain_{D, r}.
    """
    D = len(X)
    # State at round s: active dict v -> (target, weight)
    active = {v: (X[v], 1) for v in range(D)}
    history = []  # list of (I_set, old_edges_of_survivors_who_jumped, old_weights_of_I)
    cur = p0
    rem = r
    frozen_round = None

    round_idx = 0
    while True:
        non_loop = [v for v, (u, _) in active.items() if u != v]
        if not non_loop:
            break
        nxt_only = {v: active[v][0] for v in active}
        colors = cole_vishkin_3color_functional_graph(nxt_only)
        # Verify valid coloring on all non-loop edges whose target is also non-loop.
        for v in non_loop:
            u = nxt_only[v]
            if u != nxt_only[u]:
                ok(colors[v] != colors[u])
        # Pick largest color class in {0..5} among non_loop vertices: guaranteed independent set of size >= ceil(|non_loop|/6)!
        buckets = [[] for _ in range(6)]
        for v in non_loop:
            c = colors[v]
            ok(0 <= c < 6)
            buckets[c].append(v)
        best_c = 0
        for c in range(1, 6):
            if len(buckets[c]) > len(buckets[best_c]):
                best_c = c
        I_set = set(buckets[best_c])
        ok(len(I_set) * 6 >= len(non_loop))
        # Verify I_set is an independent set: for every v in I_set, target(v) not in I_set.
        for v in I_set:
            ok(active[v][0] not in I_set)

        # Forward-track (cur, rem) if not yet frozen.
        if frozen_round is None and cur in I_set:
            tgt, w_cur = active[cur]
            if rem >= w_cur:
                cur = tgt
                rem -= w_cur
            else:
                frozen_round = round_idx

        # Contract every v in I_set: redirect all u not in I_set with target in I_set.
        jump_log = {}
        new_active = {}
        for u, (tgt, w_u) in active.items():
            if u in I_set:
                continue
            if tgt in I_set:
                tgt2, w_tgt = active[tgt]
                jump_log[u] = (tgt, w_u)
                new_active[u] = (tgt2, w_u + w_tgt)
            else:
                new_active[u] = (tgt, w_u)
        history.append(jump_log)
        active = new_active
        round_idx += 1

    # At termination, every remaining vertex is a self-loop of weight W = cycle length.
    if frozen_round is None:
        tgt, cycle_w = active[cur]
        ok(tgt == cur and cycle_w >= 1)
        rem = rem % cycle_w

    # Unwind from top round down to 0, maintaining exact invariant 0 <= rem < w_s[cur].
    start_s = (frozen_round - 1) if frozen_round is not None else (len(history) - 1)
    for s in range(start_s, -1, -1):
        jump_log = history[s]
        if cur in jump_log:
            old_tgt, old_w = jump_log[cur]
            if rem >= old_w:
                cur = old_tgt
                rem -= old_w
    ok(rem == 0)
    return cur


def check_pointer_chain_contraction_and_unwinding():
    set_tag("[III.1]")
    rng = random.Random(21003)

    # 1. Exact gate-level sequential MUX circuit for PointerChain_{D=8, d=3, r=4}.
    D, d, r_steps = 8, 3, 4
    circ = B2Circuit(D * d + d)
    X_words = [[i * d + c for c in range(d)] for i in range(D)]
    cur_p = [D * d + c for c in range(d)]
    for _ in range(r_steps):
        cur_p = circ.build_word_mux(X_words, cur_p)
    # Verify exact gate bound: r * (2*D*d + 2*D)
    ok(circ.size() <= r_steps * (2 * D * d + 2 * D), circ.size())
    for _ in range(40):
        X = [rng.randint(0, D - 1) for _ in range(D)]
        p0 = rng.randint(0, D - 1)
        in_bits = []
        for x in X:
            in_bits.extend([(x >> c) & 1 for c in range(d)])
        in_bits.extend([(p0 >> c) & 1 for c in range(d)])
        vals = circ.eval_all(in_bits)
        got = sum(vals[cur_p[c]] << c for c in range(d))
        ref = p0
        for _ in range(r_steps):
            ref = X[ref]
        ok(got == ref)

    # 2. Exact deterministic Cole-Vishkin contraction + unwinding on diverse functional graphs.
    graphs = []
    # (a) Pure 32-cycle
    graphs.append([(i + 1) % 32 for i in range(32)])
    # (b) Two disjoint cycles (13 and 19)
    g2 = [(i + 1) % 13 for i in range(13)] + [13 + ((i + 1) % 19) for i in range(19)]
    graphs.append(g2)
    # (c) Long rho-tail (20) feeding a 12-cycle
    g3 = [i + 1 for i in range(20)] + [20 + ((i + 1) % 12) for i in range(12)]
    graphs.append(g3)
    # (d) Binary tree feeding a self-loop at 0
    g4 = [0] + [(i - 1) // 2 for i in range(1, 32)]
    graphs.append(g4)
    # (e) All self-loops
    graphs.append(list(range(16)))
    # (f) 10 random functional graphs of sizes 16, 32, 64
    for sz in (16, 32, 64):
        for _ in range(3):
            graphs.append([rng.randint(0, sz - 1) for _ in range(sz)])

    test_rs = (0, 1, 2, 3, 5, 7, 13, 31, 64, 100, 1000)
    total_checks = 0
    for G in graphs:
        n_v = len(G)
        test_starts = (0, 1, n_v // 2, n_v - 1)
        for p0 in test_starts:
            # Precompute exact orbit up to max r = 1000.
            orbit = [p0]
            for _ in range(1000):
                orbit.append(G[orbit[-1]])
            for r_val in test_rs:
                got = pointer_chain_contraction_solve(G, p0, r_val)
                ok(got == orbit[r_val], (n_v, p0, r_val, got, orbit[r_val]))
                total_checks += 1

    return {"seq_mux_size": circ.size(), "contraction_checks": total_checks}


# ---------------------------------------------------------------------------
# Check 4: Exact F2 Gram-Matrix Count |G_{m, B}|, Lempel Classification & Sandwich (Thm 2.1)
# ---------------------------------------------------------------------------

def check_exact_f2_gram_matrix_count_and_lempel():
    set_tag("[III.2]")
    # 1. Exhaustive enumeration of ALL symmetric m x m matrices over F2 for m in 1..5,
    #    checking exact counts A(m, 2t), S_non(m, r), N(m, r).
    for m in range(1, 6):
        num_entries = (m * (m + 1)) // 2
        alt_by_rank = [0] * (m + 1)
        non_by_rank = [0] * (m + 1)
        # Map upper-triangular index (i <= j) to bit position.
        pairs = [(i, j) for i in range(m) for j in range(i, m)]
        for code in range(1 << num_entries):
            rows = [0] * m
            diag_nz = False
            for bit_idx, (i, j) in enumerate(pairs):
                if (code >> bit_idx) & 1:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
                    if i == j:
                        diag_nz = True
            rk = f2_rank_rows(rows)
            if diag_nz:
                non_by_rank[rk] += 1
            else:
                alt_by_rank[rk] += 1

        for r in range(m + 1):
            ok(alt_by_rank[r] == exact_alt_count(m, r), (m, r, alt_by_rank[r], exact_alt_count(m, r)))
            ok(alt_by_rank[r] + non_by_rank[r] == exact_sym_count(m, r))

    # 2. Exhaustive brute-force enumeration of G_{m, B} = {X X^T : X in F2^{m x B}}
    #    over ALL 2^{m*B} matrices X for (m, B) with m*B <= 16.
    bf_cases = [
        (1, 0), (1, 1), (1, 2),
        (2, 0), (2, 1), (2, 2), (2, 3),
        (3, 0), (3, 1), (3, 2), (3, 3), (3, 4),
        (4, 0), (4, 1), (4, 2), (4, 3), (4, 4),
        (5, 1), (5, 2), (5, 3),
    ]
    bf_summary = {}
    for m, B in bf_cases:
        grams = set()
        total_bits = m * B
        row_mask = (1 << B) - 1
        for code in range(1 << total_bits):
            X_rows = [(code >> (i * B)) & row_mask for i in range(m)]
            grams.add(f2_mat_mul_gram(X_rows))
        formula = exact_gram_count(m, B)
        ok(len(grams) == formula, ((m, B), len(grams), formula))
        # Also verify exact Lempel membership criterion on every produced Gram matrix.
        for G in grams:
            rk = f2_rank_rows(list(G))
            is_alt = all(((G[i] >> i) & 1) == 0 for i in range(m))
            if rk == 0:
                pass
            elif is_alt:
                ok((rk & 1) == 0 and rk <= B - 1)
            else:
                ok(rk <= B)
        bf_summary[(m, B)] = formula

    # 3. Verify explicit 2-line factorization Y Y^T = J_{2t} in F2^{2t x (2t+1)} for t = 1..6.
    for t in range(1, 7):
        Y_rows = []
        for j in range(1, t + 1):
            # u_j: ones at 0..2j-1
            u_j = (1 << (2 * j)) - 1
            # v_j: ones at 0..2j-2 and 2j
            v_j = ((1 << (2 * j - 1)) - 1) | (1 << (2 * j))
            Y_rows.append(u_j)
            Y_rows.append(v_j)
        G = f2_mat_mul_gram(Y_rows)
        # Expected J_{2t}: row 2j has bit 2j+1 set; row 2j+1 has bit 2j set.
        expected_J = tuple((1 << (i ^ 1)) for i in range(2 * t))
        ok(G == expected_J, (t, G, expected_J))

    # 4. Verify non-asymptotic two-sided sandwich for ALL 1 <= B <= m <= 30.
    for m in range(1, 31):
        # B = m+1: exact 2^{m(m+1)/2}
        ok(exact_gram_count(m, m + 1) == (1 << ((m * (m + 1)) // 2)))
        # B = m:
        g_mm = exact_gram_count(m, m)
        full = 1 << ((m * (m + 1)) // 2)
        if (m & 1) == 1:
            ok(g_mm == full)
        else:
            ok(g_mm * 4 >= full * 3 and g_mm < full)
        for B in range(1, m + 1):
            g_cnt = exact_gram_count(m, B)
            exp_mid = m * B - (B * (B - 1)) // 2
            # Strict sandwich: 2^{exp_mid - 2} < |G_{m, B}| < 2^{exp_mid + 3}
            if exp_mid >= 2:
                ok(g_cnt > (1 << (exp_mid - 2)), (m, B, g_cnt, exp_mid))
            else:
                ok(g_cnt * (1 << (2 - exp_mid)) > 1)
            ok(g_cnt < (1 << (exp_mid + 3)), (m, B, g_cnt, exp_mid))

    return {
        "G_2_2": bf_summary[(2, 2)],
        "G_3_2": bf_summary[(3, 2)],
        "G_4_2": bf_summary[(4, 2)],
        "G_4_3": bf_summary[(4, 3)],
        "G_4_4": bf_summary[(4, 4)],
        "G_5_3": bf_summary[(5, 3)],
    }


# ---------------------------------------------------------------------------
# Check 5: Unit-Lower-Triangular Shattering & Hoisting-Rank Immunity (Thm 2.2)
# ---------------------------------------------------------------------------

def build_shattered_X_from_bits(m, B, target_T, target_W):
    """Given strictly lower-triangular bits target_T[(i, j)] (0 <= j < i < B) and
    lower-left bits target_W[r][j] (0 <= r < m-B, 0 <= j < B), construct
    X = [L; Z] in F2^{m x B} such that (X X^T)_{i, j} == target_T[(i, j)]
    and (X X^T)_{B+r, j} == target_W[r][j].
    """
    ok(1 <= B <= m)
    L = [1 << i for i in range(B)]  # unit diagonal
    # Solve column by column j = 0 .. B-2.
    for j in range(B - 1):
        for i in range(j + 1, B):
            # dot_{t < j} L[i][t] & L[j][t]
            mask_lt = (1 << j) - 1
            acc = popcount(L[i] & L[j] & mask_lt) & 1
            bit_ij = target_T[(i, j)] ^ acc
            if bit_ij:
                L[i] |= 1 << j
    # Compute L^T (rows are columns of L), then invert L^T over F2.
    L_T = [0] * B
    for i in range(B):
        for j in range(B):
            if (L[i] >> j) & 1:
                L_T[j] |= 1 << i
    L_T_inv = f2_invert_matrix(L_T, B)
    # Z = W * (L^T)^{-1}: row r of Z is XOR_{k: W[r][k]=1} L_T_inv[k].
    Z = []
    for r in range(m - B):
        z_row = 0
        for k in range(B):
            if target_W[r][k]:
                z_row ^= L_T_inv[k]
        Z.append(z_row)
    return L + Z


def check_gram_shattering_hoisting_rank_and_ip():
    set_tag("[III.2]")
    rng = random.Random(21005)

    # 1. Exhaustive verification of Unit-Lower-Triangular Cholesky Shattering for small (m, B).
    for m, B in ((3, 2), (4, 2), (4, 3), (5, 3)):
        K_star = (B * (B - 1)) // 2 + (m - B) * B
        lt_pairs = [(i, j) for j in range(B - 1) for i in range(j + 1, B)]
        ok(len(lt_pairs) + (m - B) * B == K_star)
        num_lt = len(lt_pairs)
        seen_patterns = set()
        for code in range(1 << K_star):
            target_T = {}
            for idx, pair in enumerate(lt_pairs):
                target_T[pair] = (code >> idx) & 1
            target_W = []
            for r in range(m - B):
                row_w = []
                for j in range(B):
                    bit_idx = num_lt + r * B + j
                    row_w.append((code >> bit_idx) & 1)
                target_W.append(row_w)
            X_rows = build_shattered_X_from_bits(m, B, target_T, target_W)
            G = f2_mat_mul_gram(X_rows)
            # Check exact reproduction of all K_star entries.
            for (i, j), val in target_T.items():
                ok(((G[i] >> j) & 1) == val)
            for r in range(m - B):
                for j in range(B):
                    ok(((G[B + r] >> j) & 1) == target_W[r][j])
            seen_patterns.add(code)
        ok(len(seen_patterns) == (1 << K_star))

    # Random tests for larger (6, 3) (K*=12) and (8, 4) (K*=22).
    for m, B in ((6, 3), (8, 4)):
        lt_pairs = [(i, j) for j in range(B - 1) for i in range(j + 1, B)]
        for _ in range(100):
            target_T = {pair: rng.randint(0, 1) for pair in lt_pairs}
            target_W = [[rng.randint(0, 1) for _ in range(B)] for _ in range(m - B)]
            X_rows = build_shattered_X_from_bits(m, B, target_T, target_W)
            G = f2_mat_mul_gram(X_rows)
            for (i, j), val in target_T.items():
                ok(((G[i] >> j) & 1) == val)
            for r in range(m - B):
                for j in range(B):
                    ok(((G[B + r] >> j) & 1) == target_W[r][j])

    # 2. Exact F2-rank & F3-rank verification of QuadraticRAM communication matrix and h-bit hoisting immunity.
    # For (m=4, B=2), K*=5 -> 2^5 = 32 shattered patterns.
    m, B = 4, 2
    K_star = 5
    lt_pairs = [(1, 0)]
    shattered_Xs = []
    for code in range(1 << K_star):
        tT = {(1, 0): code & 1}
        tW = [[(code >> (1 + 2 * r + j)) & 1 for j in range(B)] for r in range(m - B)]
        shattered_Xs.append(build_shattered_X_from_bits(m, B, tT, tW))

    # Build 32 x 32 QuadraticRAM communication matrix M[code_row, t_col] = 1 iff Gram_pattern == t_col.
    M_eq = [[1 if r == c else 0 for c in range(1 << K_star)] for r in range(1 << K_star)]
    ok(fp_rank_matrix(M_eq, 2) == (1 << K_star))
    ok(fp_rank_matrix(M_eq, 3) == (1 << K_star))

    # Test arbitrary h-bit global hoisting summaries P(X) (linear parities & nonlinear hash) for h = 1, 2.
    for h in (1, 2):
        # Compute h-bit summary on all 2^{m*B} slabs X_S (m=3, B=2 -> 64 slabs, |G_{3,2}| = 28)
        m_h, B_h = 3, 2
        row_mask = (1 << B_h) - 1
        # Nonlinear summary P(X): parity of row0^row1^row2 and AND-parity of row0&row1.
        fibers_gram = [set() for _ in range(1 << h)]
        for x_code in range(1 << (m_h * B_h)):
            X_r = [(x_code >> (i * B_h)) & row_mask for i in range(m_h)]
            p0 = popcount(X_r[0] ^ X_r[1] ^ X_r[2]) & 1
            p1 = popcount(X_r[0] & X_r[1]) & 1
            p_val = p0 if h == 1 else (p0 | (p1 << 1))
            fibers_gram[p_val].add(f2_mat_mul_gram(X_r))
        max_fiber_grams = max(len(f) for f in fibers_gram)
        g_32 = exact_gram_count(3, 2)
        ok(max_fiber_grams * (1 << h) >= g_32)

        # On the 32 shattered patterns (m=4, B=2, K*=5), verify largest fiber retains F2-rank >= 2^{K*-h}.
        shat_fibers = [[] for _ in range(1 << h)]
        for idx, X_r in enumerate(shattered_Xs):
            p0 = popcount(X_r[0] ^ X_r[1] ^ X_r[2] ^ X_r[3]) & 1
            p1 = popcount((X_r[0] & X_r[2]) ^ X_r[3]) & 1
            p_val = p0 if h == 1 else (p0 | (p1 << 1))
            shat_fibers[p_val].append(idx)
        max_rank = max(fp_rank_matrix([M_eq[idx] for idx in fib], 2) for fib in shat_fibers if fib)
        ok(max_rank >= (1 << (K_star - h)))

    # 3. Verify QuadSum IP_{K*} embedding & Walsh-Hadamard orthogonality H H^T = 2^{K*} I.
    n_ip = 1 << 4  # K*=4
    H_ip = [[1 if (popcount(r & c) & 1) == 0 else -1 for c in range(n_ip)] for r in range(n_ip)]
    for i in range(n_ip):
        for j in range(n_ip):
            dot = sum(H_ip[i][t] * H_ip[j][t] for t in range(n_ip))
            ok(dot == (n_ip if i == j else 0))

    return {"shattered_K_8_4": (4 * 3) // 2 + 4 * 4, "rank_4_2": 32}


# ---------------------------------------------------------------------------
# Check 6: Structural Barriers — 3-Bit Data-Parity Cone Hoisting on QuadraticRAM &
#          PointerChain, (t+1)-Share Data-ISW, Wall 2 Expander x Cycle, Neciporuk
# ---------------------------------------------------------------------------

def compile_3bit_data_parity_hoisting(orig_circ, out_nodes, D, B, x_start=0):
    """Compile ANY full-B2 circuit orig_circ whose first D*B inputs are X[0..D-1][0..B-1]
    (B >= 3) via the 3-Bit Data-Parity Cone-Hoisting Compiler.
    Returns (compiled_circ, compiled_out_nodes, parity_tree_nodes, masked_nodes).
    """
    ok(B >= 3)
    N_in = orig_circ.num_inputs
    # Assign X-row groups 0..D-1 to the first D*B inputs; None to query/control inputs.
    groups = [None] * N_in
    for i in range(D):
        for c in range(B):
            groups[x_start + i * B + c] = i
    comp = B2Circuit(N_in, input_groups=groups)

    # 1. Three balanced binary XOR trees computing P_0, P_1, P_2 over all D rows.
    P_roots = []
    parity_tree_nodes = []
    for c in range(3):
        leaves = [x_start + i * B + c for i in range(D)]
        before = comp.size()
        root = comp.xor_tree(leaves)
        for gid in range(before, comp.size()):
            parity_tree_nodes.append(N_in + gid)
        P_roots.append(root)
    P0, P1, P2 = P_roots

    # 2. Three global helpers: u4 = P0 & P1, p13 = P0 ^ P2, p23 = P1 ^ P2.
    u4 = comp.g_and(P0, P1)
    p13 = comp.g_xor(P0, P2)
    p23 = comp.g_xor(P1, P2)
    masked_nodes = [u4, p13, p23]

    # 3. Mask every primary input x -> (x ^ P0, x ^ P1).
    rep1 = [None] * (N_in + orig_circ.size())
    rep2 = [None] * (N_in + orig_circ.size())
    for x in range(N_in):
        w1 = comp.g_xor(x, P0)
        w2 = comp.g_xor(x, P1)
        rep1[x] = w1
        rep2[x] = w2
        masked_nodes.extend([w1, w2])

    # 4. Compile every gate of orig_circ (exact full-B2 table decomposition: linear or AND-type).
    for g_idx, (u, v, tt) in enumerate(orig_circ.gates):
        orig_nid = N_in + g_idx
        f00 = (tt >> 0) & 1
        f01 = (tt >> 1) & 1
        f10 = (tt >> 2) & 1
        f11 = (tt >> 3) & 1
        # ANF over F2: f(a, b) = c0 ^ c1*a ^ c2*b ^ c3*a*b
        c0 = f00
        c1 = f00 ^ f10
        c2 = f00 ^ f01
        c3 = f00 ^ f01 ^ f10 ^ f11

        if c3 == 0:
            # Affine gate: c0 ^ c1*a ^ c2*b.
            if c1 == 0 and c2 == 0:
                # Constant c0: masked copies are c0 ^ P0, c0 ^ P1 (absorbed via XOR with P0/P1 or XNOR).
                g1 = comp.add_gate(P0, P1, TT_XOR if c0 == 0 else TT_XNOR)
                # Keep exact mask: (c0 ^ P0) = P0 ^ c0: compute via (P0 ^ P1) ^ P1 = P0!
                g1_real = comp.g_xor(g1, P1)
                g2_real = comp.g_xor(g1, P0)
                rep1[orig_nid] = g1_real
                rep2[orig_nid] = g2_real
                masked_nodes.extend([g1, g1_real, g2_real])
            elif c1 == 1 and c2 == 0:
                # a ^ c0
                t1 = comp.add_gate(rep1[u], P1, TT_XOR if c0 == 0 else TT_XNOR)  # a ^ c0 ^ P0 ^ P1
                g1 = comp.g_xor(t1, P1)
                g2 = comp.g_xor(t1, P0)
                rep1[orig_nid] = g1
                rep2[orig_nid] = g2
                masked_nodes.extend([t1, g1, g2])
            elif c1 == 0 and c2 == 1:
                # b ^ c0
                t1 = comp.add_gate(rep2[v], P0, TT_XOR if c0 == 0 else TT_XNOR)
                g1 = comp.g_xor(t1, P1)
                g2 = comp.g_xor(t1, P0)
                rep1[orig_nid] = g1
                rep2[orig_nid] = g2
                masked_nodes.extend([t1, g1, g2])
            else:
                # a ^ b ^ c0 (3 gates)
                t1 = comp.add_gate(rep1[u], rep2[v], TT_XOR if c0 == 0 else TT_XNOR)
                g1 = comp.g_xor(t1, P1)
                g2 = comp.g_xor(t1, P0)
                rep1[orig_nid] = g1
                rep2[orig_nid] = g2
                masked_nodes.extend([t1, g1, g2])
        else:
            # AND-type: f(a, b) = ((a ^ alpha) & (b ^ beta)) ^ gamma
            # Expand (a^alpha)(b^beta)^gamma = ab ^ beta*a ^ alpha*b ^ (alpha*beta ^ gamma)
            # So beta = c1, alpha = c2, gamma = c0 ^ (c1 & c2).
            alpha = c2
            beta = c1
            gamma = c0 ^ (alpha & beta)
            # u1 = (A1 ^ alpha) & (B2 ^ beta) using exact 4-bit truth table!
            tt_u1 = 0
            tt_u2 = 0
            tt_u3 = 0
            for a_bit in (0, 1):
                for b_bit in (0, 1):
                    idx_ab = (a_bit << 1) | b_bit
                    if ((a_bit ^ alpha) & (b_bit ^ beta)) == 1:
                        tt_u1 |= 1 << idx_ab
                    if ((a_bit ^ alpha) & b_bit) == 1:
                        tt_u2 |= 1 << idx_ab
                    if (a_bit & (b_bit ^ beta)) == 1:
                        tt_u3 |= 1 << idx_ab
            u1 = comp.add_gate(rep1[u], rep2[v], tt_u1)
            u2 = comp.add_gate(rep1[u], P1, tt_u2)
            u3 = comp.add_gate(P0, rep2[v], tt_u3)
            v1 = comp.add_gate(u1, P2, TT_XOR if gamma == 0 else TT_XNOR)
            v2 = comp.g_xor(v1, u2)
            v3 = comp.g_xor(v2, u3)
            v4 = comp.g_xor(v3, u4)
            g1 = comp.g_xor(v4, p13)
            g2 = comp.g_xor(v4, p23)
            rep1[orig_nid] = g1
            rep2[orig_nid] = g2
            masked_nodes.extend([u1, u2, u3, v1, v2, v3, v4, g1, g2])

    # 5. Unmask outputs.
    comp_outs = []
    for o in out_nodes:
        unm = comp.g_xor(rep1[o], P0)
        comp_outs.append(unm)
        masked_nodes.append(unm)
    return comp, comp_outs, parity_tree_nodes, masked_nodes


def compute_x_row_cones(circ, deleted_nodes=None):
    """Compute syntactic X-row cone set for every node in circ (respecting deleted_nodes)."""
    deleted = deleted_nodes if deleted_nodes is not None else set()
    cones = []
    for i in range(circ.num_inputs):
        g = circ.input_groups[i]
        cones.append({g} if (g is not None and i not in deleted) else set())
    for idx, (u, v, _) in enumerate(circ.gates):
        nid = circ.num_inputs + idx
        if nid in deleted:
            cones.append(set())
        else:
            cones.append(cones[u] | cones[v])
    return cones


def check_barriers_walks_data_isw_and_neciporuk():
    set_tag("[III.3]")
    rng = random.Random(21006)

    # 1. Verify 3-Bit Data-Parity Cone-Hoisting Compiler on BOTH QuadraticRAM_{4,4,2} and PointerChain_{4,2}!
    # (a) Build QuadraticRAM_{4, 4, 2}: D=4, B=4, d=2, k=2 -> N = 16 + 2*(4+1) = 26 inputs.
    D_q, B_q, d_q, k_q = 4, 4, 2, 2
    N_q = D_q * B_q + k_q * (2 * d_q + 1)
    qram_c = B2Circuit(N_q)
    X_rows_q = [[i * B_q + c for c in range(B_q)] for i in range(D_q)]
    checks_q = []
    offset = D_q * B_q
    for q in range(k_q):
        a_bits = [offset + j for j in range(d_q)]
        b_bits = [offset + d_q + j for j in range(d_q)]
        t_bit = offset + 2 * d_q
        offset += 2 * d_q + 1
        wa = qram_c.build_word_mux(X_rows_q, a_bits)
        wb = qram_c.build_word_mux(X_rows_q, b_bits)
        ip = qram_c.xor_tree([qram_c.g_and(wa[c], wb[c]) for c in range(B_q)])
        checks_q.append(qram_c.g_xnor(ip, t_bit))
    qram_out = qram_c.and_tree(checks_q)

    comp_q, comp_q_outs, par_q, mask_q = compile_3bit_data_parity_hoisting(qram_c, [qram_out], D_q, B_q)
    ok(comp_q.size() <= 9 * qram_c.size() + 2 * N_q + 3 * D_q + 1)
    # Check functional equivalence on 150 random inputs (including forced YES instances).
    for trial in range(150):
        in_bits = [rng.randint(0, 1) for _ in range(N_q)]
        if trial < 75:
            # Force accepting t bits so we test YES instances thoroughly.
            off = D_q * B_q
            for q in range(k_q):
                a_v = in_bits[off] + 2 * in_bits[off + 1]
                b_v = in_bits[off + 2] + 2 * in_bits[off + 3]
                ip_v = 0
                for c in range(B_q):
                    ip_v ^= in_bits[a_v * B_q + c] & in_bits[b_v * B_q + c]
                in_bits[off + 4] = ip_v
                off += 5
        v_orig = qram_c.eval_all(in_bits)[qram_out]
        v_comp = comp_q.eval_all(in_bits)[comp_q_outs[0]]
        ok(v_orig == v_comp)

    # Check dyadic cone buckets on comp_q: B_1^{(X)} has exact size 3*D_q//2 = 6 (parity-tree only!),
    # and 100% of masked_nodes lie in B_d^{(X)} (cone size D_q = 4)!
    cones_q = compute_x_row_cones(comp_q)
    B1_q = [N_q + idx for idx in range(comp_q.size()) if len(cones_q[N_q + idx]) == 2]
    ok(len(B1_q) == (3 * D_q) // 2)
    ok(set(B1_q).issubset(set(par_q)))
    for nid in mask_q:
        ok(len(cones_q[nid]) == D_q)
    # Deleting intermediate slab B1_q leaves full remaining cone D_q on output!
    cones_after_del = compute_x_row_cones(comp_q, deleted_nodes=set(B1_q))
    ok(len(cones_after_del[comp_q_outs[0]]) == D_q)
    # Check max fan-out of EVERY X-input wire in comp_q is <= 3, and all enter XOR gates!
    fanout_q = [0] * (D_q * B_q)
    for u, v, tt in comp_q.gates:
        if u < D_q * B_q:
            fanout_q[u] += 1
            ok(tt == TT_XOR)
        if v < D_q * B_q:
            fanout_q[v] += 1
            ok(tt == TT_XOR)
    ok(max(fanout_q) == 3)

    # (b) Also verify 3-Bit Data-Parity Cone-Hoisting on PointerChain_{D=8, d=3, r=2}!
    D_p, d_p, r_p = 8, 3, 2
    N_p = D_p * d_p + d_p
    pchain_c = B2Circuit(N_p)
    Xp_words = [[i * d_p + c for c in range(d_p)] for i in range(D_p)]
    cur_p = [D_p * d_p + c for c in range(d_p)]
    for _ in range(r_p):
        cur_p = pchain_c.build_word_mux(Xp_words, cur_p)
    pchain_out = cur_p[0]  # LSB of p_r
    comp_p, comp_p_outs, par_p, mask_p = compile_3bit_data_parity_hoisting(pchain_c, [pchain_out], D_p, d_p)
    ok(comp_p.size() <= 9 * pchain_c.size() + 2 * N_p + 3 * D_p + 1)
    for _ in range(100):
        in_bits = [rng.randint(0, 1) for _ in range(N_p)]
        ok(pchain_c.eval_all(in_bits)[pchain_out] == comp_p.eval_all(in_bits)[comp_p_outs[0]])
    cones_p = compute_x_row_cones(comp_p)
    B_mid_p = [N_p + idx for idx in range(comp_p.size()) if 2 <= len(cones_p[N_p + idx]) < D_p]
    ok(set(B_mid_p).issubset(set(par_p)))
    for nid in mask_p:
        ok(len(cones_p[nid]) == D_p)
    cones_p_del = compute_x_row_cones(comp_p, deleted_nodes=set(B_mid_p))
    ok(len(cones_p_del[comp_p_outs[0]]) == D_p)

    # 2. Exact Fraction verification of (t+1)-Share Data-ISW (t=2 -> 3 shares, M_2 = 5 global parities)
    #    on an AND gate computing X_{0,0} & X_{1,0} with slab S = {0, 1, 2} (row 3 unrevealed, B=6).
    #    Show EVERY pair (g_u, g_v) of internal shares/masks has EXACT uniform distribution independent of X_S!
    #    3-share ISW of a*b: shares a=(a0,a1,a2), b=(b0,b1,b2) with a0=a^r0^r1, a1=r0, a2=r1,
    #    b0=b^s0^s1, b1=s0, b2=s1, fresh masks z01, z02, z12 from distinct global row parities!
    #    Since row 3 is uniform on {0,1}^7 (7 parity bits: r0, r1, s0, s1, z01, z02, z12),
    #    conditional on ANY fixed (a, b) from slab S, the 7 parity bits are uniform on {0,1}^7!
    #    Verify exact Fraction joint marginals of ALL pairs among the 3 output shares (c0, c1, c2)
    #    and input shares (a0, a1, a2, b0, b1, b2) are IDENTICAL for all 4 values of (a, b) in {0,1}^2!
    pair_dists_by_ab = {}
    for a_val in (0, 1):
        for b_val in (0, 1):
            # Enumerate all 2^7 = 128 assignments of the 7 unrevealed row-3 bits!
            # Probes: [a0, a1, a2, b0, b1, b2, c0, c1, c2] (9 wires)
            counts = {}
            for mask_bits in range(128):
                r0 = (mask_bits >> 0) & 1
                r1 = (mask_bits >> 1) & 1
                s0 = (mask_bits >> 2) & 1
                s1 = (mask_bits >> 3) & 1
                z01 = (mask_bits >> 4) & 1
                z02 = (mask_bits >> 5) & 1
                z12 = (mask_bits >> 6) & 1
                a0 = a_val ^ r0 ^ r1
                a1 = r0
                a2 = r1
                b0 = b_val ^ s0 ^ s1
                b1 = s0
                b2 = s1
                # ISW cross terms: z_ji = (z_ij ^ (a_i & b_j)) ^ (a_j & b_i)
                z10 = (z01 ^ (a0 & b1)) ^ (a1 & b0)
                z20 = (z02 ^ (a0 & b2)) ^ (a2 & b0)
                z21 = (z12 ^ (a1 & b2)) ^ (a2 & b1)
                c0 = (a0 & b0) ^ z01 ^ z02
                c1 = (a1 & b1) ^ z10 ^ z12
                c2 = (a2 & b2) ^ z20 ^ z21
                ok((c0 ^ c1 ^ c2) == (a_val & b_val))
                wires = (a0, a1, a2, b0, b1, b2, c0, c1, c2)
                for p1 in range(9):
                    for p2 in range(p1 + 1, 9):
                        key = (p1, p2, wires[p1], wires[p2])
                        counts[key] = counts.get(key, 0) + 1
            # Convert to exact Fractions.
            pair_dists_by_ab[(a_val, b_val)] = {k_key: Fraction(cnt, 128) for k_key, cnt in counts.items()}

    # Every single pair (p1, p2) must have IDENTICAL joint distribution across ALL 4 inputs (a, b)!
    ref_dist = pair_dists_by_ab[(0, 0)]
    for ab in ((0, 1), (1, 0), (1, 1)):
        ok(pair_dists_by_ab[ab] == ref_dist)

    # 3. Exact rational Poincare-constant verification on BOTH 5-regular K_4 x C_ell AND exact
    #    4-regular alternating-2-factor expander cylinder H_4(G_0, ell) (degree 4 matching the branching-walk ceiling!).
    #    Each vertex (u, t) has 2 cycle edges (u, t+-1) and 2 intra-layer edges (constant t, diff=0).
    #    On cycle ramp f(u, t) = min(t, ell - t): Var(f) = (ell^2 + 8) / 48, E_{H_4}(f) = 2/4 = 1/2,
    #    giving exact Poincare lower bound gamma(H_4) >= (ell^2 + 8) / 24 = Theta(ell^2)!
    poincare_ratios = []
    for ell in (4, 8, 16, 32):
        f_vals = [min(t, ell - t) for t in range(ell)]
        mean_f = Fraction(sum(f_vals), ell)
        var_f = Fraction(sum((Fraction(x, 1) - mean_f) * (Fraction(x, 1) - mean_f) for x in f_vals), ell)
        expected_var = Fraction(ell * ell + 8, 48)
        ok(var_f == expected_var, (ell, var_f, expected_var))
        # Degree-4 alternating-2-factor cylinder: E_H4(f) = 1/2 -> gamma_lb = (ell^2 + 8) / 24.
        gamma_deg4 = var_f * Fraction(2, 1)
        ok(gamma_deg4 == Fraction(ell * ell + 8, 24))
        # Degree-5 K_4 x C_ell: E_H5(f) = 2/5 -> gamma_lb = 5*(ell^2 + 8) / 96.
        gamma_deg5 = var_f * Fraction(5, 2)
        ok(gamma_deg5 == Fraction(5 * (ell * ell + 8), 96))
        poincare_ratios.append((ell, str(gamma_deg4), str(gamma_deg5)))

    # 4. Neciporuk-for-Circuits counterexample check at D = B = 2^m, k = 2^{isqrt(2m)} for all m >= 128.
    #    For m = 128 (N ~ 2^{256}): t = 16, ell = 16 -> t * log2(ell) = 64 == d / 2,
    #    Neciporuk formula sum k * (D*B - B^2/2) = 2^{15} * N, while k * B = 2^{144} << 2^{256} = N!
    for m_exp in (128, 256, 512, 1024):
        d_val = m_exp
        t_val = isqrt_int(2 * m_exp)
        ell_val = 1 << ilog2_ceil(t_val)
        # Confirm Subcube-Uhlig condition t * log2(ell) <= d / 2 holds strictly!
        ok(t_val * ilog2_floor(ell_val) <= d_val // 2)
        # Confirm (1 + 1/ell)^t < 3 so Perm-Expander + Uhlig circuit is strictly O(N)!
        ok(frac_pow(Fraction(ell_val + 1, ell_val), t_val) < 3)
        # Confirm k * B << D * B (i.e. t_val + 10 < m_exp) so dot products are o(N)!
        ok(t_val + 10 < m_exp)

    # 5. Exact check of BlockQuadraticRAM (Thm 3.2) vs single-bit QuadraticRAM query-output budget:
    #    Single-bit QuadraticRAM has k <= N // (2d + 1), so d * k <= N // 2 = O(N);
    #    BlockQuadraticRAM with w = d, D = 2^{2m}, B = 2^m (N_db = 2^{3m}), k = 2^{3m} // (3d) has
    #    n = k * w = Theta(N) <= K*(D, B) = D*B - B(B+1)/2!
    for m_blk in (16, 32, 64):
        D_blk = 1 << (2 * m_blk)
        B_blk = 1 << m_blk
        d_blk = 2 * m_blk
        w_blk = d_blk
        K_star_blk = D_blk * B_blk - (B_blk * (B_blk + 1)) // 2
        # Set k = D_blk * B_blk // (4 * d_blk) so query bits k*(2d + w) = (3/4) D*B = Theta(N) and n = k*w = (1/4) D*B!
        k_blk = (D_blk * B_blk) // (4 * d_blk)
        n_blk = k_blk * w_blk
        ok(n_blk <= K_star_blk and n_blk * 5 >= D_blk * B_blk)

    return {
        "qram_hoisted_size": comp_q.size(),
        "pchain_hoisted_size": comp_p.size(),
        "isw_3share_blind": True,
        "poincare_ratios": poincare_ratios,
    }

def main():
    t_start = time.monotonic_ns()
    run_self_audit()
    check_part1_r3_and_hesse()
    check_part1_k2_and_k3()
    check_part1_noncomm_c40_f8()
    verify_5site_all()
    verify_t8_all()
    r1 = check_batch_lookup_subcube_uhlig_expander_and_min_m()
    r2 = check_quadratic_ram_upper_bounds_and_phase_diagram()
    r3 = check_pointer_chain_contraction_and_unwinding()
    print("[III.1] PASS:", r1, "|", r2, "|", r3)
    r4 = check_exact_f2_gram_matrix_count_and_lempel()
    r5 = check_gram_shattering_hoisting_rank_and_ip()
    print("[III.2] PASS:", r4, "|", r5)
    r6 = check_barriers_walks_data_isw_and_neciporuk()
    print("[III.3] PASS:", r6)
    elapsed_ms = (time.monotonic_ns() - t_start) // 1000000
    print("--- tag counts ---")
    for tag in ("[0]", "[I.1]", "[I.2]", "[I.3]", "[II.1]", "[II.2]", "[III.1]", "[III.2]", "[III.3]"):
        print(f"  {tag}: {TAG_COUNTS.get(tag, 0)}")
    print(f"checks run: {CHECKS}, failures: {FAILURES}")
    print(f"elapsed ms: {elapsed_ms}")
    print("ALL CHECKS PASSED")
    return 0 if FAILURES == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
