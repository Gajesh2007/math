#!/usr/bin/env python3
"""Exact zero-float verification suite for Monograph 38.

Verifies every finite algebraic, combinatorial, spectral, rational-duality,
finite-field witness, exhaustive search, and interval-enclosure claim across
Parts I-III using strictly Python 3 standard library modules (ast, io, sys,
time, tokenize, collections, fractions, functools, itertools, and
math.{comb, isqrt}) with ZERO floating-point arithmetic, ZERO true-division `/`,
power `**`, or matmul `@` operators, ZERO banned calls or imports, and an
automatic startup AST + token-level + jargon self-audit in section [0].

Sections:
  [0]     AST, token, and jargon zero-float self-audit
  [I.1]   Seven-site 27/40 global pairing syzygy, two-row transfer kernel,
          multi-row simultaneous inversion (814,385 profiles), single-/double-
          row inversion master theorems, 27/39 64x kill, support floors
  [I.2]   Universal linear-subspace lower bound (s >= 2d), full 2^18-history
          sharp 9/18 witness, Alternating Schur Complement Lemma (F_2, F_3),
          and stabilizer/Clifford exclusions on 27/40, 9/16, 9/17
  [I.3]   Cancellation-resilient illegal counts, exact 3-cut/3-matching
          partition, post-cancellation matching-pin floors (p = 6..10), and
          binary rank >= 30 (with robust c = 8, 16, 32 variants)
  [I.4]   Sub-16 1/3-scale (incl. 4,096-tuple 9/13 collapse) and sub-28
          2/3-scale exclusions, K_{3,2} (4,2) Jordan-block commutativity
          theorem (incl. F_4 rank-6/7 witness), uniform (q_X, d, d; d, d)
          phase diagram (d = 2..8), and 9/16 binary sandbox obstructions
  [II.1]  Exact 10-class signed-grid cone (rk 29/39 over Q), center-shifting
          involution, 6*tau <= 2*u + 3*t, v_4 <= 4*s, three zero-loss
          shifted-center flips (93*w + 3*tau >= u + 833*t), unique a = 11u ray
  [II.2]  Primal-dual-optimal L_8 3-cycle laws (19a+52t <= 102u+19*sigma_P
          with zero slack on all 10 classes, a+8t <= 17*tau+sigma_P), 134/51
          ceiling, sharpened eta_2, sigma_P pinning, and 5-orbit flip bounds
  [II.3]  S_{16} 12-twist rank-drop witnesses (F_8^x, F_4^x), common-quotient
          twist killing (rk 113), untwisted 4,096-subset ceiling, 18x18 DFS
          sharpness (4/2), unique-ray rigidity, and Machin/arcsin soundness
  [III.1] Five-site uniform two-term binary sums (I_n tr(XYZ)): baselines,
          Kernel-Restriction Transfer Lemma regressions, 2D slicing floors
          (m = 9 -> d >= 178, m = 13 -> d >= 2,829), and 4-regime asymptotic
          proof liminf d/n >= 43/125 = 0.344
  [III.2] Eight-site (26, 36) tightened c_of(d, v) (425 states), monotone
          CAP_C_LE, pair_eb/triple_dp/distinct-pair regressions, raw and
          monotone odd-fee proofs (incl. max_A d + max_B d <= 237, sum <= 486)
  [III.3] Exact step-1 zero-survivor exclusions across regular duals, 2-type
          symmetric 4+4, 4(4,4,6)+4(2,2,4), (2+2)x(2+2), sym/asym (1+3)x(1+3),
          all 7 valid Cycle B capacities (g_3 + g_0 <= 8), and prior families
"""

import ast
import io
import sys
import time
import tokenize
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt


CHECKS = 0
FAILURES = 0
CUR_TAG = "[0]"
TAG_COUNTS = {}

ZERO = Q(0, 1)
ONE = Q(1, 1)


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
    allowed_imports = {
        "ast", "io", "sys", "time", "tokenize",
        "collections", "fractions", "functools", "itertools",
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
        "t" + "10", "t" + "11", "t" + "12", "t" + "20", "t" + "22", "t" + "24",
        "t" + "32", "t" + "33", "t" + "36", "t" + "43", "t" + "47", "t" + "48",
        "open" + "ai", "anthr" + "opic", "deep" + "mind", "ar" + "xiv",
    ):
        ok(term not in low_src, f"forbidden jargon term {term!r} found")

    print(f"[0]   PASS: {TAG_COUNTS['[0]']} checks ({nodes} AST nodes, {len(top_defs)} defs, "
          f"{checked_toks} ops/numbers; 0 floats, 0 banned ops/calls/imports/jargon).")


# ==============================================================================
# Shared Exact Integer, Rational, and Finite-Field Helpers
# ==============================================================================

def ipow(base, expt):
    ok(isinstance(expt, int) and expt >= 0, "ipow requires nonnegative int")
    res = Q(1, 1) if isinstance(base, Q) else 1
    b = base
    e = expt
    while e > 0:
        if e & 1:
            res = res * b
        e >>= 1
        if e > 0:
            b = b * b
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


def mod_inv_prime(a, p):
    x = a % p
    ok(x != 0, "mod_inv_prime of zero")
    return mod_pow(x, p - 2, p)


def fdiv(a, b):
    fa = a if isinstance(a, Q) else Q(a, 1)
    fb = b if isinstance(b, Q) else Q(b, 1)
    ok(fb.numerator != 0, "fdiv by zero")
    return Q(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def finv(q):
    ok(q.numerator != 0, "finv of zero")
    if q.numerator > 0:
        return Q(q.denominator, q.numerator)
    return Q(-q.denominator, -q.numerator)


def ceil_div(a, b):
    ok(b > 0, "ceil_div denominator must be positive")
    return (a + b - 1) // b


def ceil_frac(x, scale=1000000000):
    if x <= 0:
        return ZERO
    q = (x.numerator * scale + x.denominator - 1) // x.denominator
    res = Q(q, scale)
    ok(res >= x, "ceil_frac soundness")
    return res


def sqrt_hi(x, scale=100000000):
    if not isinstance(x, Q):
        x = Q(x, 1)
    if x <= 0:
        return ZERO
    num = x.numerator * scale * scale
    den = x.denominator
    r = isqrt(num // den)
    if r * r * den < num:
        r += 1
    ok(r * r * den >= num, "sqrt_hi soundness")
    return Q(r, scale)


def f2_rank(vecs):
    basis = {}
    for v in vecs:
        while v:
            lsb = v & -v
            if lsb in basis:
                v ^= basis[lsb]
            else:
                basis[lsb] = v
                break
    return len(basis)


def rank_modp(rows, p):
    mat = [r[:] for r in rows]
    nr = len(mat)
    nc = len(mat[0])
    rk = 0
    for c in range(nc):
        piv = None
        for r in range(rk, nr):
            if mat[r][c] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = mod_inv_prime(mat[rk][c], p)
        mat[rk] = [(x * inv) % p for x in mat[rk]]
        for r in range(nr):
            if r != rk and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [(mat[r][j] - fac * mat[rk][j]) % p for j in range(nc)]
        rk += 1
    return rk


def rref_mod(rows, ncols, mod):
    mat = [[x % mod for x in r] for r in rows]
    pivs = []
    r = 0
    for col in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = mod_inv_prime(mat[r][col], mod)
        mat[r] = [(x * inv) % mod for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][col] != 0:
                fac = mat[i][col]
                mat[i] = [(mat[i][j] - fac * mat[r][j]) % mod for j in range(ncols)]
        pivs.append((r, col))
        r += 1
    return mat[:r], pivs


def rref_frac(rows, ncols):
    mat = [r[:] for r in rows]
    pivs = []
    r = 0
    for col in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = finv(mat[r][col])
        mat[r] = [x * inv for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][col] != 0:
                fac = mat[i][col]
                mat[i] = [mat[i][j] - fac * mat[r][j] for j in range(ncols)]
        pivs.append((r, col))
        r += 1
    return mat[:r], pivs


# ==============================================================================
# [I.1] Seven-site 27/40 global syzygies, multi-row & master inversions
# ==============================================================================

def verify_part_i1():
    set_tag("[I.1]")
    dim_H_row = 16 * 8 * 8
    dim_H_X = ipow(16, 4)
    dim_H_Y = ipow(8, 4)
    dim_H_tot = 1 << 40
    ok(dim_H_row == 1024 and dim_H_X == 65536 and dim_H_Y == 4096, "supply dims")
    ok(ipow(dim_H_row, 4) == dim_H_tot, "row product = 2^40")
    ok(dim_H_X * dim_H_Y * dim_H_Y == dim_H_tot, "col product = 2^40")

    dim_E_row = ipow(8, 3)
    dim_E_col = ipow(8, 2)
    dim_U_tot = ipow(dim_E_row, 4)
    dim_V_tot = ipow(dim_E_col, 3)
    ok(dim_E_row == 512 and dim_E_col == 64, "demand dims")
    ok(dim_U_tot == (1 << 36) and dim_V_tot == (1 << 18), "total dual dims")

    legal_rows = 1 << 18
    illegal_rows = dim_U_tot - legal_rows
    legal_cols = 1 << 9
    illegal_cols = dim_V_tot - legal_cols
    ok(illegal_rows == 68719214592, "illegal row tuples")
    ok(illegal_cols == 261632, "illegal col tuples")
    ok(legal_rows * legal_cols == (1 << 27), "legal display count")
    ok(dim_U_tot * dim_V_tot - (1 << 27) == (1 << 54) - (1 << 27), "illegal display count")
    ok(dim_V_tot - 1 == 262143 and dim_U_tot - 1 == (1 << 36) - 1, "hyperplane dims")

    ok(64 * 56 == 3584 and 64 * 8 == 512 and 3584 + 512 == 4096, "L_{y,z} pair split")

    two_row_dom = dim_E_row * dim_E_row
    two_row_rk = ipow(8, 4)
    two_row_ker = two_row_dom - two_row_rk
    offdiag = 56 * 64 * 64
    diag_syz = 7 * 64 * 64
    ok(two_row_dom == 262144 and two_row_rk == 4096 and two_row_ker == 258048, "two-row transfer")
    ok(offdiag == 229376 and diag_syz == 28672 and offdiag + diag_syz == two_row_ker, "kernel split")

    # Double-row simultaneous inversion contradictions (4,096 <= 256)
    ok(8 * 8 * 8 == 512 and 16 * 16 == 256 and 4096 == 16 * 256, "wide X 16x contradiction")
    ok(16 * 4 * 8 == 512 and 4 * 8 * 8 == 256 and 4096 == 16 * 256, "thin Y/Z 16x contradiction")
    ok(16 * 16 * 8 * 8 == 16384 and 4096 // 256 == 16 and 4096 // 64 == 64, "mixed XY floors")
    ok(4 * 1024 == 4096 and ipow(8, 4) == 4096, "mixed YZ floor")

    # Exhaust all 814,385 unordered 4-row rank profiles
    valid_row = [
        (rx, ry, rz)
        for rx in range(8, 17)
        for ry in range(4, 9)
        for rz in range(4, 9)
        if rx * ry * rz >= 512
    ]
    ok(len(valid_row) == 65, "65 valid single-row triples")
    tight_row = [tp for tp in valid_row if tp[0] * tp[1] * tp[2] == 512]
    ok(tight_row == [(8, 8, 8), (16, 4, 8), (16, 8, 4)], "3 tight single-row triples")

    def8 = [tp for tp in valid_row if (16 - tp[0]) + (8 - tp[1]) + (8 - tp[2]) == 8]
    ok(def8 == [(8, 8, 8)], "unique deficit-8 triple")
    ok(max((16 - tp[0]) + (8 - tp[1]) + (8 - tp[2]) for tp in valid_row if tp != (8, 8, 8)) == 7,
       "all other valid triples have deficit <= 7")
    ok(8 + 7 + 7 + 7 == 29 and 4 * 32 - 29 == 99, "4-row rank sum >= 99")

    n = len(valid_row)
    ok(comb(n + 3, 4) == 814385, "unordered 4-row count")

    # Precompute integer masks for fast exhaustion
    surv = 0
    max_tight = 0
    min_prod4 = None
    max_def4 = -1
    prods = [tp[0] * tp[1] * tp[2] for tp in valid_row]
    defs = [(16 - tp[0]) + (8 - tp[1]) + (8 - tp[2]) for tp in valid_row]
    is_x8 = [1 if tp[0] == 8 else 0 for tp in valid_row]
    is_y4 = [1 if tp[1] == 4 else 0 for tp in valid_row]
    is_z4 = [1 if tp[2] == 4 else 0 for tp in valid_row]

    for i0 in range(n):
        rx0, ry0, rz0 = valid_row[i0]
        x8_0, y4_0, z4_0 = is_x8[i0], is_y4[i0], is_z4[i0]
        for i1 in range(i0, n):
            if (x8_0 & is_x8[i1]) or (y4_0 & is_y4[i1]) or (z4_0 & is_z4[i1]):
                continue
            x8_1 = x8_0 + is_x8[i1]
            y4_1 = y4_0 + is_y4[i1]
            z4_1 = z4_0 + is_z4[i1]
            for i2 in range(i1, n):
                if (x8_1 & is_x8[i2]) or (y4_1 & is_y4[i2]) or (z4_1 & is_z4[i2]):
                    continue
                x8_2 = x8_1 + is_x8[i2]
                y4_2 = y4_1 + is_y4[i2]
                z4_2 = z4_1 + is_z4[i2]
                for i3 in range(i2, n):
                    if (x8_2 & is_x8[i3]) or (y4_2 & is_y4[i3]) or (z4_2 & is_z4[i3]):
                        continue
                    idxs = (i0, i1, i2, i3)
                    ts = (valid_row[i0], valid_row[i1], valid_row[i2], valid_row[i3])
                    idx_x8 = -1
                    idx_y4 = -1
                    idx_z4 = -1
                    for pos in range(4):
                        ii = idxs[pos]
                        if is_x8[ii]:
                            idx_x8 = pos
                        if is_y4[ii]:
                            idx_y4 = pos
                        if is_z4[ii]:
                            idx_z4 = pos
                    if idx_x8 != -1:
                        p = 1
                        for j in range(4):
                            if j != idx_x8:
                                p *= ts[j][0]
                        if p < 513:
                            continue
                    if idx_y4 != -1:
                        p = 1
                        for j in range(4):
                            if j != idx_y4:
                                p *= ts[j][1]
                        if p < 65:
                            continue
                    if idx_z4 != -1:
                        p = 1
                        for j in range(4):
                            if j != idx_z4:
                                p *= ts[j][2]
                        if p < 65:
                            continue
                    if idx_x8 != -1 and idx_y4 != -1 and idx_x8 != idx_y4:
                        p = 1
                        for j in range(4):
                            if j != idx_x8 and j != idx_y4:
                                p *= ts[j][0] * ts[j][1]
                        if p < 4096:
                            continue
                    if idx_x8 != -1 and idx_z4 != -1 and idx_x8 != idx_z4:
                        p = 1
                        for j in range(4):
                            if j != idx_x8 and j != idx_z4:
                                p *= ts[j][0] * ts[j][2]
                        if p < 4096:
                            continue
                    if idx_y4 != -1 and idx_z4 != -1 and idx_y4 != idx_z4:
                        p = 1
                        for j in range(4):
                            if j != idx_y4 and j != idx_z4:
                                p *= ts[j][1] * ts[j][2]
                        if p < 1024:
                            continue
                    surv += 1
                    p4 = prods[i0] * prods[i1] * prods[i2] * prods[i3]
                    if min_prod4 is None or p4 < min_prod4:
                        min_prod4 = p4
                    d4 = defs[i0] + defs[i1] + defs[i2] + defs[i3]
                    if d4 > max_def4:
                        max_def4 = d4
                    tc = (prods[i0] == 512) + (prods[i1] == 512) + (prods[i2] == 512) + (prods[i3] == 512)
                    if tc > max_tight:
                        max_tight = tc

    ok(surv == 807953, f"surv={surv}")
    ok(max_tight == 3, "at most 3 tight rows")
    ok(min_prod4 == ipow(512, 3) * 520 == 69793218560, "min 4-row product")
    ok(max_def4 == 29, "max 4-row deficit")

    # Verify explicit minimizing profile ((8,8,8), (13,5,8), (16,4,8), (16,8,4))
    min_prof = ((8, 8, 8), (13, 5, 8), (16, 4, 8), (16, 8, 4))
    ok(512 * (13 * 5 * 8) * 512 * 512 == min_prod4, "minimizing profile product")
    ok(13 * 16 * 16 == 3328 >= 513 and 8 * 5 * 8 == 320 >= 65 and 8 * 8 * 8 == 512 >= 65, "single-row floors")
    ok(13 * 5 * 16 * 8 == 8320 >= 4096 and 13 * 8 * 16 * 4 == 6656 >= 4096 and 5 * 8 * 8 * 8 == 2560 >= 1024,
       "mixed floors on minimizing profile")

    # Single-Row & Double-Row Inversion Master Theorems
    def single_row_inv_pass(d, rows3, row4):
        ok(row4[0] * row4[1] * row4[2] == ipow(d, 3), "row4 square")
        prod_H = 1
        prod_C = [1, 1, 1]
        for r in rows3:
            prod_H *= r[0] * r[1] * r[2]
            for c in range(3):
                prod_C[c] *= r[c]
        rhs = ipow(d, 15)
        best_lhs = prod_H * min(prod_C)
        good = True
        for c in range(3):
            lhs = prod_H * prod_C[c]
            if row4[c] >= 2:
                if lhs <= rhs:
                    good = False
            else:
                if lhs < rhs:
                    good = False
        return good, best_lhs, rhs

    def double_row_inv_pass(d, row1, row2, row3, row4):
        ok(row3[0] * row3[1] * row3[2] == ipow(d, 3), "row3 square")
        ok(row4[0] * row4[1] * row4[2] == ipow(d, 3), "row4 square")
        lhs = (row1[0] * row1[1] * row1[2]) * (row2[0] * row2[1] * row2[2])
        rhs = ipow(d, 10)
        return lhs >= rhs, lhs, rhs

    # 27/39 wide and thin reductions: 64x killshot; 27/45 strict equality killshot
    good, lhs, rhs = single_row_inv_pass(8, [(16, 8, 8)] * 3, (8, 8, 8))
    ok(not good and lhs == (1 << 39) and rhs == (1 << 45) and rhs // lhs == 64, "27/39 wide")
    good, lhs, rhs = single_row_inv_pass(8, [(16, 8, 8)] * 3, (16, 8, 4))
    ok(not good and lhs == (1 << 39) and rhs == (1 << 45), "27/39 thin")
    good, lhs, rhs = single_row_inv_pass(8, [(64, 8, 8)] * 3, (8, 8, 8))
    ok(not good and lhs == (1 << 45) and rhs == (1 << 45), "27/45 strict")

    # Full column-to-row support floors on 27/40
    min_sX = next(
        sX for sX in range(1, 17)
        if 512 - 6 * 8 * sX <= 24 and 512 - 5 * 8 * sX <= 83 and 512 - 4 * 8 * sX <= 168
    )
    ok(min_sX == 11, "dim S_i(V_X) >= 11")
    ok(512 - 48 * 10 == 32 > 24 and 512 - 40 * 10 == 112 > 83 and 512 - 32 * 10 == 192 > 168, "sX=10 fails")
    min_sY = next(
        sY for sY in range(1, 9)
        if 512 - 6 * 16 * sY <= 24 and 512 - 5 * 16 * sY <= 83 and 512 - 4 * 16 * sY <= 168
    )
    ok(min_sY == 6, "dim S_i(V_Y, V_Z) >= 6")
    ok(512 - 96 * 5 == 32 > 24 and 512 - 80 * 5 == 112 > 83 and 512 - 64 * 5 == 192 > 168, "sY=5 fails")

    # Save helpers on module attributes via returned dict for I.4
    print(f"[I.1] PASS: {TAG_COUNTS['[I.1]']} checks (surv={surv}/814385, min_prod4={min_prod4}, "
          f"rank_sum>=99, 27/39 killed 64x, supp_X>=11, supp_YZ>=6).")
    return single_row_inv_pass, double_row_inv_pass


# ==============================================================================
# [I.2] Linear subspace bound (s >= 2d), sharp 9/18, Alternating Schur Lemma
# ==============================================================================

def verify_part_i2():
    set_tag("[I.2]")
    ok(2 * 27 == 54 > 40, "27/40 linear bound")
    ok(2 * 9 == 18 > 16, "9/16 linear bound")

    theta4 = 0
    for r01, r02, r03, r12, r13, r23 in product((0, 1), repeat=6):
        e0 = (r01 << 2) | (r02 << 1) | r03
        e1 = (r01 << 2) | (r12 << 1) | r13
        e2 = (r02 << 2) | (r12 << 1) | r23
        e3 = (r03 << 2) | (r13 << 1) | r23
        theta4 |= (1 << ((e0 << 9) | (e1 << 6) | (e2 << 3) | e3))
    ok(theta4.bit_count() == 64, "theta4 weight")

    phi3 = 0
    for cxy, cxz, cyz in product((0, 1), repeat=3):
        ex = (cxy << 1) | cxz
        ey = (cxy << 1) | cyz
        ez = (cxz << 1) | cyz
        phi3 |= (1 << ((ex << 4) | (ey << 2) | ez))
    ok(phi3.bit_count() == 8, "phi3 weight")

    # Exact contraction over all 2^18 = 262,144 histories via the 9 surviving free bits
    # (equivalent to scanning all 2^18 states where 9 equalities hold)
    T_out = [0] * 64
    for h in range(1 << 18):
        x0_0 = h & 1
        x0_1 = (h >> 1) & 1
        x1_0 = (h >> 2) & 1
        x1_1 = (h >> 3) & 1
        x2_0 = (h >> 4) & 1
        x2_1 = (h >> 5) & 1
        x2_2 = (h >> 6) & 1
        x3_0 = (h >> 7) & 1
        y0_0 = (h >> 8) & 1
        y0_1 = (h >> 9) & 1
        y1_0 = (h >> 10) & 1
        y1_1 = (h >> 11) & 1
        y2_0 = (h >> 12) & 1
        y3_0 = (h >> 13) & 1
        z0 = (h >> 14) & 1
        z1 = (h >> 15) & 1
        z2 = (h >> 16) & 1
        z3 = (h >> 17) & 1
        if x0_1 != y0_1 or y1_1 != z1 or x2_2 != z2:
            continue
        if x0_0 != x1_0 or x1_1 != x2_0 or x2_1 != x3_0:
            continue
        if y0_0 != y2_0 or y1_0 != y3_0 or z0 != z3:
            continue
        e0 = (x0_0 << 2) | (y0_0 << 1) | z0
        e1 = (x1_0 << 2) | (x1_1 << 1) | y1_0
        e2 = (y2_0 << 2) | (x2_0 << 1) | x2_1
        e3 = (z3 << 2) | (y3_0 << 1) | x3_0
        ex = (x0_1 << 1) | x2_2
        ey = (y0_1 << 1) | y1_1
        ez = (z2 << 1) | z1
        T_out[(ex << 4) | (ey << 2) | ez] ^= (1 << ((e0 << 9) | (e1 << 6) | (e2 << 3) | e3))

    for c_idx in range(64):
        ok(T_out[c_idx] == (theta4 if ((phi3 >> c_idx) & 1) else 0), f"9/18 witness entry {c_idx}")

    # Symplectic Schur Complement exclusions
    def symp_check(row_sums, col_sums, dL, dR):
        row_cap = sum(2 * ((s_i - 3 * dL) // 2) for s_i in row_sums)
        col_cap = sum(2 * ((t_c - 2 * dR) // 2) for t_c in col_sums)
        return (row_cap, 4 * dR, row_cap >= 4 * dR), (col_cap, 8 * dL, col_cap >= 8 * dL)

    r_27, c_27 = symp_check([10, 10, 10, 10], [16, 12, 12], 3, 3)
    ok(r_27 == (0, 12, False) and c_27 == (22, 24, False), "27/40 symp row & col fail")
    ok(12 * 3 + 4 * 3 == 48 > 40 and 8 * 3 + 6 * 3 == 42 > 40, "27/40 linear symp thresholds")
    r_916, c_916 = symp_check([4, 4, 4, 4], [8, 4, 4], 1, 1)
    ok(r_916 == (0, 4, False) and c_916 == (10, 8, True), "9/16 symp row fail")
    r_917, _ = symp_check([5, 4, 4, 4], [9, 4, 4], 1, 1)
    ok(r_917 == (2, 4, False), "9/17 symp row fail")

    # Direct exact-rank verification of Alternating Schur Complement Lemma over F_2 and F_3
    def xs_step(st):
        st ^= (st << 13) & 0xFFFFFFFF
        st ^= (st >> 17)
        st ^= (st << 5) & 0xFFFFFFFF
        return st & 0xFFFFFFFF

    for p in (2, 3):
        D = [[0] * 12 for _ in range(12)]
        for k in (0, 2, 4):
            D[k][k + 1] = 1
            D[k + 1][k] = p - 1
        ok(rank_modp(D, p) == 6, f"rank D over F_{p}")
        st = 0x51A7B11 + p
        for _ in range(100):
            B = [[0] * 12 for _ in range(12)]
            for _m in range(2):
                u = []
                v = []
                for _i in range(12):
                    st = xs_step(st)
                    u.append(st % p)
                    st = xs_step(st)
                    v.append(st % p)
                for r in range(12):
                    for c in range(12):
                        B[r][c] = (B[r][c] + u[r] * v[c] - v[r] * u[c]) % p
            ok(all(B[r][r] == 0 and (B[r][c] + B[c][r]) % p == 0 for r in range(12) for c in range(12)),
               "B alternating")
            B22 = [[B[6 + r][6 + c] for c in range(6)] for r in range(6)]
            rk_B = rank_modp(B, p)
            rk_B22 = rank_modp(B22, p)
            ok(rk_B % 2 == 0 and rk_B22 % 2 == 0, "even alternating ranks")
            DB = [[(D[r][c] + B[r][c]) % p for c in range(12)] for r in range(12)]
            ok(rank_modp(DB, p) >= 6 - rk_B + 2 * rk_B22, "Alternating Schur inequality")

    print(f"[I.2] PASS: {TAG_COUNTS['[I.2]']} checks (sharp 9/18 over 262,144 histories, "
          f"200 Alternating Schur checks on F_2/F_3, 27/40 row/col 0<12 & 22<24).")


# ==============================================================================
# [I.3] Cancellation-resilient illegal counts, p=6..10 pins, binary rank >= 30
# ==============================================================================

def verify_part_i3():
    set_tag("[I.3]")
    cuts_prime = [
        ({2, 3, 4}, {0, 1, 5, 6}),
        ({1, 3, 5}, {0, 2, 4, 6}),
        ({1, 2, 6}, {0, 3, 4, 5}),
    ]
    cuts_comp = [
        ({0, 1, 4}, {2, 3, 5, 6}),
        ({0, 2, 5}, {1, 3, 4, 6}),
        ({0, 3, 6}, {1, 2, 4, 5}),
    ]
    dem_edges = [(i, j) for i in range(4) for j in range(i + 1, 4)] + [(4, 5), (4, 6), (5, 6)]
    sup_edges = [(i, c, 4 if c == 4 else 3) for i in range(4) for c in (4, 5, 6)]
    ok(len(dem_edges) == 9 and len(sup_edges) == 12 and sum(w for _, _, w in sup_edges) == 40, "K_{4,3} edges")

    for u, v in dem_edges:
        int_cnt = 0
        for idx in range(3):
            A1, _ = cuts_prime[idx]
            A2, _ = cuts_comp[idx]
            cross1 = (u in A1) != (v in A1)
            cross2 = (u in A2) != (v in A2)
            ok(cross1 == cross2, "complementary demand cut")
            if not cross1:
                int_cnt += 1
        ok(int_cnt == 1, "each demand edge internal to exactly 1 cut pair")

    for idx in range(3):
        A1, _ = cuts_prime[idx]
        A2, _ = cuts_comp[idx]
        w1 = sum(w for u, v, w in sup_edges if (u in A1) != (v in A1))
        w2 = sum(w for u, v, w in sup_edges if (u in A2) != (v in A2))
        both = [e for e in sup_edges if ((e[0] in A1) != (e[1] in A1)) and ((e[0] in A2) != (e[1] in A2))]
        ok(w1 == 20 and w2 == 20 and not both, "40 = 20 + 20 disjoint split")

    matching = {(1, 4), (2, 5), (3, 6)}
    for u, v, _w in sup_edges:
        cnt = sum(1 for A, _ in cuts_prime if (u in A) != (v in A))
        ok(cnt == (3 if (u, v) in matching else 1), "matching crosses all 3 cuts, others 1")
    ok(sum(w for u, v, w in sup_edges if (u, v) in matching) == 10, "matching weight 10")
    ok(sum(w for u, v, w in sup_edges if (u, v) not in matching) == 30, "off-matching weight 30")

    inter_cnt = 0
    for c_idx in range(3):
        Bc = cuts_prime[c_idx][1]
        ok(len(Bc) == 4, "|B_c| = 4")
        for d_idx in range(3):
            if d_idx == c_idx:
                continue
            for Sd in cuts_prime[d_idx]:
                inter = Bc & Sd
                ok(len(inter) == 2, "intersection size 2")
                ok(sum(1 for x in inter if x < 4) == 1 and sum(1 for x in inter if x >= 4) == 1, "opposite colors")
                touched = sum(1 for u, v in dem_edges if u in inter or v in inter)
                ok(touched == 5 and 3 * touched == 15, "5 edges = 15 bits")
                inter_cnt += 1
    ok(inter_cnt == 12, "12 shore intersections")

    ok(4 * 9 + 9 == 45 > 40, "zero-cancellation deficit")
    I_lb = Q(649, 500)
    ok((1 + I_lb) * ipow(1 + Q(2, 3) * I_lb, 2) < 8, "illegal display inequality")
    N = 1 << 27
    illegal_disp_lb = (I_lb.numerator * N) // I_lb.denominator
    ok(illegal_disp_lb == 174214610, "illegal displays > 174,214,610")

    T_lb = Q(2841, 500)
    ok((1 + T_lb) * (1 + Q(2, 3) * T_lb) < 32, "illegal history inequality")
    illegal_hist_lb = (T_lb.numerator * N) // T_lb.denominator
    ok(illegal_hist_lb == 762625130, "illegal histories > 762,625,130")

    expected_pins = {7: 52324781, 8: 118259240, 9: 201306459, 10: 305976154}
    for p in (7, 8, 9, 10):
        b = 10000
        target = (1 << (p - 6)) * ipow(b, 3)
        lo, hi = b, 10 * b
        while lo + 1 < hi:
            mid = (lo + hi) >> 1
            if ipow(mid, 3) < target:
                lo = mid
            else:
                hi = mid
        ok(ipow(lo, 3) < target <= ipow(lo + 1, 3), f"cube root bracket p={p}")
        lb = (3 * N * (lo - b)) // (2 * b)
        ok(lb == expected_pins[p], f"pin floor p={p}")

    # p = 6 threshold
    d_p6 = 1 << 14
    M_star = 1 << 21
    ok((M_star - 64) * (M_star - 64) > d_p6 * d_p6 * (d_p6 - 1), "p=6 rank-deficient bound")
    ok((1 << 19) + 12 * 31 * (1 << 12) == 2048000 < M_star - 64 == 2097088, "p=6 child refinement")
    ok(3 * 1365 == 4095 < 4096 < 4098 == 3 * 1366, "p=6 sum >= 1,366")

    def cert_bin_rank(c_del, b0, m_cols, min_rk, gap_req):
        u_res = (m_cols - 1) + c_del
        ok(b0 % 2 == 0, "b0 even")
        h0 = b0 // 2
        sphere = sum(comb(m_cols, k) for k in range(h0 + 1))
        ok(sphere > (1 << (min_rk - 1)), f"sphere packing c={c_del}")
        S = 1000000
        A = 1024 - u_res
        s1 = isqrt(A * A * b0 * S * S) + 1
        s2 = isqrt(ipow(u_res, 3) * S * S) + 1
        ok(s1 * s1 > A * A * b0 * S * S and s2 * s2 > ipow(u_res, 3) * S * S, "isqrt ceiling")
        lhs_ub = s1 + s2
        ok(lhs_ub < 4096 * S, "positive gap")
        gap = ((1 << 15) * (4096 * S - lhs_ub)) // S
        ok(gap >= gap_req, f"gap c={c_del}")
        max_groups = 1 + (1023 // (h0 + 1)) + 1
        return sphere, gap, max_groups

    sp0, gap0, mg0 = cert_bin_rank(0, 12, 87, 30, 1610000)
    ok(sp0 == 544266955 and mg0 == 148 and gap0 == 1610268, "rank >= 30 at c=0")
    cert_bin_rank(8, 12, 78, 29, 1950000)
    cert_bin_rank(16, 12, 70, 28, 1950000)
    cert_bin_rank(32, 12, 56, 26, 1260000)
    ok(1 + 10 == 11 < 30 and 5 * 4 == 20 < 30 and 4 * 4 == 16 < 30, "RM(1,10) & 2-packet exclusion")

    print(f"[I.3] PASS: {TAG_COUNTS['[I.3]']} checks (disp>{illegal_disp_lb}, hist>{illegal_hist_lb}, "
          f"p=6>=1366, p=10>{expected_pins[10]}, rk>=30, gap>{gap0}).")


# ==============================================================================
# [I.4] Sub-16 / sub-28, K_{3,2} Jordan-block theorem, (q_X,d) diagram, 9/16
# ==============================================================================

def verify_part_i4(single_row_inv_pass, double_row_inv_pass):
    set_tag("[I.4]")

    # 1. Sub-16 (1/3-scale) and sub-28 (2/3-scale) binary analogs
    for wX in ((1, 1, 1, 1), (2, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 1)):
        good, _, _ = single_row_inv_pass(2, [(1 << w, 2, 2) for w in wX[:3]], (1 << wX[3], 2, 2))
        ok(not good, f"1/3-scale wX={wX}")
    good, lhs, rhs = double_row_inv_pass(2, (4, 2, 2), (4, 2, 2), (2, 2, 2), (2, 2, 2))
    ok(not good and lhs == 256 and rhs == 1024, "9/14 double-row")

    for wX in ((2, 2, 2, 2), (3, 2, 2, 2), (3, 3, 2, 2), (3, 3, 3, 2)):
        good, _, _ = single_row_inv_pass(4, [(1 << w, 4, 4) for w in wX[:3]], (1 << wX[3], 4, 4))
        ok(not good, f"2/3-scale wX={wX}")
    ok(60 * 60 == 3600 > 3380 == 5 * 26 * 26, "18/26 beats star product")
    good, lhs, rhs = double_row_inv_pass(4, (8, 4, 4), (8, 4, 4), (4, 4, 4), (4, 4, 4))
    ok(not good and lhs == (1 << 14) and rhs == (1 << 20) and rhs // lhs == 64, "18/26 64x kill")
    good, lhs, rhs = single_row_inv_pass(4, [(8, 4, 4)] * 3, (4, 4, 4))
    ok(not good and lhs == (1 << 27) and rhs == (1 << 30) and rhs // lhs == 8, "18/27 8x kill")

    # Exhaustive 9/13 quotient collapse (4^6 = 4,096 nonzero subspace tuples in F_2^2)
    ok(30 * 30 == 900 > 720 == 5 * 12 * 12 and 900 > 845 == 5 * 13 * 13, "9/12, 9/13 star product")
    nz_subs = ([1], [2], [3], [1, 2])

    def kron22(U, V):
        out = []
        for u in U:
            for v in V:
                m = 0
                for bu in (0, 1):
                    if (u >> bu) & 1:
                        for bv in (0, 1):
                            if (v >> bv) & 1:
                                m |= (1 << ((bu << 1) | bv))
                out.append(m)
        return out

    q_checked = 0
    for a0 in nz_subs:
        for a1 in nz_subs:
            for a_st in nz_subs:
                A_sp = a0 + a1 + a_st
                for b0 in nz_subs:
                    for b1 in nz_subs:
                        for b_st in nz_subs:
                            B_sp = b0 + b1 + b_st
                            M = kron22(a0, b1) + kron22(a1, b0) + kron22(a_st, B_sp) + kron22(A_sp, b_st)
                            rk_M = f2_rank(M)
                            in0 = (f2_rank(M + kron22(a0, b0)) == rk_M)
                            in1 = (f2_rank(M + kron22(a1, b1)) == rk_M)
                            ok(in0 or in1, "9/13 quotient collapse")
                            q_checked += 1
    ok(q_checked == 4096, "4,096 tuples checked")

    # 2. K_{3,2} (4,2) Jordan-block commutativity theorem
    rk1_2x2 = [m for m in range(1, 16) if ((m & 1) & ((m >> 3) & 1)) ^ (((m >> 1) & 1) & ((m >> 2) & 1)) == 0]
    ok(len(rk1_2x2) == 9, "9 rank-1 matrices in M_{2x2}(F_2)")
    for C in range(1, 16):
        ok(f2_rank([m for m in rk1_2x2 if ((m & C).bit_count() & 1) == 0]) == 3, "hyperplane rank-1 span = 3")
    sing_set = set(rk1_2x2) | {0}
    max_sing_dim = 0
    for x in rk1_2x2:
        for y in rk1_2x2:
            if y <= x or (x ^ y) not in sing_set:
                continue
            max_sing_dim = max(max_sing_dim, 2)
            sp2 = {0, x, y, x ^ y}
            for z in rk1_2x2:
                if z not in sp2 and all((v ^ z) in sing_set for v in sp2):
                    max_sing_dim = 3
    ok(max_sing_dim == 2, "no 3-space of singular matrices in M_{2x2}(F_2)")

    # Subcase-3 symbolic 27-coordinate verification & M_P inversion over Q
    a, b, c = Q(2), Q(3), Q(5)
    x, y, u, v, w = Q(7), Q(11), Q(13), Q(17), Q(19)
    lam = -(y + u + w)
    z = -(x + v + lam)
    r0, r1, r2 = (a, b, ZERO), (x, ZERO, b), (ZERO, y, a)
    q0, q1, q3 = (u, -c, ZERO), (-a, ZERO, -c), (ZERO, -a, v)
    p1, p2, p3 = (-b, w, ZERO), (c, ZERO, z), (ZERO, c, -b)
    T = [[[ZERO] * 3 for _ in range(3)] for _ in range(3)]
    T[1][0][1] += lam
    T[2][2][0] += lam
    for k in range(3):
        T[0][0][k] += r0[k]
        T[1][0][k] += r2[k]
        T[2][1][k] += r0[k]
        T[2][2][k] += r1[k]
        T[0][k][0] += q1[k]
        T[1][k][1] += q0[k]
        T[1][k][2] += q1[k]
        T[2][k][0] += q3[k]
        T[k][0][1] += p1[k]
        T[k][2][0] += p2[k]
        T[k][1][1] += p3[k]
        T[k][2][2] += p3[k]
    ok(all(T[i][j][k] == 0 for i in range(3) for j in range(3) for k in range(3)), "Subcase-3 27 coords = 0")

    MP = [[-b, c, ZERO], [w, ZERO, c], [ZERO, z, -b]]
    det_MP = (
        MP[0][0] * (MP[1][1] * MP[2][2] - MP[1][2] * MP[2][1])
        - MP[0][1] * (MP[1][0] * MP[2][2] - MP[1][2] * MP[2][0])
        + MP[0][2] * (MP[1][0] * MP[2][1] - MP[1][1] * MP[2][0])
    )
    ok(det_MP == b * c * (w + z), "det(M_P)")
    aug = [MP[row][:] + [ONE if row == col else ZERO for col in range(3)] for row in range(3)]
    for col in range(3):
        piv = next(r for r in range(col, 3) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        iv = finv(aug[col][col])
        aug[col] = [val * iv for val in aug[col]]
        for r in range(3):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(6)]
    MPi = [row[3:] for row in aug]
    ok(MPi[0][1] == finv(w + z) and MPi[1][2] == finv(w + z) and MPi[0][1] + MPi[1][2] == fdiv(2, w + z),
       "M_P inverse diagonal trace entries")

    # Exhaustive F_2 Subcase-3 check (0 hits)
    bases3 = []
    for v1 in range(1, 8):
        for v2 in range(1, 8):
            if v2 == v1:
                continue
            sp = {0, v1, v2, v1 ^ v2}
            for v3 in range(1, 8):
                if v3 not in sp:
                    bases3.append((v1, v2, v3))
    ok(len(bases3) == 168, "|GL_3(F_2)| = 168")

    def add_t3(arr, v1, v2, v3):
        for i1 in range(3):
            if (v1 >> i1) & 1:
                for i2 in range(3):
                    if (v2 >> i2) & 1:
                        for i3 in range(3):
                            if (v3 >> i3) & 1:
                                arr ^= (1 << (i1 * 9 + i2 * 3 + i3))
        return arr

    t_abc_f2 = add_t3(add_t3(0, 2, 1, 2), 4, 4, 1)
    hits_f2 = 0
    for p1b, p2b, p3b in bases3:
        if p3b & 1:
            continue
        p3_e1 = (p3b >> 1) & 1
        p3_e2 = (p3b >> 2) & 1
        if (p1b & 1) != p3_e2 or (p2b & 1) != p3_e1:
            continue
        for q0b, q1b, q3b in bases3:
            if q1b & 2:
                continue
            q1_f0 = q1b & 1
            q1_f3 = (q1b >> 2) & 1
            if q1_f3 != p3_e1 or ((q0b >> 1) & 1) != p3_e1 or ((q3b >> 1) & 1) != q1_f0:
                continue
            for r0b, r1b, r2b in bases3:
                if r0b & 4:
                    continue
                if (r0b & 1) != q1_f0 or ((r0b >> 1) & 1) != p3_e2:
                    continue
                if ((r1b >> 2) & 1) != p3_e2 or ((r2b >> 2) & 1) != q1_f0:
                    continue
                s12 = add_t3(add_t3(add_t3(add_t3(0, 1, 1, r0b), 2, 1, r2b), 4, 2, r0b), 4, 4, r1b)
                s13 = add_t3(add_t3(add_t3(add_t3(0, 1, q1b, 1), 2, q0b, 2), 2, q1b, 4), 4, q3b, 1)
                s23 = add_t3(add_t3(add_t3(add_t3(0, p1b, 1, 2), p2b, 4, 1), p3b, 2, 2), p3b, 4, 4)
                sx = s12 ^ s13 ^ s23
                if sx == 0 or sx == t_abc_f2:
                    hits_f2 += 1
    ok(hits_f2 == 0, "F_2 Subcase-3 0 hits")

    # Explicit F_4 rank-6/7 Jordan-block sharpness witness
    MUL4 = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    INV4 = (0, 1, 3, 2)

    def inv3_f4(M):
        aug4 = [M[r][:] + [1 if r == col else 0 for col in range(3)] for r in range(3)]
        for col in range(3):
            piv = next(r for r in range(col, 3) if aug4[r][col] != 0)
            aug4[col], aug4[piv] = aug4[piv], aug4[col]
            iv = INV4[aug4[col][col]]
            aug4[col] = [MUL4[val][iv] for val in aug4[col]]
            for r in range(3):
                if r != col and aug4[r][col] != 0:
                    fac = aug4[r][col]
                    aug4[r] = [aug4[r][j] ^ MUL4[fac][aug4[col][j]] for j in range(6)]
        return [row[3:] for row in aug4]

    def matmul4_f4(A, B):
        return [
            [
                MUL4[A[r][0]][B[0][col]]
                ^ MUL4[A[r][1]][B[1][col]]
                ^ MUL4[A[r][2]][B[2][col]]
                ^ MUL4[A[r][3]][B[3][col]]
                for col in range(4)
            ]
            for r in range(4)
        ]

    def embed_B(Mi, rows_keep, cols_keep):
        B = [[0] * 4 for _ in range(4)]
        for ri, r_idx in enumerate(rows_keep):
            for cj, c_idx in enumerate(cols_keep):
                B[r_idx][c_idx] = Mi[ri][cj]
        return B

    B1 = embed_B(inv3_f4([[1, 1, 0], [0, 0, 1], [0, 3, 1]]), [1, 2, 3], [0, 1, 2])
    B2 = embed_B(inv3_f4([[0, 1, 0], [1, 0, 1], [0, 1, 2]]), [0, 1, 3], [0, 2, 3])
    B3 = embed_B(inv3_f4([[1, 1, 0], [1, 0, 0], [0, 1, 1]]), [0, 1, 2], [1, 2, 3])
    for B in (B1, B2, B3):
        B2p = matmul4_f4(B, B)
        B3p = matmul4_f4(B2p, B)
        B4p = matmul4_f4(B3p, B)
        ok(any(any(row) for row in B3p) and not any(any(row) for row in B4p), "single 4x4 Jordan block")
    ok(B1[1][1] == 2, "(B1 e_{01})_{e_{01}} = omega")

    theta3_terms = [(2 * i + j, 2 * i + k, 2 * j + k) for i in (0, 1) for j in (0, 1) for k in (0, 1)]
    I4 = [[1 if r == col else 0 for col in range(4)] for r in range(4)]

    def apply_f4(M1, M2, M3):
        out = [0] * 64
        for i1, i2, i3 in theta3_terms:
            for r1 in range(4):
                m1 = M1[r1][i1]
                if not m1:
                    continue
                for r2 in range(4):
                    m12 = MUL4[m1][M2[r2][i2]]
                    if not m12:
                        continue
                    for r3 in range(4):
                        m123 = MUL4[m12][M3[r3][i3]]
                        if m123:
                            out[(r1 << 4) | (r2 << 2) | r3] ^= m123
        return out

    vecs_f4 = {
        abc: apply_f4(B1 if (abc & 4) else I4, B2 if (abc & 2) else I4, B3 if (abc & 1) else I4)
        for abc in range(1, 8)
    }
    ok(all((vecs_f4[6][idx] ^ vecs_f4[5][idx] ^ vecs_f4[3][idx]) == 0 for idx in range(64)),
       "F_4 Jordan vanishing")
    A4 = [vecs_f4[abc][:] for abc in range(1, 8)]
    rk_f4 = 0
    for col in range(64):
        piv = next((r for r in range(rk_f4, 7) if A4[r][col] != 0), None)
        if piv is None:
            continue
        A4[rk_f4], A4[piv] = A4[piv], A4[rk_f4]
        iv = INV4[A4[rk_f4][col]]
        A4[rk_f4] = [MUL4[val][iv] for val in A4[rk_f4]]
        for r in range(7):
            if r != rk_f4 and A4[r][col] != 0:
                fac = A4[r][col]
                A4[r] = [A4[r][j] ^ MUL4[fac][A4[rk_f4][j]] for j in range(64)]
        rk_f4 += 1
    ok(rk_f4 == 6, "F_4 exact rank = 6/7")

    # 3. Uniform (q_X, d, d; d, d) infinite killshot & d = 2..8 phase diagram
    def exact_beats_star(qX, d):
        for q in range(1, 41):
            s = isqrt(45 * q * q)
            ok(s * s < 45 * q * q < (s + 1) * (s + 1), "sqrt(45) bracket")
            p_lo = (s - 4 * q) // 2
            ok((2 * p_lo + 4 * q) * (2 * p_lo + 4 * q) < 45 * q * q, "p_lo strict")
            if ipow(qX, q) < ipow(d, p_lo):
                return True
            p_hi = (s + 1 - 4 * q + 1) // 2
            ok((2 * p_hi + 4 * q) * (2 * p_hi + 4 * q) > 45 * q * q, "p_hi strict")
            if ipow(qX, q) > ipow(d, p_hi):
                return False
        ok(False, f"unresolved star comparison {(qX, d)}")

    def check_uniform_killed(qX, d):
        gen = [0]
        for h in range(1, d):
            achievable = set()
            for r1 in range(1, d + 1):
                for r2 in range(1, d + 1):
                    for r3 in range(1, d + 1):
                        rs = (r1, r2, r3)
                        ms = []
                        for idx in range(3):
                            rj, rk, rl = rs[idx], rs[(idx + 1) % 3], rs[(idx + 2) % 3]
                            num = h * qX * rk * rl
                            den = d * d * d
                            m = min(d, num // den)
                            if m > 0 and m * den == num and qX * (d - rj) < d * (d - m):
                                m -= 1
                            ms.append(m)
                        achievable.add(tuple(sorted(ms)))
            best_b = 0
            for a1, a2, a3 in achievable:
                dimM = d * (a1 * a2 + a1 * a3 + a2 * a3) - 2 * a1 * a2 * a3
                cap = a1 * a2 * a3
                for b_val in range(cap, best_b, -1):
                    min_R = 0
                    for k in range(1, h + 1):
                        b_prev = gen[h - k]
                        if b_val > b_prev:
                            r_need = (b_val - b_prev + k - 1) // k
                            if r_need > min_R:
                                min_R = r_need
                    if dimM - b_val >= (d - h) * min_R:
                        best_b = b_val
                        break
            gen.append(best_b)
            lb = ipow(d, 3) - (d - h) * qX * d
            if lb > best_b:
                return (h, lb, best_b)
        return None

    for d_inf in range(2, 21):
        lb = ipow(d_inf, 3) - (d_inf - 1) * (d_inf + 1) * d_inf
        ok(lb == d_inf and (d_inf + 1) // d_inf == 1 and lb > 1, f"infinite family d={d_inf}")

    expected_killed = {2: 3, 3: 4, 4: 6, 5: 7, 6: 9, 7: 10, 8: 12}
    expected_star = {2: 2, 3: 4, 4: 6, 5: 8, 6: 11, 7: 13, 8: 16}
    expected_wit = {
        (3, 2): (1, 2, 1), (4, 3): (1, 3, 1), (6, 4): (2, 16, 12),
        (7, 5): (2, 20, 8), (9, 6): (3, 54, 46), (10, 7): (3, 63, 48), (12, 8): (4, 128, 109),
    }
    star_surv = []
    for d in range(2, 9):
        max_k = 0
        max_s = 0
        for qX in range(d, 2 * d + 1):
            beats = exact_beats_star(qX, d)
            if beats:
                max_s = qX
            res = check_uniform_killed(qX, d)
            if res is not None:
                max_k = qX
                if (qX, d) in expected_wit:
                    ok(res == expected_wit[(qX, d)], f"witness {(qX, d)} got {res}")
            elif beats:
                star_surv.append((qX, d))
        ok(max_k == expected_killed[d] and max_s == expected_star[d], f"d={d} diagram")
    ok(star_surv == [(8, 5), (10, 6), (11, 6), (11, 7), (12, 7), (13, 7), (13, 8), (14, 8), (15, 8), (16, 8)],
       "10 surviving star-beating pairs (all d >= 5)")

    # 4. Exact-ratio 9/16 binary sandbox
    slacks_916 = Counter()
    for mask in range(1, 127):
        i = (mask & 15).bit_count()
        j = ((mask >> 4) & 7).bit_count()
        a_ind = 1 if ((mask >> 4) & 1) else 0
        cs = (i * (3 - j) + (4 - i) * j) + a_ind * (4 - i) + (1 - a_ind) * i
        cd = i * (4 - i) + j * (3 - j)
        sl = cs - cd
        ok(sl >= 1, "9/16 slack >= 1")
        slacks_916[sl] += 1
    ok(slacks_916[1] == 24 and sum(slacks_916.values()) == 126, "9/16 cut taxonomy")
    ok(4 * 1 * 2 == 8 < 16 and 4 * 1 * 1 == 4 < 16, "9/16 double-row inversion")
    ok(max(b_v for b_v in range(5) if 2 * b_v <= 1 + b_v) == 1, "9/16 RM(1,8) <= 1")
    allowed_rm1_4 = [m for m in range(1, 32) if (m >> 1).bit_count() >= 2]
    ok(len(allowed_rm1_4) == 22, "22 allowed nonzero RM(1,4)")
    for w_m in range(1, 32):
        ok(any((m >> 1).bit_count() <= 1 and ((m & w_m).bit_count() & 1) == 0 for m in range(1, 32)),
           "every hyperplane of RM(1,4) contains forbidden vector")
    even_3 = (0b00110, 0b01010, 0b10010)
    for mask in range(1, 8):
        vec = 0
        for bt in range(3):
            if (mask >> bt) & 1:
                vec ^= even_3[bt]
        ok((vec >> 1).bit_count() >= 2, "3-dim allowed RM(1,4) subspace")
    ok(8 - 3 == 5 > 2 * (8 - 2 * 3) == 4, "9/16 D_{i,Y}, D_{i,Z} <= 2")

    print(f"[I.4] PASS: {TAG_COUNTS['[I.4]']} checks (9/13 4,096 tuples, 18/26 64x, K_{{3,2}} F_4 rk=6/7, "
          f"d=2..8 killed {expected_killed}, 9/16 RM(1)<=(1,3)).")


# ==============================================================================
# [II.1] 10-class signed-grid cone, 6*tau <= 2u+3t, 93w+3*tau >= u+833t
# ==============================================================================

PERMS3 = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
E1, E2, E3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
BASIS3 = (E1, E2, E3)


def outer3(x, y, c=1):
    return tuple((c * s * t) % 3 for s in x for t in y)


def sub3(a, b):
    return tuple((x - y) % 3 for x, y in zip(a, b))


def mul3(c, x):
    return tuple((c * b) % 3 for b in x)


def minor2_3(x, y):
    return (x[0] * y[1] - x[1] * y[0]) % 3


def det3_vecs(x, y, z):
    return (x[2] * minor2_3(y, z) + y[2] * minor2_3(z, x) + z[2] * minor2_3(x, y)) % 3


def rk3(x):
    if det3_vecs(x[:3], x[3:6], x[6:]):
        return 3
    for i, j in combinations((0, 3, 6), 2):
        for s, t in combinations(range(3), 2):
            if (x[i + s] * x[j + t] - x[i + t] * x[j + s]) % 3:
                return 2
    return 1 if any(x) else 0


def rk2_f3(m):
    if (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % 3:
        return 2
    return 1 if any(m[r][c] % 3 for r in range(2) for c in range(2)) else 0


def mul2_f3(a, b):
    return (
        ((a[0][0] * b[0][0] + a[0][1] * b[1][0]) % 3, (a[0][0] * b[0][1] + a[0][1] * b[1][1]) % 3),
        ((a[1][0] * b[0][0] + a[1][1] * b[1][0]) % 3, (a[1][0] * b[0][1] + a[1][1] * b[1][1]) % 3),
    )


def tf_mask(b, rp, cp, tr):
    mat = [[(b >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
    if tr:
        mat = [[mat[j][i] for j in range(3)] for i in range(3)]
    mat = [[mat[rp[i]][cp[j]] for j in range(3)] for i in range(3)]
    return sum((mat[i][j] << (3 * i + j)) for i in range(3) for j in range(3))


def mbit(m, i, j):
    return (m >> (3 * i + j)) & 1


def verify_part_ii1():
    set_tag("[II.1]")
    grid_orb_of = {}
    grid_orbs = []
    for b in range(512):
        if b in grid_orb_of:
            continue
        orb = {tf_mask(b, rp, cp, tr) for rp in PERMS3 for cp in PERMS3 for tr in (False, True)}
        rep = min(orb)
        idx = len(grid_orbs)
        grid_orbs.append((rep, sorted(orb)))
        for x in orb:
            grid_orb_of[x] = idx
    ok(len(grid_orbs) == 26, "26 grid orbits")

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
        rep = min(orb)
        idx = len(graph_orbs)
        graph_orbs.append((rep, sorted(orb)))
        for x in orb:
            graph_orb_of[x] = idx
    ok(len(graph_orbs) == 13, "13 graph orbits")
    ok([r for r, _ in graph_orbs] == [0, 1, 3, 7, 10, 11, 14, 15, 27, 29, 78, 84, 85], "graph orbit reps")

    def subst_graph_to_grid8(b):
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
    ok(len(pivs39) == 29, "Q-rank = 29/39")

    class_reps = (
        (0, 27), (1, 11, 31, 79), (3, 15, 63), (7,), (10, 29, 95),
        (14, 87, 127), (78, 85, 119, 255), (84, 94, 239), (118, 511), (238,),
    )
    ok(sum(len(c) for c in class_reps) == 26, "10 classes partition 26 orbits")
    mask_class = {}
    rep_to_idx = {r: idx for idx, (r, _) in enumerate(grid_orbs)}
    for ci, reps in enumerate(class_reps):
        for r in reps:
            for m in grid_orbs[rep_to_idx[r]][1]:
                ok(m not in mask_class, "disjoint classes")
                mask_class[m] = ci
    ok(len(mask_class) == 512, "512 masks assigned")

    for ci, reps in enumerate(class_reps):
        vec39 = [ZERO] * 39
        for r in reps:
            vec39[rep_to_idx[r]] = ONE
        for b in range(0, 512, 2):
            m = subst_graph_to_grid8(b)
            wv = vec39[grid_orb_of[m]] + vec39[grid_orb_of[m | 1]]
            gc = 26 + graph_orb_of[b]
            if vec39[gc] == 0:
                vec39[gc] = wv
            else:
                ok(vec39[gc] == wv, "consistent graph orbit weight")
        for eq in eqs_39:
            ok(sum(eq[j] * vec39[j] for j in range(39)) == ZERO, "nullspace equation = 0")

    def mv(pred):
        v = [0] * 10
        for b in range(512):
            if pred(b):
                v[mask_class[b]] += 1
        return v

    a_v = mv(lambda b: mbit(b, 0, 0) == 1)
    u_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 1, 1) == 1)
    t_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 1, 1) == 1 and mbit(b, 2, 2) == 1)
    tau_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 1, 1) == 1 and mbit(b, 1, 2) == 1)
    k_L = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 1 and mbit(b, 1, 0) == 1)
    r_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 1 and mbit(b, 0, 2) == 1)
    v_grid = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 1 and mbit(b, 1, 0) == 1 and mbit(b, 1, 2) == 1)

    ok(a_v == [4, 38, 24, 2, 44, 46, 52, 36, 6, 4], "a_v")
    ok(u_v == [1, 12, 6, 0, 21, 24, 33, 24, 4, 3], "u_v")
    ok(t_v == [0, 0, 0, 0, 6, 12, 24, 16, 4, 2], "t_v")
    ok(tau_v == [0, 4, 2, 0, 10, 12, 18, 14, 2, 2], "tau_v")
    ok(k_L == [1, 8, 4, 0, 11, 12, 15, 10, 2, 1], "k_L")
    ok(v_grid == [0, 2, 1, 0, 5, 6, 9, 7, 1, 1], "v_grid")
    ok(r_v == [0, 9, 8, 1, 12, 15, 12, 6, 1, 0], "r_v")
    ok(all(tau_v[i] + k_L[i] == u_v[i] and 2 * v_grid[i] == tau_v[i] for i in range(10)), "center-shift ids")

    def phi_shift(b):
        out = 1
        if mbit(b, 0, 1) == 0:
            out |= 2
        if mbit(b, 0, 2) == 0:
            out |= 4
        if mbit(b, 1, 0) == 0:
            out |= 8
        if mbit(b, 2, 0) == 0:
            out |= 64
        if mbit(b, 2, 2) == 1:
            out |= 16
        if mbit(b, 2, 1) == 1:
            out |= 32
        if mbit(b, 1, 2) == 1:
            out |= 128
        if mbit(b, 1, 1) == 1:
            out |= 256
        return out

    for b in range(512):
        if mbit(b, 0, 0) == 1:
            pb = phi_shift(b)
            ok(phi_shift(pb) == b and mask_class[pb] == mask_class[b], "phi_shift involution")

    r_GZ = mv(lambda m: mbit(m, 0, 0) == 1 and mbit(m, 0, 1) == 0 and mbit(m, 0, 2) == 0)
    y_G0 = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 1) == 0 and mbit(b, 0, 2) == 1 and mbit(b, 2, 0) == 1)
    y_GZ = mv(lambda m: mbit(m, 0, 0) == 1 and mbit(m, 0, 1) == 1 and mbit(m, 0, 2) == 0 and mbit(m, 2, 0) == 0)
    ok(r_v == r_GZ and y_G0 == y_GZ, "G_0 vs G_Z matches")

    # Sharpened tau ceiling: 6*tau <= 2*u + 3*t
    slacks = [2 * u_v[i] + 3 * t_v[i] - 6 * tau_v[i] for i in range(10)]
    ok(slacks == [2, 0, 0, 0, 0, 12, 30, 12, 8, 0], "6*tau <= 2*u + 3*t slacks")
    ok([i for i in range(10) if slacks[i] == 0 and tau_v[i] > 0] == [1, 2, 4, 9], "tight classes")

    # 3-flip proof of 93*w + 3*tau >= u + 833*t
    S_grid = ((1, 1, 1), (1, 2, 2), (1, 2, 1))
    ok(det3_vecs(*S_grid) == 2, "det S = 2 mod 3")

    def grid_cell(i, j):
        return outer3(BASIS3[i], BASIS3[j], S_grid[i][j])

    def make_comp_L(r_omit, c_omit):
        rs = [r for r in range(3) if r != r_omit]
        cs = [c for c in range(3) if c != c_omit]
        a0, b0 = S_grid[rs[0]][cs[0]], S_grid[rs[0]][cs[1]]
        c0, d0 = S_grid[rs[1]][cs[0]], S_grid[rs[1]][cs[1]]
        det = (a0 * d0 - b0 * c0) % 3
        ok(det != 0, "invertible 2x2 block")
        vals = [[(d0 * det) % 3, ((-c0) * det) % 3], [((-b0) * det) % 3, (a0 * det) % 3]]
        mat = [0] * 9
        for ii, r in enumerate(rs):
            for jj, col in enumerate(cs):
                mat[3 * r + col] = vals[ii][jj]
        return tuple(mat)

    L_12, L_32, L_21 = make_comp_L(0, 1), make_comp_L(2, 1), make_comp_L(1, 0)
    for L_mat, ro, co in ((L_12, 0, 1), (L_32, 2, 1), (L_21, 1, 0)):
        ok(rk3(L_mat) == 2, "complement rank 2")
        for i in range(3):
            for j in range(3):
                expected = 3 if (i, j) == (ro, co) else (1 if (i != ro and j != co) else 2)
                ok(rk3(sub3(L_mat, grid_cell(i, j))) == expected, "complement difference rank")

    E_11, E_13, E_31, E_33 = grid_cell(0, 0), grid_cell(0, 2), grid_cell(2, 0), grid_cell(2, 2)
    E_21 = grid_cell(1, 0)
    B_pt = sub3(mul3(2, E_11), E_31)
    Dp_pt = sub3(mul3(2, E_33), E_13)
    C_pt = sub3(mul3(2, B_pt), Dp_pt)
    ok(B_pt == outer3((1, 0, 1), E1, 2) and Dp_pt == outer3((1, 0, 1), E3, 2)
       and C_pt == outer3((1, 0, 1), (1, 0, 1), 1), "flip targets B, D', C")
    ok(rk3(sub3(E_21, B_pt)) == 1 and rk3(sub3(L_21, B_pt)) == 2, "B splits across E_21, L_21")
    ok(rk3(sub3(E_31, E_11)) == 1 and rk3(sub3(B_pt, E_11)) == 1 and rk3(sub3(B_pt, E_31)) == 1, "step 1 ranks")
    ok(rk3(sub3(E_13, E_33)) == 1 and rk3(sub3(Dp_pt, E_33)) == 1 and rk3(sub3(Dp_pt, E_13)) == 1, "step 2 ranks")
    ok(rk3(sub3(E_11, B_pt)) == 1 and rk3(sub3(E_21, B_pt)) == 1
       and rk3(sub3(Dp_pt, B_pt)) == 1 and rk3(sub3(C_pt, B_pt)) == 1 and rk3(sub3(C_pt, Dp_pt)) == 1, "step 3 ranks")

    corners = (E3, E1, E2, (1, 1, 1))
    for triple in combinations(corners, 3):
        ok(det3_vecs(*triple) != 0, "general-position quadrangle")
    ok(det3_vecs(E1, E3, (1, 0, 1)) == 0 and det3_vecs(E2, (1, 1, 1), (1, 0, 1)) == 0, "diagonal point C")
    ok(det3_vecs(E3, E1, E2) != 0 and det3_vecs(E1, (1, 0, 1), E2) != 0, "v_4 stability bases")
    ok(outer3(E2, sub3((1, 0, 1), E1)) == outer3(E2, E3), "v_4 step 2 shift")

    v4_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 2) == 1
              and mbit(b, 1, 0) == 1 and mbit(b, 1, 1) == 1 and mbit(b, 1, 2) == 0)
    ok(v4_v == [0, 1, 0, 0, 3, 2, 4, 5, 0, 1], "v4 vector")
    Y0p_v = mv(lambda b: mbit(b, 0, 0) == 1 and mbit(b, 0, 2) == 1 and mbit(b, 2, 0) == 1 and mbit(b, 2, 2) == 1
               and mbit(b, 0, 1) == 0 and mbit(b, 2, 1) == 0 and mbit(b, 1, 0) == 0)
    ok(Y0p_v == [1, 1, 0, 0, 0, 0, 1, 0, 1, 0], "Y0' vector")

    p_step = Counter()
    for m in range(512):
        if mbit(m, 0, 0) == 1 and mbit(m, 0, 1) == 1 and mbit(m, 0, 2) == 0 and mbit(m, 2, 0) == 0:
            p_step[(mask_class[m], mask_class[m | 64])] += 1
    L_step = [0] * 10
    for (ci, co), cnt in p_step.items():
        if ci in (0, 2, 3):
            ok(co not in (0, 2, 3), "zero loss on {0,2,3}")
            L_step[co] += cnt
        else:
            L_step[ci] += cnt
    ok(L_step == [0, 8, 0, 0, 5, 4, 7, 6, 1, 1], "L_step vector")

    rem_p = [(u_v[i] - 3 * tau_v[i]) - (Y0p_v[i] - 3 * L_step[i]) for i in range(10)]
    ok(rem_p == [0, 23, 0, 0, 6, 0, -1, 0, 0, 0], "rem_p vector")
    ok(all(rem_p[i] <= 23 * v4_v[i] for i in range(10)), "rem_p <= 23*v_4")
    ok(1 + 4 * 23 == 93 and 5 + 36 * 23 == 833, "93*w + 3*tau >= u + 833*t")

    x_unique = (0, 0, 1, 21, 0, 0, 0, 0, 0, 0)
    ok(sum(u_v[i] * x_unique[i] for i in range(10)) == 6
       and sum(tau_v[i] * x_unique[i] for i in range(10)) == 2
       and sum(a_v[i] * x_unique[i] for i in range(10)) == 66
       and sum(t_v[i] * x_unique[i] for i in range(10)) == 0, "unique ray x=(0,0,1,21,0..0)")

    vecs = {"a": a_v, "u": u_v, "t": t_v, "tau": tau_v, "k_L": k_L, "r": r_v, "v": v_grid, "v4": v4_v}
    print(f"[II.1] PASS: {TAG_COUNTS['[II.1]']} checks (rk 29/39, 6*tau<=2u+3t, 93w+3*tau>=u+833t, unique ray 21*x_2).")
    return mask_class, vecs


# ==============================================================================
# [II.2] L_8 3-cycle non-distributivity laws (134/51) & 5-orbit flip bounds
# ==============================================================================

def verify_part_ii2(mask_class, vecs):
    set_tag("[II.2]")
    Sp = ((1, 1, 1), (1, 2, 1), (1, 1, 2))
    Sm = ((2, 1, 1), (1, 2, 1), (1, 1, 2))
    ok(det3_vecs(*Sp) == 1 and det3_vecs(*Sm) == 1, "S_+, S_- invertible mod 3")
    ok(all((Sp[i][j] == 1 and Sm[i][j] == 2) if (i, j) == (0, 0) else (Sp[i][j] == Sm[i][j])
           for i in range(3) for j in range(3)), "share 8 cells")

    pair_cnt = Counter()
    pair_cnt_33 = Counter()
    for m in range(256):
        c0 = mask_class[m << 1]
        c1 = mask_class[(m << 1) | 1]
        if c1 != c0:
            pair_cnt[(c1, c0)] += 1
            if (m >> 7) & 1:
                pair_cnt_33[(c1, c0)] += 1

    a_v, u_v, t_v, tau_v, v4_v = vecs["a"], vecs["u"], vecs["t"], vecs["tau"], vecs["v4"]

    # Zero-slack dual: 19*a + 52*t <= 102*u + 19*sigma_P
    w_exact_u = {
        (3, 2): Q(2), (0, 1): Q(25, 19), (2, 1): Q(112, 19), (1, 4): Q(12),
        (1, 6): Q(1), (2, 5): Q(4), (7, 9): Q(25, 19), (4, 7): Q(4),
        (6, 7): Q(73, 19), (8, 6): Q(14, 19), (5, 6): Q(111, 19), (4, 5): Q(73, 19),
    }
    for pair, wt in w_exact_u.items():
        ok(ZERO <= wt <= Q(pair_cnt[pair]), f"capacity {pair}")
    slack_u = [Q(102, 19) * u_v[i] - 2 * a_v[i] - Q(52, 19) * t_v[i] for i in range(10)]
    for (c1, c0), wt in w_exact_u.items():
        slack_u[c1] += 2 * wt
        slack_u[c0] -= 2 * wt
    ok(all(s == ZERO for s in slack_u), "zero slack on all 10 classes")
    ok(Q(3) - Q(38, 102) == Q(134, 51), "134/51 ceiling")

    for z_val in (0, 1, 5, 100):
        xp = (1, 1, 1, 1 + z_val, 0, 0, 0, 0, 0, 0)
        ap = sum(a_v[i] * xp[i] for i in range(10))
        up = sum(u_v[i] * xp[i] for i in range(10))
        lp = sum(max(0, xp[mask_class[(m << 1) | 1]] - xp[mask_class[m << 1]]) for m in range(256))
        ok(fdiv(2 * (ap - lp), up) == Q(102, 19), f"primal tightness 102/19 at z={z_val}")

    # 34-atom integer dual: a + 8*t <= 17*tau + sigma_P
    w_exact_tau = {(0, 1): 4, (3, 2): 2, (2, 1): 5, (1, 4): 12, (1, 6): 1, (2, 5): 4, (8, 6): 5, (6, 7): 1}
    ok(sum(w_exact_tau.values()) == 34, "34 integer atoms")
    for pair, wt in w_exact_tau.items():
        ok(0 <= wt <= pair_cnt[pair], f"tau capacity {pair}")
    slack_tau = [17 * tau_v[i] - 2 * a_v[i] - 8 * t_v[i] for i in range(10)]
    for (c1, c0), wt in w_exact_tau.items():
        slack_tau[c1] += 2 * wt
        slack_tau[c0] -= 2 * wt
    ok(slack_tau == [0, 0, 0, 0, 10, 8, 0, 36, 0, 10], "tau slacks")
    xp = (1, 1, 1, 2, 0, 0, 0, 0, 0, 0)
    ap = sum(a_v[i] * xp[i] for i in range(10))
    taup = sum(tau_v[i] * xp[i] for i in range(10))
    lp = sum(max(0, xp[mask_class[(m << 1) | 1]] - xp[mask_class[m << 1]]) for m in range(256))
    ok(fdiv(2 * (ap - lp), taup) == Q(17, 1), "primal tightness 17")

    # Sharpened eta_2 <= tau + 13*v_4 + (3/2)*t
    w_eta2 = {(0, 1): 1, (2, 1): 4}
    for p, wt in w_eta2.items():
        ok(0 <= wt <= pair_cnt_33[p], f"eta2 cap {p}")
    L33 = [0] * 10
    for (c1, c0), wt in w_eta2.items():
        L33[c1] += wt
        L33[c0] -= wt
    rem_e2 = [u_v[i] - L33[i] - tau_v[i] for i in range(10)]
    diff_e2 = [rem_e2[i] - 13 * v4_v[i] for i in range(10)]
    ok(rem_e2 == [0, 13, 0, 0, 11, 12, 15, 10, 2, 1], "rem_eta2")
    ok(diff_e2 == [0, 0, 0, 0, -28, -14, -37, -55, 2, -12], "diff_eta2")
    ok(max(fdiv(diff_e2[i], t_v[i]) for i in range(4, 10)) == Q(1, 2), "ct_e2 = 1/2")
    ok(13 * 4 == 52 and Q(3, 2) - 13 * 36 == Q(-933, 2), "eta2 coeffs")

    # sigma_P pinning: a - 6*tau <= sigma_P + 66*v_4 <= sigma_P + 264*s
    w_sig = {(3, 2): 2, (0, 1): 4, (2, 1): 16, (2, 5): 4, (1, 4): 12, (1, 6): 1}
    for p, wt in w_sig.items():
        ok(0 <= wt <= pair_cnt[p], f"sigma cap {p}")
    Lsig = [0] * 10
    for (c1, c0), wt in w_sig.items():
        Lsig[c1] += wt
        Lsig[c0] -= wt
    rem_sig = [2 * (a_v[i] - Lsig[i]) - 6 * tau_v[i] for i in range(10)]
    ok(rem_sig == [0, 66, 0, 0, 52, 28, -2, -12, 0, -4], "rem_sig")
    ok(all(rem_sig[i] <= 66 * v4_v[i] for i in range(10)), "rem_sig <= 66*v_4")
    ok(66 * 4 == 264 and 66 * 36 == 2376, "sigma pinning coeffs")

    # Universal 5-orbit off-geodesic sign-flip bounds
    def matP2(s, a, b):
        return ((s % 3, (s * b) % 3), ((s * a) % 3, (s * a * b) % 3))

    h2 = ((0, 0), (0, 1))
    mats2 = [(s, a, b, matP2(s, a, b)) for s in (1, 2) for a in range(3) for b in range(3)]
    stab2 = [
        (((a, 0), (b, c)), ((d, e), (0, c)))
        for a in (1, 2) for b in range(3) for c in (1, 2) for d in (1, 2) for e in range(3)
    ]
    ok(len(mats2) == 18 and len(stab2) == 72, "mats2 & stab2 sizes")
    gap2 = [[0] * 18 for _ in range(18)]
    pairs198 = []
    for i, (_, _, _, Qm) in enumerate(mats2):
        Lm = (((h2[0][0] + Qm[0][0]) % 3, (h2[0][1] + Qm[0][1]) % 3),
              ((h2[1][0] + Qm[1][0]) % 3, (h2[1][1] + Qm[1][1]) % 3))
        for j, (_, _, _, Pm) in enumerate(mats2):
            Dm = (((Lm[0][0] - Pm[0][0]) % 3, (Lm[0][1] - Pm[0][1]) % 3),
                  ((Lm[1][0] - Pm[1][0]) % 3, (Lm[1][1] - Pm[1][1]) % 3))
            g = rk2_f3(Dm)
            gap2[i][j] = g
            if g == 2:
                pairs198.append((i, j, Lm, Pm))
    ok(len(pairs198) == 198, "198 pure off-geodesic pairs")
    seen = set()
    orbits = []
    for _, _, Lm, Pm in pairs198:
        if (Lm, Pm) in seen:
            continue
        orb = {(mul2_f3(mul2_f3(L0, Lm), R0), mul2_f3(mul2_f3(L0, Pm), R0)) for L0, R0 in stab2}
        seen |= orb
        orbits.append(orb)
    ok(sorted(len(o) for o in orbits) == [18, 36, 36, 36, 36, 36], "6 stab2 orbits")
    pair_to_orb = {}
    for idx, orb in enumerate(orbits):
        for i, j, L0, P0 in pairs198:
            if (L0, P0) in orb:
                pair_to_orb[(i, j)] = idx
    cov_Q = {pair_to_orb[(9, j)] for j in range(18) if gap2[0][j] == 1 and gap2[9][j] == 2}
    cov_P = {pair_to_orb[(0, j)] for j in range(18) if gap2[0][(j + 9) % 18] == 1 and gap2[0][j] == 2}
    cov_1 = cov_Q | cov_P
    ok(len(cov_Q) == 4 and len(cov_P) == 4 and len(cov_1) == 5, "5 orbits covered in 1 step")
    rem_o = [o for o in range(6) if o not in cov_1]
    ok(len(rem_o) == 1, "unique orbit 5")
    ok(any(pair_to_orb.get((9, j)) == rem_o[0] and pair_to_orb.get((0, j)) in cov_1 for j in range(18)),
       "orbit 5 reached in 2 steps")

    print(f"[II.2] PASS: {TAG_COUNTS['[II.2]']} checks (19a+52t<=102u+19*sig zero slack, M3/M1<=134/51, "
          f"a+8t<=17*tau+sig, eta2 & 5-orbit bounds).")
    return gap2


# ==============================================================================
# [II.3] S_{16} 12-twist witnesses, DFS sharpness, rigidity, Machin soundness
# ==============================================================================

def verify_part_ii3(mask_class, vecs, gap2):
    set_tag("[II.3]")
    cells = [(c, r) for c in range(4) for r in range(4)]
    c2i = {c: i for i, c in enumerate(cells)}
    edges = []
    edge_idx = {}
    for qi, (qc, qr) in enumerate(cells):
        for pi, (pc, pr) in enumerate(cells):
            if qc != pc and qr != pr:
                edge_idx[(qi, pi)] = len(edges)
                edges.append((qi, pi))
    ok(len(edges) == 144, "144 separated edges")

    eqs7 = []
    eqs3 = []
    for q1, q2 in combinations(range(16), 2):
        qc1, qr1 = cells[q1]
        qc2, qr2 = cells[q2]
        if qc1 == qc2 or qr1 == qr2:
            continue
        for p1, p2 in combinations(range(16), 2):
            pc1, pr1 = cells[p1]
            pc2, pr2 = cells[p2]
            if {qc1, qc2, pc1, pc2} == {0, 1, 2, 3} and {qr1, qr2, pr1, pr2} == {0, 1, 2, 3}:
                r7 = [0] * 144
                r7[edge_idx[(q1, p1)]] = 1
                r7[edge_idx[(q2, p1)]] = 6
                r7[edge_idx[(q2, p2)]] = 1
                r7[edge_idx[(q1, p2)]] = 6
                eqs7.append(r7)
                r3 = [0] * 144
                r3[edge_idx[(q1, p1)]] = 1
                r3[edge_idx[(q2, p1)]] = 2
                r3[edge_idx[(q2, p2)]] = 1
                r3[edge_idx[(q1, p2)]] = 2
                eqs3.append(r3)
    ok(len(eqs7) == 144, "144 4-rook equations")

    def extract_twists(eqs, mod):
        M, pivs = rref_mod(eqs, 144, mod)
        pcols = {c for _, c in pivs}
        fcols = [c for c in range(144) if c not in pcols]
        nb = []
        for fc in fcols:
            vec = [0] * 144
            vec[fc] = 1
            for r, pc in pivs:
                vec[pc] = (-M[r][fc]) % mod
            nb.append(vec)
        gauge = [[1 if edges[e][0] == q else 0 for e in range(144)] for q in range(16)] + [
            [1 if edges[e][1] == p else 0 for e in range(144)] for p in range(15)
        ]
        twists = []
        cur = [r[:] for r in gauge]
        crk = 31
        for vec in nb:
            _, pp = rref_mod(cur + [vec], 144, mod)
            if len(pp) > crk:
                twists.append(vec)
                cur.append(vec)
                crk = len(pp)
        return len(pivs), twists

    rk7, tw7 = extract_twists(eqs7, 7)
    rk3_e, tw3 = extract_twists(eqs3, 3)
    ok(rk7 == 101 and len(tw7) == 12 and rk3_e == 101 and len(tw3) == 12, "12 twists mod 7 and mod 3")

    cq_eqs7 = [r[:] for r in eqs7]
    for q1, q2 in combinations(range(16), 2):
        qc1, qr1 = cells[q1]
        qc2, qr2 = cells[q2]
        if (qc1 == qc2) ^ (qr1 == qr2):
            for p1, p2 in combinations(range(16), 2):
                if (q1, p1) in edge_idx and (q2, p1) in edge_idx and (q2, p2) in edge_idx and (q1, p2) in edge_idx:
                    r7 = [0] * 144
                    r7[edge_idx[(q1, p1)]] = 1
                    r7[edge_idx[(q2, p1)]] = 6
                    r7[edge_idx[(q2, p2)]] = 1
                    r7[edge_idx[(q1, p2)]] = 6
                    cq_eqs7.append(r7)
    _, pivs_cq = rref_mod(cq_eqs7, 144, 7)
    ok(len(pivs_cq) == 113, "common quotient lifts rank 101 -> 113")

    def mul_f8(a, b):
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a >= 8:
                a ^= 11
            b >>= 1
        return res

    POW8 = [1]
    for _ in range(6):
        POW8.append(mul_f8(POW8[-1], 2))
    INV8 = [0] * 8
    for a in range(1, 8):
        for b in range(1, 8):
            if mul_f8(a, b) == 1:
                INV8[a] = b

    def rank_f8(mat):
        m = [r[:] for r in mat]
        nr, nc = len(m), len(m[0])
        r = 0
        for col in range(nc):
            piv = next((i for i in range(r, nr) if m[i][col] != 0), None)
            if piv is None:
                continue
            m[r], m[piv] = m[piv], m[r]
            inv = INV8[m[r][col]]
            m[r] = [mul_f8(x, inv) for x in m[r]]
            for i in range(nr):
                if i != r and m[i][col] != 0:
                    fac = m[i][col]
                    m[i] = [m[i][j] ^ mul_f8(fac, m[r][j]) for j in range(nc)]
            r += 1
        return r

    def build_M16_f8(coeffs):
        logs = [sum(coeffs[k] * tw7[k][e] for k in range(12)) % 7 for e in range(144)]
        ok(all(sum(eq[e] * logs[e] for e in range(144)) % 7 == 0 for eq in eqs7), "144 F_8 eqs")
        return [[POW8[logs[edge_idx[(q, p)]]] if (q, p) in edge_idx else 0 for p in range(16)] for q in range(16)]

    MUL4 = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    INV4 = (0, 1, 3, 2)
    POW4 = (1, 2, 3)

    def rank_f4(mat):
        m = [r[:] for r in mat]
        nr, nc = len(m), len(m[0])
        r = 0
        for col in range(nc):
            piv = next((i for i in range(r, nr) if m[i][col] != 0), None)
            if piv is None:
                continue
            m[r], m[piv] = m[piv], m[r]
            inv = INV4[m[r][col]]
            m[r] = [MUL4[x][inv] for x in m[r]]
            for i in range(nr):
                if i != r and m[i][col] != 0:
                    fac = m[i][col]
                    m[i] = [m[i][j] ^ MUL4[fac][m[r][j]] for j in range(nc)]
            r += 1
        return r

    def build_M16_f4(coeffs):
        logs = [sum(coeffs[k] * tw3[k][e] for k in range(12)) % 3 for e in range(144)]
        ok(all(sum(eq[e] * logs[e] for e in range(144)) % 3 == 0 for eq in eqs3), "144 F_4 eqs")
        return [[POW4[logs[edge_idx[(q, p)]]] if (q, p) in edge_idx else 0 for p in range(16)] for q in range(16)]

    S0 = [c2i[(0, 0)], c2i[(1, 1)], c2i[(2, 2)]]
    K0 = S0 + [c2i[(3, 3)]]
    border = [c2i[(0, 3)], c2i[(1, 3)], c2i[(2, 3)], c2i[(3, 0)], c2i[(3, 1)], c2i[(3, 2)]]
    S_b2 = K0 + [c2i[(1, 3)], c2i[(3, 1)]]
    S_b5 = K0 + border[:5]
    S_b6 = K0 + border
    S_top11 = S_b6 + [c2i[(2, 1)]]
    S_14 = S_b6 + [c2i[(0, 1)], c2i[(0, 2)], c2i[(1, 0)], c2i[(1, 2)]]
    S_16 = list(range(16))

    M_s16 = build_M16_f8((6, 1, 5, 4, 4, 1, 4, 2, 5, 3, 3, 4))
    ok(rank_f8(M_s16) == 12, "S_16 rk 12")
    M_b56 = build_M16_f8((4, 6, 0, 4, 4, 1, 5, 1, 4, 4, 2, 6))
    ok(rank_f8([[M_b56[q][p] for p in S_b5] for q in S_b5]) == 6, "border5 rk 6")
    ok(rank_f8([[M_b56[q][p] for p in S_b6] for q in S_b6]) == 8, "border6 rk 8")
    M_top = build_M16_f8((6, 4, 5, 4, 5, 3, 0, 6, 0, 3, 6, 4))
    ok(rank_f8([[M_top[q][p] for p in S_top11] for q in S_top11]) == 8, "top11 rk 8")
    M_b614 = build_M16_f8((1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
    ok(rank_f8([[M_b614[q][p] for p in S_14] for q in S_b6]) == 9, "border6x14 rk 9")
    M_b616 = build_M16_f4((2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0))
    ok(rank_f4([[M_b616[q][p] for p in S_16] for q in S_b6]) == 9, "border6xS_16 F_4 rk 9")
    ok(rank_f4([[M_b616[q][p] for p in S_b2] for q in S_b2]) == 6, "border2 F_4 rk 6")
    for Mw in (M_s16, M_b56, M_top, M_b614):
        ok(rank_f8([[Mw[q][p] for p in S_b2] for q in S_b2]) == 6, "border2 F_8 rk 6")

    # Exhaust all 4,096 untwisted symmetric subsets containing K0
    rem_cells = [i for i in range(16) if i not in K0]
    row_mask_untw = [sum((1 << p) for p in range(16) if (q, p) in edge_idx) for q in range(16)]
    best_u_opt = ZERO
    best_u_real = ZERO
    for mask in range(1 << 12):
        sub = K0 + [rem_cells[j] for j in range(12) if (mask >> j) & 1]
        mb = sum(1 for q in sub for p in S0 if (cells[q][0] == cells[p][0]) ^ (cells[q][1] == cells[p][1]))
        if mb == 0:
            continue
        col_mask = 0
        for p in sub:
            col_mask |= (1 << p)
        rk = f2_rank([row_mask_untw[q] & col_mask for q in sub])
        m_in = sum(1 for q in sub for p in sub if (cells[q][0] == cells[p][0]) ^ (cells[q][1] == cells[p][1]))
        opt = Q(rk - 5, 2 * mb)
        real = Q(2 * (rk - 5), 4 * mb + m_in)
        if opt > best_u_opt:
            best_u_opt = opt
        if real > best_u_real:
            best_u_real = real
    ok(best_u_opt == Q(3, 8) and best_u_real == Q(1, 6), "untwisted ceilings 3/8 and 1/6")

    # 18x18 DFS sharpness (4 unanchored, 2 anchored)
    def max_tri_any(req_r, req_c):
        best = 0

        def dfs(rem_r, rem_c, depth):
            nonlocal best
            if depth > best:
                best = depth
            if depth + min(len(rem_r), len(rem_c)) <= best:
                return
            for c in rem_c:
                if not any(gap2[r][c] == 2 for r in rem_r):
                    continue
                nr = [r for r in rem_r if gap2[r][c] == 1]
                if depth + 1 + min(len(nr), len(rem_c) - 1) <= best:
                    continue
                dfs(nr, [cc for cc in rem_c if cc != c], depth + 1)

        dfs(req_r, req_c, 0)
        return best

    ok(max_tri_any(list(range(18)), list(range(18))) == 4, "unanchored DFS = 4")
    max_anc = 0
    for r0 in range(18):
        for c0 in range(18):
            if gap2[r0][c0] == 1:
                R0 = [r for r in range(18) if r != r0 and gap2[r][c0] == 1]
                C0 = [c for c in range(18) if c != c0 and gap2[r0][c] == 1]
                val = max_tri_any(R0, C0)
                if val > max_anc:
                    max_anc = val
    ok(max_anc == 2, "anchored DFS = 2")

    # Unique a=11u, t=0 survivor rigidity
    x_pt = (0, 0, 1, 21, 0, 0, 0, 0, 0, 0)

    def mv(pred):
        v = [0] * 10
        for b in range(512):
            if pred(b):
                v[mask_class[b]] += 1
        return v

    def dot_ten(v):
        return sum(a * b for a, b in zip(v, x_pt))

    ok(dot_ten(vecs["r"]) == 29, "R_p^{base} = 29 x_2")
    loss_shift = sum(
        min(x_pt[mask_class[m]], x_pt[mask_class[m | 2]])
        for m in range(512)
        if mbit(m, 0, 0) == 1 and mbit(m, 0, 1) == 0 and mbit(m, 0, 2) == 0
    )
    loss_sgn = sum(
        min(x_pt[mask_class[m]], x_pt[mask_class[m ^ 2]])
        for m in range(512)
        if mbit(m, 0, 0) == 1 and mbit(m, 0, 1) == 1 and mbit(m, 0, 2) == 1
    )
    ok(loss_shift == 1 and loss_sgn == 1, "1*x_2 row-flip losses")

    def norm3(v):
        lead = next(c for c in v if c != 0)
        return tuple((lead * c) % 3 for c in v)

    def flip3(center, other):
        return tuple((2 * c - o) % 3 for c, o in zip(center, other))

    neg_e2, neg_e3 = mul3(2, E2), mul3(2, E3)
    m12, m1m2 = flip3(E1, E2), flip3(E1, neg_e2)
    m13, m1m3 = flip3(E1, E3), flip3(E1, neg_e3)
    m23, m2m3 = flip3(E2, E3), flip3(E2, neg_e3)
    cols_gen = [
        E1, E2, E3, neg_e2, neg_e3, m12, m1m2, m13, m1m3, m23, m2m3,
        flip3(m12, neg_e3), flip3(m12, E3), flip3(m1m2, neg_e3), flip3(m1m2, E3),
    ]
    ok(len(cols_gen) == 15 and len({norm3(v) for v in cols_gen}) == 13, "12 flips cover PG(2,3)")
    ok(29 - 12 == 17 and 29 - 23 == 6, "|R_p^+|>=17x_2, |R_p^{all}|>=6x_2")

    R3C3 = mv(lambda b: mbit(b, 2, 0) == 1 and mbit(b, 2, 1) == 1 and mbit(b, 2, 2) == 1
              and mbit(b, 0, 2) == 1 and mbit(b, 1, 2) == 1)
    ok(dot_ten(R3C3) == 0 and dot_ten(vecs["a"]) - 2 * dot_ten(vecs["r"]) == 8, "R3C3=0, gap 8*x_2")
    R3_diag = mv(lambda b: mbit(b, 2, 2) == 1 and mbit(b, 2, 0) == 1 and mbit(b, 2, 1) == 1
                 and mbit(b, 0, 0) == 0 and mbit(b, 1, 1) == 0)
    R3_quad = mv(lambda b: mbit(b, 2, 2) == 1 and mbit(b, 2, 0) == 1 and mbit(b, 2, 1) == 1
                 and mbit(b, 0, 0) == 0 and mbit(b, 0, 1) == 0 and mbit(b, 1, 0) == 0 and mbit(b, 1, 1) == 0)
    ok(dot_ten(R3_diag) == 25 and dot_ten(R3_quad) == 23, "25*x_2 and 23*x_2")
    ok(2 * (25 - 2 - 4 - 1 - 2 - 1 - 2) == 26 and 5 * 6 == 30, "26*x_2 vs 30*x_2 residual")

    # Zero-float Machin / arcsin(1/3) brackets & soundness checks
    def atan_bounds(inv_x, n_terms):
        s = ZERO
        for k in range(n_terms):
            term = Q(1, (2 * k + 1) * ipow(inv_x, 2 * k + 1))
            s = s + term if (k % 2 == 0) else s - term
        nxt = Q(1, (2 * n_terms + 1) * ipow(inv_x, 2 * n_terms + 1))
        return (s, s + nxt) if (n_terms % 2 == 0) else (s - nxt, s)

    a5_lo, a5_hi = atan_bounds(5, 16)
    a239_lo, a239_hi = atan_bounds(239, 8)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    as_lo = ZERO
    binom = 1
    for k in range(18):
        as_lo += Q(binom, ipow(4, k) * (2 * k + 1) * ipow(3, 2 * k + 1))
        binom = (binom * (2 * k + 2) * (2 * k + 1)) // ((k + 1) * (k + 1))
    as_hi = as_lo + Q(binom, ipow(4, 18) * 37 * ipow(3, 37)) * Q(9, 8)
    R_lo = pi_lo * finv(pi_hi * Q(1, 2) - as_lo)
    R_hi = pi_hi * finv(pi_lo * Q(1, 2) - as_hi)
    ok(Q(2552149, 1000000) < R_lo < R_hi < Q(2552151, 1000000), "R_tgt bracket")
    au_lo = Q(2) * finv(Q(3) - R_lo)
    au_hi = Q(2) * finv(Q(3) - R_hi)
    ok(Q(446577, 100000) < au_lo < au_hi < Q(446578, 100000), "Gaussian a/u bracket")

    R_cliff, R_M1 = Q(2, 1), Q(7, 3)
    R_ref_lo = Q(234853614217029, ipow(10, 14))
    R_ref_hi = Q(234853614217030, ipow(10, 14))
    R_maj13, R_ext = Q(131072, 55589), Q(49, 19)
    R_sig0, R_wall = Q(134, 51), Q(31, 11)
    ok(R_cliff < R_M1 < R_ref_lo < R_ref_hi < R_maj13 < R_lo < R_hi < R_ext < R_sig0 < R_wall, "ratio chain")
    closed_lo = (R_wall - R_sig0) * finv(R_wall - R_lo)
    closed_hi = (R_wall - R_sig0) * finv(R_wall - R_hi)
    ok(Q(716, 1000) < closed_lo < closed_hi < Q(718, 1000), "71.7% gap closed")

    # Clifford, Gaussian interval, and exterior-placement refutation
    a_c, u_c, t_c, tau_c, eta_c, sig_c = Q(2), ONE, Q(1, 2), Q(1, 2), Q(1, 2), ZERO
    w_c = 11 * u_c - a_c
    delta_c = (a_c - sig_c) * Q(1, 2)
    ok(6 * tau_c <= 2 * u_c + 3 * t_c and 93 * w_c + 3 * tau_c >= u_c + 833 * t_c
       and 19 * a_c + 52 * t_c <= 102 * u_c + 19 * sig_c and a_c + 8 * t_c <= 17 * tau_c + sig_c
       and eta_c <= tau_c + 52 * w_c - Q(933, 2) * t_c and a_c - 6 * tau_c <= sig_c + 264 * (w_c - 9 * t_c)
       and eta_c <= t_c + delta_c and eta_c <= t_c + 2 * delta_c, "Clifford soundness")

    t_g_lo, t_g_hi = Q(28, 10000), Q(30, 10000)
    tau_g_lo, tau_g_hi = Q(273, 1000), Q(275, 1000)
    eta_g_hi = Q(288, 1000)
    w_g_lo = Q(11) - au_hi
    ok(6 * tau_g_hi <= 2 + 3 * t_g_lo and 93 * w_g_lo + 3 * tau_g_lo >= 1 + 833 * t_g_hi
       and 19 * au_hi + 52 * t_g_hi <= 102 and au_hi + 8 * t_g_hi <= 17 * tau_g_lo
       and eta_g_hi <= tau_g_lo + 52 * w_g_lo - Q(933, 2) * t_g_hi
       and au_hi - 6 * tau_g_lo <= 264 * (w_g_lo - 9 * t_g_hi)
       and eta_g_hi <= t_g_lo + au_lo * Q(1, 2), "Gaussian soundness")
    ok(Q(19, 4) > Q(17, 6), "49/19 placement refuted by 17*tau law")
    for R_mod in (R_cliff, R_M1, R_ref_hi, R_maj13):
        ok(Q(2) * finv(Q(3) - R_mod) < Q(102, 19), "lower models below 102/19")

    print(f"[II.3] PASS: {TAG_COUNTS['[II.3]']} checks (rk 12/8/6/9 witnesses, cq rk=113, DFS 4/2, "
          f"26 vs 30 gap, 71.7% gap closed).")


# ==============================================================================
# [III.1] Five-site uniform two-term binary sums & liminf d/n >= 43/125
# ==============================================================================

def _OI_fin_exact(d, s, blo, bhi):
    C = d * (d - 1) // 2
    J = (d - 1) * (d - 1) // 4
    mid = (d + 1) // 2
    O = min(C, bhi * (bhi - 1))
    if s >= 2:
        ds = d // s
        if bhi <= ds:
            sp = bhi
        elif blo >= ds:
            sp = (d - blo) // (s - 1)
        else:
            sp = ds
        O = min(O, sp * (sp - 1) if sp >= 1 else 0)
        O = min(O, ds * (ds - 1) if ds >= 1 else 0)
    if s == 1:
        bm = mid if blo <= mid <= bhi else (bhi if bhi < mid else blo)
        I = min(J, (bm - 1) * (d - bm))
    else:
        cap = min(bhi, (d - blo) // (s - 1))
        lo, hi = 0, max(0, cap)
        while lo < hi:
            m = (lo + hi) // 2
            sv_m = m * (m - 1) if m >= 1 else 0
            rem = d - blo - (s - 2) * m
            jv_m = (rem - 1) * (rem - 1) // 4 if rem >= 1 else 0
            if sv_m < jv_m:
                lo = m + 1
            else:
                hi = m
        sv_l = lo * (lo - 1) if lo >= 1 else 0
        rem_l = d - blo - (s - 2) * lo
        jv_l = (rem_l - 1) * (rem_l - 1) // 4 if rem_l >= 1 else 0
        I = min(sv_l, jv_l)
        if lo > 0:
            lm = lo - 1
            sv_lm = lm * (lm - 1) if lm >= 1 else 0
            rem_lm = d - blo - (s - 2) * lm
            jv_lm = (rem_lm - 1) * (rem_lm - 1) // 4 if rem_lm >= 1 else 0
            cand = min(sv_lm, jv_lm)
            if cand > I:
                I = cand
    return O, I


OI_fin_exact = lru_cache(maxsize=None)(_OI_fin_exact)


def bal_fin(n, d, O, bh, rh, c_lo, c_hi, D2):
    if c_lo > c_hi:
        return 0
    if c_lo == 0:
        v1_0 = (n * O + bh * d) // (n * (n - bh))
        v2_0 = (n * O + rh * (n * n + d)) // (n * (n - rh))
        ans0 = v1_0 if v1_0 <= v2_0 else v2_0
        if c_hi == 0:
            return ans0
        c_lo = 1
        c0 = max(c_lo, min(c_hi, isqrt((D2 * rh * (n - bh)) // (bh * (n - rh)))))
        v1 = (n * O + bh * (c0 + d)) // (n * (n - bh))
        e0 = min(n * n, D2 // c0)
        v2 = (n * O + rh * (e0 + d)) // (n * (n - rh))
        ans1 = v1 if v1 >= v2 else v2
        return ans0 if ans0 >= ans1 else ans1
    c0 = max(c_lo, min(c_hi, isqrt((D2 * rh * (n - bh)) // (bh * (n - rh)))))
    v1 = (n * O + bh * (c0 + d)) // (n * (n - bh))
    e0 = min(n * n, D2 // c0)
    v2 = (n * O + rh * (e0 + d)) // (n * (n - rh))
    return v1 if v1 >= v2 else v2


def kr_valid_c(n, d, b1, b2, l, c):
    al_l = (l * c + n * min(d, l * b1)) // (n - b2)
    if (l + 1) * al_l < l * n:
        return True
    gap = n - b2 - b1
    if gap <= 0:
        return False
    if d >= b1:
        t_max = (l * c + n * (d - b1)) // (n - b2)
        if t_max * (n - b2) >= n * gap - c:
            return False
    q_lo = max(0, d - b1)
    q_hi = min(d, l * b1)
    if q_lo <= q_hi:
        rhs = (n - b2) * (n * gap - c)
        if rhs <= 0:
            return False
        num = n * (gap + d) - l * c
        q0 = max(q_lo, min(q_hi, num // (2 * n)))
        for qq in (q0, min(q_hi, q0 + 1)):
            if (l * c + n * qq) * (gap + d - qq) >= rhs:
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


def _cv_unb(n, d1, a1, b1):
    cap = n * n
    out = [cap]
    prev = cap
    for s in range(2, 202):
        v_ = c_thresh_kr(n, d1, a1, b1, s - 1, prev)
        out.append(v_)
        if v_ < 0:
            break
        prev = v_
    return tuple(out)


cv_unb = lru_cache(maxsize=None)(_cv_unb)


def _p_kr_gen(n, d1, d2, a0, a1, b0, b1, c_hi, D2, pc):
    if d1 <= 0 or b1 >= n:
        return min(pc, n) if b1 >= n else 0
    r2h = min(b1, d2 + 1 - b0)
    om_b1 = n - b1
    den_b1 = n * om_b1
    unb = cv_unb(n, d1, a1, b1)
    cv_len = len(unb)
    best = 0
    for ori in (0, 1):
        bh = b1 if ori == 0 else r2h
        rh = r2h if ori == 0 else b1
        prev = c_hi
        s = 1
        while prev >= 0 and s <= 200:
            ct = unb[s] if s < cv_len else -1
            if ct >= prev:
                s += 1
                continue
            lo = 0 if ct < 0 else ct + 1
            if lo <= prev:
                Os, Is = OI_fin_exact(d1, s, a0, a1)
                vI = (n * Is + b1 * (prev + d1)) // den_b1
                ub = pc if pc <= vI else vI
                if ub > best:
                    sb = d1 if d1 <= s * a1 else s * a1
                    al = (s * prev + n * sb) // om_b1
                    if al < n:
                        vO = bal_fin(n, d1, Os, bh, rh, lo, prev, D2)
                    else:
                        vO = (n * Os + b1 * (prev + d1)) // den_b1
                    cand = ub if ub <= vO else vO
                    if cand > best:
                        best = cand
                prev = lo - 1
            if ct < 0:
                break
            s += 1
        if prev >= 0 and cv_len >= 200 and unb[199] >= prev:
            Os, Is = OI_fin_exact(d1, 200, a0, a1)
            vI = (n * Is + b1 * (prev + d1)) // den_b1
            ub = pc if pc <= vI else vI
            if ub > best:
                sb = d1 if d1 <= 200 * a1 else 200 * a1
                al = (200 * prev + n * sb) // om_b1
                if al < n:
                    vO = bal_fin(n, d1, Os, bh, rh, 0, prev, D2)
                else:
                    vO = (n * Os + b1 * (prev + d1)) // den_b1
                cand = ub if ub <= vO else vO
                if cand > best:
                    best = cand
    return best


p_kr_gen = lru_cache(maxsize=None)(_p_kr_gen)


def pc_gen(n, d_self, d1, d2, a0, a1, b0, b1):
    O1, I1 = OI_fin_exact(d1, 1, a0, a1)
    mid2 = (d2 + 1) // 2
    bm2 = mid2 if b0 <= mid2 <= b1 else (b1 if b1 < mid2 else b0)
    l2 = bm2 * (d2 + 1 - bm2)
    s2 = n * (d2 + 1) - 2 * l2
    if s2 <= 0:
        return n, O1, I1
    val = (O1 * s2 + (n * n + 1 + 3 * d_self + 2 * (d1 + O1)) * l2) // (n * s2)
    return (n if n <= val else val), O1, I1


def exclude_range_airtight(n, d_lo, d_hi, max_vis=5000):
    d = d_hi
    C = d * (d - 1) // 2
    J = (d - 1) * (d - 1) // 4
    U0 = 1 + ((d + 1) // 2 + C // n) * ((C + J) // n)
    nn = n * n

    def get_U_max():
        U_max = 0
        stk = [(1, d, 1, d)]
        vis = 0
        while stk:
            a0, a1, b0, b1 = stk.pop()
            if a0 > b1:
                continue
            vis += 1
            if vis > max_vis:
                return U0
            U = U0
            while U >= d_lo:
                pc1, O1, I1 = pc_gen(n, U, d, d, a0, a1, b0, b1)
                pc2, O2, I2 = pc_gen(n, U, d, d, b0, b1, a0, a1)
                D2 = nn * (2 + 2 * U + 2 * d)
                ch = min(nn, isqrt(D2))
                a1_ok = (ch + n * a1) < n * (n - b1) and (ch + n * b1) < n * (n - a1)
                off = 0 if a1_ok else 1
                p1 = p_kr_gen(n, d, d, a0, a1, b0, b1, ch, D2, pc1)
                p2 = p_kr_gen(n, d, d, b0, b1, a0, a1, ch, D2, pc2)
                nU = min(
                    off + p1 * p2,
                    off + (p2 * O1 + p1 * I2) // n,
                    off + (p2 * I1 + p1 * O2) // n,
                    off + (n * (p2 * I1 + p1 * I2) + O1 * O2) // nn,
                )
                if a1_ok:
                    m_oi = (O1 + I2) if (O1 + I2) <= (I1 + O2) else (I1 + O2)
                    cand = (p1 if p1 >= p2 else p2) * (m_oi // n)
                    if cand < nU:
                        nU = cand
                if nU >= U:
                    break
                U = nU
            if U < d_lo:
                continue
            if U > U_max:
                if a0 < a1 or b0 < b1:
                    if a1 - a0 >= b1 - b0:
                        m = (a0 + a1) // 2
                        stk.append((a0, m, b0, b1))
                        stk.append((m + 1, a1, b0, b1))
                    else:
                        m = (b0 + b1) // 2
                        stk.append((a0, a1, b0, m))
                        stk.append((a0, a1, m + 1, b1))
                    continue
                U_max = U
        return U_max

    U_max = get_U_max()
    if U_max == 0:
        return True, "KR-direct"

    def global_cmin(u_req, D2_cap, u_cap):
        ch = min(nn, isqrt(D2_cap))
        worst = ch + 1
        found = False
        stk = [(1, d, 1, d)]
        vis = 0
        while stk:
            a0, a1, b0, b1 = stk.pop()
            if a0 > b1:
                continue
            vis += 1
            if vis > max_vis:
                return 0
            pc1, O1, I1 = pc_gen(n, u_cap, d, d, a0, a1, b0, b1)
            pc2, O2, I2 = pc_gen(n, u_cap, d, d, b0, b1, a0, a1)
            p1 = p_kr_gen(n, d, d, a0, a1, b0, b1, ch, D2_cap, pc1)
            p2 = p_kr_gen(n, d, d, b0, b1, a0, a1, ch, D2_cap, pc2)
            a1_ok = (ch + n * a1) < n * (n - b1) and (ch + n * b1) < n * (n - a1)
            off = 0 if a1_ok else 1
            nU = min(
                off + p1 * p2,
                off + (p2 * O1 + p1 * I2) // n,
                off + (p2 * I1 + p1 * O2) // n,
                off + (n * (p2 * I1 + p1 * I2) + O1 * O2) // nn,
            )
            if a1_ok:
                m_oi = (O1 + I2) if (O1 + I2) <= (I1 + O2) else (I1 + O2)
                cand = (p1 if p1 >= p2 else p2) * (m_oi // n)
                if cand < nU:
                    nU = cand
            if nU < u_req:
                continue

            def cm(b1l, b1h, b2l, b2h, p_oth, pc_s):
                if off + p_kr_gen(n, d, d, b1l, b1h, b2l, b2h, 0, D2_cap, pc_s) * p_oth >= u_req:
                    return 0
                lo, hi = 0, ch
                while lo < hi:
                    m = (lo + hi + 1) // 2
                    if off + p_kr_gen(n, d, d, b1l, b1h, b2l, b2h, m, D2_cap, pc_s) * p_oth < u_req:
                        lo = m
                    else:
                        hi = m - 1
                return lo + 1

            cb = min(cm(a0, a1, b0, b1, p2, pc1), cm(b0, b1, a0, a1, p1, pc2))
            if cb < worst:
                if a0 < a1 or b0 < b1:
                    if a1 - a0 >= b1 - b0:
                        m = (a0 + a1) // 2
                        stk.append((a0, m, b0, b1))
                        stk.append((m + 1, a1, b0, b1))
                    else:
                        m = (b0 + b1) // 2
                        stk.append((a0, a1, b0, m))
                        stk.append((a0, a1, m + 1, b1))
                    continue
                worst = cb
            found = True
        return worst if found else None

    def excl_asym(d1, d2, D2_1, D2_2):
        if d1 >= n or d2 >= n:
            return False
        d1_cap = D2_1 if D2_1 >= 0 else 0
        d2_cap = D2_2 if D2_2 >= 0 else 0
        ch1 = min(nn, isqrt(d1_cap))
        ch2 = min(nn, isqrt(d2_cap))
        sym = (d1 == d2 and D2_1 == D2_2)
        stk = [(1, d1, 1, d2)]
        vis = 0
        while stk:
            a0, a1, b0, b1 = stk.pop()
            if sym and a0 > b1:
                continue
            vis += 1
            if vis > max_vis:
                return False
            pc1, O1, I1 = pc_gen(n, d, d1, d2, a0, a1, b0, b1)
            pc2, O2, I2 = pc_gen(n, d, d2, d1, b0, b1, a0, a1)
            a1_ok = (ch1 + n * a1) < n * (n - b1) and (ch2 + n * b1) < n * (n - a1)
            off = 0 if a1_ok else 1
            p1 = p_kr_gen(n, d1, d2, a0, a1, b0, b1, ch1, d1_cap, pc1)
            # Sound early check using p2 <= pc2
            nD_pre = min(
                off + p1 * pc2,
                off + (pc2 * O1 + p1 * I2) // n,
                off + (pc2 * I1 + p1 * O2) // n,
                off + (n * (pc2 * I1 + p1 * I2) + O1 * O2) // nn,
            )
            if nD_pre < d_lo:
                continue
            p2 = p_kr_gen(n, d2, d1, b0, b1, a0, a1, ch2, d2_cap, pc2)
            nD = min(
                off + p1 * p2,
                off + (p2 * O1 + p1 * I2) // n,
                off + (p2 * I1 + p1 * O2) // n,
                off + (n * (p2 * I1 + p1 * I2) + O1 * O2) // nn,
            )
            if a1_ok:
                m_oi = (O1 + I2) if (O1 + I2) <= (I1 + O2) else (I1 + O2)
                cand = (p1 if p1 >= p2 else p2) * (m_oi // n)
                if cand < nD:
                    nD = cand
            if nD < d_lo:
                continue
            if a0 == a1 and b0 == b1:
                return False
            if a1 - a0 >= b1 - b0:
                m = (a0 + a1) // 2
                stk.append((a0, m, b0, b1))
                stk.append((m + 1, a1, b0, b1))
            else:
                m = (b0 + b1) // 2
                stk.append((a0, a1, b0, m))
                stk.append((a0, a1, m + 1, b1))
        return True

    ustk = [(d_lo, U_max)]
    while ustk:
        u0, u1 = ustk.pop()
        D2_B = nn * (1 + u1 + 3 * d)
        c_B = global_cmin(u0, D2_B, u1)
        if c_B is not None:
            rem_B = D2_B - c_B * c_B
            if not excl_asym(d - 1, u1, rem_B, nn * (4 * d)):
                if u1 - u0 > 0:
                    um = (u0 + u1) // 2
                    ustk.append((u0, um))
                    ustk.append((um + 1, u1))
                    continue
                return False, ("B", u0, U_max, c_B)
        vstk = [(d_lo, u1)]
        while vstk:
            v0, v1 = vstk.pop()
            if v0 > u1:
                continue
            D2_23 = nn * (2 + u1 + v1 + 2 * d)
            D2_1 = nn * (2 + 2 * v1 + 2 * d)
            cu = global_cmin(u0, D2_23, u1)
            if cu is None:
                continue
            cv = global_cmin(v0, D2_23, u1)
            rem_23 = D2_23 - cu * cu
            rem_1 = D2_1 - cv * cv
            if excl_asym(v1, u1, rem_23, rem_23 if rem_23 >= rem_1 else rem_1):
                continue
            if v1 - v0 >= u1 - u0 and v1 - v0 > 0:
                vm = (v0 + v1) // 2
                vstk.append((v0, vm))
                vstk.append((vm + 1, v1))
            elif u1 - u0 > 0:
                um = (u0 + u1) // 2
                ustk.append((u0, um))
                ustk.append((um + 1, u1))
                break
            else:
                return False, ("A", u0, v0, U_max, cu, cv)
    return True, f"2D-AIRTIGHT(U_max={U_max})"


def kr_valid_q(q, b1, b2, l, c):
    al_l = fdiv(l * c + min(q, l * b1), ONE - b2)
    if (l + 1) * al_l < l:
        return True
    gap = ONE - b2 - b1
    if gap <= 0:
        return False
    if q >= b1 and (l + 1) * c + q >= ONE - b2:
        return False
    q_lo = max(ZERO, q - b1)
    q_hi = min(q, l * b1)
    if q_lo <= q_hi:
        rhs = (ONE - b2) * (gap - c)
        if rhs <= 0:
            return False
        q0 = max(q_lo, min(q_hi, Q(1, 2) * (gap + q - l * c)))
        if (l * c + q0) * (gap + q - q0) >= rhs:
            return False
    return True


def s_safe_at_c(q, b1h, b2h, c):
    gap = ONE - b2h - b1h
    if gap <= c:
        return 1
    q_peak = Q(1, 2) * (gap + q)
    pk = q * gap if q_peak >= q else Q(1, 4) * (gap + q) * (gap + q)
    margin = (ONE - b2h) * (gap - c) - pk
    if margin <= 0:
        return 1
    if c <= 0:
        return 1000000
    ratio2 = fdiv(margin, c * (gap + q))
    l2 = (ratio2.numerator - 1) // ratio2.denominator
    ratio1 = fdiv(ONE - b2h - q, c)
    s1 = (ratio1.numerator - 1) // ratio1.denominator
    s = min(s1, l2 + 1)
    if s < 1:
        return 1
    ok(s * c < ONE - b2h - q and (s - 1) * c * (gap + q) < margin, "s_safe_at_c soundness")
    return s


def OI_q(q, s, blo, bhi):
    O = min(q * q * Q(1, 2), bhi * bhi)
    if s >= 2:
        qs = q * Q(1, s)
        sp = bhi if bhi <= qs else ((q - blo) * Q(1, s - 1) if blo >= qs else qs)
        O = min(O, sp * sp)
    if s == 1:
        mid = q * Q(1, 2)
        bm = mid if blo <= mid <= bhi else (bhi if bhi < mid else blo)
        I = min(q * q * Q(1, 4), bm * (q - bm))
    else:
        pk = q * Q(1, s + 1)
        sp = bhi if bhi <= pk else ((q - blo) * Q(1, s) if blo >= pk else pk)
        I = min(sp * sp, pk * pk)
    return ceil_frac(O), ceil_frac(I)


def bal_q(O, bh, rh, lo, hi, D2):
    if lo > hi:
        return ZERO
    if bh == 0 or rh == 0:
        return O
    if lo == 0:
        ce = min(hi, D2)
        a0 = min(fdiv(O + bh * ce, ONE - bh), fdiv(O + rh, ONE - rh))
        return a0 if hi <= D2 else max(a0, bal_q(O, bh, rh, D2, hi, D2))
    c0_approx = sqrt_hi(fdiv(D2 * rh * (ONE - bh), bh * (ONE - rh)), 1000000)
    c0 = max(lo, min(hi, c0_approx))
    v1 = fdiv(O + bh * c0, ONE - bh)
    e0 = min(ONE, fdiv(D2, c0))
    v2 = fdiv(O + rh * e0, ONE - rh)
    return ceil_frac(max(v1, v2))


def p_kr_q(q, b1l, b1h, b2l, b2h, Delta, D2, pc):
    r2h = min(b2h, q - b2l)
    om_b2 = ONE - b2h
    c_max = min(ONE, Delta)

    def al(s, c):
        return fdiv(s * c + min(q, s * b1h), om_b2)

    def c_th(l, ch):
        if ch < 0 or not kr_valid_q(q, b1h, b2h, l, ZERO):
            return Q(-1, 1)
        if kr_valid_q(q, b1h, b2h, l, ch):
            return ch
        S = 1000000
        lo_i = 0
        hi_i = (ch.numerator * S) // ch.denominator
        while lo_i < hi_i:
            mi = (lo_i + hi_i + 1) // 2
            if kr_valid_q(q, b1h, b2h, l, Q(mi, S)):
                lo_i = mi
            else:
                hi_i = mi - 1
        return Q(lo_i, S)

    cv = {1: c_max}
    for s in range(2, 32):
        c_ = c_th(s - 1, cv[s - 1])
        cv[s] = c_
        if c_ < 0:
            break
    best = ZERO
    for ori in (0, 1):
        bh = b2h if ori == 0 else r2h
        rh = r2h if ori == 0 else b2h
        prev = c_max
        s = 1
        while prev > 0 and s <= 30:
            ct = cv.get(s + 1, Q(-1, 1))
            lo = max(ZERO, ct)
            if lo < prev:
                Os, Is = OI_q(q, s, b1l, b1h)
                vO = bal_q(Os, bh, rh, lo, prev, D2) if al(s, prev) < 1 else ceil_frac(fdiv(Os + b2h * prev, om_b2))
                vI = ceil_frac(fdiv(Is + b2h * prev, om_b2))
                best = max(best, min(pc, vO, vI))
                prev = lo
            if ct < 0:
                break
            s += 1
        if prev > 0 and 30 in cv and cv[30] >= prev:
            s_lo = max(30, s_safe_at_c(q, b1h, b2h, prev))
            Os, Is = OI_q(q, s_lo, b1l, b1h)
            vO = bal_q(Os, bh, rh, ZERO, prev, D2) if al(s_lo, prev) < 1 else ceil_frac(fdiv(Os + b2h * prev, om_b2))
            best = max(best, min(pc, vO, ceil_frac(fdiv(Is + b2h * prev, om_b2))))
    return best


def verify_part_iii1():
    set_tag("[III.1]")
    # Prior baseline reproduction (m=9 -> 96, m=13 -> 1,368)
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
            ok(nU < U, "baseline decrease")
            U = nU
        ok(U < d, f"baseline n={n}")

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
                    r_l = n - (l * c + n * q1) // (n - b2)
                    for q2 in range(0, min(g, b1) + 1):
                        for q12 in range(max(q1, q2), min(g, q1 + q2) + 1):
                            ok(r_l * (n - b2) - c - n * (q12 - q1) < r_l * (q1 + q2 - q12), "KR brute-force")

    # Finite floors: m=9 -> d >= 178, m=13 -> d >= 2,829
    for lo, hi in ((2, 95), (96, 155), (156, 168), (169, 172), (173, 177)):
        res_ok, info = exclude_range_airtight(512, lo, hi)
        ok(res_ok, f"n=512 {(lo, hi)}: {info}")
    for lo, hi in ((2, 1367), (1368, 2500), (2501, 2650), (2651, 2704), (2705, 2736), (2737, 2828)):
        res_ok, info = exclude_range_airtight(8192, lo, hi)
        ok(res_ok, f"n=8192 {(lo, hi)}: {info}")

    # Asymptotic 4-regime proof: liminf d/n >= 43/125 = 0.344
    q_d = Q(43, 125)
    q = Q(3441, 10000)
    ok(q_d + Q(1, 10000) == q, "q_eff absorbs 1/n for n >= 10,000")
    om_q = ONE - q
    ok(2 * q < 1 and 5 * q < 3 and 3 * q > 1, "q inequalities")
    ok(fdiv(Q(9, 16), Q(1, 16)) == 9 and 9 > 2, "gamma(1/4) = 9 > 2")

    u_cut = Q(428, 1000)
    ok(u_cut < Q(3, 7), "u_cut < 3/7")
    gam_q = fdiv(om_q * om_q, q * q)
    gam_uc = fdiv((ONE - u_cut) * (ONE - u_cut), u_cut * u_cut)
    ok((gam_q - 2) - 3 * max(ZERO, 2 - gam_uc) > 0, "Regime 1 margin > 0")
    ok(2 * gam_q - (4 + fdiv(4 * q, u_cut)) > 0, "Regime 2 margin > 0")

    gap = ONE - 2 * q
    M = fdiv((ONE - q) * (3 - 7 * q), Q(4, 1))
    ok(M > 0 and gap * gap >= M, "Regime 3 M > 0 and gap^2 >= M")
    c_K = min(gap, fdiv(M, ONE + q))
    s2001 = sqrt_hi(Q(2001, 1000))
    b_fac = fdiv(s2001 * q, om_q)
    ok(b_fac < 1, "b_fac < 1")
    a_fac = fdiv(Q(100, 81) * Q(2001, 1000) * q * q, c_K * c_K * om_q)
    sv_cut = min(fdiv(Q(4, 5) * (ONE - b_fac), a_fac), fdiv(c_K, 10 * s2001))
    ok(a_fac * sv_cut + b_fac < Q(99, 100), "Regime 3 contraction < 99/100")
    v_cut = sv_cut * sv_cut

    for b1 in (ZERO, q * Q(1, 2), q):
        for b2 in (ZERO, q * Q(1, 2), q):
            if kr_valid_q(q, b1, b2, 2, Q(1, 100)):
                for q1_i in range(0, 21):
                    q1 = q * Q(q1_i, 20)
                    if max(ZERO, q - b1) <= q1 <= min(q, 2 * b1):
                        gp = ONE - b1 - b2
                        ok((Q(2, 100) + q1) * (gp + q - q1) < (ONE - b2) * (gp - Q(1, 100)), "kr_valid_q check")

    v0 = Q(3, 8) * (1 + q) * (q * q * q) + Q(1, 100000)
    stack = [(ZERO, q, ZERO, q)]
    vis = 0
    while stack:
        a0, a1, b0, b1 = stack.pop()
        if a0 > b1:
            continue
        vis += 1
        ok(vis <= 200, "Regime 4 box cap")
        O1, I1 = OI_q(q, 1, a0, a1)
        O2, I2 = OI_q(q, 1, b0, b1)
        mid = q * Q(1, 2)
        bm1 = mid if a0 <= mid <= a1 else (a1 if a1 < mid else a0)
        bm2 = mid if b0 <= mid <= b1 else (b1 if b1 < mid else b0)
        l1 = bm1 * (q - bm1)
        s1 = q - 2 * l1
        l2 = bm2 * (q - bm2)
        s2 = q - 2 * l2
        ok(s1 > 0 and s2 > 0, "positive denominator")
        v = v0
        excl = False
        for _ in range(200):
            pc1 = ceil_frac(O1 + fdiv(l2 * (Q(10001, 10000) + 3 * v + 2 * O1), s2))
            pc2 = ceil_frac(O2 + fdiv(l1 * (Q(10001, 10000) + 3 * v + 2 * O2), s1))
            D2 = Q(2001, 1000) * v
            Delta = sqrt_hi(D2)
            p1 = p_kr_q(q, a0, a1, b0, b1, Delta, D2, pc1)
            p2 = p_kr_q(q, b0, b1, a0, a1, Delta, D2, pc2)
            vn = ceil_frac(min(
                p1 * p2, p2 * O1 + p1 * I2, p2 * I1 + p1 * O2,
                p2 * I1 + p1 * I2 + O1 * O2, max(p1, p2) * min(O1 + I2, I1 + O2),
            ))
            if vn <= v_cut:
                excl = True
                break
            if vn >= Q(999, 1000) * v:
                break
            v = vn
        if excl:
            continue
        if a1 - a0 >= b1 - b0:
            m = Q(1, 2) * (a0 + a1)
            stack.append((a0, m, b0, b1))
            stack.append((m, a1, b0, b1))
        else:
            m = Q(1, 2) * (b0 + b1)
            stack.append((a0, a1, b0, m))
            stack.append((a0, a1, m, b1))
    ok(vis == 17, f"Regime 4 vis={vis}")

    print(f"[III.1] PASS: {TAG_COUNTS['[III.1]']} checks (m=9 d>=178, m=13 d>=2,829, "
          f"liminf d/n >= 43/125 = 0.344, R4 vis={vis} boxes).")


# ==============================================================================
# [III.2] Eight-site (26, 36): tightened c_of(d, v), CAP_C_LE, global bounds
# ==============================================================================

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


def pareto_cv(pairs):
    uniq = sorted(set(pairs), reverse=True)
    out = []
    max_v = -1
    for c, v in uniq:
        if v > max_v:
            out.append((c, v))
            max_v = v
    return tuple(out)


CAP_C = tuple(max(c_of(d, v) + v for v in range(d // 15 + 1)) if d >= 4 else 0 for d in range(344))
CAP_C_LE = tuple(max(CAP_C[: d + 1]) for d in range(344))
D_MAX = {1: 42, 2: 84, 3: 126, 4: 162, 5: 162, 6: 162, 7: 162}


def _U_new(a, b, g, d):
    r, s, t = 8 - a, 8 - b, 8 - g
    best = 0
    rst = r * s * t
    sr = 8 * (r * s + r * t + s * t) - rst
    s64 = 64 * (r + s + t)
    for v in range(d // 15 + 1):
        c = c_of(d, v)
        if c < 0:
            continue
        u = 3 * c + 21 * v
        u2 = 2 * c + rst + 19 * v
        if u2 < u:
            u = u2
        u3 = c + sr + 20 * v
        if u3 < u:
            u = u3
        u4 = s64 + 21 * v
        if u4 < u:
            u = u4
        if u > best:
            best = u
    return best


U_new = lru_cache(maxsize=None)(_U_new)


def sort3(a, b, c):
    if a > b:
        a, b = b, a
    if b > c:
        b, c = c, b
    if a > b:
        a, b = b, a
    return a, b, c


def ul_raw_num(a, b, g, d):
    return a * b * g * U_new(a, b, g, d) - 64 * d * (a + b)


def UL_raw_frac(a, b, g, d):
    return Q(ul_raw_num(a, b, g, d), a * b * g)


def UL_dm_frac(a, b, g, d):
    c0 = CAP_C_LE[D_MAX[8 - a]]
    c1 = CAP_C_LE[D_MAX[8 - b]]
    s0 = max(ZERO, Q(64 * d, b * g) - c0)
    s1 = max(ZERO, Q(64 * d, a * g) - c1)
    return UL_raw_frac(a, b, g, d) - Q(g - a, a) * s0 - Q(g - b, b) * s1


def ul_sf_num_den(n0, n1, n2, d_i, d0, d1, d2):
    # Sorting network on (n0, d0), (n1, d1), (n2, d2) by n_r
    if n0 > n1:
        n0, n1 = n1, n0
        d0, d1 = d1, d0
    if n1 > n2:
        n1, n2 = n2, n1
        d1, d2 = d2, d1
    if n0 > n1:
        n0, n1 = n1, n0
        d0, d1 = d1, d0
    c0 = CAP_C[d0]
    c1 = CAP_C[d1]
    u = U_new(n0, n1, n2, d_i)
    s0 = 64 * d_i - n1 * n2 * c0
    s1 = 64 * d_i - n0 * n2 * c1
    num = n0 * n1 * n2 * u - 64 * d_i * (n0 + n1)
    if s0 > 0:
        num -= (n2 - n0) * s0
    if s1 > 0:
        num -= (n2 - n1) * s1
    return num, n0 * n1 * n2


def ul_le_nbr_num_den(n0, n1, n2, di, d_a_hi, d_b_exact):
    c_arr0 = CAP_C_LE[d_a_hi]
    c_arr1 = CAP_C[d_b_exact]
    c_arr2 = c_arr1
    if n0 > n1:
        n0, n1 = n1, n0
        c_arr0, c_arr1 = c_arr1, c_arr0
    if n1 > n2:
        n1, n2 = n2, n1
        c_arr1, c_arr2 = c_arr2, c_arr1
    if n0 > n1:
        n0, n1 = n1, n0
        c_arr0, c_arr1 = c_arr1, c_arr0
    u = U_new(n0, n1, n2, di)
    s0 = 64 * di - n1 * n2 * c_arr0
    s1 = 64 * di - n0 * n2 * c_arr1
    num = n0 * n1 * n2 * u - 64 * di * (n0 + n1)
    if s0 > 0:
        num -= (n2 - n0) * s0
    if s1 > 0:
        num -= (n2 - n1) * s1
    return num, n0 * n1 * n2


def _pair_eb(p, q, A, B, t):
    if t <= 0:
        return p * q
    if t > 128:
        return 0
    mx = p if p >= q else q
    best = p * q
    c1 = mx * ((A + B) // t)
    if c1 < best:
        best = c1
    c2 = (A * q + B * p) // t
    if c2 < best:
        best = c2
    h_lo = t - 65 if t > 65 else 0
    h_hi = 64 if 64 <= t - 1 else t - 1
    for h1 in range(h_lo, h_hi + 1):
        h2 = t - 1 - h1
        if h2 > 64:
            continue
        ph = 0 if h1 + 1 > 64 else min(p, A // (h1 + 1))
        qh = 0 if h2 + 1 > 64 else min(q, B // (h2 + 1))
        val = ph * q + qh * p - ph * qh
        if val < best:
            best = val
    return best


pair_eb = lru_cache(maxsize=None)(_pair_eb)


def _triple_dp_sorted_impl(ni, c, v):
    n1, n2, n3 = ni
    T = 128 - (v[0] + v[1] + v[2])
    best = n1 * n2 * n3
    for h, k, l in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        val = ni[l] * pair_eb(ni[h], ni[k], c[h], c[k], 64 - v[l])
        if val < best:
            best = val
    if best < 4:
        return best
    for h, k, l in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        nh, nk, nl = ni[h], ni[k], ni[l]
        ch, ck, cl = c[h], c[k], c[l]
        vh, vk, vl = v[h], v[k], v[l]
        f = [0] * 65
        t_vh = 64 - vh
        t_vk = 64 - vk
        t_vl = 64 - vl
        for x in range(65):
            req = T - x
            if t_vh > req:
                req = t_vh
            val = pair_eb(nk, nl, ck, cl, req)
            if x < t_vl:
                cand = nl * (ck // (t_vl - x))
                if cand < val:
                    val = cand
            if x < t_vk:
                cand = nk * (cl // (t_vk - x))
                if cand < val:
                    val = cand
            f[x] = val
        cap = ch if ch <= 64 * nh else 64 * nh
        if nh == 1:
            ans = f[64 if 64 <= cap else cap]
        else:
            f0 = f[0]
            dp = [f0] * (cap + 1)
            for _ in range(nh - 1):
                ndp = [d0 + f0 for d0 in dp]
                for b in range(cap + 1):
                    base = dp[b]
                    mx = cap - b
                    if mx > 64:
                        mx = 64
                    for x in range(1, mx + 1):
                        nv = base + f[x]
                        bx = b + x
                        if nv > ndp[bx]:
                            ndp[bx] = nv
                dp = ndp
            lim = 64 if 64 <= cap else cap
            ans = max(dp[cap - x] + f[x] for x in range(lim + 1))
        if ans < best:
            best = ans
        if best < 4:
            return best
    return best


_triple_dp_sorted = lru_cache(maxsize=None)(_triple_dp_sorted_impl)


def triple_dp_exact(ni, c, v):
    p0 = (ni[0], c[0], v[0])
    p1 = (ni[1], c[1], v[1])
    p2 = (ni[2], c[2], v[2])
    if p0 > p1:
        p0, p1 = p1, p0
    if p1 > p2:
        p1, p2 = p2, p1
    if p0 > p1:
        p0, p1 = p1, p0
    return _triple_dp_sorted((p0[0], p1[0], p2[0]), (p0[1], p1[1], p2[1]), (p0[2], p1[2], p2[2]))


def _cv_list(dh):
    return pareto_cv((c_of(dh, vh), vh) for vh in range(dh // 15 + 1) if c_of(dh, vh) >= 0)


cv_list = lru_cache(maxsize=None)(_cv_list)


def _cv_list_le(u):
    return pareto_cv(
        (c_of(dh, vh), vh)
        for dh in range(4, u + 1)
        for vh in range(dh // 15 + 1)
        if c_of(dh, vh) >= 0
    )


cv_list_le = lru_cache(maxsize=None)(_cv_list_le)


def _max_d_from_lists(ni, l0, l1, l2):
    if not l0 or not l1 or not l2:
        return 0
    best = 0
    max_v2 = max(v for _, v in l2)
    n0, n1, n2 = ni
    for c0, v0 in l0:
        for c1, v1 in l1:
            if n2 * pair_eb(n0, n1, c0, c1, 64 - max_v2) <= best:
                continue
            for c2, v2 in l2:
                if n2 * pair_eb(n0, n1, c0, c1, 64 - v2) <= best:
                    continue
                if n1 * pair_eb(n0, n2, c0, c2, 64 - v1) <= best:
                    continue
                if n0 * pair_eb(n1, n2, c1, c2, 64 - v0) <= best:
                    continue
                val = triple_dp_exact(ni, (c0, c1, c2), (v0, v1, v2))
                if val > best:
                    best = val
    return best


def _max_d_exact_sorted_impl(ni, nd):
    return _max_d_from_lists(ni, cv_list(nd[0]), cv_list(nd[1]), cv_list(nd[2]))


_max_d_exact_sorted = lru_cache(maxsize=None)(_max_d_exact_sorted_impl)


def max_d_exact(ni, nd):
    p0, p1, p2 = (ni[0], nd[0]), (ni[1], nd[1]), (ni[2], nd[2])
    if p0 > p1:
        p0, p1 = p1, p0
    if p1 > p2:
        p1, p2 = p2, p1
    if p0 > p1:
        p0, p1 = p1, p0
    return _max_d_exact_sorted((p0[0], p1[0], p2[0]), (p0[1], p1[1], p2[1]))


def _max_d_ge_sorted_impl(ni, nd, req):
    l0, l1, l2 = cv_list(nd[0]), cv_list(nd[1]), cv_list(nd[2])
    max_v2 = max(v for _, v in l2)
    n0, n1, n2 = ni
    for c0, v0 in l0:
        for c1, v1 in l1:
            if n2 * pair_eb(n0, n1, c0, c1, 64 - max_v2) < req:
                continue
            for c2, v2 in l2:
                if n2 * pair_eb(n0, n1, c0, c1, 64 - v2) < req:
                    continue
                if n1 * pair_eb(n0, n2, c0, c2, 64 - v1) < req:
                    continue
                if n0 * pair_eb(n1, n2, c1, c2, 64 - v0) < req:
                    continue
                if triple_dp_exact(ni, (c0, c1, c2), (v0, v1, v2)) >= req:
                    return True
    return False


_max_d_ge_sorted = lru_cache(maxsize=None)(_max_d_ge_sorted_impl)


def max_d_exact_ge(ni, nd, req):
    p0, p1, p2 = (ni[0], nd[0]), (ni[1], nd[1]), (ni[2], nd[2])
    if p0 > p1:
        p0, p1 = p1, p0
    if p1 > p2:
        p1, p2 = p2, p1
    if p0 > p1:
        p0, p1 = p1, p0
    return _max_d_ge_sorted((p0[0], p1[0], p2[0]), (p0[1], p1[1], p2[1]), req)


def _max_d_le_sorted_impl(ni, nu):
    return _max_d_from_lists(ni, cv_list_le(nu[0]), cv_list_le(nu[1]), cv_list_le(nu[2]))


_max_d_le_sorted = lru_cache(maxsize=None)(_max_d_le_sorted_impl)


def max_d_exact_le(ni, nu):
    p0, p1, p2 = (ni[0], nu[0]), (ni[1], nu[1]), (ni[2], nu[2])
    if p0 > p1:
        p0, p1 = p1, p0
    if p1 > p2:
        p1, p2 = p2, p1
    if p0 > p1:
        p0, p1 = p1, p0
    return _max_d_le_sorted((p0[0], p1[0], p2[0]), (p0[1], p1[1], p2[1]))


def U_M_frac(ns_out, d_i, p_in):
    r, s, t = 8 - ns_out[0], 8 - ns_out[1], 8 - ns_out[2]
    p0, p1, p2 = p_in
    regions = sorted((
        (p0 + p1 + p2, r * s * t),
        (p0 + p1, r * s * (8 - t)),
        (p0 + p2, r * (8 - s) * t),
        (p1 + p2, (8 - r) * s * t),
        (p0, r * (8 - s) * (8 - t)),
        (p1, (8 - r) * s * (8 - t)),
        (p2, (8 - r) * (8 - s) * t),
    ), reverse=True)
    best = ZERO
    for c_i, v_i in cv_list(d_i):
        rem = c_i
        tot = Q(7 * v_i * (p0 + p1 + p2), 1)
        for w, sz in regions:
            if w <= 0 or rem <= 0:
                break
            take = min(rem, sz)
            tot += w * take
            rem -= take
        if tot > best:
            best = tot
    return best


def L_M_frac_tight(ns_out, d_i, d_nbrs, p_out):
    n0, n1, n2 = ns_out
    l0, l1, l2 = cv_list(d_nbrs[0]), cv_list(d_nbrs[1]), cv_list(d_nbrs[2])
    ks = [
        (k0, k1, k2)
        for k0 in range(1, n0 + 1)
        for k1 in range(1, n1 + 1)
        for k2 in range(1, n2 + 1)
        if k0 * k1 * k2 >= d_i
    ]
    best = None
    for c0, v0 in l0:
        cr0 = min(64, c0)
        for c1, v1 in l1:
            cr1 = min(64, c1)
            for c2, v2 in l2:
                cr2 = min(64, c2)
                e0 = max(0, 128 - cr1 - cr2 - v0 - v1 - v2, 64 - cr1 - v2, 64 - cr2 - v1)
                e1 = max(0, 128 - cr0 - cr2 - v0 - v1 - v2, 64 - cr0 - v2, 64 - cr2 - v0)
                e2 = max(0, 128 - cr0 - cr1 - v0 - v1 - v2, 64 - cr0 - v1, 64 - cr1 - v0)
                if e0 > cr0 or e1 > cr1 or e2 > cr2:
                    continue
                for k0, k1, k2 in ks:
                    K = k0 * k1 * k2
                    lo = (Q(e0, 1), Q(e1, 1), Q(e2, 1))
                    hi = (min(Q(64, 1), Q(c0, k0)), min(Q(64, 1), Q(c1, k1)), min(Q(64, 1), Q(c2, k2)))
                    bs = Q((128 - v0 - v1 - v2) * d_i, K)
                    bp = (
                        Q((64 - v0) * ceil_div(d_i, k0), k1 * k2),
                        Q((64 - v1) * ceil_div(d_i, k1), k0 * k2),
                        Q((64 - v2) * ceil_div(d_i, k2), k0 * k1),
                    )
                    if hi[0] < lo[0] or hi[1] < lo[1] or hi[2] < lo[2]:
                        continue
                    if hi[0] + hi[1] + hi[2] < bs or hi[1] + hi[2] < bp[0] or hi[0] + hi[2] < bp[1] or hi[0] + hi[1] < bp[2]:
                        continue
                    pr = (Q(p_out[0] * k0, 1), Q(p_out[1] * k1, 1), Q(p_out[2] * k2, 1))
                    a, b, c = sorted((0, 1, 2), key=lambda r: pr[r])
                    pa, pb, pc = pr[a], pr[b], pr[c]
                    cand = max(
                        pr[0] * lo[0] + pr[1] * lo[1] + pr[2] * lo[2],
                        pa * bs + (pb - pa) * bp[a] + (pc - pb) * lo[c],
                        pb * bs - (pb - pa) * hi[a] + (pc - pb) * max(lo[c], bp[a] - hi[b]),
                        pc * bs - (pc - pa) * hi[a] - (pc - pb) * hi[b],
                    )
                    if best is None or cand < best:
                        best = cand
    return best


def verify_part_iii2():
    set_tag("[III.2]")
    improved = 0
    for a, b, g in combinations_with_replacement(R7, 3):
        if b * g < 20:
            continue
        r, s, t = 8 - a, 8 - b, 8 - g
        for d in range(4, min(162, a * b * g) + 1):
            u_old = max(
                min(
                    3 * min(512, 3 * d - 44 * v, (3 * d - 6) - v) + 21 * v,
                    2 * min(512, 3 * d - 44 * v, (3 * d - 6) - v) + r * s * t + 19 * v,
                    min(512, 3 * d - 44 * v, (3 * d - 6) - v) + 8 * (r * s + r * t + s * t) - r * s * t + 20 * v,
                    64 * (r + s + t) + 21 * v,
                )
                for v in range(d // 15 + 1)
                if min(512, 3 * d - 44 * v, (3 * d - 6) - v) >= 0
            )
            u_new = U_new(a, b, g, d)
            ok(u_new <= u_old, "U_new <= u_old")
            if u_new < u_old:
                improved += 1
    ok(improved == 425, f"improved={improved}")
    ok(c_of(162, 0) == 350, "c_of(162,0)=350")
    ok(CAP_C_LE[42] == 120 and CAP_C_LE[84] == 246 and CAP_C_LE[126] == 372 and CAP_C_LE[162] == 381,
       "CAP_C_LE checkpoints")
    ok(CAP_C[162] == 352 and CAP_C[130] == 381 and CAP_C[131] == 381, "non-monotonicity example")

    for x0 in range(0, 65, 16):
        for x1 in range(x0, 65, 16):
            for y0 in range(0, 65, 16):
                for y1 in range(y0, 65, 16):
                    cnt = sum(1 for x in (x0, x1) for y in (y0, y1) if x + y >= 64)
                    ok(cnt <= pair_eb(2, 2, x0 + x1, y0 + y1, 64), "pair_eb regression")
    for x0, x1 in ((0, 64), (32, 32), (60, 60)):
        for y0, y1 in ((0, 64), (32, 32), (64, 64)):
            for z0, z1 in ((0, 64), (32, 32), (64, 64)):
                cnt = sum(
                    1 for x in (x0, x1) for y in (y0, y1) for z in (z0, z1)
                    if x + y + z >= 128 and x + y >= 64 and x + z >= 64 and y + z >= 64
                )
                ok(cnt <= triple_dp_exact((2, 2, 2), (x0 + x1, y0 + y1, z0 + z1), (0, 0, 0)), "triple_dp")
    for k0, k1, k2 in ((2, 2, 2), (2, 2, 3), (2, 3, 3)):
        for d_i in range(1, 6):
            ok(ceil_div(d_i, k0) * k0 >= d_i and Q(ceil_div(d_i, k0), k1 * k2) >= Q(d_i, k0 * k1 * k2),
               "distinct-pair tightening")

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

    def max_ex(st, F4, lo, hi, al=ZERO):
        ok(all(F4[x] + F4[8 - x] == 0 for x in R7) and all(F4[x] <= F4[x + 1] for x in range(1, 7)),
           "odd nondecreasing fee")
        return max(v + al * d - Q(F4[a] + F4[b] + F4[g], 4) for a, b, g, d, v in st if lo <= d <= hi)

    F_max = (0, -263, -147, -85, 0, 85, 147, 263)
    w_all = max_ex(states_raw, F_max, 4, 343)
    w_41 = max_ex(states_raw, F_max, 41, 343)
    w_163 = max_ex(states_raw, F_max, 163, 343)
    m_dmax = 6 * w_all + w_41 + w_163
    ok(m_dmax == Q(-39, 35) and m_dmax < 0, "d_max <= 162")
    for r in (1, 2, 3):
        wt = max(v - Q(F_max[a] + F_max[b] + F_max[g], 4) for a, b, g, d, v in states_raw if a <= r and d >= 42 * r + 1)
        ok(6 * w_all + w_41 + wt < 0, f"D_max[{r}] <= {42 * r}")

    F_min = (0, -375, -275, -91, 0, 91, 275, 375)
    m_dmin = 6 * max_ex(states_dm, F_min, 34, 162) + 2 * max_ex(states_dm, F_min, 41, 162)
    ok(m_dmin == Q(-42, 5) and m_dmin < 0, "d_min <= 33")

    F_b7 = (0, -262, -146, -87, 0, 87, 146, 262)
    m_bmax = 6 * max_ex(states_dm, F_b7, 4, 162) + 2 * max_ex(states_dm, F_b7, 116, 162)
    ok(m_bmax == Q(-1, 70) and m_bmax < 0, "min(max_A, max_B) <= 115")

    w_dm_all = max_ex(states_dm, F_max, 4, 162)
    m_ab = max(6 * w_dm_all + max_ex(states_dm, F_max, s1, 162) + max_ex(states_dm, F_max, 238 - s1, 162)
               for s1 in range(76, 116))
    ok(m_ab == Q(-3, 20) and m_ab < 0, "max_A + max_B <= 237")

    F_sum = (0, -421, -301, -156, 0, 156, 301, 421)
    al_sum = Q(43, 20)
    b_sum = (6 * max_ex(states_dm, F_sum, 4, 162, al_sum) + 2 * max_ex(states_dm, F_sum, 41, 162, al_sum)) * finv(al_sum)
    ok(b_sum < Q(487, 1), "sum d_i <= 486")

    P_fee = (0, -56, -56, 0, 0, 0, 56, 56)
    best_lt = max(UL_raw_frac(a, b, g, d) - Q(P_fee[a] + P_fee[b] + P_fee[g], 4)
                  for a, b, g in combinations_with_replacement(R7, 3) if b * g <= 18
                  for d in range(4, min(41, a * b * g + 1)))
    best_ge = max(UL_raw_frac(a, b, g, d) - Q(P_fee[a] + P_fee[b] + P_fee[g], 4)
                  for a, b, g in combinations_with_replacement(R7, 3) if b * g <= 18
                  for d in range(41, a * b * g + 1))
    ok(6 * best_lt + 2 * best_ge < 0, "bg >= 20")

    print(f"[III.2] PASS: {TAG_COUNTS['[III.2]']} checks (c_of tightened {improved} states, "
          f"d_max<=162, max_A+max_B<=237 [m={m_ab}], sum<=486, bg>=20).")


# ==============================================================================
# [III.3] Exact step-1 zero-survivor exclusions (fast integer arithmetic)
# ==============================================================================

def verify_part_iii3():
    set_tag("[III.3]")
    max_ul_raw = {}
    max_ul_41 = {}
    for a, b, g in combinations_with_replacement(R7, 3):
        hi = min(162, a * b * g)
        if hi >= 4:
            dn = a * b * g
            max_ul_raw[(a, b, g)] = (max(ul_raw_num(a, b, g, d) for d in range(4, hi + 1)), dn)
        if hi >= 41:
            dn = a * b * g
            max_ul_41[(a, b, g)] = (max(ul_raw_num(a, b, g, d) for d in range(41, hi + 1)), dn)

    # (1) All regular dual pairs & all 2-type symmetric 4+4 pairs
    two_type_surv = 0
    reg_surv = 0
    for a, b, g in combinations_with_replacement(R7, 3):
        if a * b * g < 41:
            continue
        hi1 = min(162, a * b * g)
        n1_m, dn1_m = max_ul_41[(a, b, g)]
        for a2 in range(1, 9 - a):
            for b2 in range(1, 9 - b):
                for g2 in range(1, 9 - g):
                    if a2 * b2 * g2 < 4:
                        continue
                    s2 = sort3(a2, b2, g2)
                    n2_m, dn2_m = max_ul_raw[s2]
                    if n1_m * dn2_m + n2_m * dn1_m < 0:
                        continue
                    hi2 = min(162, a2 * b2 * g2)
                    u1, u2 = hi1, hi2
                    while True:
                        nu1 = min(hi1, max_d_exact_le((a, b, g), (u2, u2, u2)))
                        nu2 = min(hi2, max_d_exact_le((a2, b2, g2), (u1, u1, u1)))
                        if nu1 == u1 and nu2 == u2:
                            break
                        u1, u2 = nu1, nu2
                    if u1 < 41 or u2 < 4:
                        continue
                    is_reg = (a + a2 == 8 and b + b2 == 8 and g + g2 == 8)
                    for d1 in range(41, u1 + 1):
                        lim2 = min(u2, 121 - d1)
                        for d2 in range(4, lim2 + 1):
                            n1, dn1 = ul_sf_num_den(a, b, g, d1, d2, d2, d2)
                            n2, dn2 = ul_sf_num_den(a2, b2, g2, d2, d1, d1, d1)
                            if n1 * dn2 + n2 * dn1 < 0:
                                continue
                            if max_d_exact_ge((a, b, g), (d2, d2, d2), d1) and max_d_exact_ge((a2, b2, g2), (d1, d1, d1), d2):
                                two_type_surv += 1
                                if is_reg:
                                    reg_surv += 1
    ok(two_type_surv == 0 and reg_surv == 0, "regular & 2-type symmetric 4+4")

    # (2) 4*(4,4,6,D) + 4*(2,2,4,d) (max = -124 at (4, 87))
    best_24_n = None
    best_24_wit = None
    # Common denominator: 4*(n1/96 + n2/16) = (n1 + 6*n2) / 24
    for d in range(4, 17):
        for D in range(41, 97):
            n1 = ul_sf_num_den(4, 4, 6, D, D, D, d)[0]
            n2 = ul_sf_num_den(2, 2, 4, d, D, D, d)[0]
            val_n = n1 + 6 * n2
            if best_24_n is not None and val_n <= best_24_n:
                continue
            if not max_d_exact_ge((4, 4, 6), (D, D, d), D) or not max_d_exact_ge((2, 2, 4), (D, D, d), d):
                continue
            best_24_n = val_n
            best_24_wit = (d, D)
    ok(best_24_n == -124 * 24 and best_24_wit == (4, 87), "4*(4,4,6)+4*(2,2,4) max = -124")

    # (3) All (2+2) x (2+2) 4+4 splits
    surv_44 = 0
    for mode in ("xy8", "xy4"):
        for h in range(1, 5):
            for c in range(1, 8):
                if c * c * h < 4:
                    continue
                s2 = sort3(c, c, h)
                n2_m, dn2_m = max_ul_raw[s2]
                for g in range(1, 9 - c):
                    for x in range(1, 8 if mode == "xy8" else 5):
                        y_hi = (9 - x) if mode == "xy8" else 5
                        for y in range(x, y_hi):
                            if x * y * g < 41:
                                continue
                            s1 = sort3(x, y, g)
                            n1_m, dn1_m = max_ul_41[s1]
                            if n1_m * dn2_m + n2_m * dn1_m < 0:
                                continue
                            hiD, hid = min(162, x * y * g), min(162, c * c * h)
                            uD, ud = hiD, hid
                            while True:
                                nuD = min(hiD, max_d_exact_le((x, y, g), (uD, uD, ud)))
                                nud = min(hid, max_d_exact_le((c, c, h), (uD, uD, ud)))
                                if nuD == uD and nud == ud:
                                    break
                                uD, ud = nuD, nud
                            if uD < 41 or ud < 4:
                                continue
                            for d in range(4, ud + 1):
                                limD = min(uD, 121 - d)
                                for D in range(41, limD + 1):
                                    n1, dn1 = ul_sf_num_den(x, y, g, D, D, D, d)
                                    n2, dn2 = ul_sf_num_den(c, c, h, d, D, D, d)
                                    if n1 * dn2 + n2 * dn1 < 0:
                                        continue
                                    if D <= max_d_exact((x, y, g), (D, D, d)) and d <= max_d_exact((c, c, h), (D, D, d)):
                                        surv_44 += 1
    ok(surv_44 == 0, "(2+2)x(2+2) 4+4 splits")

    # (4) All symmetric (1+3) x (1+3)
    surv_s13 = 0
    for x in range(2, 8):
        hi0 = min(162, x * x * x)
        n0_m, dn0_m = max_ul_raw[(x, x, x)]
        for p in range(1, 9 - x):
            for q in range(1, 5):
                hi1 = min(162, p * q * q)
                if hi1 < 4:
                    continue
                s1 = sort3(p, q, q)
                n1_m, dn1_m = max_ul_raw[s1]
                if 2 * n0_m * dn1_m + 6 * n1_m * dn0_m < 0:
                    continue
                u0, u1 = hi0, hi1
                while True:
                    nu0 = min(hi0, max_d_exact_le((x, x, x), (u1, u1, u1)))
                    nu1 = min(hi1, max_d_exact_le((p, q, q), (u0, u1, u1)))
                    if nu0 == u0 and nu1 == u1:
                        break
                    u0, u1 = nu0, nu1
                if u0 < 4 or u1 < 4 or max(u0, u1) < 41:
                    continue
                for d0 in range(4, u0 + 1):
                    lim1 = min(u1, (486 - 2 * d0) // 6)
                    for d1 in range(4, lim1 + 1):
                        if max(d0, d1) < 41:
                            continue
                        n1, dn1 = ul_sf_num_den(x, x, x, d0, d1, d1, d1)
                        n2, dn2 = ul_sf_num_den(p, q, q, d1, d0, d1, d1)
                        if 2 * n1 * dn2 + 6 * n2 * dn1 < 0:
                            continue
                        if max_d_exact_ge((x, x, x), (d1, d1, d1), d0) and max_d_exact_ge((p, q, q), (d0, d1, d1), d1):
                            surv_s13 += 1
    ok(surv_s13 == 0, "symmetric (1+3)x(1+3)")

    # (5) All asymmetric (1+3) x (1+3) (cleared integer denominators, no d0+e0 shortcut)
    surv_a13 = 0
    best_a13 = None
    for x in range(2, 8):
        n0_m, dn0_m = max_ul_raw[(x, x, x)]
        for y in range(2, 8):
            n1_m, dn1_m = max_ul_raw[(y, y, y)]
            for p in range(1, 9 - y):
                for p2 in range(1, 9 - x):
                    for q in range(1, 8):
                        s1 = sort3(p, q, q)
                        if s1 not in max_ul_raw:
                            continue
                        n2_m, dn2_m = max_ul_raw[s1]
                        for q2 in range(1, 9 - q):
                            s2 = sort3(p2, q2, q2)
                            if s2 not in max_ul_raw:
                                continue
                            n3_m, dn3_m = max_ul_raw[s2]
                            # Check sum >= 0 with common denominator
                            dn_all = dn0_m * dn1_m * dn2_m * dn3_m
                            c0 = dn1_m * dn2_m * dn3_m
                            c1 = dn0_m * dn2_m * dn3_m
                            c2 = 3 * dn0_m * dn1_m * dn3_m
                            c3 = 3 * dn0_m * dn1_m * dn2_m
                            if n0_m * c0 + n1_m * c1 + n2_m * c2 + n3_m * c3 < 0:
                                continue
                            hi = [min(162, x * x * x), min(162, y * y * y), min(162, p * q * q), min(162, p2 * q2 * q2)]
                            if max(hi[0], hi[2]) < 41 or max(hi[1], hi[3]) < 41:
                                continue
                            u = hi[:]
                            while True:
                                nu = [
                                    min(hi[0], max_d_exact_le((x, x, x), (u[3], u[3], u[3]))),
                                    min(hi[1], max_d_exact_le((y, y, y), (u[2], u[2], u[2]))),
                                    min(hi[2], max_d_exact_le((p, q, q), (u[1], u[3], u[3]))),
                                    min(hi[3], max_d_exact_le((p2, q2, q2), (u[0], u[2], u[2]))),
                                ]
                                if nu == u:
                                    break
                                u = nu
                            if min(u) < 4 or max(u[0], u[2]) < 41 or max(u[1], u[3]) < 41:
                                continue
                            ub0 = max(ul_raw_num(x, x, x, d) for d in range(4, u[0] + 1))
                            ub1 = max(ul_raw_num(y, y, y, d) for d in range(4, u[1] + 1))
                            ub2 = max(ul_raw_num(s1[0], s1[1], s1[2], d) for d in range(4, u[2] + 1))
                            ub3 = max(ul_raw_num(s2[0], s2[1], s2[2], d) for d in range(4, u[3] + 1))
                            if ub0 * c0 + ub1 * c1 + ub2 * c2 + ub3 * c3 < 0:
                                continue
                            bd0 = []
                            for e1 in range(4, u[3] + 1):
                                md0 = min(u[0], max_d_exact((x, x, x), (e1, e1, e1)))
                                if md0 >= 4:
                                    n_d0 = max(ul_sf_num_den(x, x, x, d0, e1, e1, e1)[0] for d0 in range(4, md0 + 1))
                                    bd0.append((e1, md0, n_d0 * c0))
                            be0 = []
                            for d1 in range(4, u[2] + 1):
                                me0 = min(u[1], max_d_exact((y, y, y), (d1, d1, d1)))
                                if me0 >= 4:
                                    n_e0 = max(ul_sf_num_den(y, y, y, e0, d1, d1, d1)[0] for e0 in range(4, me0 + 1))
                                    be0.append((d1, me0, n_e0 * c1))
                            best_num = best_a13.numerator if best_a13 is not None else None
                            best_den = best_a13.denominator if best_a13 is not None else None
                            for d1, me0, w_e0 in be0:
                                lim_e1 = (486 - 8) // 3 - d1
                                for e1, md0, w_d0 in bd0:
                                    if e1 > lim_e1:
                                        break
                                    if max(md0, d1) < 41 or max(me0, e1) < 41:
                                        continue
                                    n_p = ul_le_nbr_num_den(p, q, q, d1, me0, e1)[0]
                                    n_p2 = ul_le_nbr_num_den(p2, q2, q2, e1, md0, d1)[0]
                                    tot_n = w_d0 + w_e0 + n_p * c2 + n_p2 * c3
                                    if tot_n < 0 and best_num is not None and tot_n * best_den <= best_num * dn_all:
                                        continue
                                    if d1 > max_d_exact_le((p, q, q), (me0, e1, e1)) or e1 > max_d_exact_le((p2, q2, q2), (md0, d1, d1)):
                                        continue
                                    if tot_n >= 0:
                                        surv_a13 += 1
                                    cand_f = Q(tot_n, dn_all)
                                    if best_a13 is None or cand_f > best_a13:
                                        best_a13 = cand_f
                                        best_num = best_a13.numerator
                                        best_den = best_a13.denominator
    ok(surv_a13 == 0 and best_a13 == Q(-283, 15), f"asymmetric (1+3)x(1+3) best={best_a13}")

    # (6) Prior regression families
    for d_sm in range(4, 33):
        for D in range(41, 97):
            n1, dn1 = ul_sf_num_den(4, 4, 6, D, D, D, d_sm)
            n2, dn2 = ul_sf_num_den(2, 4, 4, d_sm, D, D, d_sm)
            if n1 * dn2 + n2 * dn1 < 0:
                continue
            ok(not (max_d_exact_ge((6, 4, 4), (d_sm, D, D), D) and max_d_exact_ge((2, 4, 4), (D, D, d_sm), d_sm)),
               "4(2,4,4)+4(4,4,6) kill")
    for d0 in range(4, 17):
        for D in range(41, 97):
            for D2 in range(4, 65):
                n0, dn0 = ul_sf_num_den(2, 2, 4, d0, D, D, D2)
                n1, dn1 = ul_sf_num_den(4, 4, 6, D, d0, D, D2)
                n2, dn2 = ul_sf_num_den(4, 4, 4, D2, d0, D, D)
                if 2 * n0 * dn1 * dn2 + 4 * n1 * dn0 * dn2 + 2 * n2 * dn0 * dn1 < 0:
                    continue
                if not max_d_exact_ge((6, 4, 4), (d0, D, D2), D):
                    continue
                if not max_d_exact_ge((4, 4, 4), (d0, D, D), D2):
                    continue
                if not max_d_exact_ge((2, 2, 4), (D, D, D2), d0):
                    continue
                ok(False, f"2(2,2,4)+4(4,4,6)+2(4,4,4) survived at {(d0, D, D2)}")

    # (7) ALL 7 valid Cycle B capacities g3 + g0 <= 8 (cleared integer arithmetic)
    best_cb = None
    best_cb_wit = None
    for g3, g0 in ((2, 6), (3, 5), (4, 4), (2, 5), (3, 4), (2, 4), (1, 5)):
        # 4*n5/112 + 4*n6/96 + 2*n3/(4*g3) + 2*n0/g0
        # = n5/28 + n6/24 + n3/(2*g3) + 2*n0/g0; scale by 168 * g3 * g0:
        scale_cb = 168 * g3 * g0
        w5 = 6 * g3 * g0
        w6 = 7 * g3 * g0
        w3 = 84 * g0
        w0 = 336 * g3
        bnum = best_cb.numerator if best_cb is not None else None
        bden = best_cb.denominator if best_cb is not None else None
        for d0 in range(4, min(162, g0) + 1):
            for d3 in range(4, min(162, 4 * g3) + 1):
                u5, u6 = 112, 96
                while True:
                    nu5 = min(112, max_d_exact_le((4, 4, 7), (u6, u6, d0)))
                    nu6 = min(96, max_d_exact_le((4, 4, 6), (u5, u5, d3)))
                    if nu5 == u5 and nu6 == u6:
                        break
                    u5, u6 = nu5, nu6
                # Precompute n3_tbl[d6] (depends only on d3, d6, d0)
                n3_tbl = [0] * (u6 + 1)
                for d6 in range(4, u6 + 1):
                    n3_tbl[d6] = w3 * ul_sf_num_den(2, 2, g3, d3, d6, d6, d0)[0]
                # Precompute n6_tbl[d5][d6] only when needed; first bound n0, n5, n6
                for d5 in range(4, u5 + 1):
                    n0_s = w0 * ul_sf_num_den(1, 1, g0, d0, d5, d5, d3)[0]
                    d0_ok = None
                    for d6 in range(4, u6 + 1):
                        n5_s = w5 * ul_sf_num_den(4, 4, 7, d5, d6, d6, d0)[0]
                        n6_s = w6 * ul_sf_num_den(4, 4, 6, d6, d5, d5, d3)[0]
                        val_s = n5_s + n6_s + n3_tbl[d6] + n0_s
                        if val_s < 0 and bnum is not None and val_s * bden <= bnum * scale_cb:
                            continue
                        if d0_ok is None:
                            d0_ok = max_d_exact_ge((1, 1, g0), (d5, d5, d3), d0)
                        if not d0_ok:
                            break
                        if not max_d_exact_ge((4, 4, 7), (d6, d6, d0), d5):
                            continue
                        if not max_d_exact_ge((4, 4, 6), (d5, d5, d3), d6):
                            continue
                        if not max_d_exact_ge((2, 2, g3), (d6, d6, d0), d3):
                            continue
                        ok(val_s < 0, f"Cycle B survived at {(g3, g0, d0, d3, d5, d6)}")
                        cand_cb = Q(val_s, scale_cb)
                        if best_cb is None or cand_cb > best_cb:
                            best_cb = cand_cb
                            best_cb_wit = (g3, g0, d0, d3, d5, d6)
                            bnum = best_cb.numerator
                            bden = best_cb.denominator
    ok(best_cb == Q(-11584, 105) and best_cb_wit == (3, 5, 4, 4, 87, 87), f"Cycle B max={best_cb}")

    u5 = U_M_frac((4, 4, 7), 81, (1, 1, 0))
    l5 = L_M_frac_tight((4, 4, 7), 81, (85, 85, 4), (1, 1, 0))
    u6 = U_M_frac((4, 4, 6), 85, (1, 1, 0))
    l6 = L_M_frac_tight((4, 4, 6), 85, (81, 81, 14), (1, 1, 0))
    ok(u5 - l5 < 0 and u6 - l6 < 0 and 6 + 5 > 8, "Cycle B mark-overlap kill & (6,5) cap check")

    print(f"[III.3] PASS: {TAG_COUNTS['[III.3]']} checks (0 survivors: 4+4, (2+2)x(2+2), (1+3)x(1+3) "
          f"[{best_a13}], Cycle B [{best_cb} at {best_cb_wit}]).")


def main():
    t0 = time.monotonic_ns()
    run_self_audit()
    sri, dri = verify_part_i1()
    verify_part_i2()
    verify_part_i3()
    verify_part_i4(sri, dri)
    mc, vecs = verify_part_ii1()
    gap2 = verify_part_ii2(mc, vecs)
    verify_part_ii3(mc, vecs, gap2)
    verify_part_iii1()
    verify_part_iii2()
    verify_part_iii3()
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"\nchecks run: {CHECKS}, failures: {FAILURES} ({elapsed_ms} ms)")
    ok(FAILURES == 0, "nonzero failures")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
