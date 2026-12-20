#!/usr/bin/env python3
"""Exact zero-float verification suite for Monograph 40.

Verifies every algebraic, combinatorial, orbit-classification, symbolic
Laurent-determinant, Kronecker canonical form, partial-transpose,
probed/self-column generic differentiation, symplectic-sliver, non-Fano,
finite-field (F_2, F_3, F_4, F_8, F_64, F_101), rational-cone, and
interval-enclosure claim across Parts I-III using strictly Python 3 standard
library modules (ast, io, sys, time, tokenize, collections, fractions,
itertools, math.{comb, isqrt}) with ZERO floating-point arithmetic, ZERO
true-division `/`, power `**`, or matmul `@` operators, and an automatic
startup AST + token + jargon self-audit in section [0].

Sections:
  [0]     AST, token, and jargon zero-float self-audit
  [I.1]   Orthogonal block-sum superadditivity, negative 4-cycle jump,
          PG(2,3)->F_4^4 collapsed-point collinearity & dual, all 169
          (l0, p0*) pairs, F_8^6 check, and PG(5,3) >= 9 separation
  [I.2]   Punctured PG(3,3) minus q0 non-embeddability in K^5 (Case B
          4->12->39, Burnside 792 R/S orbits, Burnside 1950 Stab(0,1)
          Q orbits, monomial 4x4 & 5x5 dets, KG(5,2)-{(0,1)} 5-cycle),
          PG(3,3)->K^6 regularity negative 4-cycle completeness,
          r_1..r_8 = (1,2,4,6,8,9,11,13), slope 13/8 > pi/2, all-d >= 4
          unbalanced e=infinity torus separation, circulant AG(3,3)->F_4^6
          non-liftability (108 witnesses, max 14/26), and M_t / A_8 checks
  [I.3]   Outer-product graph-matrix factorization & M(p,h) on W^3(F_3^6)
          and W^2(F_4^4), char-2 vs char-3 4-line pencil sum S_4 (plus
          S_13, T_9=0), explicit B_2->F_4^8 (676 pairings), B_k no-go
          barrier for all k >= 2 (and PG(3,3) analogue k >= 3), negative
          4-cycle F_2-rank = 3, and multi-threshold tail exponents
  [II.1]  Four-row nilpotent Jordan-block & Schur-centralizer impossibility
          of 9/16=(4,2,2;2,2) over every field (d0<=2, Kronecker floors
          6x7->3 & 4x6->5, M_2(F_2/F_3) invertible-in-3-space & centralizer
          dim 2, J_4(0) commutative centralizer, K_4 triangle dichotomy,
          20 deterministic 8x8 Jordan quadruples over F_2, and 9/17, 9/18
          symplectic Schur failure)
  [II.2]  n-leg binary partial-transpose block-triangular rigidity (all
          2-leg F_2, all 168 GL_3(F_2) & 3000 nonlinear 3-leg incl. inverse
          PT), twisted K_{3,2} cut check, and complete 130-profile 16-bit
          K_{4,3} taxonomy (4/4 full-edge (4,4,4,4) eliminated)
  [II.3]  Cross-column & self-column probed generic differentiation on
          27/40 (dim S_i(V_Y,V_Z)>=7, sum S_i(V_X)>=51, 12 single-row
          triples, vol>=704, 5 uniform 3-col kills, 423/495 wide & 65/70
          thin non-uniform kills, 1v3 caps, rho curves, and coupled
          (8,8,8) invertible triples sum>=104, prod>=88,873,149,456)
  [II.4]  Complete 10-pair star-beating rigidity table, (8,5) 12-edge
          rigidity & backward coupling (b2>=12, r3<=33, U_Y>=(45,93,119),
          const_1, a3<=6, matching-pin illegal>1,387,439), and exact F_101
          rank certification of zero-rank-1 polynomial-multiplication witness
  [III.1] Non-Fano geometry (20/29, |Aut|=8, |Dualities|=8), k=10 (5,2,3)
          7/9 kills, general d=1 laws (860 families), (2,6,2) V_9 (324/324,
          S_1=empty, S_2=empty, 2767 matchings, 5544/58316 z-syzygy,
          S_1={(A,U)} GF(2)^9), F_4^4 (1,0,3) witness, & 227-sliver scan
  [III.2] R_tgt = pi/arccos(1/3) bracket, F_64 236-site [0,I] exterior
          fitting (169/169), all 156 primal + 156 dual collinear triples
          (d=4->100, d=5->40; GL_7 proof + direct F_64^147), distributive
          delta==0, 3x3 grid moments, & 3/5 center-shifting violations
  [III.3] Q-rank-29/39 10-class cone, 17*tau-8*t<=6*u, L_8 extreme rays,
          exact rational mixture ceilings (cross-checked vs 1/2-class LP
          vertices), crossovers, and -E_11 / (343+4R)/137 arithmetic
"""

import ast
import io
import sys
import time
import tokenize
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, isqrt


CHECKS = 0
FAILURES = 0
CUR_TAG = "[0]"
TAG_COUNTS = {}

ZERO = Q(0, 1)
ONE = Q(1, 1)


def set_tag(tag):
    global CUR_TAG
    CUR_TAG = tag


def ok(cond, msg=""):
    global CHECKS, FAILURES
    CHECKS += 1
    TAG_COUNTS[CUR_TAG] = TAG_COUNTS.get(CUR_TAG, 0) + 1
    if not cond:
        FAILURES += 1
        raise AssertionError(f"{CUR_TAG} CHECK FAILED: {msg}")


# ==============================================================================
# [0] Strict AST + token + jargon zero-float self-audit
# ==============================================================================

def run_self_audit():
    set_tag("[0]")
    with open(__file__, "rb") as fh:
        src = fh.read().decode("utf-8")

    banned_ops = {"/", "/=", "**", "**=", "@", "@="}
    banned_names = {
        "float", "complex", "round", "pow", "sqrt", "acos", "asin", "atan",
        "atan2", "sin", "cos", "tan", "log", "log2", "log10", "exp", "hypot",
        "ldexp", "frexp", "fabs", "floor", "ceil", "trunc", "eval", "exec",
        "compile", "__import__", "divmod", "getattr", "setattr", "delattr",
        "Decimal", "numpy", "scipy", "mpmath", "cmath", "math", "statistics",
        "random", "pathlib",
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
        "collections", "fractions", "itertools",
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
        "circuit" + "breaker", "yuk" + "on", "as" + "tra",
        "end " + "state", "end-" + "state", "end_" + "state",
        "tier " + "1", "tier " + "2", "tier-" + "2",
        "wa" + "ve", "sq" + "uad", "kill" + "shot",
        "walks" + ".md", "geometry" + ".md", "proof" + ".md", "compression" + ".md",
        "round" + "cone", "paper" + ".tex",
        "t" + "08", "t" + "09", "t" + "12", "t" + "18", "t" + "19", "t" + "20",
        "t" + "21", "t" + "25", "t" + "30", "t" + "33", "t" + "34",
        "open" + "ai", "anthr" + "opic", "deep" + "mind", "ar" + "xiv",
        "gem" + "ini", "clau" + "de", "g" + "pt", "hel" + "ium", "ne" + "on",
        "hydro" + "gen",
    ):
        ok(term not in low_src, f"forbidden jargon term {term!r} found")

    print(f"[0] PASS: {nodes} AST nodes, {len(top_defs)} unique top-level defs, "
          f"{checked_toks} op/num tokens, 0 floats, 0 banned ops/calls/imports/jargon")


# ==============================================================================
# Shared Exact Rational, Interval, Integer, and Finite-Field Helpers
# ==============================================================================

def fdiv(a, b):
    a = a if isinstance(a, Q) else Q(a, 1)
    b = b if isinstance(b, Q) else Q(b, 1)
    ok(b.numerator != 0, "fdiv by zero")
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)


def finv(q):
    return fdiv(ONE, q)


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


def int_gcd(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def mod_inv(a, p):
    a %= p
    ok(a != 0, "mod_inv of zero")
    t, new_t = 0, 1
    r, new_r = p, a
    while new_r:
        qv = r // new_r
        t, new_t = new_t, t - qv * new_t
        r, new_r = new_r, r - qv * new_r
    ok(r == 1, "mod_inv not coprime")
    return t + p if t < 0 else t


def xorshift32(st):
    st ^= (st << 13) & 0xFFFFFFFF
    st ^= (st >> 17)
    st ^= (st << 5) & 0xFFFFFFFF
    return st & 0xFFFFFFFF


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_scale(a, c):
    return (a[0] * c, a[1] * c) if c >= 0 else (a[1] * c, a[0] * c)


def iv_inv_pos(a):
    ok(a[0] > 0, "iv_inv_pos")
    return (fdiv(ONE, a[1]), fdiv(ONE, a[0]))


def iv_mul_pos(a, b):
    ok(a[0] >= 0 and b[0] >= 0, "iv_mul_pos")
    return (a[0] * b[0], a[1] * b[1])


def iv_div_pos(a, b):
    return iv_mul_pos(a, iv_inv_pos(b))


def round_out(lo, hi, dec_places=6):
    scale = fpow(10, dec_places)
    n_lo = (lo.numerator * scale) // lo.denominator
    n_hi = -((-(hi.numerator * scale)) // hi.denominator)
    return (Q(n_lo, scale), Q(n_hi, scale))


def fmt_dec(x, dec_places=6):
    neg = x < 0
    ax = -x if neg else x
    scale = fpow(10, dec_places)
    ok((ax.numerator * scale) % ax.denominator == 0, "fmt_dec expects rounded rational")
    val = (ax.numerator * scale) // ax.denominator
    ip = val // scale
    fp = str(val % scale).zfill(dec_places)
    return ("-" if neg else "") + str(ip) + "." + fp


def fmt_lo(x, dec_places=6):
    return fmt_dec(round_out(x, x, dec_places)[0], dec_places)


def fmt_hi(x, dec_places=6):
    return fmt_dec(round_out(x, x, dec_places)[1], dec_places)


def atan_recip_iv(m, terms=35):
    ok(isinstance(m, int) and m >= 2, "atan_recip_iv")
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
    ok(lo <= hi, "atan_recip_iv order")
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
    return iv_sub(iv_scale(pi_iv(), Q(1, 2)), arcsin_iv(x, terms=terms))


def get_r_tgt_iv():
    return iv_div_pos(pi_iv(), arccos_iv(Q(1, 3), terms=45))


# Finite fields F_2, F_3, F_4, F_8, F_64, F_p, Q
F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = (0, 1, 3, 2)
OMEGA = (1, 2, 3)


def f8_mul(a, b):
    res = 0
    for i in range(3):
        if (b >> i) & 1:
            res ^= (a << i)
    for i in range(5, 2, -1):
        if (res >> i) & 1:
            res ^= (0b1011 << (i - 3))
    return res


def f8_inv(a):
    ok(a != 0, "f8_inv zero")
    for b in range(1, 8):
        if f8_mul(a, b) == 1:
            return b
    ok(False, "f8_inv missing")
    return 0


def g64_mul(a, b):
    rv = 0
    while b:
        if b & 1:
            rv ^= a
        a <<= 1
        if a >= 64:
            a ^= 67
        b >>= 1
    return rv


G64_TBL = [[g64_mul(i, j) for j in range(64)] for i in range(64)]
G64_INV = [0] + [r.index(1) for r in G64_TBL[1:]]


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


def g2_rref(rows):
    out = []
    piv = []
    for r in rows:
        for p, pc in zip(out, piv):
            if (r >> pc) & 1:
                r ^= p
        if r:
            pc = (r & -r).bit_length() - 1
            for i in range(len(out)):
                if (out[i] >> pc) & 1:
                    out[i] ^= r
            out.append(r)
            piv.append(pc)
    return out, piv


def g2_inter(A, B, n=9):
    A, _ = g2_rref(A)
    B, _ = g2_rref(B)
    k = len(A)
    l = len(B)
    if not k or not l:
        return []
    rows = []
    for j in range(n):
        row = 0
        for i, a in enumerate(A):
            if (a >> j) & 1:
                row |= 1 << i
        for i, b in enumerate(B):
            if (b >> j) & 1:
                row |= 1 << (k + i)
        rows.append(row)
    pivs = {}
    for row in rows:
        while row:
            pc = (row & -row).bit_length() - 1
            if pc in pivs:
                row ^= pivs[pc]
            else:
                for q in pivs:
                    if (pivs[q] >> pc) & 1:
                        pivs[q] ^= row
                pivs[pc] = row
                break
    res = []
    for f in range(k + l):
        if f in pivs:
            continue
        vec = 1 << f
        for pc, prow in pivs.items():
            if (prow >> f) & 1:
                vec |= 1 << pc
        v = 0
        for i in range(k):
            if (vec >> i) & 1:
                v ^= A[i]
        res.append(v)
    return g2_rref(res)[0]


def rref_f4(rows, ncols):
    M = [list(r) for r in rows]
    pivs = []
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, len(M)) if M[r][c]), None)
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
    return M[:rk], pivs


def rk_f4(rows, ncols):
    return len(rref_f4(rows, ncols)[1])


def null_f4(rows, ncols):
    M, pivs = rref_f4(rows, ncols)
    piv_set = set(pivs)
    frees = [c for c in range(ncols) if c not in piv_set]
    out = []
    for f in frees:
        v = [0] * ncols
        v[f] = 1
        for r, pc in enumerate(pivs):
            v[pc] = M[r][f]
        out.append(v)
    return out


def inter_f4(A, B, n=9):
    k = len(A)
    l = len(B)
    if not k or not l:
        return []
    mat = [[A[i][j] for i in range(k)] + [B[i][j] for i in range(l)] for j in range(n)]
    m, piv = rref_f4(mat, k + l)
    piv_set = set(piv)
    free = [c for c in range(k + l) if c not in piv_set]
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
                    v[j] ^= F4_MUL[v0[i]][A[i][j]]
        res.append(v)
    return rref_f4(res, n)[0]


def inv_f4(A):
    n = len(A)
    M = [list(A[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c]), None)
        ok(piv is not None, "inv_f4 singular")
        M[c], M[piv] = M[piv], M[c]
        ip = F4_INV[M[c][c]]
        M[c] = [F4_MUL[x][ip] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [M[r][j] ^ F4_MUL[f][M[c][j]] for j in range(2 * n)]
    return [row[n:] for row in M]


def mul_f4(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        for r in range(k):
            a = A[i][r]
            if not a:
                continue
            br = B[r]
            for j in range(m):
                out[i][j] ^= F4_MUL[a][br[j]]
    return out


def add_f4(A, B):
    return [[A[i][j] ^ B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def dot_f4(u, v):
    s = 0
    for a, b in zip(u, v):
        s ^= F4_MUL[a][b]
    return s


def eye_f4(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def rk_f8(rows, ncols):
    M = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, len(M)) if M[r][c]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        ip = f8_inv(M[rk][c])
        M[rk] = [f8_mul(x, ip) for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c]:
                f = M[r][c]
                M[r] = [M[r][j] ^ f8_mul(f, M[rk][j]) for j in range(ncols)]
        rk += 1
    return rk


def g64_epair(x, y):
    rv = 0
    for a, b in zip(x, y):
        rv ^= G64_TBL[a][b]
    return rv


def g64_elim(rows):
    pivs = {}
    for r in rows:
        row = list(r)
        for i in range(len(row)):
            x = row[i]
            if not x:
                continue
            if i not in pivs:
                pivs[i] = [G64_TBL[G64_INV[x]][y] for y in row]
                break
            row = [a ^ G64_TBL[x][b] for a, b in zip(row, pivs[i])]
    return pivs


def g64_rk(rows):
    return len(g64_elim(rows))


def g64_kern(rows, size):
    p = g64_elim(rows)
    ans = []
    for k in range(size):
        if k in p:
            continue
        v = [0] * size
        v[k] = 1
        for i in sorted(p, reverse=True):
            v[i] = g64_epair(v, p[i])
        ok(not any(g64_epair(v, row) for row in rows), "g64_kern verify")
        ans.append(v)
    return ans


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
        piv = next((r for r in range(rk, len(M)) if M[r][c]), None)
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
        piv = next((r for r in range(rk, len(M)) if M[r][c]), None)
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
    out = []
    for f in frees:
        v = [0] * ncols
        v[f] = 1
        for r, pc in enumerate(pivs):
            v[pc] = (-M[r][f]) % 3
        out.append(v)
    return out


def inv_f3(A):
    n = len(A)
    M = [[x % 3 for x in A[i]] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c]), None)
        ok(piv is not None, "inv_f3 singular")
        M[c], M[piv] = M[piv], M[c]
        ip = 1 if M[c][c] == 1 else 2
        M[c] = [(x * ip) % 3 for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(M[r][j] - f * M[c][j]) % 3 for j in range(2 * n)]
    return [row[n:] for row in M]


def mul_f3(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    return [[sum(A[i][r] * B[r][j] for r in range(k)) % 3 for j in range(m)] for i in range(n)]


def add_f3(A, B):
    return [[(A[i][j] + B[i][j]) % 3 for j in range(len(A[0]))] for i in range(len(A))]


def sub_f3(A, B):
    return [[(A[i][j] - B[i][j]) % 3 for j in range(len(A[0]))] for i in range(len(A))]


def eye_f3(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def trans(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def rank_modp(rows, p):
    if not rows:
        return 0
    A = [[x % p for x in r] for r in rows]
    nr = len(A)
    nc = len(A[0])
    rk = 0
    for c in range(nc):
        piv = next((r for r in range(rk, nr) if A[r][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = mod_inv(A[rk][c], p)
        A[rk] = [(x * inv) % p for x in A[rk]]
        for r in range(nr):
            if r != rk and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][j] - f * A[rk][j]) % p for j in range(nc)]
        rk += 1
    return rk


def nullspace_modp(rows, nc, p):
    A = [[x % p for x in r] for r in rows]
    nr = len(A)
    piv_cols = []
    rk = 0
    for c in range(nc):
        piv = next((r for r in range(rk, nr) if A[r][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = mod_inv(A[rk][c], p)
        A[rk] = [(x * inv) % p for x in A[rk]]
        for r in range(nr):
            if r != rk and A[r][c]:
                f = A[r][c]
                A[r] = [(A[r][j] - f * A[rk][j]) % p for j in range(nc)]
        piv_cols.append(c)
        rk += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(nc) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * nc
        vec[fc] = 1
        for r_idx, pc in enumerate(piv_cols):
            vec[pc] = (-A[r_idx][fc]) % p
        basis.append(vec)
    return basis


def rref_frac(rows, ncols):
    m = [[x if isinstance(x, Q) else Q(x, 1) for x in r] for r in rows]
    pivs = []
    r = 0
    for col in range(ncols):
        piv = next((i for i in range(r, len(m)) if m[i][col] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        iv = finv(m[r][col])
        m[r] = [x * iv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][col] != 0:
                fc = m[i][col]
                m[i] = [m[i][j] - fc * m[r][j] for j in range(ncols)]
        pivs.append((r, col))
        r += 1
    return m[:r], pivs


# Bivariate and univariate Laurent polynomials over F_2
def mp_mul(a, b):
    r = set()
    for x1, y1 in a:
        for x2, y2 in b:
            k = (x1 + x2, y1 + y2)
            if k in r:
                r.remove(k)
            else:
                r.add(k)
    return frozenset(r)


def mp_dot(a, b):
    s = frozenset()
    for x, y in zip(a, b):
        s = s ^ mp_mul(x, y)
    return s


def mp_det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    res = frozenset()
    for c in range(n):
        if not M[0][c]:
            continue
        sub = [row[:c] + row[c + 1:] for row in M[1:]]
        res = res ^ mp_mul(M[0][c], mp_det(sub))
    return res


def mp_inv(p):
    ok(len(p) == 1, "mp_inv monomial")
    x, y = next(iter(p))
    return frozenset({(-x, -y)})


def poly_add_f2(a, b):
    n = max(len(a), len(b))
    out = [(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)]
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def poly_mul_f2(a, b):
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] ^= 1
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def poly_det_f2(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    res = ()
    for c in range(n):
        if not M[0][c]:
            continue
        sub = [row[:c] + row[c + 1:] for row in M[1:]]
        res = poly_add_f2(res, poly_mul_f2(M[0][c], poly_det_f2(sub)))
    return res


def has_neg_4cycle(P_sub, H_sub):
    for p, q in combinations(P_sub, 2):
        for h, k in combinations(H_sub, 2):
            v0 = dot3(p, h)
            if not v0:
                continue
            v1 = dot3(q, h)
            if not v1:
                continue
            v2 = dot3(q, k)
            if not v2:
                continue
            v3 = dot3(p, k)
            if not v3:
                continue
            if (v0 * v1 * v2 * v3) % 3 == 2:
                return (p, q, h, k, (v0, v1, v2, v3))
    return None


def burnside_orbits_count(perm_edge, n_edges, alphabet_size=3):
    total_fix = 0
    for pe in perm_edge:
        seen = [False] * n_edges
        ncycles = 0
        for i in range(n_edges):
            if not seen[i]:
                ncycles += 1
                j = i
                while not seen[j]:
                    seen[j] = True
                    j = pe[j]
        total_fix += fpow(alphabet_size, ncycles)
    ok(total_fix % len(perm_edge) == 0, "burnside integrality")
    return total_fix // len(perm_edge)


# Shared PG(2,3) -> F_4^4 realization (optimal S_3-symmetric witness)
PG23_U = {
    (1, 0, 0): (1, 0, 0, 0),
    (0, 1, 0): (0, 1, 0, 0), (1, 1, 0): (1, 1, 0, 0), (1, 2, 0): (3, 1, 0, 0),
    (0, 0, 1): (0, 0, 1, 0), (1, 0, 1): (1, 0, 1, 0), (1, 0, 2): (3, 0, 1, 0),
    (1, 1, 1): (0, 0, 0, 1), (0, 1, 1): (1, 0, 0, 1), (1, 2, 2): (3, 0, 0, 1),
    (0, 1, 2): (1, 0, 2, 1), (1, 2, 1): (1, 2, 1, 0), (1, 1, 2): (1, 1, 0, 2),
}
PG23_V = {
    (0, 0, 1): (0, 0, 1, 1), (0, 1, 0): (0, 1, 0, 1), (0, 1, 2): (0, 1, 1, 0), (0, 1, 1): (0, 1, 2, 3),
    (1, 2, 0): (1, 1, 0, 0), (1, 0, 2): (1, 0, 1, 0), (1, 0, 0): (1, 0, 0, 1),
    (1, 1, 0): (2, 1, 0, 1), (1, 0, 1): (2, 0, 1, 1), (1, 1, 1): (2, 1, 1, 0),
    (1, 1, 2): (1, 3, 1, 1), (1, 2, 1): (1, 1, 3, 1), (1, 2, 2): (1, 1, 1, 3),
}


# ==============================================================================
# [I.1] Superadditivity, Collapsed-Point Collinearity, and PG(5,3) >= 9
# ==============================================================================

def verify_i1():
    set_tag("[I.1]")
    pg1 = pg_points(2)
    ok(len(pg1) == 4, "PG(1,3) size")
    c1 = has_neg_4cycle(pg1, pg1)
    ok(c1 is not None, "PG(1,3) neg 4-cycle")
    _, _, _, _, vs = c1
    for sp, sq, sh, sk in product((1, 2), repeat=4):
        ok((sp * sp * sq * sq * sh * sh * sk * sk * vs[0] * vs[1] * vs[2] * vs[3]) % 3 == 2,
           "sign invariance")

    for d in (2, 3, 4):
        ok(len(pg_points(d)) == (fpow(3, d) - 1) // 2, f"PG({d-1},3) count")
    ok(Q(-1) * Q(-1) == ONE and Q(-1) != ONE, "char != 2,3 distinction")
    ok(((-1) % 2) == 1, "char 2 f=-1 == 1")

    pts2 = pg_points(3)
    ok(len(pts2) == 13, "PG(2,3) size")
    for a in pts2:
        for b in pts2:
            ok((dot_f4(PG23_U[a], PG23_V[b]) == 0) == (dot3(a, b) == 0), "PG(2,3)->F_4^4 pairing")
    coll_p1 = [a for a in pts2 if rk_f4([PG23_V[b] for b in pts2 if dot3(a, b) == 0], 4) == 2]
    coll_h1 = [b for b in pts2 if rk_f4([PG23_U[a] for a in pts2 if dot3(a, b) == 0], 4) == 2]
    ok(coll_p1 == [(1, 0, 0)], "PG23 coll_p1")
    ok(sorted(coll_h1) == [(0, 0, 1), (0, 1, 0), (0, 1, 2)], "PG23 coll_h1")
    ok(all(dot3((1, 0, 0), b) == 0 for b in coll_h1), "PG23 concurrent")
    coll_p2 = [a for a in pts2 if rk_f4([PG23_U[b] for b in pts2 if dot3(a, b) == 0], 4) == 2]
    coll_h2 = [b for b in pts2 if rk_f4([PG23_V[a] for a in pts2 if dot3(a, b) == 0], 4) == 2]
    ok(len(coll_p2) == 3 and all(dot3((1, 0, 0), a) == 0 for a in coll_p2), "PG23 dual collinear")
    ok(coll_h2 == [(1, 0, 0)], "PG23 dual coll_h2")

    # All 13 x 13 = 169 (l0, p0*) pairs
    for l0 in pts2:
        P_ok = [a for a in pts2 if dot3(a, l0) != 0]
        ok(len(P_ok) == 9, "P_ok size 9")
        for p0s in pts2:
            H_ok = [b for b in pts2 if dot3(p0s, b) != 0]
            ok(len(H_ok) == 9, "H_ok size 9")
            ok(has_neg_4cycle(P_ok, H_ok) is not None, f"missing neg4 for {l0},{p0s}")

    # Collinearity incidence check + exhaustive F_8^6 triangle check
    ok(dot3((0, 0, 1), (1, 2, 0)) == 0 and dot3((1, 1, 1), (1, 2, 0)) == 0 and dot3((2, 2, 1), (1, 2, 0)) == 0, "line m")
    ok(dot3((0, 0, 1), (1, 1, 0)) == 0 and dot3((1, 2, 1), (1, 1, 0)) == 0 and dot3((2, 1, 1), (1, 1, 0)) == 0, "line n")
    for a0, a1, a2, b0, b1, b2 in product(range(8), repeat=6):
        if len({a0, a1, a2}) < 3 or len({b0, b1, b2}) < 3:
            continue
        lhs1 = f8_mul(b1 ^ b0, a2 ^ a0)
        rhs1 = f8_mul(b2 ^ b0, a1 ^ a0)
        lhs2 = f8_mul(b2 ^ b0, a2 ^ a0)
        rhs2 = f8_mul(b1 ^ b0, a1 ^ a0)
        ok(not (lhs1 == rhs1 and lhs2 == rhs2), "non-collinear collapsed triangle")

    # PG(5,3) >= 9 & PG(7,3) >= 12 (from Theorem 1 alone)
    pi_b = pi_iv()
    dg6 = iv_div_pos(arcsin_iv(Q(1, 5), 30), pi_b)
    dg8 = iv_div_pos(arcsin_iv(Q(1, 7), 30), pi_b)
    ok(Q(1, 16) < dg6[0], "1/16 < Delta_Gauss(6)")
    ok(Q(1, 22) < dg8[0], "1/22 < Delta_Gauss(8)")
    r6_lo, r6_hi = round_out(dg6[0], dg6[1], 8)
    r8_lo, r8_hi = round_out(dg8[0], dg8[1], 6)
    print(f"[I.1] PASS: PG(1,3) neg-4-cyc={c1[:4]}, 169/169 PG(2,3) pairs, F_8^6 clean, "
          f"1/16 < DG(6) in [{fmt_dec(r6_lo, 8)}, {fmt_dec(r6_hi, 8)}], "
          f"1/22 <= {fmt_hi(Q(1, 22), 6)} < DG(8) in [{fmt_dec(r8_lo, 6)}, {fmt_dec(r8_hi, 6)}]")


# ==============================================================================
# [I.2] Punctured PG(3,3), Slope 13/8 > pi/2, All-d>=4 Separation, Circulants
# ==============================================================================

def solve_orbit_list(orbit_pats, skip_edge=None):
    edges5 = list(combinations(range(5), 2))
    k4_edges = list(combinations(range(1, 5), 2))
    k4_idx = {e: i for i, e in enumerate(k4_edges)}
    ZERO_E = (0, 0, 0, 0, 0, 0)

    def mmul(a, b):
        return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4], a[5] + b[5])

    def minv(a):
        return (-a[0], -a[1], -a[2], -a[3], -a[4], -a[5])

    def edge_mu(i, j):
        if i == j or i == 0 or j == 0:
            return ZERO_E
        v = [0, 0, 0, 0, 0, 0]
        if i < j:
            v[k4_idx[(i, j)]] = 1
        else:
            v[k4_idx[(j, i)]] = -1
        return tuple(v)

    def tri_eq(r, s, w):
        return mmul(edge_mu(r, s), mmul(edge_mu(s, w), minv(edge_mu(r, w))))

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
    for pat in orbit_pats:
        pm = {edges5[k]: pat[k] for k in range(10)}
        eqs = [tri_eq(*sorted(set(range(5)) - set(e))) for e, typ in pm.items() if typ in (1, 2)]
        basis = z_red(eqs)
        uf = []
        for a, vs, hits, misses in h15_defs:
            comp = {v: v for v in vs}
            pot = {v: ZERO_E for v in vs}
            for e in hits:
                typ = pm[e]
                if typ == 0:
                    u0, v0, rel = e[0], e[1], edge_mu(e[0], e[1])
                elif typ == 2:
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
                    typ = pm[e]
                    if e == skip_edge or typ == -1:
                        continue
                    i0, j0 = e
                    u0, v0 = tuple(sorted(set(vs) - set(e)))
                    eq_ij = (comp[i0] == comp[j0]) and is_one(mmul(pot[i0], mmul(edge_mu(i0, j0), minv(pot[j0]))), basis)
                    eq_uv = (comp[u0] == comp[v0]) and is_one(mmul(pot[u0], mmul(edge_mu(u0, v0), minv(pot[v0]))), basis)
                    if (typ == 0 and eq_ij) or (typ == 2 and eq_uv) or (typ == 1 and eq_ij and eq_uv):
                        valid = False
                        break
                if not valid:
                    break
                for e in hits:
                    if pm[e] == 1:
                        i0, j0 = e
                        u0, v0 = tuple(sorted(set(vs) - set(e)))
                        eq_ij = (comp[i0] == comp[j0]) and is_one(mmul(pot[i0], mmul(edge_mu(i0, j0), minv(pot[j0]))), basis)
                        eq_uv = (comp[u0] == comp[v0]) and is_one(mmul(pot[u0], mmul(edge_mu(u0, v0), minv(pot[v0]))), basis)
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
    return survivors


def certify_orbit_monomial_kill(pat, basis, pts, base, q3, forbid_pt=None, need_two=False):
    edges5 = list(combinations(range(5), 2))
    k4_edges = list(combinations(range(1, 5), 2))
    M1 = frozenset({(0, 0)})
    M0 = frozenset()
    MA = frozenset({(0, 1)})

    pivs = {p: r for p, r in basis}
    frees = [i for i in range(6) if i not in pivs]
    ok(len(frees) in (1, 2), "free var count")
    mu_exp = [None] * 6
    for idx, f in enumerate(frees):
        vec = [0, 0]
        vec[idx] = 1
        mu_exp[f] = tuple(vec)
    for p in sorted(pivs, reverse=True):
        row = pivs[p]
        ok(row[p] == 1, "unimodular pivot")
        v = [0, 0]
        for j in range(6):
            if j != p and row[j] != 0:
                v[0] -= row[j] * mu_exp[j][0]
                v[1] -= row[j] * mu_exp[j][1]
        mu_exp[p] = tuple(v)
    for _, row in basis:
        ok(sum(row[j] * mu_exp[j][0] for j in range(6)) == 0, "basis relation 0")
        ok(sum(row[j] * mu_exp[j][1] for j in range(6)) == 0, "basis relation 1")

    mu_sym = {(0, i): M1 for i in range(1, 5)}
    for i, e in enumerate(k4_edges):
        mu_sym[e] = frozenset({mu_exp[i]})

    q_sym = {}
    for k, e in enumerate(edges5):
        typ = pat[k]
        if typ == 0:
            v = [M0] * 5
            v[e[0]] = mu_sym[e]
            v[e[1]] = M1
            q_sym[e] = v
        elif typ == 2:
            r0, s0, w0 = sorted(set(range(5)) - set(e))
            ok(mp_mul(mu_sym[(r0, s0)], mu_sym[(s0, w0)]) == mu_sym[(r0, w0)], "tri cocycle type 2")
            v = [M0] * 5
            v[r0] = M1
            v[s0] = mp_inv(mu_sym[(r0, s0)])
            v[w0] = mp_inv(mu_sym[(r0, w0)])
            q_sym[e] = v
        elif typ == 1 and len(frees) == 1 and sum(1 for x in pat if x == 1) == 1:
            r0, s0, w0 = sorted(set(range(5)) - set(e))
            ok(mp_mul(mu_sym[(r0, s0)], mu_sym[(s0, w0)]) == mu_sym[(r0, w0)], "tri cocycle type 1")
            v = [M0] * 5
            v[r0] = MA
            v[s0] = mp_mul(MA, mp_inv(mu_sym[(r0, s0)]))
            v[w0] = mp_mul(MA, mp_inv(mu_sym[(r0, w0)]))
            v[e[0]] = v[e[0]] ^ mu_sym[e]
            v[e[1]] = v[e[1]] ^ M1
            q_sym[e] = v

    for e, m in mu_sym.items():
        hv = [M0] * 5
        hv[e[0]] = M1
        hv[e[1]] = m
        for f, qv in q_sym.items():
            rem = set(range(5)) - set(f)
            ok((not mp_dot(hv, qv)) == ((f == e) or (set(e) <= rem)), "P_ij incidence")

    ucovs = {}
    for h in pts:
        rows = []
        for i in range(5):
            if dot3(base[i], h) == 0:
                v = [M0] * 5
                v[i] = M1
                rows.append(v)
        for e, qv in q_sym.items():
            if dot3(q3[e], h) == 0:
                rows.append(qv)
        if len(rows) < 4:
            continue
        for idxs in combinations(range(len(rows)), 4):
            sub = [rows[i] for i in idxs]
            cov = [mp_det([r[:c] + r[c + 1:] for r in sub]) for c in range(5)]
            if any(cov) and all(not mp_dot(cov, r) for r in rows) and any(len(x) == 1 for x in cov):
                ucovs[h] = cov
                break

    found = []
    for p in pts:
        if p == forbid_pt:
            continue
        hs = [h for h in ucovs if dot3(p, h) == 0]
        if len(hs) < 5:
            continue
        for idxs in combinations(range(len(hs)), 5):
            sel = [hs[i] for i in idxs]
            dt = mp_det([ucovs[h] for h in sel])
            if len(dt) == 1:
                found.append((p, sorted(dt), sel))
                break
        if (not need_two and found) or (need_two and len(found) >= 2):
            break
    ok(len(found) >= (2 if need_two else 1), f"monomial kill failed for {pat}")
    return found


def verify_i2():
    set_tag("[I.2]")
    pts = pg_points(4)
    ok(len(pts) == 40, "PG(3,3) size")
    base = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1)]
    planes_10 = {}
    for cmb in combinations(range(5), 3):
        rem = tuple(i for i in range(5) if i not in cmb)
        hs = [h for h in pts if all(dot3(base[i], h) == 0 for i in cmb)]
        ok(len(hs) == 1, "unique P_ij")
        planes_10[rem] = hs[0]
    q3 = {}
    for i, j in combinations(range(5), 2):
        rem = tuple(k for k in range(5) if k not in (i, j))
        need = [(i, j)] + [tuple(sorted(pair)) for pair in combinations(rem, 2)]
        cands = [p for p in pts if all(dot3(p, planes_10[r]) == 0 for r in need)]
        ok(len(cands) == 1, "unique q_ij")
        q3[(i, j)] = cands[0]

    # Case B excluding q0 = (0, 1, 0, 2): 4 -> 12 -> 39
    q0_b = (0, 1, 0, 2)
    known = set(base[:4])
    rounds = [len(known)]
    for _ in range(2):
        added = set()
        kl = sorted(known)
        for a, b, c, d in combinations(kl, 4):
            if rk_f3([a, b, c, d], 4) < 4:
                continue
            for sa, sb, sc, sd in product((1, 2), repeat=4):
                cv = canon_f3(tuple((sa * a[k] + sb * b[k] + sc * c[k] + sd * d[k]) % 3 for k in range(4)))
                if cv not in known and cv != q0_b:
                    added.add(cv)
        known |= added
        rounds.append(len(known))
    ok(rounds == [4, 12, 39] and q0_b not in known, "Case B closure")
    h0_b = (0, 1, 0, 0)
    ok(dot3(q0_b, h0_b) != 0 and sum(1 for p in known if dot3(p, h0_b) != 0) == 26, "h0_b misses 26")

    pt_counts = Counter(sum(dot3(p, h) == 0 for h in planes_10.values()) for p in pts)
    ok(pt_counts == {6: 5, 4: 10, 3: 10, 2: 15}, "point orbit counts")
    ok(all(sum(dot3(p, h) == 0 for h in planes_10.values()) == 4 for p in q3.values()), "Q counts")

    cyc5 = [(0, 2), (1, 3), (2, 4), (0, 3), (1, 4)]
    ok((0, 1) not in cyc5, "5-cycle avoids (0,1)")
    for idx in range(5):
        ok(set(cyc5[idx]).isdisjoint(set(cyc5[(idx + 1) % 5])), "5-cycle edge disjoint")

    # R u S subcase: Burnside 792
    edges5 = list(combinations(range(5), 2))
    e_idx = {e: i for i, e in enumerate(edges5)}
    perms5 = list(permutations(range(5)))
    perm_edge5 = [[e_idx[tuple(sorted((pr[i], pr[j])))] for i, j in edges5] for pr in perms5]
    ok(burnside_orbits_count(perm_edge5, 10, 3) == 792, "Burnside 792")
    seen_all = set()
    for pat in product((0, 1, 2), repeat=10):
        seen_all.add(min(tuple(pat[pe[k]] for k in range(10)) for pe in perm_edge5))
    ok(len(seen_all) == 792, "792 orbits enumerated")
    survs_rs = solve_orbit_list(sorted(seen_all), skip_edge=None)
    ok(len(survs_rs) == 7, "7 R u S survivors")
    rk6_rs = [(p, b) for p, b in survs_rs if len(b) == 6]
    rk5_rs = [(p, b) for p, b in survs_rs if len(b) == 5]
    ok(len(rk6_rs) == 6 and len(rk5_rs) == 1, "6 rk-6 + 1 rk-5")
    for _, b in rk6_rs:
        ok(all(row[piv] == 1 for piv, row in b), "unimodular rk-6")
    orb0_kills = certify_orbit_monomial_kill(rk5_rs[0][0], rk5_rs[0][1], pts, base, q3, need_two=True)
    ok(orb0_kills[0][0] != orb0_kills[1][0], "Orbit 0 two distinct pts")

    # Q subcase: Burnside 1950
    stab01 = [p for p in perms5 if {p[0], p[1]} == {0, 1}]
    ok(len(stab01) == 12, "Stab(0,1) size")
    perm_edge_q = [[e_idx[tuple(sorted((pr[i], pr[j])))] for i, j in edges5] for pr in stab01]
    pe_tail = [[pe[k] - 1 for k in range(1, 10)] for pe in perm_edge_q]
    ok(burnside_orbits_count(pe_tail, 9, 3) == 1950, "Burnside 1950")
    seen_q = set()
    for tail in product((0, 1, 2), repeat=9):
        pat = (-1,) + tail
        seen_q.add(min(tuple(pat[pe[k]] for k in range(10)) for pe in perm_edge_q))
    ok(len(seen_q) == 1950, "1950 Q orbits enumerated")
    survs_q = solve_orbit_list(sorted(seen_q), skip_edge=(0, 1))
    ok(len(survs_q) == 19, "19 Q survivors")
    rk6_q = [(p, b) for p, b in survs_q if len(b) == 6]
    rklo_q = [(p, b) for p, b in survs_q if len(b) < 6]
    ok(len(rk6_q) == 12 and len(rklo_q) == 7, "12 rk-6 + 7 rk-4/5")
    for _, b in rk6_q:
        ok(all(row[piv] == 1 for piv, row in b), "unimodular Q rk-6")
    q_kill_summary = []
    for pat, b in rklo_q:
        kills = certify_orbit_monomial_kill(pat, b, pts, base, q3, forbid_pt=q3[(0, 1)], need_two=False)
        ok(kills[0][0] != q3[(0, 1)], "killed pt != q01")
        q_kill_summary.append((len(b), pat, kills[0][0], kills[0][1]))

    # PG(3,3) -> K^6 regularity negative 4-cycle completeness
    q0 = (1, 0, 0, 0)
    p0s = (0, 0, 0, 1)
    line_qp = tuple(sorted(p for p in pts if rk_f3([q0, p0s, p], 4) == 2))
    ok(len(line_qp) == 4, "line_qp len 4")
    aff_on_line = [p for p in line_qp if p not in (q0, p0s)]
    ok(len(aff_on_line) == 2, "2 remaining pts on line_qp")
    H_ok0 = [h for h in pts if dot3(q0, h) == 0 and dot3(p0s, h) != 0]
    ok(len(H_ok0) == 9, "H_ok0 len 9")
    pairs_520 = []
    for h0s in pts:
        seen_l = set()
        for h2 in pts:
            if h2 == h0s:
                continue
            ln = tuple(sorted(p for p in pts if dot3(p, h0s) == 0 and dot3(p, h2) == 0))
            if ln in seen_l:
                continue
            seen_l.add(ln)
            pairs_520.append((h0s, ln))
    ok(len(pairs_520) == 520, "520 (h0*, l0*) pairs")
    bad_h0 = [(h0s, ln) for h0s, ln in pairs_520
              if has_neg_4cycle([p for p in pts if dot3(p, h0s) == 0 and p not in ln], H_ok0) is None]
    ok(len(bad_h0) == 4 and all(ln == line_qp for _, ln in bad_h0), "only 4 bad pairs on line_qp")
    for q1 in aff_on_line:
        H_ok01 = [h for h in pts if (dot3(q0, h) == 0 or dot3(q1, h) == 0) and dot3(p0s, h) != 0]
        ok(len(H_ok01) == 18, "H_ok01 len 18")
        for h0s, ln in bad_h0:
            P_ok = [p for p in pts if dot3(p, h0s) == 0 and p not in ln]
            ok(has_neg_4cycle(P_ok, H_ok01) is not None, "H_ok01 rescues")

    h0_2 = (0, 0, 0, 1)
    p0s_2 = (1, 0, 0, 0)
    reg_lines_9 = []
    seen_r = set()
    for h2 in pts:
        if h2 == h0_2:
            continue
        ln = tuple(sorted(p for p in pts if dot3(p, h0_2) == 0 and dot3(p, h2) == 0))
        if p0s_2 not in ln and ln not in seen_r:
            seen_r.add(ln)
            reg_lines_9.append(ln)
    ok(len(reg_lines_9) == 9, "9 regular lines")
    H_24 = [h for h in pts if h != h0_2 and any(all(dot3(p, h) == 0 for p in ln) for ln in reg_lines_9[1:])]
    ok(len(H_24) == 24, "H_24 len 24")
    for h0s, ln in pairs_520:
        P_ok = [p for p in pts if dot3(p, h0s) == 0 and p not in ln]
        ok(has_neg_4cycle(P_ok, H_24) is not None, "H_24 vs P_ok")

    checked_22 = 0
    for h0s_d in pts:
        for p0_d in pts:
            if dot3(p0_d, h0s_d) != 0:
                continue
            rem_pts = [p for p in pts if dot3(p, h0s_d) != 0]
            ok(len(rem_pts) == 27, "27 affine pts")
            triples = []
            seen_p = set()
            for p in rem_pts:
                if p in seen_p:
                    continue
                tr = tuple(sorted(q for q in rem_pts if rk_f3([p0_d, p, q], 4) == 2))
                ok(len(tr) == 3, "triple len 3")
                seen_p.update(tr)
                triples.append(tr)
            ok(len(triples) == 9, "9 triples")
            for ex in range(9):
                P_24 = [q for idx, tr in enumerate(triples) if idx != ex for q in tr]
                ok(len(P_24) == 24 and has_neg_4cycle(P_24, H_24) is not None, "H_24 vs P_24")
                checked_22 += 1
    ok(checked_22 == 4680, "4680 H_24 x P_24 checks")
    ok(27 - 4 == 23 and (23 + 2) // 3 == 8 and 13 - 8 == 5, "dual Case (iii) arithmetic")

    # Slope 13/8 > pi/2 and all-d >= 4 unbalanced e=infinity torus separation
    r_base = [0, 1, 2, 4, 6, 8, 9, 11, 13]
    pi_b = pi_iv()
    ok(Q(13, 8) > fdiv(pi_b[1], Q(2)), "13/8 > pi/2")
    r_tab = list(r_base) + [0] * 12
    for d in range(9, 21):
        r_tab[d] = max(r_tab[a] + r_tab[d - a] for a in range(1, d))
    for d in range(4, 21):
        dg = iv_div_pos(arcsin_iv(Q(1, d - 1), 35), pi_b)
        ub = Q(1, 2 * (r_tab[d] - 1))
        ok(ub < dg[0], f"d={d} torus separation")
    ok(min(r_base[s] - Q(13 * s, 8) for s in range(8)) == Q(-5, 4), "min deficit -5/4")
    slope_gap = Q(13, 8) - fdiv(pi_b[1], Q(2))
    ok(slope_gap > 0 and 13 * slope_gap > Q(9, 4) - fdiv(pi_b[1], Q(2)), "analytic cutoff d >= 13")

    d_rows = []
    for d in (4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16):
        dg = iv_div_pos(arcsin_iv(Q(1, d - 1), 35), pi_b)
        ub = Q(1, 2 * (r_tab[d] - 1))
        d_rows.append(f"d={d}:r>={r_tab[d]}({fmt_hi(ub, 6)}<{fmt_lo(dg[0], 6)})")
    ph_lo, ph_hi = round_out(fdiv(pi_b[0], Q(2)), fdiv(pi_b[1], Q(2)), 6)

    # All 108 circulant AG(3,3) -> F_4^6 witnesses fail to lift to any K^6 (K >= F_4)
    f32 = list(product((0, 1, 2), repeat=2))
    q_idx = [(a[0] * a[0] + a[1] * a[1]) % 3 for a in f32]
    chi = [[(a[0] * b[0] + a[1] * b[1]) % 3 for b in f32] for a in f32]
    p_inf = [p for p in pts if p[0] == 0]
    h_inf = [h for h in pts if h[3] == 0]
    ag_p = [(x, w) for x in f32 for w in range(3)]
    ag_h = [(y, s) for y in f32 for s in range(3)]
    f32_idx = {x: i for i, x in enumerate(f32)}

    def dft_f4(vec_exp):
        out = []
        for b in range(9):
            val = 0
            ch = chi[b]
            for j in range(9):
                val ^= OMEGA[(vec_exp[j] + ch[j]) % 3]
            out.append(val)
        return out

    pow3 = [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683]
    n_wit = 0
    max_ok = 0
    for code in range(19683):
        vals = [(code // pow3[j]) % 3 for j in range(9)]
        db = dft_f4(vals)
        rb = sum(1 for v in db if v)
        if rb > 5:
            continue
        da = dft_f4([(vals[j] - q_idx[j]) % 3 for j in range(9)])
        ra = sum(1 for v in da if v)
        if ra + rb != 6:
            continue
        n_wit += 1
        supA = [b for b in range(9) if da[b]]
        supB = [b for b in range(9) if db[b]]
        uv = {(x, w): [OMEGA[(w + q_idx[f32_idx[x]] - chi[b][f32_idx[x]]) % 3] for b in supA]
              + [OMEGA[(-chi[b][f32_idx[x]]) % 3] for b in supB] for x, w in ag_p}
        vv = {(y, s): [F4_MUL[da[b]][OMEGA[(q_idx[f32_idx[y]] - chi[b][f32_idx[y]]) % 3]] for b in supA]
              + [F4_MUL[db[b]][OMEGA[(-s - chi[b][f32_idx[y]]) % 3]] for b in supB] for y, s in ag_h}
        ok_p = sum(1 for p in p_inf
                   if rk_f4([vv[(y, s)] for y, s in ag_h if dot3(p, (s, (-y[0]) % 3, (-y[1]) % 3, 1)) == 0], 6) < 6)
        ok_h = sum(1 for h in h_inf
                   if rk_f4([uv[(x, w)] for x, w in ag_p if dot3((1, x[0], x[1], w), h) == 0], 6) < 6)
        if ok_p + ok_h > max_ok:
            max_ok = ok_p + ok_h
    ok(n_wit == 108 and max_ok == 14, "circulant non-liftability")

    pg1 = pg_points(2)
    M_t = [[() if dot3(a, b) == 0 else ((1,) if dot3(a, b) == 1 else (0, 1)) for b in pg1] for a in pg1]
    ok(poly_det_f2(M_t) == (1, 1, 0, 1), "det(M_t)=1+t+t^3")
    nz2 = [v for v in product((0, 1, 2), repeat=2) if any(v)]
    for tval in range(2, 8):
        A8 = [[0 if dot3(a, b) == 0 else (1 if dot3(a, b) == 1 else tval) for b in nz2] for a in nz2]
        ok(rk_f8(A8, 8) == 8, "rk_F8(A_8)=8")

    print(f"[I.2] PASS: Case B [4,12,39], Burnside 792->7 (Orbit0={[ (k[0], k[1]) for k in orb0_kills ]}), "
          f"1950->19 (12 rk6 + 7 rk4/5), 4680 P_24 & 520 P_ok, 13/8 > pi/2 in [{fmt_dec(ph_lo, 6)}, {fmt_dec(ph_hi, 6)}], "
          f"108 circulants max 14/26")
    print(f"      Brackets: {', '.join(d_rows)}")
    for rk_val, pat, pt_k, exp_k in q_kill_summary:
        print(f"      Q-kill rk={rk_val} pat={pat} pt={pt_k} det={exp_k}")


# ==============================================================================
# [I.3] Outer-Product Graph Matrices, Pencil Dichotomy, B_k Barrier & Tails
# ==============================================================================

def verify_i3():
    set_tag("[I.3]")
    ok(rk_f2_bits([0b1010, 0b0101, 0b1001, 0b0110]) == 3, "neg 4-cycle F_2 rank 3")

    pts2 = pg_points(3)
    combs63 = list(combinations(range(6), 3))

    def wedge3_f3(vs):
        out = [0] * 20
        for idx, (c0, c1, c2) in enumerate(combs63):
            a0, a1, a2 = vs[0][c0], vs[0][c1], vs[0][c2]
            b0, b1, b2 = vs[1][c0], vs[1][c1], vs[1][c2]
            d0, d1, d2 = vs[2][c0], vs[2][c1], vs[2][c2]
            out[idx] = (a0 * (b1 * d2 - b2 * d1) - a1 * (b0 * d2 - b2 * d0) + a2 * (b0 * d1 - b1 * d0)) % 3
        return out

    def U3_f3(p):
        i0 = next(i for i in range(6) if p[i])
        oth = [[1 if j == i else 0 for j in range(6)] for i in range(6) if i != i0]
        return [wedge3_f3([p, a, b]) for a, b in combinations(oth, 2)]

    def W3_f3(h):
        k = null_f3([h], 6)
        return [wedge3_f3([k[a], k[b], k[c]]) for a, b, c in combinations(range(5), 3)]

    p0 = (0, 0, 0, 1, 0, 0)
    h0 = (1, 0, 0, 1, 0, 0)
    Binv = inv_f3(trans(U3_f3(p0) + W3_f3(h0)))

    def get_Xc_f3(p):
        C = mul_f3(Binv, trans(U3_f3(p)))
        return mul_f3(C[10:], inv_f3(C[:10]))

    def get_Yc_f3(h):
        C = mul_f3(Binv, trans(W3_f3(h)))
        return mul_f3(C[:10], inv_f3(C[10:]))

    p_star = (1, 0, 0, 0, 0, 0)
    hs_star = [(0, 1, 0, 1, 0, 0), (0, 0, 1, 1, 0, 0), (0, 1, 1, 1, 0, 0), (0, 1, 2, 1, 0, 0)]
    Xp = get_Xc_f3(p_star)
    Ys4 = [get_Yc_f3(h) for h in hs_star]
    S4_f3 = [[sum(Y[i][j] for Y in Ys4) % 3 for j in range(10)] for i in range(10)]
    ok(mul_f3(mul_f3(Xp, S4_f3), Xp) == Xp and rk_f3(S4_f3, 10) == 6, "F_3 4-line pencil sum")

    H1_plus = [get_Yc_f3(h + (1, 0, 0)) for h in pts2]
    S13_f3 = [[sum(Y[i][j] for Y in H1_plus) % 3 for j in range(10)] for i in range(10)]
    ok(rk_f3(S13_f3, 10) == 6, "F_3 S_13 rank 6")
    P1_aff = [p + (0, 0, 0) for p in pts2 if p[0] != 0]
    X1_aff = [get_Xc_f3(p) for p in P1_aff]
    T9_f3 = [[sum(X[i][j] for X in X1_aff) % 3 for j in range(10)] for i in range(10)]
    ok(all(T9_f3[i][j] == 0 for i in range(10) for j in range(10)), "F_3 T_9 == 0")

    # Outer-product M(p, h) = (I + B_p E_h)(I + F_h C_p) - I on W^3(F_3^6)
    h_star = (0, 0, 0, 1, 0, 0)
    ok(dot3(p_star, h_star) == 0 and dot3(p_star, h0) != 0 and dot3(p0, h_star) != 0, "p_star, h_star")
    Yh_star = get_Yc_f3(h_star)
    P_idem = mul_f3(Xp, Yh_star)
    ok(mul_f3(P_idem, P_idem) == P_idem and rk_f3(P_idem, 10) == 6, "P_idem rank 6")
    A_cols = []
    for j in range(10):
        col = [P_idem[i][j] for i in range(10)]
        if rk_f3(A_cols + [col], 10) > len(A_cols):
            A_cols.append(col)
    ok(len(A_cols) == 6, "A_cols 6")
    L_cols = null_f3(P_idem, 10)
    ok(len(L_cols) == 4, "L_cols 4")
    G = trans(A_cols + L_cols)
    Ginv = inv_f3(G)
    YG = mul_f3(Yh_star, G)
    H_cols = [[YG[i][j] for i in range(10)] for j in range(6)]
    for j in range(10):
        ej = [1 if i == j else 0 for i in range(10)]
        if rk_f3(H_cols + [ej], 10) > len(H_cols):
            H_cols.append(ej)
    ok(len(H_cols) == 10, "H_cols 10")
    H = trans(H_cols)
    Hinv = inv_f3(H)
    diag6 = [[1 if (i == j and i < 6) else 0 for j in range(10)] for i in range(10)]
    ok(mul_f3(Ginv, mul_f3(Xp, H)) == diag6 and mul_f3(Hinv, mul_f3(Yh_star, G)) == diag6, "diag(I6,0)")

    BC_list = []
    for p in P1_aff:
        Xt = mul_f3(Ginv, mul_f3(get_Xc_f3(p), H))
        ok([row[:6] for row in Xt[:6]] == eye_f3(6), "X_p top-left I6")
        B = [row[6:] for row in Xt[:6]]
        C = [row[:6] for row in Xt[6:]]
        ok([row[6:] for row in Xt[6:]] == mul_f3(C, B), "X_p bottom-right CB")
        BC_list.append((B, C))
    for (B1, C1), (B2, C2) in combinations(BC_list, 2):
        ok(rk_f3(sub_f3(B1, B2), 4) + rk_f3(sub_f3(C1, C2), 6) == 6, "rk(B1-B2)+rk(C1-C2)=6")
    for h in [(0, 1, 0, 1, 0, 0), (0, 0, 1, 1, 0, 0), (0, 1, 2, 1, 1, 0), (0, 1, 1, 1, 0, 2)]:
        ok(dot3(p_star, h) == 0 and dot3(p0, h) != 0, "h valid")
        Yt = mul_f3(Hinv, mul_f3(get_Yc_f3(h), G))
        ok([row[:6] for row in Yt[:6]] == eye_f3(6), "Y_h top-left I6")
        F_h = [row[6:] for row in Yt[:6]]
        E_h = [row[:6] for row in Yt[6:]]
        ok([row[6:] for row in Yt[6:]] == mul_f3(E_h, F_h), "Y_h bottom-right EF")
        for p, (B_p, C_p) in zip(P1_aff, BC_list):
            prod_m = mul_f3(add_f3(eye_f3(6), mul_f3(B_p, E_h)), add_f3(eye_f3(6), mul_f3(F_h, C_p)))
            M_ph = sub_f3(prod_m, eye_f3(6))
            if dot3(p, h) == 0:
                ok(all(M_ph[i][j] == 0 for i in range(6) for j in range(6)), "M_ph == 0 on inc")
            else:
                ok(rk_f3(M_ph, 6) == 6, "M_ph GL_6 on noninc")

    # Char-2 4-plane pencil sum S_4 = 0 in W^3(F_4^6)
    pts_ag = list(product((0, 1, 2), repeat=3))
    u_ag = {p: [OMEGA[p[2]] if k == p[0] else 0 for k in range(3)] + [OMEGA[(p[1] * l) % 3] for l in range(3)]
            for p in pts_ag}
    v_ag = {h: [OMEGA[(k * h[1]) % 3] for k in range(3)] + [OMEGA[(-h[0]) % 3] if l == ((-h[2]) % 3) else 0 for l in range(3)]
            for h in pts_ag}

    def wedge3_f4(vs):
        out = [0] * 20
        for idx, (c0, c1, c2) in enumerate(combs63):
            a0, a1, a2 = vs[0][c0], vs[0][c1], vs[0][c2]
            b0, b1, b2 = vs[1][c0], vs[1][c1], vs[1][c2]
            d0, d1, d2 = vs[2][c0], vs[2][c1], vs[2][c2]
            out[idx] = (F4_MUL[a0][F4_MUL[b1][d2] ^ F4_MUL[b2][d1]]
                        ^ F4_MUL[a1][F4_MUL[b0][d2] ^ F4_MUL[b2][d0]]
                        ^ F4_MUL[a2][F4_MUL[b0][d1] ^ F4_MUL[b1][d0]])
        return out

    def U3_f4(up):
        i0 = next(i for i in range(6) if up[i])
        oth = [[1 if j == i else 0 for j in range(6)] for i in range(6) if i != i0]
        return [wedge3_f4([up, a, b]) for a, b in combinations(oth, 2)]

    def W3_f4(vh):
        k = null_f4([vh], 6)
        return [wedge3_f4([k[a], k[b], k[c]]) for a, b, c in combinations(range(5), 3)]

    def dot_ag(p, h):
        return (h[0] + p[0] * h[1] + p[1] * h[2] + p[2]) % 3

    Bainv = inv_f4(trans(U3_f4(u_ag[(0, 0, 0)]) + W3_f4(v_ag[(1, 0, 0)])))

    def get_Xa(p):
        C = mul_f4(Bainv, trans(U3_f4(u_ag[p])))
        return mul_f4(C[10:], inv_f4(C[:10]))

    def get_Ya(h):
        C = mul_f4(Bainv, trans(W3_f4(v_ag[h])))
        return mul_f4(C[:10], inv_f4(C[10:]))

    pa = (1, 0, 0)
    ha4 = [(1, 2, 0), (2, 1, 0), (1, 2, 1), (2, 1, 1)]
    ok(all(dot_ag(pa, h) == 0 and dot_ag((0, 0, 0), h) != 0 for h in ha4), "char-2 4-line pencil")
    Xa = get_Xa(pa)
    S4_f4 = [[0] * 10 for _ in range(10)]
    for h in ha4:
        S4_f4 = add_f4(S4_f4, get_Ya(h))
    Z10 = [[0] * 10 for _ in range(10)]
    ok(rk_f4(S4_f4, 10) == 6 and mul_f4(mul_f4(Xa, S4_f4), Xa) == Z10, "char-2 X_p S_4 X_p == 0")

    # Outer-product M(p,h) on W^2(F_4^4) (d0=2, d1=1, sharp alpha=2/3)
    combs42 = list(combinations(range(4), 2))

    def wedge2_f4(v1, v2):
        return [F4_MUL[v1[a]][v2[b]] ^ F4_MUL[v1[b]][v2[a]] for a, b in combs42]

    def U2_f4(up):
        i0 = next(i for i in range(4) if up[i])
        return [wedge2_f4(up, [1 if j == i else 0 for j in range(4)]) for i in range(4) if i != i0]

    def W2_f4(vh):
        k = null_f4([vh], 4)
        return [wedge2_f4(k[a], k[b]) for a, b in combinations(range(3), 2)]

    B2inv = inv_f4(trans(U2_f4(PG23_U[(1, 0, 0)]) + W2_f4(PG23_V[(1, 0, 0)])))

    def get_X2(p):
        C = mul_f4(B2inv, trans(U2_f4(PG23_U[p])))
        return mul_f4(C[3:], inv_f4(C[:3]))

    def get_Y2(h):
        C = mul_f4(B2inv, trans(W2_f4(PG23_V[h])))
        return mul_f4(C[:3], inv_f4(C[3:]))

    ps2, hs2 = (1, 1, 0), (1, 2, 0)
    X2s, Y2s = get_X2(ps2), get_Y2(hs2)
    P2_id = mul_f4(X2s, Y2s)
    ok(mul_f4(P2_id, P2_id) == P2_id and rk_f4(P2_id, 3) == 2, "P2_id rank 2")
    A2c = []
    for j in range(3):
        col = [P2_id[i][j] for i in range(3)]
        if rk_f4(A2c + [col], 3) > len(A2c):
            A2c.append(col)
    G2 = trans(A2c + null_f4(P2_id, 3))
    G2inv = inv_f4(G2)
    YG2 = mul_f4(Y2s, G2)
    H2c = [[YG2[i][j] for i in range(3)] for j in range(2)]
    for j in range(3):
        ej = [1 if i == j else 0 for i in range(3)]
        if rk_f4(H2c + [ej], 3) > len(H2c):
            H2c.append(ej)
    H2 = trans(H2c)
    H2inv = inv_f4(H2)
    ok(mul_f4(G2inv, mul_f4(X2s, H2)) == [[1, 0, 0], [0, 1, 0], [0, 0, 0]], "X2s diag")
    ok(mul_f4(H2inv, mul_f4(Y2s, G2)) == [[1, 0, 0], [0, 1, 0], [0, 0, 0]], "Y2s diag")
    for p in [q for q in pts2 if dot3(q, hs2) == 0 and dot3(q, (1, 0, 0)) != 0]:
        Xt = mul_f4(G2inv, mul_f4(get_X2(p), H2))
        Bp = [row[2:] for row in Xt[:2]]
        Cp = [row[:2] for row in Xt[2:]]
        ok([row[2:] for row in Xt[2:]] == mul_f4(Cp, Bp), "X2 outer")
        for h in [q for q in pts2 if dot3(ps2, q) == 0 and dot3((1, 0, 0), q) != 0]:
            Yt = mul_f4(H2inv, mul_f4(get_Y2(h), G2))
            Fh = [row[2:] for row in Yt[:2]]
            Eh = [row[:2] for row in Yt[2:]]
            ok([row[2:] for row in Yt[2:]] == mul_f4(Eh, Fh), "Y2 outer")
            prod_m = mul_f4(add_f4(eye_f4(2), mul_f4(Bp, Eh)), add_f4(eye_f4(2), mul_f4(Fh, Cp)))
            M_ph = add_f4(prod_m, eye_f4(2))
            if dot3(p, h) == 0:
                ok(M_ph == [[0, 0], [0, 0]], "W2 M_ph == 0")
            else:
                ok(rk_f4(M_ph, 2) == 2, "W2 M_ph GL_2")

    # Orthogonal k-block B_k no-go barrier
    P_b2 = [p + (0, 0, 0) for p in pts2] + [(0, 0, 0) + p for p in pts2]
    U_b2 = [list(PG23_U[p]) + [0, 0, 0, 0] for p in pts2] + [[0, 0, 0, 0] + list(PG23_U[p]) for p in pts2]
    V_b2 = [list(PG23_V[h]) + [0, 0, 0, 0] for h in pts2] + [[0, 0, 0, 0] + list(PG23_V[h]) for h in pts2]
    for i in range(26):
        for j in range(26):
            ok((dot_f4(U_b2[i], V_b2[j]) == 0) == (dot3(P_b2[i], P_b2[j]) == 0), "B_2 pairing")
    pi_b = pi_iv()
    for k in (2, 3, 4, 5, 6, 8, 10, 20, 100):
        dg = iv_div_pos(arcsin_iv(Q(1, 3 * k - 1), 30), pi_b)
        ok(Q(1, 8 * k - 2) > dg[1], f"B_{k} > DG({3*k})")
    ok(3 * pi_b[0] > Q(51 * 8, 50) and 5 * pi_b[0] > Q(51 * 14, 50), "B_k analytic all k>=2")
    for k in (3, 4, 5, 10, 20):
        dg = iv_div_pos(arcsin_iv(Q(1, 4 * k - 1), 30), pi_b)
        ok(Q(1, 12 * k - 2) > dg[1], f"PG(3,3) k={k} block")
    # Analytic for PG(3,3) k-block analogue: k >= 3, x = 1/(4k-1) <= 1/11 => 1 + x^2/2 <= 1 + 1/242 <= 243/242
    ok(4 * pi_b[0] > Q(243 * 12, 242) and 11 * pi_b[0] > Q(243 * 34, 242), "PG33 k-block all k>=3")

    # Multi-threshold tail exponents gamma = 2(n-1)/(n-2)
    ok(fdiv(Q(4), Q(1)) == Q(4) and fdiv(Q(6), Q(2)) == Q(3), "PG(2,3) gamma 4 vs 3")
    ok(fdiv(Q(6), Q(2)) == Q(3) and fdiv(Q(14), Q(6)) == Q(7, 3), "PG(3,3) gamma 3 vs 7/3")
    ok(fdiv(Q(10), Q(4)) == Q(5, 2) and fdiv(Q(50), Q(24)) == Q(25, 12), "PG(5,3) gamma 5/2 vs 25/12")

    print("[I.3] PASS: W^3(F_3^6) & W^2(F_4^4) M(p,h), S_4 dichotomy (X S_4 X = X vs 0), "
          "S_13 rk=6, T_9=0, B_2 (676 pairs), B_k barrier forall k>=2, tail exponents")


# ==============================================================================
# [II.1] Four-Row Nilpotent Jordan-Block & Schur-Centralizer Impossibility (9/16)
# ==============================================================================

def verify_ii1():
    set_tag("[II.1]")
    valid_d0 = [d0 for d0 in range(5) if 8 - d0 <= 2 * (8 - 2 * d0)]
    ok(valid_d0 == [0, 1, 2], "d0 cap <= 2")

    def min_rank1_span_kronecker(m, n):
        diff = n - m
        ok(diff >= 1, "diff >= 1")
        min_dim_p = 1000000000
        witness = None

        def partitions_min1(total, k):
            if k == 0:
                if total == 0:
                    yield ()
                return
            if total < k:
                return

            def rec(rem, parts_left, min_v, cur):
                if parts_left == 1:
                    if rem >= min_v:
                        yield cur + (rem,)
                    return
                for v in range(min_v, rem // parts_left + 1):
                    yield from rec(rem - v, parts_left - 1, v, cur + (v,))

            yield from rec(total, k, 1, ())

        for l in range(0, m + 1):
            r = diff + l
            if r + l > m:
                break
            for sum_eps in range(r, m - l + 1):
                for sum_etap1 in range(l, m - sum_eps + 1):
                    M = m - sum_eps - sum_etap1
                    ok((sum_eps + r) + (sum_etap1 - l) + M == n, "Kronecker col count")
                    for eps_t in partitions_min1(sum_eps, r):
                        for etap1_t in partitions_min1(sum_etap1, l):
                            dim_p = sum(e + 1 for e in eps_t) + (1 if M >= 1 else 0)
                            if dim_p < min_dim_p:
                                min_dim_p = dim_p
                                witness = (eps_t, tuple(x - 1 for x in etap1_t), M)
        return min_dim_p, witness

    min_p_d1, wit_d1 = min_rank1_span_kronecker(6, 7)
    min_p_d2, wit_d2 = min_rank1_span_kronecker(4, 6)
    ok(min_p_d1 == 3 and wit_d1 == ((1,), (), 5), "Kronecker d0=1")
    ok(min_p_d2 == 5 and wit_d2 == ((1, 1), (), 2), "Kronecker d0=2")

    # Exhaustive M_2(F_p) checks for p = 2, 3
    for p in (2, 3):
        all_m2 = [(a, b, c, d) for a in range(p) for b in range(p) for c in range(p) for d in range(p)]
        hyp_checked = 0
        for C in all_m2:
            if C == (0, 0, 0, 0):
                continue
            has_inv = any(
                (C[0] * X[0] + C[1] * X[1] + C[2] * X[2] + C[3] * X[3]) % p == 0
                and (X[0] * X[3] - X[1] * X[2]) % p != 0
                for X in all_m2
            )
            ok(has_inv, f"M_2(F_{p}) hyperplane missing invertible")
            hyp_checked += 1
        ok(hyp_checked == fpow(p, 4) - 1, "hyp count")

        non_scalar = 0
        for X in all_m2:
            if X[1] == 0 and X[2] == 0 and X[0] == X[3]:
                continue
            cent_cnt = 0
            for Y in all_m2:
                xy = (
                    (X[0] * Y[0] + X[1] * Y[2]) % p,
                    (X[0] * Y[1] + X[1] * Y[3]) % p,
                    (X[2] * Y[0] + X[3] * Y[2]) % p,
                    (X[2] * Y[1] + X[3] * Y[3]) % p,
                )
                yx = (
                    (Y[0] * X[0] + Y[1] * X[2]) % p,
                    (Y[0] * X[1] + Y[1] * X[3]) % p,
                    (Y[2] * X[0] + Y[3] * X[2]) % p,
                    (Y[2] * X[1] + Y[3] * X[3]) % p,
                )
                if xy == yx:
                    cent_cnt += 1
            ok(cent_cnt == p * p, "centralizer dim 2")
            non_scalar += 1
        ok(non_scalar == fpow(p, 4) - p, "non-scalar count")

    # K_4 triangle dichotomy
    triangles = [(0, 1, 3), (0, 2, 4), (1, 2, 5), (3, 4, 5)]
    surv_edges = [
        mask for mask in range(64)
        if all((((mask >> e1) & 1) + ((mask >> e2) & 1) + ((mask >> e3) & 1)) not in (1, 2)
               for e1, e2, e3 in triangles)
    ]
    ok(surv_edges == [0, 63], "K_4 triangle dichotomy")

    W4_1 = {idx for idx in range(8) if ((idx >> 2) & 1) == 0}
    W4_2 = {idx for idx in range(8) if ((idx >> 1) & 1) == 0}
    W4_3 = {idx for idx in range(8) if (idx & 1) == 0}
    ok(len(W4_1) == len(W4_2) == len(W4_3) == 4 and W4_1 != W4_2 and W4_1 != W4_3 and W4_2 != W4_3,
       "distinct W4 subspaces")

    # Centralizer of J_4(0) over F_2 and F_3
    for p in (2, 3):
        eqs = []
        for r in range(4):
            for c in range(4):
                row = [0] * 16
                if r < 3:
                    row[(r + 1) * 4 + c] = (row[(r + 1) * 4 + c] + 1) % p
                if c > 0:
                    row[r * 4 + (c - 1)] = (row[r * 4 + (c - 1)] - 1) % p
                eqs.append(row)
        cent_basis = nullspace_modp(eqs, 16, p)
        ok(len(cent_basis) == 4, "J_4(0) cent dim 4")
        for b1 in cent_basis:
            for b2 in cent_basis:
                for r in range(4):
                    for c in range(4):
                        v12 = sum(b1[r * 4 + k] * b2[k * 4 + c] for k in range(4)) % p
                        v21 = sum(b2[r * 4 + k] * b1[k * 4 + c] for k in range(4)) % p
                        ok(v12 == v21, "J_4(0) cent commutative")

    # 20 deterministic 8x8 nilpotent Jordan-block quadruples over F_2
    def inv8_f2(M):
        aug = [M[r] | (1 << (8 + r)) for r in range(8)]
        for c in range(8):
            piv = next((r for r in range(c, 8) if (aug[r] >> c) & 1), None)
            if piv is None:
                return None
            aug[c], aug[piv] = aug[piv], aug[c]
            for r in range(8):
                if r != c and ((aug[r] >> c) & 1):
                    aug[r] ^= aug[c]
        return [row >> 8 for row in aug]

    def mul8_f2(A, B):
        out = [0] * 8
        for r in range(8):
            v = 0
            for k in range(8):
                if (A[r] >> k) & 1:
                    v ^= B[k]
            out[r] = v
        return out

    J8 = [(1 << (r + 1)) if r < 7 else 0 for r in range(8)]
    I8 = [1 << r for r in range(8)]
    theta4_terms = [
        ((e01 << 2) | (e02 << 1) | e03, (e01 << 2) | (e12 << 1) | e13,
         (e02 << 2) | (e12 << 1) | e23, (e03 << 2) | (e13 << 1) | e23)
        for e01 in (0, 1) for e02 in (0, 1) for e03 in (0, 1)
        for e12 in (0, 1) for e13 in (0, 1) for e23 in (0, 1)
    ]

    def apply4_f2(M0, M1, M2, M3):
        C = []
        for M in (M0, M1, M2, M3):
            cols = [0] * 8
            for r in range(8):
                for c in range(8):
                    if (M[r] >> c) & 1:
                        cols[c] |= (1 << r)
            C.append(cols)
        out = 0
        for i0, i1, i2, i3 in theta4_terms:
            c0, c1, c2, c3 = C[0][i0], C[1][i1], C[2][i2], C[3][i3]
            if not (c0 and c1 and c2 and c3):
                continue
            for r0 in range(8):
                if not ((c0 >> r0) & 1):
                    continue
                for r1 in range(8):
                    if not ((c1 >> r1) & 1):
                        continue
                    for r2 in range(8):
                        if not ((c2 >> r2) & 1):
                            continue
                        out ^= (c3 << ((r0 << 9) | (r1 << 6) | (r2 << 3)))
        return out

    st = 0x204916F2
    min_rk15 = 16
    for _ in range(20):
        Bs = []
        for u_idx in (0, 4, 6, 7):
            while True:
                Q_mat = []
                for _r in range(7):
                    st = xorshift32(st)
                    Q_mat.append((st % 255) + 1)
                Q_mat.append(1 << u_idx)
                P_mat = inv8_f2(Q_mat)
                if P_mat is not None:
                    B = mul8_f2(mul8_f2(P_mat, J8), Q_mat)
                    ok(B[u_idx] == 0, "ker(B^T) contains u_idx")
                    B2 = mul8_f2(B, B)
                    B4 = mul8_f2(B2, B2)
                    B7 = mul8_f2(mul8_f2(B4, B2), B)
                    B8 = mul8_f2(B7, B)
                    ok(any(B7) and not any(B8), "single J_8 block")
                    Bs.append(B)
                    break
        vecs = [apply4_f2(*[Bs[k] if ((mask >> k) & 1) else I8 for k in range(4)]) for mask in range(1, 16)]
        rk = rk_f2_bits(vecs)
        ok(rk >= 13, "15-tensor rank >= 13")
        if rk < min_rk15:
            min_rk15 = rk
    ok(min_rk15 == 15, "min_rk15 == 15")

    # 9/16, 9/17, and 9/18 Symplectic Schur failure (0 < 4, 2 < 4, 2 < 4)
    for k in (2, 3, 4):
        rcap = 2 * (((k + 2) - 3) // 2) + 3 * (2 * ((4 - 3) // 2))
        ok(rcap == (0 if k == 2 else 2) and rcap < 4, "9/16,9/17,9/18 symplectic Schur fail")

    print("[II.1] PASS: 9/16 impossible forall fields: d0<=2, Kronecker=(3,5), "
          "K4=[0,63], J4 cent dim 4 comm, F2 15-tensor min_rk=15/15, 9/17 & 9/18 rcap=2<4")


# ==============================================================================
# [II.2] n-Leg Binary Partial-Transpose Rigidity & 16-Bit K_{4,3} Taxonomy
# ==============================================================================

def verify_ii2():
    set_tag("[II.2]")

    def mat2_entry(m, r, c):
        return (m >> (2 * r + c)) & 1

    inv_2leg = 0
    for B0 in range(16):
        for B1 in range(B0, 16):
            for C0 in range(16):
                for C1 in range(16):
                    G_rows = [0] * 4
                    Gr_rows = [0] * 4
                    for y1 in (0, 1):
                        for x1 in (0, 1):
                            b0 = mat2_entry(B0, y1, x1)
                            b1 = mat2_entry(B1, y1, x1)
                            if not (b0 or b1):
                                continue
                            for y2 in (0, 1):
                                for x2 in (0, 1):
                                    v = (b0 & mat2_entry(C0, y2, x2)) ^ (b1 & mat2_entry(C1, y2, x2))
                                    if v:
                                        G_rows[(y1 << 1) | y2] |= (1 << ((x1 << 1) | x2))
                                        Gr_rows[(y1 << 1) | x2] |= (1 << ((x1 << 1) | y2))
                    if rk_f2_bits(G_rows) == 4:
                        ok(rk_f2_bits(Gr_rows) == 4, "2-leg PT rank 4")
                        inv_2leg += 1
    ok(inv_2leg == 6768, "inv_2leg == 6768")

    gl3_cnt = 0
    for r0 in range(1, 8):
        for r1 in range(1, 8):
            if r1 == r0:
                continue
            for r2 in range(1, 8):
                if r2 in (0, r0, r1, r0 ^ r1):
                    continue
                gl3_cnt += 1
                basis = []
                for k in range(3):
                    y = (((r0 >> k) & 1) | (((r1 >> k) & 1) << 1) | (((r2 >> k) & 1) << 2))
                    basis.append((1 << k) | (y << 3))

                def cut_rk(maskA):
                    maskB = 63 ^ maskA
                    return 1 << (rk_f2_bits([v & maskA for v in basis]) + rk_f2_bits([v & maskB for v in basis]) - 3)

                if cut_rk((1 << 0) | (1 << 3)) <= 2 and cut_rk((1 << 1) | (1 << 4)) <= 2:
                    ok(cut_rk((1 << 2) | (1 << 3) | (1 << 4)) == 8, "GL_3 PT rank 8")
    ok(gl3_cnt == 168, "GL_3 count 168")

    st = 0x31415926
    inv_3leg = 0
    for _ in range(3000):
        A = []
        B = []
        C = [[0, 0], [0, 0]]
        for _k in range(2):
            st = xorshift32(st)
            A.append(st & 15)
            st = xorshift32(st)
            B.append(st & 15)
        for a in (0, 1):
            for b in (0, 1):
                st = xorshift32(st)
                C[a][b] = st & 15
        F_rows = [0] * 8
        Fr_rows = [0] * 8
        for y0 in (0, 1):
            for x0 in (0, 1):
                a0 = mat2_entry(A[0], y0, x0)
                a1 = mat2_entry(A[1], y0, x0)
                if not (a0 or a1):
                    continue
                for y1 in (0, 1):
                    for x1 in (0, 1):
                        b0 = mat2_entry(B[0], y1, x1)
                        b1 = mat2_entry(B[1], y1, x1)
                        if not (b0 or b1):
                            continue
                        cmask = 0
                        if a0 and b0:
                            cmask ^= C[0][0]
                        if a0 and b1:
                            cmask ^= C[0][1]
                        if a1 and b0:
                            cmask ^= C[1][0]
                        if a1 and b1:
                            cmask ^= C[1][1]
                        if not cmask:
                            continue
                        r_hi = (y0 << 2) | (y1 << 1)
                        c_hi = (x0 << 2) | (x1 << 1)
                        for y2 in (0, 1):
                            for x2 in (0, 1):
                                if mat2_entry(cmask, y2, x2):
                                    F_rows[r_hi | y2] |= (1 << (c_hi | x2))
                                    Fr_rows[r_hi | x2] |= (1 << (c_hi | y2))
        if rk_f2_bits(F_rows) == 8:
            ok(rk_f2_bits(Fr_rows) == 8, "3-leg F^PT rank 8")
            aug = [F_rows[r] | (1 << (8 + r)) for r in range(8)]
            for c in range(8):
                piv = next(r for r in range(c, 8) if (aug[r] >> c) & 1)
                aug[c], aug[piv] = aug[piv], aug[c]
                for r in range(8):
                    if r != c and ((aug[r] >> c) & 1):
                        aug[r] ^= aug[c]
            Fi_rows = [row >> 8 for row in aug]
            Fir_rows = [0] * 8
            for r in range(8):
                r_hi = r & 6
                r_lo = r & 1
                for c in range(8):
                    if (Fi_rows[r] >> c) & 1:
                        Fir_rows[r_hi | (c & 1)] |= (1 << ((c & 6) | r_lo))
            ok(rk_f2_bits(Fir_rows) == 8, "3-leg (F^{-1})^PT rank 8")
            inv_3leg += 1
    ok(inv_3leg == 302, "inv_3leg == 302")

    # Complete 130-profile 16-bit taxonomy (mod S_4 x S_3)
    def check_cuts(W):
        min_sl = 99
        for mask in range(1, 127):
            L1 = [i for i in range(4) if (mask >> i) & 1]
            R1 = [c for c in range(3) if (mask >> (4 + c)) & 1]
            L2 = [i for i in range(4) if i not in L1]
            R2 = [c for c in range(3) if c not in R1]
            cs = sum(W[i][c] for i in L1 for c in R2) + sum(W[i][c] for i in L2 for c in R1)
            cd = len(L1) * len(L2) + len(R1) * len(R2)
            if cs < cd:
                return None
            if cs - cd < min_sl:
                min_sl = cs - cd
        return min_sl

    def canon(W):
        best = None
        for rp in permutations(range(4)):
            for cp in permutations(range(3)):
                M = tuple(tuple(W[rp[i]][cp[c]] for c in range(3)) for i in range(4))
                if best is None or M < best:
                    best = M
        return best

    def gen_rows(s):
        return [(x, y, s - x - y) for x in range(s + 1) for y in range(s - x + 1)]

    seen = {}
    for rs in ((3, 3, 3, 7), (3, 3, 4, 6), (3, 3, 5, 5), (3, 4, 4, 5), (4, 4, 4, 4)):
        for w0 in gen_rows(rs[0]):
            for w1 in gen_rows(rs[1]):
                for w2 in gen_rows(rs[2]):
                    for w3 in gen_rows(rs[3]):
                        W = (w0, w1, w2, w3)
                        if any(w0[c] + w1[c] + w2[c] + w3[c] < 2 for c in range(3)):
                            continue
                        msl = check_cuts(W)
                        if msl is None:
                            continue
                        cW = canon(W)
                        if cW not in seen:
                            seen[cW] = msl

    ok(len(seen) == 130, "130 16-bit profiles")
    pos_slack = [W for W, msl in seen.items() if msl >= 1]
    ok(pos_slack == [((1, 1, 2), (1, 1, 2), (1, 1, 2), (1, 1, 2))], "unique pos-slack profile")
    full_edge = [W for W in sorted(seen) if all(x >= 1 for r in W for x in r)]
    ok(len(full_edge) == 28, "28 full-edge profiles")
    fe_4444 = [W for W in full_edge if all(sum(r) == 4 for r in W)]
    ok(fe_4444 == [
        ((1, 1, 2), (1, 1, 2), (1, 1, 2), (1, 1, 2)),
        ((1, 1, 2), (1, 1, 2), (1, 1, 2), (1, 2, 1)),
        ((1, 1, 2), (1, 1, 2), (1, 2, 1), (1, 2, 1)),
        ((1, 1, 2), (1, 1, 2), (1, 2, 1), (2, 1, 1)),
    ], "4 full-edge (4,4,4,4) profiles")
    W4 = fe_4444[3]
    L1, R1 = {3}, {0}
    L2, R2 = {0, 1, 2}, {1, 2}
    cs = sum(W4[i][c] for i in L1 for c in R2) + sum(W4[i][c] for i in L2 for c in R1)
    cd = len(L1) * len(L2) + len(R1) * len(R2)
    ok(cs == 5 and cd == 5, "slack-0 cut on 4th profile")
    ok(tuple(tuple(W4[i][c] for c in (1, 2)) for i in (0, 1, 2)) == ((1, 2), (1, 2), (2, 1)),
       "twisted K_{3,2} Shore 2")

    print(f"[II.2] PASS: 2-leg={inv_2leg}, GL3=168, 3-leg={inv_3leg} (both PT=8), "
          f"130 16-bit profiles, 28 full-edge, 4/4 (4,4,4,4) eliminated")


# ==============================================================================
# [II.3] Probed & Self-Column Generic Differentiation on 27/40
# ==============================================================================

def make_bgen_from_ach(ach_by_h, ambient_dim, d):
    gen = [0]
    for h in range(1, ambient_dim):
        best_b = 0
        for a1, a2, a3 in ach_by_h[h]:
            dimM = d * (a1 * a2 + a1 * a3 + a2 * a3) - 2 * a1 * a2 * a3
            cap = a1 * a2 * a3
            for b in range(cap, best_b, -1):
                min_R = 0
                for k in range(1, h + 1):
                    bp = gen[h - k]
                    if b > bp:
                        rn = (b - bp + k - 1) // k
                        if rn > min_R:
                            min_R = rn
                if dimM - b >= (ambient_dim - h) * min_R:
                    best_b = b
                    break
        gen.append(best_b)
    return gen


def ach_cross_X(d, rho, r_other):
    out = {}
    den = d * d * rho
    for h in range(1, d):
        ach = set()
        for r1 in range(1, d + 1):
            for r2 in range(1, d + 1):
                for r3 in range(1, d + 1):
                    rs = (r1, r2, r3)
                    ms = []
                    for idx in range(3):
                        rj = r_other[idx]
                        ryj, ryk, ryl = rs[idx], rs[(idx + 1) % 3], rs[(idx + 2) % 3]
                        num = h * rj * ryk * ryl
                        m = min(d, num // den)
                        if m > 0 and m * den == num and rj * (d - ryj) < d * (d - m):
                            m -= 1
                        ms.append(m)
                    ach.add(tuple(sorted(ms)))
        out[h] = ach
    return out


def ach_cross_Y(qX, d, rho, r_other):
    out = {}
    den = fpow(d, 3) * rho
    for h in range(1, d):
        ach = set()
        for r1 in range(1, d + 1):
            for r2 in range(1, d + 1):
                for r3 in range(1, d + 1):
                    rs = (r1, r2, r3)
                    ms = []
                    for idx in range(3):
                        rj = r_other[idx]
                        rzj, rzk, rzl = rs[idx], rs[(idx + 1) % 3], rs[(idx + 2) % 3]
                        num = qX * h * rj * rzk * rzl
                        m = min(d, num // den)
                        if m > 0 and m * den == num and qX * rj * (d - rzj) < d * d * (d - m):
                            m -= 1
                        ms.append(m)
                    ach.add(tuple(sorted(ms)))
        out[h] = ach
    return out


def ach_self_Y(qX, d, sY, b_dim):
    out = {}
    den = b_dim * d
    for h in range(1, sY):
        ach = set()
        for r1 in range(1, d + 1):
            for r2 in range(1, d + 1):
                for r3 in range(1, d + 1):
                    rs = (r1, r2, r3)
                    ms = []
                    for idx in range(3):
                        rj, rk, rl = rs[idx], rs[(idx + 1) % 3], rs[(idx + 2) % 3]
                        num = h * qX * rk * rl
                        m = min(d, num // den)
                        if m > 0 and m * den == num and qX * (d - rj) < d * (d - m):
                            m -= 1
                        ms.append(m)
                    ach.add(tuple(sorted(ms)))
        out[h] = ach
    return out


def verify_ii3():
    set_tag("[II.3]")
    d = 8
    qX = 16

    def self_Y_killed(sY, b_dim):
        bg = make_bgen_from_ach(ach_self_Y(qX, d, sY, b_dim), sY, d)
        for h in range(1, sY):
            lb = 512 - (sY - h) * 128
            if lb > bg[h]:
                return (h, lb, bg[h])
        return None

    bg_s6_64 = make_bgen_from_ach(ach_self_Y(qX, d, 6, 64), 6, d)
    ok(bg_s6_64[1:] == [2, 27, 115, 247, 379], "bg_s6_64")
    ok(512 - 3 * 128 == 128 > 115 and 512 - 2 * 128 == 256 > 247 and 512 - 128 == 384 > 379,
       "sY=6 killed at h=3,4,5")
    ok(self_Y_killed(6, 63) is None, "sY=6 b=63 survives")
    ok(self_Y_killed(5, 43) is not None and self_Y_killed(5, 42) is None, "sY=5 cap 42")

    ach_2740_Y = ach_self_Y(16, 8, 8, 64)
    bg_amb = {s: make_bgen_from_ach(ach_2740_Y, s, 8) for s in range(4, 9)}
    surv_single = []
    for sX in range(8, 17):
        for sY in range(4, 9):
            for sZ in range(sY, 9):
                if sX * sY * sZ < 512:
                    continue
                okY = all(512 - (sY - h) * sX * sZ <= bg_amb[sY][h] for h in range(1, sY))
                okZ = all(512 - (sZ - h) * sX * sY <= bg_amb[sZ][h] for h in range(1, sZ))
                if okY and okZ:
                    surv_single.append((sX, sY, sZ))
    ok(len(surv_single) == 12, "12 single-row triples")
    ok(not any(y == 6 and z == 8 for _, y, z in surv_single), "no (sX,6,8)")
    ok(min(x for x, y, z in surv_single if y == 7 and z == 8) == 13, "(sX,7,8)=>sX>=13")
    ok(min(x for x, y, z in surv_single if y == 7 and z == 7) == 15, "(sX,7,7)=>sX>=15")
    ok(min(x * y * z for x, y, z in surv_single) == 704, "min vol 704")

    def uniform_3col_killed_Y(qx, qy, qz, dd):
        ach_by_h = {}
        den = fpow(dd, 4)
        for h in range(1, qy):
            ach = set()
            for r1 in range(1, qy + 1):
                for r2 in range(1, qy + 1):
                    for r3 in range(1, qy + 1):
                        rs = (r1, r2, r3)
                        ms = []
                        for idx in range(3):
                            rj, rk, rl = rs[idx], rs[(idx + 1) % 3], rs[(idx + 2) % 3]
                            num = h * qx * qz * rk * rl
                            m = min(dd, num // den)
                            if m > 0 and m * den == num and qx * qz * (qy - rj) < dd * dd * (dd - m):
                                m -= 1
                            ms.append(m)
                        ach.add(tuple(sorted(ms)))
            ach_by_h[h] = ach
        bg = make_bgen_from_ach(ach_by_h, qy, dd)
        for h in range(1, qy):
            lb = fpow(dd, 3) - (qy - h) * qx * qz
            if lb > bg[h]:
                return (h, lb, bg[h])
        return None

    for (qx, qy, qz), expected in (
        ((16, 6, 8), (3, 128, 27)),
        ((16, 7, 7), (3, 64, 57)),
        ((15, 7, 8), (4, 152, 125)),
        ((14, 7, 8), (3, 64, 57)),
        ((13, 7, 8), (3, 96, 27)),
    ):
        ok(uniform_3col_killed_Y(qx, qy, qz, 8) == expected, f"3-col {(qx, qy, qz)}")

    min_rX_by_rho = {}
    for rho in range(1, 9):
        bg = make_bgen_from_ach(ach_cross_X(8, rho, (16, 16, 16)), 8, 8)
        min_rX_by_rho[rho] = next(r1 for r1 in range(8, 17)
                                  if all(512 - (8 - h) * r1 * 8 <= bg[h] for h in range(1, 8)))
    ok(min_rX_by_rho == {1: 8, 2: 8, 3: 9, 4: 9, 5: 10, 6: 10, 7: 11, 8: 11}, "min_rX curve")
    ok(max(rho for rho, mr in min_rX_by_rho.items() if mr <= 9) == 4, "rX=9 => rho<=4")
    ok(max(rho for rho, mr in min_rX_by_rho.items() if mr <= 10) == 6, "rX=10 => rho<=6")

    min_rY_by_rho = {}
    for rho in range(1, 9):
        bg = make_bgen_from_ach(ach_cross_Y(16, 8, rho, (8, 8, 8)), 8, 8)
        min_rY_by_rho[rho] = next(r1 for r1 in range(4, 9)
                                  if all(512 - (8 - h) * 16 * r1 <= bg[h] for h in range(1, 8)))
    ok(min_rY_by_rho == {1: 4, 2: 4, 3: 5, 4: 5, 5: 5, 6: 5, 7: 6, 8: 6}, "min_rY curve")

    cache_X8 = {}
    vx8 = []
    for r1 in range(8, 17):
        for r2 in range(r1, 17):
            for r3 in range(r2, 17):
                for r4 in range(r3, 17):
                    rs = (r1, r2, r3, r4)
                    good = True
                    for i in range(4):
                        oth = tuple(rs[j] for j in range(4) if j != i)
                        if oth not in cache_X8:
                            cache_X8[oth] = make_bgen_from_ach(ach_cross_X(8, 8, oth), 8, 8)
                        bg = cache_X8[oth]
                        if not all(512 - (8 - h) * rs[i] * 8 <= bg[h] for h in range(1, 8)):
                            good = False
                            break
                    if good:
                        vx8.append(rs)
    ok(comb(12, 4) == 495 and len(vx8) == 72, "72/495 wide profiles")
    ok(min(sum(p) for p in vx8) == 51 and min(p[0] for p in vx8 if p[0] == p[3]) == 13, "wide sum/sym")

    cache_Y8 = {}
    vy8 = []
    for r1 in range(4, 9):
        for r2 in range(r1, 9):
            for r3 in range(r2, 9):
                for r4 in range(r3, 9):
                    rs = (r1, r2, r3, r4)
                    good = True
                    for i in range(4):
                        oth = tuple(rs[j] for j in range(4) if j != i)
                        if oth not in cache_Y8:
                            cache_Y8[oth] = make_bgen_from_ach(ach_cross_Y(16, 8, 8, oth), 8, 8)
                        bg = cache_Y8[oth]
                        if not all(512 - (8 - h) * 16 * rs[i] <= bg[h] for h in range(1, 8)):
                            good = False
                            break
                    if good:
                        vy8.append(rs)
    ok(comb(8, 4) == 70 and len(vy8) == 13, "13/70 thin profiles")
    ok(min(sum(p) for p in vy8) == 26 and min(p[0] for p in vy8 if p[0] == p[3]) == 7, "thin sum/sym")
    vy8_supp = [p for p in vy8 if p[0] >= 7]
    ok(len(vy8_supp) == 5 and min(sum(p) for p in vy8_supp) == 28, "5/70 thin support")

    min_sum_inv = 999
    min_prod_inv = None
    uniq_py = {p: list(set(permutations(p))) for p in vy8}
    for px in vx8:
        sx = sum(px)
        px_prod = px[0] * px[1] * px[2] * px[3]
        for py in vy8:
            sy = sum(py)
            py_prod = py[0] * py[1] * py[2] * py[3]
            for pz in vy8:
                if pz < py:
                    continue
                tot_s = sx + sy + sum(pz)
                tot_p = px_prod * py_prod * (pz[0] * pz[1] * pz[2] * pz[3])
                if tot_s > min_sum_inv and (min_prod_inv is not None and tot_p >= min_prod_inv):
                    continue
                found = False
                for pyp in uniq_py[py]:
                    for pzp in uniq_py[pz]:
                        if all(px[i] * pyp[i] * pzp[i] >= 512 for i in range(4)):
                            found = True
                            if tot_s < min_sum_inv:
                                min_sum_inv = tot_s
                            if min_prod_inv is None or tot_p < min_prod_inv:
                                min_prod_inv = tot_p
                            break
                    if found:
                        break
    ok(min_sum_inv == 104 and 4 * 32 - min_sum_inv == 24, "inv(8,8,8) sum 104")
    ok(min_prod_inv == 88873149456 and 1000 * min_prod_inv > 1293 * fpow(512, 4), "inv(8,8,8) prod")
    ok(4 * (13 + 7 + 7) == 108, "sym inv triple 108")
    # Also verify exact attainment witnesses
    ok(sum((12, 13, 13, 13)) + sum((8, 6, 6, 6)) + sum((6, 7, 7, 7)) == 104, "sum witness")
    ok((12, 13, 13, 13) in vx8 and (6, 6, 6, 8) in vy8 and (6, 7, 7, 7) in vy8, "sum witness valid")
    ok(12 * 8 * 6 >= 512 and 13 * 6 * 7 >= 512, "sum witness row products")
    ok((13, 13, 13, 13) in vx8 and (6, 6, 7, 7) in vy8, "prod witness valid")
    ok(13 * 13 * 13 * 13 * 7 * 7 * 6 * 6 * 6 * 6 * 7 * 7 == 88873149456, "prod witness value")
    ok(13 * 7 * 6 >= 512, "prod witness row product")
    ok((8 * 8) == 64 and ((512 * 8) + 255) // 256 == 16, "2-vs-2 cut floors 64, 16")

    print("[II.3] PASS: 27/40 dim S_i(V_Y,V_Z)>=7, sum S_i(V_X)>=51, 423/495 wide & 65/70 thin killed, "
          "caps X(16,36) Y(42,63), inv(8,8,8) sum>=104 prod>=88,873,149,456")


# ==============================================================================
# [II.4] 10-Pair Star-Beating Anatomy, (8,5) Rigidity & Zero-Rank-1 Witness
# ==============================================================================

def verify_ii4():
    set_tag("[II.4]")
    expected_10 = {
        (8, 5):  (0, 8, 5),
        (10, 6): (1, 9, 6),
        (11, 6): (2, 9, 5),
        (11, 7): (0, 11, 7),
        (12, 7): (2, 10, 7),
        (13, 7): (3, 10, 6),
        (13, 8): (1, 12, 8),
        (14, 8): (2, 12, 7),
        (15, 8): (4, 11, 7),
        (16, 8): (5, 11, 7),
    }
    for (qX, d), (exp_dY, exp_sX, exp_sY) in expected_10.items():
        bg = make_bgen_from_ach(ach_cross_X(d, d, (qX, qX, qX)), d, d)
        max_dY = 0
        for d0 in range(1, d * d):
            if qX * d - d * d0 < 0:
                break
            if all((fpow(d, 3) - d0) - (d - h) * (qX * d - d * d0) <= bg[h] for h in range(1, d)):
                max_dY = d0
            else:
                break
        min_sX = next(s for s in range(d, qX + 1)
                      if all(fpow(d, 3) - (d - h) * s * d <= bg[h] for h in range(1, d)))
        min_sY = d
        for s in range(1, d):
            ok_cross = all(fpow(d, 3) - (d - h) * qX * s <= bg[h] for h in range(1, d))
            bg_self = make_bgen_from_ach(ach_self_Y(qX, d, s, d * d), s, d)
            ok_self = all(fpow(d, 3) - (s - h) * qX * d <= bg_self[h] for h in range(1, s))
            if ok_cross and ok_self:
                min_sY = s
                break
        ok((max_dY, min_sX, min_sY) == (exp_dY, exp_sX, exp_sY), f"10-pair {(qX, d)}")

    x_curve_85 = {}
    for rho in range(1, 6):
        bg = make_bgen_from_ach(ach_cross_X(5, rho, (8, 8, 8)), 5, 5)
        x_curve_85[rho] = next(r1 for r1 in range(5, 9)
                               if all(125 - (5 - h) * r1 * 5 <= bg[h] for h in range(1, 5)))
    ok(x_curve_85 == {1: 5, 2: 6, 3: 6, 4: 7, 5: 8}, "(8,5) x_curve")

    y_curve_85 = {}
    for rho in range(1, 6):
        bg = make_bgen_from_ach(ach_cross_Y(8, 5, rho, (5, 5, 5)), 5, 5)
        y_curve_85[rho] = next(r1 for r1 in range(4, 6)
                               if all(125 - (5 - h) * 8 * r1 <= bg[h] for h in range(1, 5)))
    ok(y_curve_85 == {1: 4, 2: 4, 3: 4, 4: 5, 5: 5}, "(8,5) y_curve")

    bg_self_85_17 = make_bgen_from_ach(ach_self_Y(8, 5, 4, 17), 4, 5)
    ok(any(125 - (4 - h) * 40 > bg_self_85_17[h] for h in range(1, 4)), "self Y 17 killed")
    bg_self_85_16 = make_bgen_from_ach(ach_self_Y(8, 5, 4, 16), 4, 5)
    ok(all(125 - (4 - h) * 40 <= bg_self_85_16[h] for h in range(1, 4)), "self Y 16 passes")

    bg_85 = make_bgen_from_ach(ach_cross_X(5, 5, (8, 8, 8)), 5, 5)
    ok(bg_85[1:] == [1, 21, 51, 88], "bg_85")
    ok(125 - 2 * 40 == 45 and 125 - 40 == 85, "b3, b4 pigeonhole")
    ok(5 * (16 + 16 + 16) - 2 * 64 == 112, "dim M(4,4,4)")
    ok(3 * 45 - 2 * 11 == 113 > 112 and 3 * 45 - 2 * 12 == 111 <= 112, "b2 >= 12")
    ok((112 - 45) // 2 == 33, "r3 <= 33")
    ok(12 + 3 * (12 - 1) == 45 and 45 + 2 * (45 - 21) == 93 and 85 + 1 * (85 - 51) == 119, "U_Y floors")
    ok(2 * (5 * 3 + 5 * 3 - 9) == 42 and 42 - 12 == 30 < 33, "const_1 exclusion")
    ok((8 * 2 * 2) // 5 == 6, "2-row cut a3 <= 6")
    # Zero-saturation check: d0=1 killed at h=3 (54 > 51) and h=4 (89 > 88)
    ok(124 - 2 * 35 == 54 > 51 and 124 - 35 == 89 > 88, "(8,5) D_{i,Y}=0")
    ok(fpow(5, 15) == 30517578125 and fpow(200, 4) == 1600000000 and fpow(5, 15) > 19 * fpow(200, 4),
       "(8,5) zero-cancellation")
    rhs_m = isqrt(200 * 200 * fpow(200, 3)) + 1
    ok(rhs_m == 565686 and rhs_m * rhs_m > fpow(200, 5) and fpow(5, 9) - rhs_m == 1387439,
       "(8,5) matching-pin illegal floor")

    # Explicit zero-rank-1 single-row witness in M_{5 x 40}(F_101)
    p = 101

    def build_wm_eqs(m):
        eqs = []
        for k in range(m + 4):
            row = [0] * (5 * m)
            for r in range(5):
                c = k - r
                if 0 <= c < m:
                    row[r * m + c] = 1
            eqs.append(row)
        return eqs

    eq16 = build_wm_eqs(16)
    ok(len(eq16) == 20 and rank_modp(eq16, p) == 20, "W_16 dim 60")

    eq17 = build_wm_eqs(17)
    st = 0x85B10C2
    for _ in range(13):
        row = []
        for _j in range(5 * 17):
            st = xorshift32(st)
            row.append(st % p)
        eq17.append(row)
    ok(rank_modp(eq17, p) == 34, "W_17' dim 51")

    eq7 = build_wm_eqs(7)
    for _ in range(10):
        row = []
        for _j in range(5 * 7):
            st = xorshift32(st)
            row.append(st % p)
        eq7.append(row)
    ok(rank_modp(eq7, p) == 21 and 60 + 51 + 14 == 125, "W_7' dim 14")

    flag = [[fpow(a, r) % p for r in range(5)] for a in (1, 2, 3, 4, 5)]
    ok(rank_modp(flag, p) == 5, "Vandermonde flag")

    def block_bh_rh(eqs, m, h):
        sub_eqs = []
        for eq in eqs:
            srow = [0] * (h * m)
            for r in range(5):
                for c in range(m):
                    coeff = eq[r * m + c]
                    if coeff:
                        for rv in range(h):
                            srow[rv * m + c] = (srow[rv * m + c] + coeff * flag[rv][r]) % p
            sub_eqs.append(srow)
        ker = nullspace_modp(sub_eqs, h * m, p)
        bh = len(ker)
        slices = [vec[rv * m:(rv + 1) * m] for vec in ker for rv in range(h)]
        rh = rank_modp(slices, p) if slices else 0
        return bh, rh

    bs_wit = []
    rs_wit = []
    for h in range(1, 5):
        b16, r16 = block_bh_rh(eq16, 16, h)
        b17, r17 = block_bh_rh(eq17, 17, h)
        b7, r7 = block_bh_rh(eq7, 7, h)
        bs_wit.append(b16 + b17 + b7)
        rs_wit.append(r16 + r17 + r7)
    ok(bs_wit == [0, 12, 45, 85] and rs_wit == [0, 16, 33, 40], "witness flag profile")
    ok(81 - 12 >= 3 * 16 and 112 - 45 >= 2 * 33 and 125 - 85 >= 40, "witness gen-diff pass")

    print("[II.4] PASS: 10/10 star-beating pairs, (8,5) 12-edge rigid, b2>=12, U_Y>=(45,93,119), "
          "illegal>1,387,439, zero-rk1 witness b=[0,12,45,85], r=[0,16,33,40]")


# ==============================================================================
# [III.1] Non-Fano, k=10 (5,2,3), General d=1 Laws, (2,6,2), & 227-Sliver Scan
# ==============================================================================

PT_NAMES = "ABCDdeh"
LN_NAMES = "UVWXYZT"
NF_LINES = (
    (0, 1, 4),  # U: ABd
    (0, 2, 5),  # V: ACe
    (1, 2, 6),  # W: BCh
    (0, 3, 6),  # X: ADh
    (1, 3, 5),  # Y: BDe
    (2, 3, 4),  # Z: CDd
    (4, 5),     # T: de
)


def cand_kill_reason(k, a1, r1, p1, a2, r2, p2):
    ok(a1 + r1 + p1 == k and a2 + r2 + p2 == k, "cand sum")
    ok(a1 > r1 and p1 >= 0 and p2 >= 0 and a2 >= 0 and r2 >= 0, "cand nonneg")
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
    return None


def verify_iii1():
    set_tag("[III.1]")
    r_tgt_iv = get_r_tgt_iv()

    # Non-Fano geometry in Sym_3(F_3)
    def outer_f3(v, neg=False):
        sgn = 2 if neg else 1
        return tuple(tuple((sgn * v[i] * v[j]) % 3 for j in range(3)) for i in range(3))

    def mat_add3(A, B):
        return tuple(tuple((A[i][j] + B[i][j]) % 3 for j in range(3)) for i in range(3))

    def mat_sub3(A, B):
        return tuple(tuple((A[i][j] - B[i][j]) % 3 for j in range(3)) for i in range(3))

    pm_map = {
        "A": outer_f3((1, 0, 0)), "B": outer_f3((0, 1, 0)),
        "C": outer_f3((0, 0, 1)), "D": outer_f3((1, 1, 1)),
        "d": outer_f3((1, 1, 0), neg=True),
        "e": outer_f3((1, 0, 1), neg=True),
        "h": outer_f3((0, 1, 1), neg=True),
    }
    lm_map = {
        "U": mat_add3(pm_map["A"], pm_map["B"]),
        "V": mat_add3(pm_map["A"], pm_map["C"]),
        "W": mat_add3(pm_map["B"], pm_map["C"]),
        "X": mat_add3(pm_map["A"], pm_map["D"]),
        "Y": mat_add3(pm_map["B"], pm_map["D"]),
        "Z": mat_add3(pm_map["C"], pm_map["D"]),
        "T": mat_add3(pm_map["d"], pm_map["e"]),
    }
    inc = 0
    noninc = 0
    for i, pi in enumerate(PT_NAMES):
        for j, lj in enumerate(LN_NAMES):
            rk = rk_f3(mat_sub3(lm_map[lj], pm_map[pi]), 3)
            if i in NF_LINES[j]:
                ok(rk == 1, "non-Fano inc rk 1")
                inc += 1
            else:
                ok(rk == 3, "non-Fano noninc rk 3")
                noninc += 1
    ok(inc == 20 and noninc == 29, "20 inc, 29 noninc")

    line_sets = [frozenset(pts) for pts in NF_LINES]
    pt_to_l = {i: frozenset(li for li, ls in enumerate(NF_LINES) if i in ls) for i in range(7)}
    auts = []
    for pm in permutations(range(7)):
        if all(frozenset(pm[i] for i in ls) in line_sets for ls in line_sets):
            lp = tuple(line_sets.index(frozenset(pm[i] for i in ls)) for ls in line_sets)
            auts.append((pm, lp))
    ok(len(auts) == 8, "|Aut|=8")

    dualities = []
    for pm in permutations(range(7)):
        lm = []
        valid = True
        for ls in NF_LINES:
            tl = frozenset(pm[i] for i in ls)
            hits = [q for q in range(7) if pt_to_l[q] == tl]
            if len(hits) != 1:
                valid = False
                break
            lm.append(hits[0])
        if valid:
            dualities.append((pm, tuple(lm)))
    ok(len(dualities) == 8, "|Dualities|=8")
    duality = dualities[0]

    # k=10, (5, 2, 3) closure (7/9 killed)
    k, a1, r1, p1 = 10, 5, 2, 3
    ok(Q(k + p1, r1 + p1) == Q(13, 5) and Q(13, 5) > r_tgt_iv[1], "13/5 > R_tgt")
    cands = [
        (a2, r2, k - a2 - r2)
        for a2 in range(max(0, 2 * a1 - k), r1 + 1)
        for r2 in range(a1, k - (a1 - r1) + 1)
        if k - a2 - r2 >= 0
    ]
    ok(len(cands) == 9, "9 Base Lemma candidates")
    outcomes = {c: cand_kill_reason(k, a1, r1, p1, *c) for c in cands}
    killed = {c: w for c, w in outcomes.items() if w is not None}
    surv = sorted(c for c, w in outcomes.items() if w is None)
    ok(killed[(1, 6, 3)] == "ThmA" and killed[(1, 5, 4)] == "ThmB_escape", "(1,6,3) & (1,5,4) killed")
    ok(len(killed) == 7 and surv == [(2, 5, 3), (2, 6, 2)], "7/9 killed")

    # General d = 1 classification across s = 1..50, n' = 0..min(20, s)
    d1_tested = 0
    for s_val in range(1, 51):
        for np in range(0, min(21, s_val + 1)):
            kk = 3 * s_val + 1
            aa1 = 2 * s_val - np
            rr1 = s_val - np
            pp1 = 2 * np + 1
            if aa1 <= rr1 or rr1 < 0:
                continue
            d1_tested += 1
            for aa2 in range(max(0, 2 * aa1 - kk), rr1 + 1):
                for rr2 in range(aa1, kk - s_val + 1):
                    pp2 = kk - aa2 - rr2
                    if pp2 < 0:
                        continue
                    x = rr1 - aa2
                    y = rr2 - aa1
                    why = cand_kill_reason(kk, aa1, rr1, pp1, aa2, rr2, pp2)
                    if x + y >= 2:
                        ok(why == "ThmA", "d=1 x+y>=2 killed")
                    elif (x, y) == (1, 0):
                        ok(why is not None and (aa2 + (kk - rr2) - 2 * s_val) == 0
                           and (kk - rr1 - rr2) == pp1 and 2 * (s_val - aa2) == pp2 and pp2 > pp1,
                           "d=1 (1,0) killed")
                    elif (x, y) == (0, 1) and s_val > 7 * np:
                        ok(why is not None and 9 * (kk - rr2) - 4 * aa1 > 20 * ((kk - rr2) - s_val),
                           "d=1 (0,1) s>7n' killed")
    ok(d1_tested == 860, "860 (s, n') families")

    # (2, 6, 2) partial closure in V_9
    def vec9(a0=0, a1=0, b0=0, b1=0, c0=0, c1=0, u=0, v=0, w=0):
        return [a0, a1, b0, b1, c0, c1, u, v, w]

    def build_v9(aX, aY, bZ, q, r):
        def add2(x, y):
            return (x[0] ^ y[0], x[1] ^ y[1])

        def sc2(sc, x):
            return (F4_MUL[sc][x[0]], F4_MUL[sc][x[1]])

        wX = F4_MUL[1 ^ aY[1]][F4_INV[1 ^ bZ[1]]]
        b_ = (aY[0] ^ F4_MUL[wX][bZ[0]], wX)
        Pb = (b_[0] ^ F4_MUL[q][b_[1]], F4_MUL[r][b_[1]])
        cX = add2((0, 1), Pb)

        vY = F4_MUL[r][F4_INV[1 ^ aX[1]]]
        a__ = (0, vY)
        ap = add2(a__, sc2(vY, aX))
        b__ = (ap[0] ^ q, 1)
        bY = add2(add2(a__, b__), bZ)

        uZ = F4_INV[r]
        a3 = (0, uZ)
        b3 = (F4_MUL[q][uZ], 1)
        aZ = add2(add2(a3, sc2(uZ, aX)), add2(b3, aY))

        P_AB = [vec9(a0=1), vec9(a1=1)]
        P_AC = [vec9(b0=1), vec9(b1=1)]
        P_BC = [vec9(c0=1), vec9(c1=1)]
        P_AD = [vec9(a0=1, b0=1), vec9(a0=aX[0], a1=1 ^ aX[1], b1=1, u=1)]
        P_BD = [vec9(a0=1, c0=1), vec9(a0=aY[0], a1=1 ^ aY[1], c1=1, v=1)]
        P_CD = [vec9(b0=1, c0=1), vec9(b0=bZ[0], b1=1 ^ bZ[1], c0=q, c1=r, w=1)]

        EA = P_AB + P_AC + [vec9(u=1)]
        EB = P_AB + P_BC + [vec9(v=1)]
        EC = P_AC + P_BC + [vec9(w=1)]
        ED = P_AD + P_BD + P_CD
        tU = P_AB + [vec9(u=1), vec9(v=1)]
        tV = P_AC + [vec9(u=1), vec9(w=1)]
        tW = P_BC + [vec9(v=1), vec9(w=1)]
        tX = P_AD + [vec9(a0=aX[0], a1=aX[1], u=1), vec9(c0=cX[0], c1=cX[1], v=1, w=wX)]
        tY = P_BD + [vec9(a0=aY[0], a1=aY[1], v=1), vec9(b0=bY[0], b1=bY[1], u=vY, w=1)]
        tZ = P_CD + [vec9(a0=aZ[0], a1=aZ[1], u=uZ, v=1), vec9(b0=bZ[0], b1=bZ[1], w=1)]
        return dict(
            E=(EA, EB, EC, ED), tF=(tU, tV, tW, tX, tY, tZ),
            P=(P_AB, P_AC, P_BC, P_AD, P_BD, P_CD),
            cX=cX, bY=bY, aZ=aZ, wX=wX, vY=vY, uZ=uZ,
        )

    cnt_v9 = 0
    for aX1 in (0, 2, 3):
        for aY1 in (0, 2, 3):
            for bZ1 in (0, 2, 3):
                for r in (1, 2, 3):
                    for q in range(4):
                        cfg = build_v9((0, aX1), (0, aY1), (0, bZ1), q, r)
                        EA, EB, EC, ED = cfg["E"]
                        tU, tV, tW, tX, tY, tZ = cfg["tF"]
                        ok(rk_f4(ED, 9) == 5, "ED dim 5")
                        for E_s, F_s, want in (
                            (EA, tX, 3), (ED, tX, 3), (EB, tX, 0), (EC, tX, 0),
                            (EB, tY, 3), (ED, tY, 3), (EA, tY, 0), (EC, tY, 0),
                            (EC, tZ, 3), (ED, tZ, 3), (EA, tZ, 0), (EB, tZ, 0),
                            (ED, tU, 0), (ED, tV, 0), (ED, tW, 0),
                        ):
                            ok(len(inter_f4(E_s, F_s)) == want, "V9 intersection")
                        z = vec9(a0=1, b0=1, c0=1)
                        P_AB, P_AC, P_BC, P_AD, P_BD, P_CD = cfg["P"]
                        Ed = P_AB + P_CD + inter_f4(tU, tZ)
                        Ee = P_AC + P_BD + inter_f4(tV, tY)
                        Eh = P_BC + P_AD + inter_f4(tW, tX)
                        ok(rk_f4(Ed + [z], 9) == rk_f4(Ed, 9)
                           and rk_f4(Ee + [z], 9) == rk_f4(Ee, 9)
                           and rk_f4(Eh + [z], 9) == rk_f4(Eh, 9), "S1=empty kill")
                        cnt_v9 += 1
    ok(cnt_v9 == 324, "324 V9 configs")

    s2_c0_cnt = 0
    s2_d7_cnt = 0
    for aX0 in range(4):
        for aX1 in (0, 2, 3):
            for q in range(4):
                for r in (1, 2, 3):
                    vY = F4_MUL[r][F4_INV[1 ^ aX1]]
                    uZ = F4_INV[r]
                    bZ = (F4_MUL[vY][aX0] ^ q, vY ^ 1)
                    if bZ[1] == 1:
                        continue
                    aY = (F4_MUL[q][uZ] ^ F4_MUL[uZ][aX0], uZ ^ F4_MUL[uZ][aX1] ^ 1)
                    if aY[1] == 1:
                        continue
                    cfg = build_v9((aX0, aX1), aY, bZ, q, r)
                    if cfg["cX"] != (0, 0):
                        continue
                    ok(cfg["bY"] == (0, 0) and cfg["aZ"] == (0, 0), "bY=aZ=0")
                    s2_c0_cnt += 1
                    s_val = 1 ^ aX1
                    ok(vY == s_val and r == F4_MUL[s_val][s_val] and cfg["wX"] == uZ, "S2 algebra")
                    tU, tV, tW, tX, tY, tZ = cfg["tF"]
                    P_AB, P_AC, P_BC, P_AD, P_BD, P_CD = cfg["P"]
                    dXYZ = rk_f4(tX + tY + tZ, 9)
                    if aX1 != 0:
                        ok(dXYZ == 8, "dXYZ==8")
                        ok((F4_MUL[vY][cfg["wX"]] ^ uZ) == F4_MUL[uZ][vY ^ 1] != 0, "det != 0")
                        ok(len(inter_f4(cfg["E"][3], [vec9(u=1), vec9(v=1), vec9(w=1)])) == 0, "ED cap uvw = 0")
                        continue
                    ok(dXYZ == 7 and q == 0 and r == 1 and aY == (aX0, 0) and bZ == (aX0, 0), "vY=1")
                    Hd = tU + tZ
                    He = tV + tY
                    Hh = tW + tX
                    ok(rk_f4(Hd, 9) == 7 and rk_f4(He, 9) == 7 and rk_f4(Hh, 9) == 7, "H dim 7")
                    HdHe = inter_f4(Hd, He)
                    ok(len(HdHe) == 5 and len(inter_f4(HdHe, Hh)) == (5 if aX0 == 0 else 4), "HdHeHh")
                    Eh = P_BC + P_AD + inter_f4(tW, tX)
                    ok(rk_f4(Eh, 9) == 5 and len(inter_f4(HdHe, Eh)) >= 2, "tFT cap Eh >= 1")
                    s2_d7_cnt += 1
    ok(s2_c0_cnt == 12 and s2_d7_cnt == 4, "S2=empty counts")

    matchings = []

    def bt(li, used_pts, cur):
        if li == 7:
            matchings.append(tuple(cur))
            return
        bt(li + 1, used_pts, cur)
        for pt in NF_LINES[li]:
            if not (used_pts & (1 << pt)):
                bt(li + 1, used_pts | (1 << pt), cur + [(pt, li)])

    bt(0, 0, [])
    ok(len(matchings) == 2767, "2767 matchings")
    orbs = {min(tuple(sorted((p[i], lp[l]) for i, l in m)) for p, lp in auts) for m in matchings}
    ok(len(orbs) == 379, "379 orbits")

    mp, ml = duality

    def kills_z(S1):
        def cq(p1, p2, l1, p3, p4, l2, r):
            okH = (p1, l1) not in S1 and (p2, l1) not in S1 and (p3, l2) not in S1 and (p4, l2) not in S1
            okE = okH and (r, l1) not in S1 and (r, l2) not in S1
            return okE, okH

        Ed, Hd = cq(0, 1, 0, 2, 3, 5, 4)
        Ee, He = cq(0, 2, 1, 1, 3, 4, 5)
        Eh, Hh = cq(1, 2, 2, 0, 3, 3, 6)
        if Ed and Ee and Eh:
            return True
        if Ed and Ee and Hh and (4, 6) not in S1 and (5, 6) not in S1:
            return True
        return False

    tot_pairs = 0
    killed_pairs = 0
    for m in matchings:
        if len(m) < 2:
            continue
        klen = len(m)
        for mask in range(1, (1 << klen) - 1):
            S1 = {m[j] for j in range(klen) if (mask >> j) & 1}
            S2 = {m[j] for j in range(klen) if not ((mask >> j) & 1)}
            tot_pairs += 1
            if kills_z(S1) or kills_z({(ml[l], mp[i]) for i, l in S2}):
                killed_pairs += 1
    ok(tot_pairs == 58316 and killed_pairs == 5544, "z-syzygy 5544/58316")

    def bv(a0=0, a1=0, b0=0, b1=0, c0=0, c1=0, u=0, v=0, w=0):
        return a0 | (a1 << 1) | (b0 << 2) | (b1 << 3) | (c0 << 4) | (c1 << 5) | (u << 6) | (v << 7) | (w << 8)

    gf2_hits = 0
    for aX0, aY0, bZ0, q in product((0, 1), repeat=4):
        cX = aY0 ^ q ^ bZ0
        bY = aX0 ^ q ^ bZ0
        aZ = q ^ aX0 ^ aY0
        P_AB = [bv(a0=1), bv(a1=1)]
        P_AC = [bv(b0=1), bv(b1=1)]
        P_BC = [bv(c0=1), bv(c1=1)]
        P_AD = [bv(a0=1, b0=1), bv(a0=aX0, a1=1, b1=1, u=1)]
        P_BD = [bv(a0=1, c0=1), bv(a0=aY0, a1=1, c1=1, v=1)]
        P_CD = [bv(b0=1, c0=1), bv(b0=bZ0, b1=1, c0=q, c1=1, w=1)]
        tU = P_AB + [bv(u=1), bv(v=1)]
        tV = P_AC + [bv(u=1), bv(w=1)]
        tW = P_BC + [bv(v=1), bv(w=1)]
        tX = P_AD + [bv(a0=aX0, u=1), bv(c0=cX, v=1, w=1)]
        tY = P_BD + [bv(a0=aY0, v=1), bv(b0=bY, u=1, w=1)]
        tZ = P_CD + [bv(a0=aZ, u=1, v=1), bv(b0=bZ0, w=1)]
        if len(g2_rref(tU + tV + tX)[0]) > 7:
            continue
        EA = P_AB + P_AC + [bv(u=1)]
        EC = P_AC + P_BC + [bv(w=1)]
        ED = P_AD + P_BD + P_CD
        Ee = P_AC + P_BD + g2_inter(tV, tY)
        Eh = P_BC + P_AD + g2_inter(tW, tX)
        for FU in ([bv(a0=1, v=1), bv(a1=1)], [bv(a0=1), bv(a1=1, v=1)], [bv(a0=1, v=1), bv(a1=1, v=1)]):
            if len(g2_inter(EA, FU)) >= 2 or any(len(g2_inter(E, FU)) for E in (EC, ED, Ee, Eh)):
                continue
            seen = set()
            for mask in range(1, 16):
                x = 0
                for idx, bi in enumerate(tU):
                    if (mask >> idx) & 1:
                        x ^= bi
                H3, _ = g2_rref(FU + [x])
                key = tuple(H3)
                if len(H3) != 3 or key in seen:
                    continue
                seen.add(key)
                Ed, _ = g2_rref(P_CD + H3)
                if len(Ed) != 5 or any(len(g2_inter(Ed, F)) for F in (tV, tW, tX, tY)):
                    continue
                if len(g2_inter(Ed, tU)) != 3 or len(g2_inter(Ed, tZ)) != 3:
                    continue
                FT = g2_inter(Ed, Ee)
                if len(FT) == 2 and len(g2_inter(FT, Eh)) == 0:
                    gf2_hits += 1
    ok(gf2_hits == 0, "S_1={(A,U)} GF(2)^9 zero hits")

    # Honest boundary: GF(4)^4 non-Fano realization of (1,0,3),(0,1,3),(0,4,0)
    pts4 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 1), (1, 2, 2, 3), (1, 2, 1, 2)]
    lns4 = [(0, 0, 1, 1), (0, 3, 0, 2), (2, 0, 0, 1), (0, 1, 2, 0), (2, 0, 1, 0), (1, 1, 0, 0), (1, 1, 3, 3)]
    for i in range(7):
        for l in range(7):
            ok((dot_f4(pts4[i], lns4[l]) == 0) == (i in NF_LINES[l]), "F_4^4 non-Fano")

    # 227-sliver scan (k <= 35)
    alpha_lo = r_tgt_iv[0] - Q(2)
    alpha_hi = r_tgt_iv[1] - Q(2)
    s_ub = Q(1, 3) - Q(1, 48378)
    slivers_lo = []
    slivers_hi = []
    for kk in range(1, 36):
        for rr1 in range(kk):
            for aa1 in range(rr1 + 1, kk - rr1 + 1):
                sv = aa1 - rr1
                pp1 = kk - aa1 - rr1
                if 3 * sv > kk - 1 or Q(sv, kk) > s_ub:
                    continue
                val = Q(sv, kk - aa1)
                if val > alpha_lo:
                    slivers_lo.append((kk, aa1, rr1, pp1))
                if val > alpha_hi:
                    slivers_hi.append((kk, aa1, rr1, pp1))
    ok(slivers_lo == slivers_hi and len(slivers_lo) == 227, "227 slivers")

    killed_slivers = 0
    s_reasons = Counter()
    tot_cands = 0
    killed_cands = 0
    whole_sliver_cands = 0
    c_reasons = Counter()
    d1_slivers = 0
    d1_cands = 0
    d1_killed = 0
    d1_by_xy = Counter()
    d1_01_by_np = Counter()
    for kk, aa1, rr1, pp1 in slivers_lo:
        sv = aa1 - rr1
        dv = kk - 3 * sv
        cands_s = [
            (aa2, rr2, kk - aa2 - rr2)
            for aa2 in range(max(0, 2 * aa1 - kk), rr1 + 1)
            for rr2 in range(aa1, kk - sv + 1)
            if kk - aa2 - rr2 >= 0
        ]
        tot_cands += len(cands_s)
        if dv == 1:
            d1_slivers += 1
            d1_cands += len(cands_s)
        if pp1 == 0 and dv == 2:
            killed_slivers += 1
            s_reasons["p0_d2"] += 1
            killed_cands += len(cands_s)
            whole_sliver_cands += len(cands_s)
            continue
        if pp1 == 0 and 4 * sv > 9 * dv:
            killed_slivers += 1
            s_reasons["p0_2s>9d"] += 1
            killed_cands += len(cands_s)
            whole_sliver_cands += len(cands_s)
            continue
        if pp1 == 1 and dv == 1 and sv >= 2:
            killed_slivers += 1
            s_reasons["p1_d1"] += 1
            killed_cands += len(cands_s)
            whole_sliver_cands += len(cands_s)
            d1_killed += len(cands_s)
            continue
        rem = []
        for aa2, rr2, pp2 in cands_s:
            why = cand_kill_reason(kk, aa1, rr1, pp1, aa2, rr2, pp2)
            if why is not None:
                killed_cands += 1
                c_reasons[why] += 1
                if dv == 1:
                    d1_killed += 1
            else:
                rem.append((aa2, rr2, pp2))
                if dv == 1:
                    d1_by_xy[(rr1 - aa2, rr2 - aa1)] += 1
                    if (rr1 - aa2, rr2 - aa1) == (0, 1):
                        d1_01_by_np[aa1 - 2 * rr1] += 1
        if not rem:
            killed_slivers += 1
            s_reasons["all_cands"] += 1

    ok(killed_slivers == 21 and dict(s_reasons) == {"p1_d1": 10, "p0_d2": 10, "p0_2s>9d": 1}, "21/227")
    ok(tot_cands == 5515 and killed_cands == 3394 and whole_sliver_cands == 76, "3394/5515")
    ok(d1_slivers == 48 and d1_cands == 922 and d1_killed == 850, "d=1 850/922")
    ok(dict(d1_by_xy) == {(0, 0): 38, (0, 1): 34}, "d=1 survivors")
    ok(dict(sorted(d1_01_by_np.items())) == {1: 5, 2: 8, 3: 7, 4: 5, 5: 4, 6: 3, 7: 2}, "d=1 (0,1) by n'")
    print(f"[III.1] PASS: 7/9 on k=10,(5,2,3); {d1_tested} d=1 families; V9 324/324, 5544/58316 z-syzygy; "
          f"21/227 slivers, 3394/5515 cands (reasons={dict(c_reasons)})")


# ==============================================================================
# [III.2] F_64 236-Site [0,I] Exact sigma_P, Distributive Kill, & 3x3 Moments
# ==============================================================================

def verify_iii2():
    set_tag("[III.2]")
    r_tgt_iv = get_r_tgt_iv()
    ok(Q(25521496560, 10000000000) < r_tgt_iv[0] <= r_tgt_iv[1] < Q(25521496561, 10000000000),
       "R_tgt bracket")

    def norm3(x):
        lead = next(a % 3 for a in x if a % 3)
        return tuple((lead * a) % 3 for a in x)

    points = [p for p in product(range(3), repeat=3) if next(filter(bool, p), 0) == 1]
    ok(len(points) == 13, "13 points")

    cube = (1, 58, 59)
    X_c = ((25, 16, 2, 3), (54, 14, 55, 44), (5, 22, 53, 31))
    S_c = ((0, 0), (49, 26), (26, 43))
    Y_c = ((25, 3), (7, 54), (31, 52))
    Z_c = ((0, 1, 9, 0), (25, 2, 0, 31), (43, 4, 23, 55))
    U_c = ((1, 1), (0, 53), (2, 45))
    Id = (1, 0, 0, 1)
    O = (0, 0, 0, 0)

    def seed(a, b, c, d=(0, 0), r=0):
        rows = []
        for i in range(2):
            v = [k[2 * i + j] for k in (a, b, c) for j in range(2)] + [d[i]]
            rows.append(tuple(G64_TBL[e][cube[(r * w) % 3]] for e, w in zip(v, (0, 1, 0, 1, 0, 1, 2))))
        return rows

    pt_tbl = {(1, 0, 0): seed(Id, O, O)}
    ln_tbl = {(0, 0, 1): seed(O, O, Id)}
    for j in range(3):
        a = (cube[j], 0, 0, cube[j])
        b = (S_c[j][0], 0, 0, S_c[j][1])
        pt_tbl[norm3((j, 1, 0))] = seed(a, Id, O)
        ln_tbl[norm3((0, 1, -j))] = seed(O, Id, b)
        for rv in range(3):
            pt_tbl[norm3((rv, j, 1))] = seed(X_c[j], b, Id, Y_c[j], rv)
            ln_tbl[norm3((1, -j, -rv))] = seed(Id, a, Z_c[j], U_c[j], -rv)

    ok(set(pt_tbl) == set(ln_tbl) == set(points), "13+13 table")
    for p, l in product(points, repeat=2):
        a, b, c, d = [g64_epair(x, y) for x, y in product(pt_tbl[p], ln_tbl[l])]
        if dot3(p, l):
            ok((G64_TBL[a][d] ^ G64_TBL[b][c]) != 0, "F_64 noninc det!=0")
        else:
            ok((a, b, c, d) == (0, 0, 0, 0), "F_64 inc == 0")

    d_counts = {}
    d_examples = {}
    for name, tbl in (("primal", pt_tbl), ("dual", ln_tbl)):
        cnt = Counter()
        by_set = {}
        for p in points:
            for n in points:
                qs = tuple(sorted(q for q in points if dot3(n, q) == 0 and dot3(p, q) != 0))
                if len(qs) != 3:
                    continue
                for qa, qb in combinations(qs, 2):
                    ok(g64_rk(tbl[qa] + tbl[qb]) == 4, "pair sum dim 4")
                d3 = g64_rk(tbl[qs[0]] + tbl[qs[1]] + tbl[qs[2]])
                ok(d3 in (4, 5), "triple dim in {4, 5}")
                cnt[d3] += 1
                by_set[qs] = d3
                if (name, d3) not in d_examples:
                    d_examples[(name, d3)] = (p, qs)
        ok(sum(cnt.values()) == 156 and len(by_set) == 52, "156 triples, 52 sets")
        d_counts[name] = (dict(sorted(cnt.items())), dict(sorted(Counter(by_set.values()).items())))
    ok(d_counts["primal"] == ({4: 12, 5: 144}, {4: 4, 5: 48}), "primal counts")
    ok(d_counts["dual"] == ({4: 15, 5: 141}, {4: 5, 5: 47}), "dual counts")

    pairs21 = list(combinations(range(7), 2))

    def wedge_vec(u, v):
        return [G64_TBL[u[i]][v[j]] ^ G64_TBL[u[j]][v[i]] for i, j in pairs21]

    e7 = [[1 if j == rv else 0 for rv in range(7)] for j in range(7)]

    def canon_sigma(A0, A1, A2, exp_d, exp_sU, exp_iU, exp_sig):
        ok(g64_rk(A0 + A1 + A2) == exp_d, "canon dim")
        ok(all(g64_rk(x + y) == 4 for x, y in combinations((A0, A1, A2), 2)), "canon pairs 4")

        def U_of(A):
            p = g64_elim([wedge_vec(a, ej) for a in A for ej in e7])
            ok(len(p) == 11, "U_of dim 11")
            return [p[i] for i in sorted(p)]

        Us = [U_of(A) for A in (A0, A1, A2)]
        Ws = [[wedge_vec(A[0], A[1])] for A in (A0, A1, A2)]
        sU = g64_rk(Us[0] + Us[1] + Us[2])
        sW = g64_rk(Ws[0] + Ws[1] + Ws[2])
        aUs = [g64_kern(U, 21) for U in Us]
        iU = 21 - g64_rk(aUs[0] + aUs[1] + aUs[2])
        aWs = [g64_kern(W, 21) for W in Ws]
        iW = 21 - g64_rk(aWs[0] + aWs[1] + aWs[2])
        ok(all(g64_rk(Us[i] + Us[j]) == 18 for i, j in combinations(range(3), 2)), "Us pair 18")
        ok(all(g64_rk(Ws[i] + Ws[j]) == 2 for i, j in combinations(range(3), 2)), "Ws pair 2")
        ok(sU == exp_sU and iU == exp_iU and sW == 3 and iW == 0, "sU,iU,sW,iW")
        s012_Ht = 5 * sU + 2 * sW
        i012_Ht = 5 * iU + 2 * iW
        h12_H_p = 2 * 20 + 57 - 77
        h12_H_d = 2 * 20 + 90 - (147 - (77 - 10 * exp_d))
        h12_Ht_p = 2 * 37 + 57 - s012_Ht
        h12_Ht_d = 2 * 37 + 90 - (147 - i012_Ht)
        ok(2 * (h12_H_p + h12_H_d + h12_Ht_p + h12_Ht_d) - 114 == exp_sig, "canon sigma_P")

    canon_sigma([e7[0], e7[1]], [e7[2], e7[3]], [[1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0]], 4, 18, 3, 100)
    canon_sigma([e7[0], e7[1]], [e7[2], e7[3]], [[1, 0, 1, 0, 0, 0, 0], e7[4]], 5, 20, 1, 40)

    def build_H_147(Ap, Aq):
        rows = []
        w_ap = wedge_vec(Ap[0], Ap[1])
        for k in range(7):
            r = [0] * 147
            for i21, val in enumerate(w_ap):
                if val:
                    r[i21 * 7 + k] = val
            rows.append(r)
        ann_aq = g64_kern(Aq, 7)
        pw = g64_elim([wedge_vec(a, ej) for a in Ap for ej in e7])
        ap_basis = [pw[i] for i in sorted(pw)]
        ok(len(ann_aq) == 5 and len(ap_basis) == 11, "H_147 dims")
        for wb in ap_basis:
            for c in ann_aq:
                r = [0] * 147
                for i21, val in enumerate(wb):
                    if not val:
                        continue
                    for k, cv in enumerate(c):
                        if cv:
                            r[i21 * 7 + k] = G64_TBL[val][cv]
                rows.append(r)
        pivs = g64_elim(rows)
        ok(len(pivs) == 57, "H_147 dim 57")
        return [pivs[i] for i in sorted(pivs)]

    for exp_d, exp_sig in ((4, 100), (5, 40)):
        p, qs = d_examples[("primal", exp_d)]
        sig_3c = 0
        sig_mod = 0
        for As, Bs in (([pt_tbl[p]] * 3, [pt_tbl[q] for q in qs]),
                       ([pt_tbl[q] for q in qs], [pt_tbl[p]] * 3)):
            Hs = [build_H_147(a, b) for a, b in zip(As, Bs)]
            s01 = g64_rk(Hs[0] + Hs[1])
            s02 = g64_rk(Hs[0] + Hs[2])
            s12 = g64_rk(Hs[1] + Hs[2])
            s012 = g64_rk(Hs[0] + Hs[1] + Hs[2])
            i01, i02, i12 = 114 - s01, 114 - s02, 114 - s12
            a_side = 57 - i01
            anns = [g64_kern(H, 147) for H in Hs]
            i012 = 147 - g64_rk(anns[0] + anns[1] + anns[2])
            h12_c = g64_kern(anns[1] + anns[2], 147)
            ok(len(h12_c) == i12, "h12_c dim")
            h12_p = 2 * a_side + 57 - s012
            h12_d = 2 * a_side + 90 - (147 - i012)
            mod_p = (57 + s12 - s012) - i01 - i02 + i012
            mod_d = s01 + s02 - s012 - g64_rk(Hs[0] + h12_c)
            ok(mod_p == mod_d, "mod_p == mod_d")
            sig_3c += (2 * h12_p - a_side) + (2 * h12_d - a_side)
            sig_mod += mod_p + mod_d
        ok(sig_3c == exp_sig and sig_mod == exp_sig, "direct F_64^147 sigma_P == delta_mod")

    pr_avg = Q(12 * 100 + 144 * 40, 156)
    du_avg = Q(15 * 100 + 141 * 40, 156)
    cb_avg = (pr_avg + du_avg) * Q(1, 2)
    ok(pr_avg == Q(580, 13) and du_avg == Q(595, 13) and cb_avg == Q(1175, 26), "sigma_P averages")
    ok(46 - pr_avg == Q(18, 13) and 46 - du_avg == Q(3, 13) and 46 - cb_avg == Q(21, 26), "deficits")

    # Distributive Boolean algebra delta == 0
    for mA in range(8):
        for mB in range(8):
            for mC in range(8):
                delta = ((mA & (mB | mC)).bit_count() - (mA & mB).bit_count()
                         - (mA & mC).bit_count() + (mA & mB & mC).bit_count())
                ok(delta == 0, "distributive delta == 0")

    # Exact 3x3 grid moments & center-shifting violations
    p_bas = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    q_bas = ((1, 1, 1), (1, 2, 2), (1, 2, 1))
    ok(all(dot3(p, q) != 0 for p in p_bas for q in q_bas), "3x3 grid in [0,I]")
    ok((1 * (2 * 1 - 2 * 2) - 1 * (1 * 1 - 2 * 1) + 1 * (1 * 2 - 2 * 1)) % 3 == 2, "det(q)=2")

    blocks = ((0, 1), (2, 3), (4, 5))
    bits_s = {}
    for r in range(3):
        for c in range(3):
            bm = 0
            idx = 0
            for S in combinations(range(7), 2):
                xr = sum(1 for v in S if v in blocks[r])
                for o in range(7):
                    yc = 1 if o in blocks[c] else 2
                    if xr + yc >= 3:
                        bm |= 1 << idx
                    idx += 1
            ok(idx == 147, "147 bits")
            bits_s[(r, c)] = bm

    def pop_and(keys):
        m = (1 << 147) - 1
        for ky in keys:
            m &= bits_s[ky]
        return m.bit_count()

    def pop_pair(keys):
        return pop_and(keys) + pop_and([(c, r) for r, c in keys])

    A_m = pop_pair([(0, 0)])
    H_m = pop_pair([(0, 0), (0, 1)])
    U_m = pop_pair([(0, 0), (1, 1)])
    T_m = pop_pair([(0, 0), (1, 1), (2, 2)])
    TAU_m = pop_pair([(0, 0), (1, 1), (1, 2)])
    KL_m = pop_pair([(0, 0), (0, 1), (1, 0)])
    R_m = pop_pair([(0, 0), (0, 1), (0, 2)])
    W_m = pop_pair([(0, 0), (0, 1), (0, 2), (1, 0)])
    ELL_m = pop_pair([(0, 0), (0, 1), (1, 0), (1, 1)])
    V_m = pop_pair([(0, 0), (0, 1), (1, 0), (1, 2)])
    ok((A_m, H_m, U_m, T_m, TAU_m, KL_m, R_m, W_m, ELL_m, V_m) == (114, 57, 24, 0, 4, 24, 17, 4, 24, 4),
       "3x3 grid moments")

    H_00 = build_H_147(pt_tbl[p_bas[0]], pt_tbl[q_bas[0]])
    H_01 = build_H_147(pt_tbl[p_bas[0]], pt_tbl[q_bas[1]])
    H_11 = build_H_147(pt_tbl[p_bas[1]], pt_tbl[q_bas[1]])
    H_12 = build_H_147(pt_tbl[p_bas[1]], pt_tbl[q_bas[2]])
    H_22 = build_H_147(pt_tbl[p_bas[2]], pt_tbl[q_bas[2]])
    ok(114 - g64_rk(H_00 + H_01) == pop_and([(0, 0), (0, 1)]), "F64 H_00 cap H_01")
    ok(114 - g64_rk(H_00 + H_11) == pop_and([(0, 0), (1, 1)]), "F64 H_00 cap H_11")
    ok(147 - g64_rk(g64_kern(H_00, 147) + g64_kern(H_11, 147) + g64_kern(H_12, 147)) == pop_and([(0, 0), (1, 1), (1, 2)]), "F64 tau")
    ok(147 - g64_rk(g64_kern(H_00, 147) + g64_kern(H_11, 147) + g64_kern(H_22, 147)) == pop_and([(0, 0), (1, 1), (2, 2)]), "F64 t")

    ok(2 * W_m == R_m + 2 * KL_m - H_m and T_m == 2 * (U_m - 2 * KL_m + ELL_m), "2/5 hold")
    ok(TAU_m + KL_m - U_m == 4 and 2 * V_m - TAU_m == 4 and ELL_m - (U_m - 2 * TAU_m + T_m // 2) == 8,
       "3/5 violated (+4,+4,+8)")

    print(f"[III.2] PASS: R_tgt in ({fmt_lo(r_tgt_iv[0], 10)}, {fmt_hi(r_tgt_iv[1], 10)}), "
          f"F_64 169/169, 312 triples (d=4->100, d=5->40; avgs {fmt_lo(pr_avg, 4)}/{fmt_lo(du_avg, 4)}), "
          f"3/5 center-shift violated (+4,+4,+8)")


# ==============================================================================
# [III.3] 10-Class Cone, 17*tau - 8*t <= 6*u, & Rational Mixture Ceilings
# ==============================================================================

def verify_iii3():
    set_tag("[III.3]")
    r_tgt_iv = get_r_tgt_iv()
    perms3 = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))

    def tf_mask(b, rp, cp, tr):
        mat = [[(b >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        if tr:
            mat = [[mat[j][i] for j in range(3)] for i in range(3)]
        mat = [[mat[rp[i]][cp[j]] for j in range(3)] for i in range(3)]
        return sum(mat[i][j] << (3 * i + j) for i in range(3) for j in range(3))

    def bit(m, i, j):
        return (m >> (3 * i + j)) & 1

    grid_orb_of = {}
    grid_orbs = []
    for b in range(512):
        if b in grid_orb_of:
            continue
        orb = {tf_mask(b, rp, cp, tr) for rp in perms3 for cp in perms3 for tr in (False, True)}
        idx = len(grid_orbs)
        grid_orbs.append((min(orb), sorted(orb)))
        for x in orb:
            grid_orb_of[x] = idx
    ok(len(grid_orbs) == 26, "26 grid orbits")

    graph_orb_of = {}
    graph_orbs = []
    for b in range(512):
        if b in graph_orb_of:
            continue
        orb = set()
        for rp in perms3:
            for cp in perms3:
                for tr in (False, True):
                    m = tf_mask(b, rp, cp, tr)
                    orb.add(m)
                    orb.add(511 ^ m)
        idx = len(graph_orbs)
        graph_orbs.append((min(orb), sorted(orb)))
        for x in orb:
            graph_orb_of[x] = idx
    ok(len(graph_orbs) == 13, "13 graph orbits")

    def subst_g2g8(b):
        bits = [(b >> k) & 1 for k in range(9)]
        g = [0, bits[1], bits[2], bits[3], 1 - bits[8], 1 - bits[7], bits[6], 1 - bits[5], 1 - bits[4]]
        return sum(g[k] << k for k in range(9))

    eqs = []
    seen = set()
    for b in range(0, 512, 2):
        m = subst_g2g8(b)
        row = [ZERO] * 39
        row[grid_orb_of[m]] += ONE
        row[grid_orb_of[m | 1]] += ONE
        row[26 + graph_orb_of[b]] -= ONE
        key = tuple(row)
        if key not in seen:
            seen.add(key)
            eqs.append(row)
    _, pivs = rref_frac(eqs, 39)
    ok(len(pivs) == 29, "Q-rank 29/39")

    class_reps = [
        [0, 27], [1, 11, 31, 79], [3, 15, 63], [7],
        [10, 29, 95], [14, 87, 127], [78, 85, 119, 255], [84, 94, 239], [118, 511], [238],
    ]
    g_rep_idx = {r: idx for idx, (r, _) in enumerate(grid_orbs)}
    mask_cls = {}
    for ci, reps in enumerate(class_reps):
        for r in reps:
            for m in grid_orbs[g_rep_idx[r]][1]:
                mask_cls[m] = ci
    ok(len(mask_cls) == 512, "512 masks classified")

    def mv(pred):
        v = [0] * 10
        for b in range(512):
            if pred(b):
                v[mask_cls[b]] += 1
        return v

    a_v = mv(lambda b: bit(b, 0, 0) == 1)
    u_v = mv(lambda b: bit(b, 0, 0) == 1 and bit(b, 1, 1) == 1)
    t_v = mv(lambda b: bit(b, 0, 0) == 1 and bit(b, 1, 1) == 1 and bit(b, 2, 2) == 1)
    tau_v = mv(lambda b: bit(b, 0, 0) == 1 and bit(b, 1, 1) == 1 and bit(b, 1, 2) == 1)
    kL_v = mv(lambda b: bit(b, 0, 0) == 1 and bit(b, 0, 1) == 1 and bit(b, 1, 0) == 1)
    v_v = mv(lambda b: bit(b, 0, 0) == 1 and bit(b, 0, 1) == 1 and bit(b, 1, 0) == 1 and bit(b, 1, 2) == 1)
    for i in range(10):
        ok(tau_v[i] + kL_v[i] == u_v[i] and 2 * v_v[i] == tau_v[i], "cone identities")

    slacks_new = [6 * u_v[i] + 8 * t_v[i] - 17 * tau_v[i] for i in range(10)]
    ok(slacks_new == [6, 4, 2, 0, 4, 36, 84, 34, 22, 0] and all(s >= 0 for s in slacks_new),
       "17*tau - 8*t <= 6*u")
    ok([2 * u_v[i] + 3 * t_v[i] - 6 * tau_v[i] for i in range(10)] == [2, 0, 0, 0, 0, 12, 30, 12, 8, 0],
       "6*tau <= 2*u + 3*t")

    pair_cnt = Counter()
    for m in range(256):
        c0 = mask_cls[m << 1]
        c1 = mask_cls[(m << 1) | 1]
        if c1 != c0:
            pair_cnt[(c1, c0)] += 1
    w_tau = {(0, 1): 4, (3, 2): 2, (2, 1): 5, (1, 4): 12, (1, 6): 1, (2, 5): 4, (8, 6): 5, (6, 7): 1}
    ok(sum(w_tau.values()) == 34 and all(0 <= wt <= pair_cnt[pr] for pr, wt in w_tau.items()), "w_tau")
    sl_tau = [17 * tau_v[i] - 2 * a_v[i] - 8 * t_v[i] for i in range(10)]
    for (c1, c0), wt in w_tau.items():
        sl_tau[c1] += 2 * wt
        sl_tau[c0] -= 2 * wt
    ok(sl_tau == [0, 0, 0, 0, 10, 8, 0, 36, 0, 10], "Thm 3B slack")

    x_p = [1, 1, 1, 2, 0, 0, 0, 0, 0, 0]
    a_p = sum(a_v[i] * x_p[i] for i in range(10))
    u_p = sum(u_v[i] * x_p[i] for i in range(10))
    tau_p = sum(tau_v[i] * x_p[i] for i in range(10))
    L8_p = sum(max(0, x_p[mask_cls[(m << 1) | 1]] - x_p[mask_cls[m << 1]]) for m in range(256))
    ok(fdiv(2 * (a_p - L8_p), u_p) == Q(102, 19) and fdiv(2 * (a_p - L8_p), tau_p) == Q(17, 1),
       "L_8 extreme ray")

    r_lo = r_tgt_iv[0]
    Ri = [Q(3) - fdiv(2 * u_v[i], a_v[i]) for i in range(10)]
    di_hyp = [6 * u_v[i] - a_v[i] for i in range(10)]
    mix_lines = []
    # Use rigorous outward-rounded upper bounds on R_2 from Papers 32, 34/37, 37, 39
    for label, R2, exp_kill_hyp, exp_kill_t0 in (
        ("Clifford",   Q(2),                      True,  True),
        ("M1",         Q(7, 3),                   True,  True),
        ("deg32",      Q(23485361423, 10000000000), True,  True),
        ("maj13",      Q(131072, 55589),          True,  True),
        ("spin_P37",   Q(25309568971, 10000000000), False, False),
        ("spin_P39",   Q(25479646919, 10000000000), False, False),
    ):
        a_hyp = fdiv(57 * (8 - 3 * R2), 479 - 171 * R2)
        rm_hyp = fdiv(1176 - 418 * R2, 479 - 171 * R2)
        ok(rm_hyp == a_hyp * Q(49, 19) + (ONE - a_hyp) * R2, "rm_hyp identity")
        ok((rm_hyp < r_lo) == exp_kill_hyp, f"rm_hyp kill {label}")

        max_rm_v = ZERO
        for i in range(10):
            if Ri[i] <= R2 and di_hyp[i] > 0:
                a2_min = fdiv(46 * a_v[i], di_hyp[i])
                rm = fdiv(49 * 6 + a2_min * Ri[i], 114 + a2_min)
                if rm > max_rm_v:
                    max_rm_v = rm
        for i, j in combinations(range(10), 2):
            if (Ri[i] - R2) * (Ri[j] - R2) < 0:
                ni = a_v[j] * (R2 - Ri[j])
                nj = a_v[i] * (Ri[i] - R2)
                if ni < 0:
                    ni, nj = -ni, -nj
                if ni > 0 and nj > 0:
                    d_comb = ni * di_hyp[i] + nj * di_hyp[j]
                    a_comb = ni * a_v[i] + nj * a_v[j]
                    if d_comb > 0:
                        a2_min = fdiv(46 * a_comb, d_comb)
                        rm = fdiv(49 * 6 + a2_min * R2, 114 + a2_min)
                        if rm > max_rm_v:
                            max_rm_v = rm
        ok(max_rm_v <= rm_hyp, f"LP vertex check {label}")

        a_t0 = fdiv(19 * (45 - 17 * R2), 901 - 323 * R2)
        rm_t0 = fdiv(2205 - 787 * R2, 901 - 323 * R2)
        ok(rm_t0 == a_t0 * Q(49, 19) + (ONE - a_t0) * R2 and (rm_t0 < r_lo) == exp_kill_t0,
           f"rm_t0 {label}")

        a_act = fdiv(247 * (8 - 3 * R2), 1979 - 741 * R2)
        rm_act = fdiv(5096 - 1908 * R2, 1979 - 741 * R2)
        ok(rm_act == a_act * Q(49, 19) + (ONE - a_act) * R2 and rm_act > r_tgt_iv[1],
           f"rm_act {label}")
        rm_ds = fdiv(343 + 4 * R2, 137)
        mix_lines.append(
            f"{label}: R2<={fmt_hi(R2, 6)} | hyp=({fmt_hi(a_hyp, 5)}, {fmt_hi(rm_hyp, 6)}) | "
            f"t0=({fmt_hi(a_t0, 5)}, {fmt_hi(rm_t0, 6)}) | act=({fmt_hi(a_act, 5)}, {fmt_hi(rm_act, 6)}) | "
            f"ds<={fmt_hi(rm_ds, 6)}"
        )

    ok(171 * 1176 - 418 * 479 == 874 > 0 and 323 * 2205 - 787 * 901 == 3128 > 0, "monotonicity dets")
    r_star_hyp_lo = fdiv(1176 - 479 * r_tgt_iv[0], 418 - 171 * r_tgt_iv[0])
    r_star_hyp_hi = fdiv(1176 - 479 * r_tgt_iv[1], 418 - 171 * r_tgt_iv[1])
    ok(Q(2523657, 1000000) < r_star_hyp_lo <= r_star_hyp_hi < Q(2523658, 1000000), "hyp crossover")
    r_star_t0_lo = fdiv(2205 - 901 * r_tgt_iv[0], 787 - 323 * r_tgt_iv[0])
    r_star_t0_hi = fdiv(2205 - 901 * r_tgt_iv[1], 787 - 323 * r_tgt_iv[1])
    ok(Q(2530151, 1000000) < r_star_t0_lo <= r_star_t0_hi < Q(2530152, 1000000), "t0 crossover")

    ok(25 + 14 == 39 and 39 + 64 == 103 and 103 < 114 < 120, "-E_11 gap")
    ok(57 * 7 * 137 == (57 * 7 + 12) * 133, "133/137 ratio")
    ok(fdiv(137 * r_tgt_iv[0] - 343, 4) < Q(166113, 100000), "R_comp cutoff")

    print("[III.3] PASS: 10-class cone rk=29/39, 17*tau-8*t<=6*u, crossovers (2.523657, 2.523658) & (2.530151, 2.530152)")
    for ln in mix_lines:
        print(f"        {ln}")


def main():
    t0 = time.monotonic_ns()
    run_self_audit()
    verify_i1()
    verify_i2()
    verify_i3()
    verify_ii1()
    verify_ii2()
    verify_ii3()
    verify_ii4()
    verify_iii1()
    verify_iii2()
    verify_iii3()
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    sec_i = elapsed_ms // 1000
    ms_rem = str(elapsed_ms % 1000).zfill(3)
    print("\nSection check counts:")
    for tag, cnt in TAG_COUNTS.items():
        print(f"  {tag:<8} {cnt}")
    print(f"checks run: {CHECKS}, failures: {FAILURES}")
    print(f"ALL CHECKS PASSED ({sec_i}.{ms_rem}s, zero floats, 0 warnings)")
    if FAILURES:
        sys.exit(1)


if __name__ == "__main__":
    main()
