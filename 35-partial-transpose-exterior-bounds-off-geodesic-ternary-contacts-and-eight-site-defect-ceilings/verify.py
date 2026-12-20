#!/usr/bin/env python3
"""Exact zero-float verification suite for Monograph 35.

Verifies every finite algebraic, linear-programming, exterior-algebra,
octahedral, ternary off-geodesic, contact-matrix, twist-obstruction,
tip-nullity, and eight-site defect claim across Parts I-III using strictly
Python 3 standard library modules (ast, io, sys, tokenize, fractions,
itertools, math.{comb, isqrt}) with ZERO floating-point arithmetic, ZERO
true-division `/`, power `**`, or matmul `@` operators, ZERO banned calls or
imports, and an automatic startup AST + token + jargon self-audit in [0].

Sections:
  [0]     AST, token, and jargon zero-float self-audit
  [I.1]   Subspace partial-transpose LP saturation in Q(2^{1/4}), n=8 full
          rational primal (2,932 + 645 tests), n=17 three-imbalance sharpness,
          and exterior-algebra fixed-M barrier over Z and F_2
  [I.2]   Exact small-N ranks R_1=1, R_{3,3}=3, R_2(F)=4 (4 universal 5x5
          minors + exhaustive F_2 check), even-odd exterior algebra (R_3<=8,
          R_4<=31, R_5<=96 < 2^{5 sqrt(2)}), restricted 2^{2n}x2^{2n} binary
          free-fermion vertex ranks (3,1), (9,7), (41,25), (183,100), and
          universal abelian block-circulant no-go checks
  [I.3]   Six-site octahedron K_{2,2,2}: H<=3 exclusion for Q_2(4,4,1)<R
          (12-point m=3^n, all n>=1) & n=4/88 barrier; H<=3 exclusion for
          5A+12B+C_w log_2 K < 39n (C_w in {20, 39/2}, all n>=1) & n=54/378
          barrier; unconditional H<=5 bound 201/50 n - 24/25 (172 exact
          rational Farkas duals), 45n/11 odd 1-Lipschitz refutation, n=16
          33n/8 barrier, and 3x2x2x3 non-submodular F_2 tensor (9 > 8)
  [II.1]  705-site three-interval ranks (13,689 pairs), 12/13 polarity ceiling
          over 729 symmetric ternary forms, 55-matrix system, 3-cycle
          non-embedding (19,683 matrices), and 5-dim char-2 algebra A_5
  [II.2]  237-site F_64 extension of the 49/19 placement (G=diag(1..7)), exact
          c=294 grid moments and center-shifting refutation, 17-site F_2^{14}
          extension with 64-transvection rigidity, and collinear-triple bounds
  [II.3]  Border-2 contact matrix (93w + 8 tau >= u + 808t; tau >= u/8) with
          GL_2(F_2) noncommutative twist test; all 6 stab(h) / 5 transpose
          off-geodesic orbits, 4 eta_o <= a + 6t, and 149w + 12 tau >= u +
          2 eta_o + 1306t explicitly verified across all 6 stab(h) orbits
  [II.4]  Graph map psi (eta_2 <= 2 tau + 3/2 t), 130-mask obstruction at
          a=11u, t=0, 12-twist S_16 barrier (101/144 mod 7, 100/144 mod 2,
          all 4,096 symmetric + 4,096 asymmetric border6 subsets <= 5/16),
          Machin/arcsin enclosures, and model soundness benchmarks
  [III.1] Five-site uniform two-term binary sums: classical baseline check,
          finite floors d>=159 (m=9) and d>=2,667 (m=13) via exact d-interval
          covers (plus first surviving witnesses), liminf d/n >= 41/125 via
          pure-integer outward-rounded 2D bisection and small-v bounds,
          shared-kernel product bound ud <= n^4/16, K=1 d_5 threshold m>=18,
          and char-2 R_{k,1} detector counterexample
  [III.2] Eight-site two-term (26, 36) all-singular defect ceilings (d_min<=33,
          d_max<=162, min branch max <= 115, max_A+max_B <= 247, sum <= 486,
          bg >= 20), pair_eb / triple_dp_exact regression checks, and exact
          step=1 exclusions of regular dual pairs, 4(2,4,4)+4(4,4,6),
          2(2,2,4)+4(4,4,6)+2(4,4,4), and the 4:4:2:2 cycle at (4,14,81,85)
"""

import ast
import io
import sys
import tokenize
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt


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
# [0] Strict AST + token + jargon zero-float self-audit
# ==============================================================================

def run_self_audit():
    set_tag("[0]")
    with open(__file__, "rb") as fh:
        src = fh.read().decode("utf-8")

    banned_ops = {"/", "/=", "**", "**=", "@", "@="}
    banned_names = (
        "fl" + "oat", "comp" + "lex", "ro" + "und", "p" + "ow", "sq" + "rt",
        "ac" + "os", "as" + "in", "at" + "an", "atan" + "2",
        "s" + "in", "c" + "os", "t" + "an", "l" + "og", "log" + "2", "log" + "10",
        "e" + "xp", "hyp" + "ot", "ld" + "exp", "fr" + "exp", "fa" + "bs",
        "fl" + "oor", "ce" + "il", "tr" + "unc", "ev" + "al", "ex" + "ec",
        "comp" + "ile", "__imp" + "ort__", "div" + "mod", "get" + "attr",
        "set" + "attr", "del" + "attr", "Dec" + "imal", "num" + "py",
        "sci" + "py", "ma" + "th",
    )
    banned_set = set(banned_names)
    toks = list(tokenize.generate_tokens(io.StringIO(src).readline))
    lines = src.splitlines()
    checked_toks = 0
    for tok in toks:
        if tok.type == tokenize.OP:
            ok(tok.string not in banned_ops, f"banned op {tok.string!r} at line {tok.start[0]}")
            checked_toks += 1
        elif tok.type == tokenize.NUMBER:
            s = tok.string.lower()
            ok("." not in s and "e" not in s and "j" not in s,
               f"non-int literal {tok.string!r} at line {tok.start[0]}")
            checked_toks += 1
        elif tok.type == tokenize.NAME and tok.string in banned_set:
            line_text = lines[tok.start[0] - 1].strip()
            if tok.string == "math" and line_text == "from math import comb, isqrt":
                continue
            ok(False, f"banned name {tok.string!r} at line {tok.start[0]}")

    tree = ast.parse(src, filename=__file__)
    allowed_imports = {"ast", "io", "sys", "tokenize", "fractions", "itertools"}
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
            ok(nm not in banned_set, f"forbidden call {nm} at line {node.lineno}")
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.ClassDef)):
            top_defs.append(stmt.name)
    ok(len(top_defs) == len(set(top_defs)), "duplicate top-level definition")

    low_src = src.lower()
    for term in (
        "circuit" + "breaker", "yuk" + "on", "end " + "state", "end-" + "state",
        "tier " + "1", "tier " + "2", "tier-" + "2", "wave " + "1", "sq" + "uad",
        "walks" + ".md", "geometry" + ".md", "proof" + ".md",
        "t09" + ".md", "t12" + ".md", "t18" + ".md", "t19" + ".md",
        "t20" + ".md", "t32" + ".md", "t33" + ".md", "t47" + ".md", "t48" + ".md",
        "open" + "ai", "anthr" + "opic", "deep" + "mind", "arx" + "iv",
    ):
        ok(term not in low_src, f"forbidden jargon term {term!r} found")

    print(f"[0] PASS: {TAG_COUNTS['[0]']} checks ({nodes} AST nodes, {len(top_defs)} top-level defs, "
          f"{checked_toks} ops/numbers; 0 floats, 0 banned ops/calls/imports/jargon).")


# ==============================================================================
# Shared Exact Integer, Rational, and Linear-Algebra Helpers (no /, **, pow)
# ==============================================================================

def ipow(base, expon):
    res = 1
    b = base
    e = expon
    while e > 0:
        if e & 1:
            res *= b
        e >>= 1
        if e:
            b *= b
    return res


def pow_mod(base, expon, mod):
    res = 1 % mod
    b = base % mod
    e = expon
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        e >>= 1
        if e:
            b = (b * b) % mod
    return res


def fdiv(a, b):
    fa = a if isinstance(a, Q) else Q(a, 1)
    fb = b if isinstance(b, Q) else Q(b, 1)
    if fb.numerator == 0:
        raise ZeroDivisionError("fdiv by zero")
    return Q(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def qinv(x):
    if x.numerator == 0:
        raise ZeroDivisionError("qinv by zero")
    return Q(x.denominator, x.numerator)


def ceil_div(a, b):
    assert b > 0
    return (a + b - 1) // b if a > 0 else a // b


def isqrt_hi(num, den):
    if num <= 0:
        return 0
    r = isqrt(num // den)
    if r * r * den < num:
        r += 1
    assert r * r * den >= num
    return r


def rank_f2_bitrows(rows):
    mat = list(rows)
    r = 0
    n = len(mat)
    if n == 0:
        return 0
    nb = max(mat).bit_length()
    for c in range(nb):
        piv = -1
        for i in range(r, n):
            if (mat[i] >> c) & 1:
                piv = i
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pr = mat[r]
        for i in range(n):
            if i != r and ((mat[i] >> c) & 1):
                mat[i] ^= pr
        r += 1
    return r


def f2_rank_insert(vecs):
    basis = []
    for v in vecs:
        x = v
        for e in basis:
            if (x ^ e) < x:
                x ^= e
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def rank_mod_p(mat, p):
    A = [[x % p for x in row] for row in mat]
    m = len(A)
    if m == 0:
        return 0
    n = len(A[0])
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow_mod(A[r][c], p - 2, p)
        row_r = A[r]
        for j in range(c, n):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        r += 1
    return r


def rref_mod(rows, ncols, mod):
    m = [r[:] for r in rows]
    pivs = []
    r = 0
    for col in range(ncols):
        piv = next((i for i in range(r, len(m)) if m[i][col] % mod != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow_mod(m[r][col], mod - 2, mod)
        m[r] = [(x * inv) % mod for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][col] != 0:
                f = m[i][col]
                m[i] = [(m[i][j] - f * m[r][j]) % mod for j in range(ncols)]
        pivs.append((r, col))
        r += 1
    return m[:r], pivs


def det_exact_int(mat):
    n = len(mat)
    A = [[Q(x, 1) for x in row] for row in mat]
    sign = 1
    det = Q(1, 1)
    for c in range(n):
        piv = -1
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            sign = -sign
        pv = A[c][c]
        det *= pv
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = fdiv(A[i][c], pv)
                for j in range(c + 1, n):
                    A[i][j] -= f * A[c][j]
    val = det * sign
    assert val.denominator == 1
    return val.numerator


# ==============================================================================
# [I.1] Subspace Partial-Transpose LP Saturation & Exterior Fixed-M Barrier
# ==============================================================================

def verify_I1_lp_saturation():
    set_tag("[I.1]")

    # Q(2^{1/4}) arithmetic: tuples (a0, a1, a2, a3) = sum a_k alpha^k, alpha^4 = 2.
    def q4_add(x, y):
        return tuple(x[i] + y[i] for i in range(4))

    def q4_sub(x, y):
        return tuple(x[i] - y[i] for i in range(4))

    def q4_mul(x, y):
        res = [Q(0, 1)] * 4
        for i in range(4):
            for j in range(4):
                k = i + j
                if k < 4:
                    res[k] += x[i] * y[j]
                else:
                    res[k - 4] += 2 * x[i] * y[j]
        return tuple(res)

    def q4_scale(c, x):
        return tuple(c * v for v in x)

    ONE = (Q(1, 1), Q(0, 1), Q(0, 1), Q(0, 1))
    ALPHA = (Q(0, 1), Q(1, 1), Q(0, 1), Q(0, 1))
    SQRT2 = q4_mul(ALPHA, ALPHA)
    ALPHA3 = q4_mul(SQRT2, ALPHA)
    INV_SQRT2 = q4_scale(Q(1, 2), SQRT2)
    INV_ALPHA = q4_scale(Q(1, 2), ALPHA3)

    two_5_4 = q4_scale(Q(2, 1), ALPHA)
    S_mid = q4_mul(two_5_4, q4_add(SQRT2, ONE))
    ok(q4_mul(q4_sub(ONE, INV_SQRT2), S_mid) == ALPHA3, "S_mid identity")
    ok(q4_mul(q4_sub(ONE, INV_SQRT2), q4_scale(Q(1, 2), S_mid)) == INV_ALPHA, "tail identity")

    slope_56 = q4_mul(q4_scale(Q(3, 1), INV_ALPHA), q4_sub(SQRT2, ONE))
    ok(q4_mul(slope_56, S_mid) == q4_scale(Q(6, 1), ONE), "slope (5)+(6)")
    ok(q4_mul(q4_sub(ONE, INV_SQRT2), q4_add(q4_scale(Q(2, 1), ONE), SQRT2)) == ONE, "endpoint weight")

    slope_5 = q4_mul(two_5_4, q4_sub(SQRT2, ONE))
    ok(q4_mul(slope_5, S_mid) == q4_scale(Q(4, 1), SQRT2), "slope (5)")

    # Decimal brackets for the slopes and additive constant (outward rounded)
    a_lo = Q(1189207115, 1000000000)
    a_hi = Q(1189207116, 1000000000)
    ok(ipow(a_lo, 4) < 2 < ipow(a_hi, 4), "2^{1/4} bracket")
    s_lo = Q(1414213562, 1000000000)
    s_hi = Q(1414213563, 1000000000)
    ok(s_lo * s_lo < 2 < s_hi * s_hi, "sqrt(2) bracket")
    sl56_lo = 3 * qinv(a_hi) * (s_lo - 1)
    sl56_hi = 3 * qinv(a_lo) * (s_hi - 1)
    ok(Q(1044932, 1000000) < sl56_lo < sl56_hi < Q(1044933, 1000000), "slope_56 decimals")
    sl5_lo = 2 * a_lo * (s_lo - 1)
    sl5_hi = 2 * a_hi * (s_hi - 1)
    ok(Q(985171, 1000000) < sl5_lo < sl5_hi < Q(985172, 1000000), "slope_5 decimals")
    # Constant for c = 2/3: (2 sqrt(2) + 3) / (c S_mid) = 3 * 2^{-9/4} * (sqrt(2) + 1)
    add_c_lo = 3 * qinv(4 * a_hi) * (s_lo + 1)
    add_c_hi = 3 * qinv(4 * a_lo) * (s_hi + 1)
    ok(Q(1522577, 1000000) < add_c_lo < add_c_hi < Q(1522578, 1000000), "additive constant decimals")

    # Constant-2 refinement slope: 2^{7/4}(sqrt(2) - 1)
    sl_c2_lo = 2 * a_lo * a_lo * a_lo * (s_lo - 1)
    sl_c2_hi = 2 * a_hi * a_hi * a_hi * (s_hi - 1)
    ok(Q(139324, 100000) < sl_c2_lo < sl_c2_hi < Q(139325, 100000), "constant-2 slope")

    # n = 8 full rational primal certificate
    def pow2_half_lb(d):
        if d % 2 == 0:
            k = d // 2
            return Q(1 << k, 1) if k >= 0 else Q(1, 1 << (-k))
        k = (d - 1) // 2
        base = Q(1 << k, 1) if k >= 0 else Q(1, 1 << (-k))
        return base * s_lo

    w8 = {d: Q(131, 500) for d in range(-15, 16)}
    w8[-16] = Q(179, 200)
    w8[16] = Q(179, 200)
    W8 = sum(w8.values())
    ok(W8 == Q(1239, 125), "W8 exact")
    ok(41 * 41 < 2 * 29 * 29, "41/29 < sqrt(2)")
    ok(ipow(1239, 29) < ipow(125, 29) * (1 << 96), "W8 < 2^{8(sqrt(2)-1)}")

    pos8 = {d: pow2_half_lb(d) for d in w8}
    neg8 = {d: pow2_half_lb(-d) for d in w8}
    N8 = 1 << 8
    eq5_count = 0
    eq6_count = 0
    for a in range(1, N8 + 1):
        max_b = N8 // a
        for b in range(1, max_b + 1):
            ab = a * b
            u1 = a * (a + 1) // 2
            v1 = b * b
            s1 = fdiv(sum(w * min(u1 * pos8[d], v1 * neg8[d]) for d, w in w8.items()), ab)
            ok(s1 >= 1, f"n=8 F^(5,1) at ({a},{b})")
            u2 = a * a
            v2 = b * (b + 1) // 2
            s2 = fdiv(sum(w * min(u2 * pos8[d], v2 * neg8[d]) for d, w in w8.items()), ab)
            ok(s2 >= 1, f"n=8 F^(5,2) at ({a},{b})")
            eq5_count += 2
            m = N8 // ab
            if m >= 2:
                coeff = Q(2 * m - 2, 3 * m - 4)
                ab_f = Q(a, b)
                ba_f = Q(b, a)
                s6 = coeff * sum(w * min(ab_f * pos8[d], ba_f * neg8[d]) for d, w in w8.items())
                ok(s6 >= 1, f"n=8 F^(6) at ({a},{b},{m})")
                eq6_count += 1
    ok(eq5_count == 2932 and eq6_count == 645, "n=8 test counts")

    # n = 17 three-imbalance sharpness certificate
    w1 = Q(453, 10)
    w0 = Q(36, 1)
    W17 = 2 * w1 + w0
    ok(W17 == Q(633, 5) and W17 < 128, "W17 < 128")
    ok(24 * 24 < 2 * 17 * 17, "17(sqrt(2)-1) > 7")
    ok(w1 * w1 > (1 << 11), "n=17 outer")
    ok(256 * (w0 * w1) * (w0 * w1) > 81 * (1 << 23), "n=17 inner AM-GM")
    ok(2 * 9 > 16, "sqrt(2) > 4/3")
    N17 = 1 << 17
    p23 = pow2_half_lb(23)
    n23 = pow2_half_lb(-23)
    for a, b in [(1, N17), (N17, 1), (2, N17 // 2), (1, 1 << 6), (1 << 6, 1), (1, 51), (51, 1), (1, 52)]:
        ok(a * b <= N17, "ab <= N17")
        u1, v1 = a * (a + 1) // 2, b * b
        val5 = fdiv(w1 * min(u1 * p23, v1 * n23) + w0 * min(u1, v1) + w1 * min(u1 * n23, v1 * p23), a * b)
        ok(val5 >= 1, "n=17 spot eq5")
        m = N17 // (a * b)
        if m >= 2:
            coeff = Q(2 * m - 2, 3 * m - 4)
            ab_f, ba_f = Q(a, b), Q(b, a)
            val6 = coeff * (w1 * min(ab_f * p23, ba_f * n23) + w0 * min(ab_f, ba_f) + w1 * min(ab_f * n23, ba_f * p23))
            ok(val6 >= 1, "n=17 spot eq6")

    # Exterior-algebra fixed-M barrier: Lambda^b(Z^Q)
    def build_exterior_ops(Q_dim, b):
        def subsets_of_size(k):
            return [mask for mask in range(1 << Q_dim) if mask.bit_count() == k]
        basis_b = subsets_of_size(b)
        basis_bm1 = subsets_of_size(b - 1) if b >= 1 else []
        basis_bp1 = subsets_of_size(b + 1) if b + 1 <= Q_dim else []
        idx_bm1 = {m: i for i, m in enumerate(basis_bm1)}
        idx_bp1 = {m: i for i, m in enumerate(basis_bp1)}
        N = len(basis_b)
        P = [[[0] * len(basis_bm1) for _ in range(N)] for _ in range(Q_dim)]
        R = [[[0] * len(basis_bm1) for _ in range(N)] for _ in range(Q_dim)]
        Sm = [[[0] * len(basis_bp1) for _ in range(N)] for _ in range(Q_dim)]
        Qm = [[[0] * len(basis_bp1) for _ in range(N)] for _ in range(Q_dim)]
        for i in range(Q_dim):
            bit = 1 << i
            below = bit - 1
            for r_idx, s_mask in enumerate(basis_b):
                sgn = -1 if ((s_mask & below).bit_count() & 1) else 1
                if s_mask & bit:
                    t_idx = idx_bm1[s_mask ^ bit]
                    P[i][r_idx][t_idx] = sgn
                    R[i][r_idx][t_idx] = sgn
                else:
                    u_idx = idx_bp1[s_mask | bit]
                    Sm[i][r_idx][u_idx] = sgn
                    Qm[i][r_idx][u_idx] = sgn
        return N, len(basis_bm1), len(basis_bp1), P, R, Sm, Qm

    for Q_dim, b, M_list in [(2, 1, [2]), (3, 1, [3]), (4, 2, [3, 4])]:
        N, p, q, P, R, Sm, Qm = build_exterior_ops(Q_dim, b)
        for i in range(Q_dim):
            for j in range(Q_dim):
                for r in range(N):
                    for c in range(N):
                        val = sum(P[i][r][k] * R[j][c][k] for k in range(p))
                        val += sum(Sm[j][r][k] * Qm[i][c][k] for k in range(q))
                        ok(val == (1 if (i == j and r == c) else 0), "Lambda^b(Z^Q) splitting")
        for M in M_list:
            rhs = Q((3 * M - 4) * N, 2 * M - 2)
            ceil_rhs = (rhs.numerator + rhs.denominator - 1) // rhs.denominator
            ok(p + q == ceil_rhs, "exact ceil match")
            if (M, N) in ((2, 2), (4, 6)):
                ok(Q(p + q, 1) == rhs, "exact unrounded equality")

    print(f"[I.1] PASS: {TAG_COUNTS['[I.1]']} checks (LP saturation, n=8, n=17, Lambda^b(Z^Q) barrier).")


# ==============================================================================
# [I.2] Exact R_2(F)=4, Even-Odd Exterior Algebra, Free-Fermion & Circulant No-Go
# ==============================================================================

def verify_I2_ranks_and_exterior():
    set_tag("[I.2]")

    def build_M3_int(B, T):
        mat = [[0] * 9 for _ in range(9)]
        for j in range(3):
            for i in range(3):
                r = 3 * j + i
                mat[r][3 * j + i] += 1
                for k in range(3):
                    mat[r][3 * i + k] -= T[j][i] * B[j][k]
        return mat

    def submatrix(M, row_pairs, col_pairs):
        return [[M[3 * rj + ri][3 * cj + ci] for (ci, cj) in col_pairs] for (ri, rj) in row_pairs]

    rows_c1 = [(0, 0), (0, 1), (0, 2), (2, 1), (1, 0)]
    cols_c1 = [(1, 0), (0, 1), (0, 2), (2, 1), (1, 1)]
    rows_c2a = [(1, 0), (0, 1), (0, 2), (2, 0), (2, 1)]
    cols_c2a = [(1, 0), (0, 1), (0, 2), (1, 2), (2, 1)]
    rows_c2b = [(1, 0), (2, 0), (0, 1), (0, 2), (2, 1)]
    cols_c2b = [(1, 0), (2, 0), (0, 1), (0, 2), (2, 1)]

    test_params = [
        ([[1, 2, 3], [5, 1, 7], [11, 13, 1]], [[1, 17, 19], [23, 1, 29], [31, 37, 1]]),
        ([[1, -3, 0], [4, 1, -2], [0, 5, 1]], [[1, 0, 7], [-5, 1, 3], [2, -4, 1]]),
        ([[1, 5, -7], [2, 1, 3], [-1, 4, 1]], [[1, 0, 0], [9, 1, -6], [3, 8, 1]]),
    ]
    B0, T0 = test_params[0]
    S1 = submatrix(build_M3_int(B0, T0), rows_c1, cols_c1)
    for r in range(5):
        for c in range(r + 1, 5):
            ok(S1[r][c] == 0, "S1 lower-tri")
    ok(det_exact_int(S1) == T0[0][1] * B0[0][1] * B0[0][1], "det S1")

    B1, T1 = test_params[1]
    S2a = submatrix(build_M3_int(B1, T1), rows_c2a, cols_c2a)
    for r in range(5):
        for c in range(r + 1, 5):
            ok(S2a[r][c] == 0, "S2a lower-tri")
    ok(det_exact_int(S2a) == -T1[0][2] * B1[0][1], "det S2a")

    B2, T2 = test_params[2]
    S2b = submatrix(build_M3_int(B2, T2), rows_c2b, cols_c2b)
    for r in range(5):
        for c in range(r + 1, 5):
            ok(S2b[r][c] == 0, "S2b lower-tri")
    ok(det_exact_int(S2b) == 1, "det S2b")

    # Verify the symbolic diagonal entries explicitly across second distinct tuple
    B0b = [[1, -4, 2], [3, 1, -5], [7, -1, 1]]
    T0b = [[1, 3, -2], [5, 1, 4], [-3, 2, 1]]
    S1b = submatrix(build_M3_int(B0b, T0b), rows_c1, cols_c1)
    ok(all(S1b[r][c] == 0 for r in range(5) for c in range(r + 1, 5)), "S1b lower-tri")
    ok(det_exact_int(S1b) == T0b[0][1] * B0b[0][1] * B0b[0][1], "det S1b")

    # Case 3b: alpha = beta = (e1, e2, e3, e1) gives literal I_5
    T4 = [[1, 2, 3, 5], [7, 1, 11, 13], [17, 19, 1, 23], [29, 31, 37, 1]]
    alphas4 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 0)]
    betas4 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 0)]
    M4 = [[0] * 12 for _ in range(12)]
    for j in range(4):
        for r in range(3):
            M4[3 * j + r][3 * j + r] += 1
            for i in range(4):
                if alphas4[i][r]:
                    for c in range(3):
                        if betas4[j][c]:
                            M4[3 * j + r][3 * i + c] -= T4[j][i] * alphas4[i][r] * betas4[j][c]
    idx5 = [3 * 1 + 2, 3 * 0 + 1, 3 * 3 + 1, 3 * 0 + 2, 3 * 3 + 2]
    for r_i, r in enumerate(idx5):
        for c_i, c in enumerate(idx5):
            ok(M4[r][c] == (1 if r_i == c_i else 0), "I_5 minor")

    # Exhaustive F_2 confirmation of M_3 (4,096) and M_4 extensions (17,920)
    good_m3 = []
    for bmask in range(64):
        B = [[1, (bmask >> 0) & 1, (bmask >> 1) & 1],
             [(bmask >> 2) & 1, 1, (bmask >> 3) & 1],
             [(bmask >> 4) & 1, (bmask >> 5) & 1, 1]]
        for tmask in range(64):
            T = [[1, (tmask >> 0) & 1, (tmask >> 1) & 1],
                 [(tmask >> 2) & 1, 1, (tmask >> 3) & 1],
                 [(tmask >> 4) & 1, (tmask >> 5) & 1, 1]]
            rows = []
            for j in range(3):
                for i in range(3):
                    row = 1 << (3 * j + i)
                    if T[j][i]:
                        for k in range(3):
                            if B[j][k]:
                                row ^= 1 << (3 * i + k)
                    rows.append(row)
            rk = rank_f2_bitrows(rows)
            if bmask != 0:
                ok(rk >= 5, "M3 B!=I3 => rk>=5")
            elif rk <= 4:
                good_m3.append((B, T))
    ok(len(good_m3) == 10, "10 surviving M3")
    vecs3 = [(a, b, c) for a in range(2) for b in range(2) for c in range(2) if (a, b, c) != (0, 0, 0)]
    ext_count = 0
    for B3, T3 in good_m3:
        for a3 in vecs3:
            alphas = [(1, 0, 0), (0, 1, 0), (0, 0, 1), a3]
            for b3 in vecs3:
                if ((b3[0] * a3[0] + b3[1] * a3[1] + b3[2] * a3[2]) & 1) != 1:
                    continue
                betas = B3 + [list(b3)]
                for t4 in range(64):
                    T = [row[:] + [(t4 >> r) & 1] for r, row in enumerate(T3)]
                    T.append([(t4 >> 3) & 1, (t4 >> 4) & 1, (t4 >> 5) & 1, 1])
                    rows = []
                    for j in range(4):
                        for r in range(3):
                            row = 1 << (3 * j + r)
                            for i in range(4):
                                if T[j][i] and alphas[i][r]:
                                    for c in range(3):
                                        if betas[j][c]:
                                            row ^= 1 << (3 * i + c)
                            rows.append(row)
                    ok(rank_f2_bitrows(rows) >= 5, "M4 extension rk>=5")
                    ext_count += 1
    ok(ext_count == 17920, "17,920 extensions")

    # Even-Odd Exterior Algebra over Z and F_2
    def build_even_odd_exterior(k):
        ev = [m for m in range(1 << k) if (m.bit_count() & 1) == 0]
        od = [m for m in range(1 << k) if (m.bit_count() & 1) == 1]
        N = len(ev)
        ok(N == (1 << (k - 1)) and len(od) == N, "even/odd dims")

        def op_mat(is_L, from_list, to_list):
            idx_to = {m: i for i, m in enumerate(to_list)}
            res = []
            for t in range(k):
                bit = 1 << t
                below = bit - 1
                mat = [[0] * len(from_list) for _ in range(len(to_list))]
                for c_idx, mask in enumerate(from_list):
                    sgn = -1 if ((mask & below).bit_count() & 1) else 1
                    if is_L:
                        if not (mask & bit):
                            mat[idx_to[mask | bit]][c_idx] = sgn
                    else:
                        if mask & bit:
                            mat[idx_to[mask ^ bit]][c_idx] = sgn
                res.append(mat)
            return res

        L_eo = op_mat(True, ev, od)
        D_eo = op_mat(False, ev, od)
        L_oe = op_mat(True, od, ev)
        D_oe = op_mat(False, od, ev)
        return 2 * k, N, D_oe + L_oe, L_eo + D_eo, L_oe + D_oe, D_eo + L_eo

    for k in (1, 2, 3, 4, 5):
        M, N, Y_oe, X_eo, X_oe, Y_eo = build_even_odd_exterior(k)
        for i in range(M):
            Yi_oe = Y_oe[i]
            Yi_eo = Y_eo[i]
            for j in range(M):
                Xj_eo = X_eo[j]
                Xj_oe = X_oe[j]
                for r in range(N):
                    row_Yi = Yi_oe[r]
                    row_Xj = Xj_oe[r]
                    for c in range(N):
                        val = sum(row_Yi[t] * Xj_eo[t][c] + row_Xj[t] * Yi_eo[t][c] for t in range(N))
                        ok(val == (1 if (i == j and r == c) else 0), "even-odd Z identity")
        if k == 4:
            A_rows = []
            B_rows = []
            for i in range(8):
                for r in range(8):
                    rowA = 0
                    rowB = 0
                    for j in range(8):
                        for c in range(8):
                            if sum(Y_oe[i][r][t] * X_eo[j][t][c] for t in range(8)) & 1:
                                rowA |= 1 << (8 * j + c)
                            if sum(X_oe[i][r][t] * Y_eo[j][t][c] for t in range(8)) & 1:
                                rowB |= 1 << (8 * j + c)
                    A_rows.append(rowA)
                    B_rows.append(rowB)
            ok(rank_f2_bitrows(A_rows) == 8 and rank_f2_bitrows(B_rows) == 8, "64x64 F_2 rank 8")

    # R_4 <= 31: Even-Odd k=5 (10x16, ranks 16,16) + Lambda^3(Z^6) restricted (6x16, ranks 15,15)
    ok(comb(6, 3) == 20 and comb(6, 2) == 15 and comb(6, 4) == 15, "Lambda^3(Z^6) dims")
    b3 = [m for m in range(64) if m.bit_count() == 3]
    b2 = [m for m in range(64) if m.bit_count() == 2]
    b4 = [m for m in range(64) if m.bit_count() == 4]
    i2 = {m: idx for idx, m in enumerate(b2)}
    i4 = {m: idx for idx, m in enumerate(b4)}
    P6 = [[[0] * 15 for _ in range(20)] for _ in range(6)]
    R6 = [[[0] * 15 for _ in range(20)] for _ in range(6)]
    Sm6 = [[[0] * 15 for _ in range(20)] for _ in range(6)]
    Qm6 = [[[0] * 15 for _ in range(20)] for _ in range(6)]
    for i in range(6):
        bit = 1 << i
        below = bit - 1
        for r_idx, s_mask in enumerate(b3):
            sgn = -1 if ((s_mask & below).bit_count() & 1) else 1
            if s_mask & bit:
                t_idx = i2[s_mask ^ bit]
                P6[i][r_idx][t_idx] = sgn
                R6[i][r_idx][t_idx] = sgn
            else:
                u_idx = i4[s_mask | bit]
                Sm6[i][r_idx][u_idx] = sgn
                Qm6[i][r_idx][u_idx] = sgn
    for i in range(6):
        for j in range(6):
            for r in range(16):
                for c in range(16):
                    val = sum(P6[i][r][t] * R6[j][c][t] + Sm6[j][r][t] * Qm6[i][c][t] for t in range(15))
                    ok(val == (1 if (i == j and r == c) else 0), "Lambda^3(Z^6) restricted")
    # R_5 <= 96 < 128 < 2^{5 sqrt(2)}
    ok(50 > 49 and 96 < (1 << 7), "96 < 2^{5 sqrt(2)}")

    # Restricted 2^{2n} x 2^{2n} normal-ordered binary free-fermion vertex-operator ranks
    def vertex_f2_ranks(twoH, twoE, N_target):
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

        I_list = [x for x in states_up_to(twoH) if x[1] != 0][:N_target]
        E_list = states_up_to(twoE)[:N_target]
        ok(len(I_list) == N_target and len(E_list) == N_target, "vertex basis sizes")

        def binom2(nv, kv):
            return 1 if (0 <= kv <= nv and (kv & nv) == kv) else 0

        def bits_of(mask):
            out = []
            i = 0
            while mask:
                if mask & 1:
                    out.append(i)
                mask >>= 1
                i += 1
            return out

        def det_f2_small(mat):
            m = len(mat)
            rows = [sum((mat[r][c] & 1) << c for c in range(m)) for r in range(m)]
            return 1 if rank_f2_bitrows(rows) == m else 0

        C = [[0] * N_target for _ in range(N_target)]
        for a, (_, mI) in enumerate(I_list):
            bI = bits_of(mI)
            for b, (_, mJ) in enumerate(I_list):
                bJ = bits_of(mJ)
                if len(bI) == len(bJ):
                    C[a][b] = det_f2_small([[binom2(i + j, i) for j in bJ] for i in bI])
        ok(rank_f2_bitrows([sum(C[r][c] << c for c in range(N_target)) for r in range(N_target)]) == N_target,
           "C invertible mod 2")

        st_mid = states_up_to(twoE + twoH)
        memo_Y = {}

        def Y_entry(mI, m_out, m_in):
            key = (mI, m_out, m_in)
            if key in memo_Y:
                return memo_Y[key]
            bI = bits_of(mI)
            only_in = m_in & ~m_out
            only_out = m_out & ~m_in
            need = len(bI) - only_in.bit_count() - only_out.bit_count()
            if need < 0 or (need & 1):
                memo_Y[key] = 0
                return 0
            s_sz = need // 2
            both_bits = bits_of(m_in & m_out)
            if s_sz > len(both_bits):
                memo_Y[key] = 0
                return 0
            total = 0

            def rec_S(pos, chosen):
                nonlocal total
                if len(chosen) == s_sz:
                    S_mask = 0
                    for x in chosen:
                        S_mask |= 1 << x
                    K_bits = bits_of(only_out | S_mask)
                    D_bits = bits_of(only_in | S_mask)
                    mat = [[binom2(r, i) for r in K_bits] + [binom2(r + i, i) for r in D_bits] for i in bI]
                    total ^= det_f2_small(mat)
                    return
                if pos == len(both_bits) or len(chosen) + (len(both_bits) - pos) < s_sz:
                    return
                chosen.append(both_bits[pos])
                rec_S(pos + 1, chosen)
                chosen.pop()
                rec_S(pos + 1, chosen)

            rec_S(0, [])
            memo_Y[key] = total
            return total

        A_rows = [0] * (N_target * N_target)
        B_rows = [0] * (N_target * N_target)
        for i_idx, (hI2, mI) in enumerate(I_list):
            for j_idx, (hJ2, mJ) in enumerate(I_list):
                if mI.bit_count() != mJ.bit_count():
                    continue
                L = (hI2 + hJ2) // 2 - 1
                for al_idx, (hA2, mA) in enumerate(E_list):
                    for be_idx, (hB2, mB) in enumerate(E_list):
                        if hA2 != hB2:
                            continue
                        valA = 0
                        valB = 0
                        for hG2, mG in st_mid:
                            diffA = hB2 + hJ2 - hG2
                            if diffA >= 0 and not (diffA & 1):
                                a = diffA // 2
                                if a <= L and binom2(L, a):
                                    if Y_entry(mI, mA, mG):
                                        valA ^= Y_entry(mJ, mG, mB)
                            diffB = hG2 - hB2 - hI2
                            if not (diffB & 1):
                                a = L + 1 + (diffB // 2)
                                if 0 <= a <= L and binom2(L, a):
                                    if Y_entry(mJ, mA, mG):
                                        valB ^= Y_entry(mI, mG, mB)
                        ok((valA ^ valB) == (C[i_idx][j_idx] if al_idx == be_idx else 0), "vertex splitting")
                        if valA:
                            A_rows[i_idx * N_target + al_idx] |= 1 << (j_idx * N_target + be_idx)
                        if valB:
                            B_rows[i_idx * N_target + be_idx] |= 1 << (j_idx * N_target + al_idx)
        return rank_f2_bitrows(A_rows), rank_f2_bitrows(B_rows)

    for twoH, twoE, N_t, exp_rks in (
        (3, 1, 2, (3, 1)),
        (5, 4, 4, (9, 7)),
        (8, 8, 8, (41, 25)),
        (12, 12, 16, (183, 100)),
    ):
        ok(vertex_f2_ranks(twoH, twoE, N_t) == exp_rks, f"vertex ranks N={N_t}")

    # Abelian block-circulant no-go checks (Z_4, F_2^2 in char 2; Z_3 in char 3)
    def check_circulant(group_sub, M, N, p, C_blocks):
        D_blocks = []
        for g in range(M):
            neg_g = group_sub(0, g)
            if g == 0:
                D_blocks.append([[(1 if r == c else 0) - C_blocks[0][r][c] for c in range(N)] for r in range(N)])
            else:
                D_blocks.append([[-C_blocks[neg_g][r][c] for c in range(N)] for r in range(N)])
        A = [[0] * (M * N) for _ in range(M * N)]
        B = [[0] * (M * N) for _ in range(M * N)]
        for g in range(M):
            for h in range(M):
                d = group_sub(g, h)
                for r in range(N):
                    for c in range(N):
                        A[g * N + r][h * N + c] = C_blocks[d][r][c] % p
                        B[g * N + r][h * N + c] = D_blocks[d][r][c] % p
        for g in range(M):
            for h in range(M):
                for r in range(N):
                    for c in range(N):
                        val = (A[g * N + r][h * N + c] + B[h * N + r][g * N + c]) % p
                        ok(val == (1 if (g == h and r == c) else 0), "circulant identity")
        ok(rank_mod_p(A, p) + rank_mod_p(B, p) >= M * N, "circulant no-go")

    check_circulant(lambda g, h: (g - h) % 4, 4, 2, 2, [
        [[1, 0], [0, 0]], [[1, 1], [0, 0]], [[0, 1], [1, 0]], [[0, 0], [1, 1]]
    ])
    check_circulant(lambda g, h: g ^ h, 4, 2, 2, [
        [[1, 0], [0, 0]], [[0, 1], [0, 0]], [[0, 0], [1, 0]], [[1, 1], [1, 1]]
    ])
    check_circulant(lambda g, h: (g - h) % 3, 3, 2, 3, [
        [[1, 0], [0, 0]], [[0, 1], [2, 1]], [[1, 2], [1, 0]]
    ])

    print(f"[I.2] PASS: {TAG_COUNTS['[I.2]']} checks (R_2(F)=4, even-odd exterior, vertex ranks, circulant no-go).")


# ==============================================================================
# [I.3] Six-Site Octahedron K_{2,2,2} Multi-Profile Obstructions & Barriers
# ==============================================================================

OPP_EDGES = [(0, 3), (1, 2), (0, 5), (1, 4), (2, 5), (3, 4)]
SAME_EDGES = [(0, 2), (1, 3), (0, 4), (1, 5), (2, 4), (3, 5)]
ALL_EDGES = OPP_EDGES + SAME_EDGES
CUTS = [
    (1, 0, 1, 0, 1, 0),
    (0, 1, 1, 0, 1, 0),
    (1, 0, 0, 1, 1, 0),
    (1, 0, 1, 0, 0, 1),
]
EDGE_CUTS = [tuple(g for g in range(4) if CUTS[g][u] != CUTS[g][v]) for (u, v) in ALL_EDGES]
NONZERO_B = [b for b in product((-1, 0, 1), repeat=3) if b != (0, 0, 0)]


def shore_caps(widths):
    caps = {}
    for mask in range(64):
        b = tuple(((mask >> (2 * i)) & 1) - ((mask >> (2 * i + 1)) & 1) for i in range(3))
        cap = sum(widths[idx] for idx, (u, v) in enumerate(ALL_EDGES) if ((mask >> u) & 1) != ((mask >> v) & 1))
        if b not in caps or cap < caps[b]:
            caps[b] = cap
    return caps


def passes_all_odd_lipschitz_weighted(profiles_caps, n, weights):
    K = len(profiles_caps)

    def wl1_sum(b1, b2):
        return sum(weights[i] * abs(b1[i] + b2[i]) for i in range(3))

    cands = [
        [b for b in NONZERO_B if caps[b] < n * sum(weights[i] * abs(b[i]) for i in range(3))]
        for caps in profiles_caps
    ]
    chosen = []

    def dfs(idx):
        if idx == K:
            return list(chosen)
        caps_i = profiles_caps[idx]
        for b in cands[idx]:
            ci = caps_i[b]
            if all(ci + profiles_caps[j][bj] < n * wl1_sum(b, bj) for j, bj in enumerate(chosen)):
                chosen.append(b)
                res = dfs(idx + 1)
                if res is not None:
                    return res
                chosen.pop()
        return None

    wit = dfs(0)
    return (wit is None, wit)


def verify_I3_octahedron():
    set_tag("[I.3]")

    # --- Q_2(4, 4, 1) < R: H <= 3 exclusion for all n >= 1 + barrier ---
    R = Q(1204575935, ipow(10, 8))
    ok(ipow(3, 200) < (1 << 317) and ipow(3, 50) > (1 << 79), "log2(3) bracket")
    t_lo = Q(79, 50)
    t_hi = Q(317, 200)
    pts12 = [
        ((9, 0), (7, 0), (1, 0), (1, 0)),
        ((7, 0), (9, 0), (1, 0), (1, 0)),
        ((1, 0), (1, 0), (9, 0), (7, 0)),
        ((1, 0), (1, 0), (7, 0), (9, 0)),
        ((5, 1), (3, 1), (5, -1), (3, -1)),
        ((5, 1), (3, 1), (3, -1), (5, -1)),
        ((3, 1), (5, 1), (5, -1), (3, -1)),
        ((3, 1), (5, 1), (3, -1), (5, -1)),
        ((5, -1), (3, -1), (5, 1), (3, 1)),
        ((5, -1), (3, -1), (3, 1), (5, 1)),
        ((3, -1), (5, -1), (5, 1), (3, 1)),
        ((3, -1), (5, -1), (3, 1), (5, 1)),
    ]
    ok(Q(1, 1) < 3 - t_hi and 3 - t_lo < 5 - t_hi and 5 - t_lo < 3 + t_lo, "coord order 1")
    ok(3 + t_hi < 5 + t_lo and 5 + t_hi < Q(7, 1) < Q(9, 1), "coord order 2")
    order_key = {(1, 0): 0, (3, -1): 1, (5, -1): 2, (3, 1): 3, (5, 1): 4, (7, 0): 5, (9, 0): 6}
    two_R = 2 * R
    valid_masks = []
    for mask in range(1, 1 << 12):
        c_sum = 0
        t_sum = 0
        for coord in range(4):
            best = (-1, 0, 0)
            for idx in range(12):
                if (mask >> idx) & 1:
                    pair = pts12[idx][coord]
                    okey = order_key[pair]
                    if okey > best[0]:
                        best = (okey, pair[0], pair[1])
            c_sum += best[1]
            t_sum += best[2]
        if min(c_sum + t_sum * t_lo, c_sum + t_sum * t_hi) <= two_R:
            valid_masks.append(mask)
    valid_masks.sort(key=lambda m: m.bit_count(), reverse=True)
    max_v = []
    for m in valid_masks:
        if not any((m & M0) == m for M0 in max_v):
            max_v.append(m)
    full12 = (1 << 12) - 1
    no3 = True
    for i in range(len(max_v)):
        m1 = max_v[i]
        for j in range(i, len(max_v)):
            rem = full12 ^ (m1 | max_v[j])
            for k in range(j, len(max_v)):
                if (max_v[k] & rem) == rem:
                    no3 = False
    ok(no3, "Q_2(4,4,1) no 3-cover of 12 points")

    def make_q2_edges(u_half, v_half, a):
        w = [a] * 12
        w[0] = w[1] = u_half
        w[6] = w[7] = v_half
        return w

    q2_widths = [make_q2_edges(12, 0, 3), make_q2_edges(8, 4, 3), make_q2_edges(4, 8, 3), make_q2_edges(0, 12, 3)]
    ok(all(sum(ew) == 48 and all(x >= 0 for x in ew) for ew in q2_widths), "q2 edge sums")
    ok_q2, wit_q2 = passes_all_odd_lipschitz_weighted([shore_caps(ew) for ew in q2_widths], 4, (4, 4, 1))
    ok(ok_q2 and wit_q2 is None and 48 * 22 + 4 < R * 88, "Q_2(4,4,1) n=4/88 barrier")

    # --- 5A + 12B + C_w log_2 K < 39n: H <= 3 exclusion for all n >= 1 + barrier ---
    tests = sorted({p for y in range(5) for p in permutations((8 + y, 8 - y, y, y))})
    ok(len(tests) == 46, "46 test permutations")
    masks = set()
    for b0 in range(13):
        rem0 = 311 - 19 * b0
        if rem0 < 0:
            continue
        for b1 in range(13):
            rem1 = rem0 - 5 * b1
            if rem1 < 0:
                continue
            for b2 in range(13):
                rem2 = rem1 - 5 * b2
                if rem2 < 0:
                    continue
                b3 = min(12, rem2 // 5)
                m = 0
                for idx, t in enumerate(tests):
                    if b0 >= t[0] and b1 >= t[1] and b2 >= t[2] and b3 >= t[3]:
                        m |= 1 << idx
                if m:
                    masks.add(m)
    maximal = []
    for m in sorted(masks, key=lambda x: x.bit_count(), reverse=True):
        if not any((m & M0) == m for M0 in maximal):
            maximal.append(m)
    ok(len(maximal) == 179, "179 maximal masks")
    full46 = (1 << 46) - 1
    by_bit = [[] for _ in range(46)]
    for idx, m in enumerate(maximal):
        for b in range(46):
            if (m >> b) & 1:
                by_bit[b].append(idx)

    def can_cover(missing, k):
        if missing == 0:
            return True
        if k == 0:
            return False
        if k == 1:
            b0 = (missing & -missing).bit_length() - 1
            return any((maximal[idx] & missing) == missing for idx in by_bit[b0])
        best_b = min((b for b in range(46) if (missing >> b) & 1), key=lambda b: len(by_bit[b]))
        cands = sorted({maximal[idx] & missing for idx in by_bit[best_b]}, key=lambda x: x.bit_count(), reverse=True)
        pruned = []
        for c in cands:
            if not any((c & p) == c for p in pruned):
                pruned.append(c)
        return any(can_cover(missing ^ c, k - 1) for c in pruned)

    ok((not can_cover(full46, 3)) and can_cover(full46, 4), "M=4 budget-311 cover")
    ok(ipow(129, 70) < 2 * ipow(128, 70), "n>=28 rounding bound")
    ok(Q(3, 10) > Q(34, 140) and Q(10, 39) > Q(34, 140), "slack margins")

    def nearest_m(y, n_val):
        target = 1 << (y * n_val)
        lo, hi = 1, 1 << n_val
        while lo < hi:
            mid = (lo + hi) // 2
            if ipow(mid * (mid + 1), 2) >= target:
                hi = mid
            else:
                lo = mid + 1
        return lo

    M_BIG = 1 << 60
    ub_cache = {}

    def u_bounds(w, n_val, C_num, C_den):
        key = (w, n_val, C_num, C_den)
        if key in ub_cache:
            return ub_cache[key]
        E = (39 * n_val - w) * C_den
        rhs = ipow(M_BIG, C_num)
        lo, hi = 0, M_BIG
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if (ipow(mid, C_num) << E) <= rhs:
                lo = mid
            else:
                hi = mid - 1
        v_lo = lo
        v_hi = v_lo if ((ipow(v_lo, C_num) << E) == rhs) else v_lo + 1
        ub_cache[key] = (v_lo, v_hi)
        return v_lo, v_hi

    SCALE = 1000
    for C_num, C_den, exp_exc in ((20, 1, 7), (39, 2, 9)):
        exc_list = []
        for n_val in range(1, 28):
            ms = [nearest_m(y, n_val) for y in range(5)]
            L = [0] * 13
            for y in range(5):
                p_m = ipow(ms[y], SCALE)
                L[y] = p_m.bit_length() - 1
            for y in range(5, 9):
                p_m = ipow(ms[8 - y], SCALE)
                L[y] = 2 * n_val * SCALE - (p_m - 1).bit_length()
            for y in range(9, 13):
                p_m = ipow(ms[y - 8], SCALE)
                L[y] = 2 * n_val * SCALE + p_m.bit_length() - 1
            # Precompute threshold of y0 and q-sums using unique D_ub values
            w_max = 39 * n_val - 1
            for B in range(0, w_max // 12 + 1):
                max_A = (w_max - 12 * B) // 5
                for A in range(0, max_A + 1):
                    w = 5 * A + 12 * B
                    D_ub = (SCALE * (39 * n_val - w) * C_den + C_num - 1) // C_num
                    # Quick upper check before computing triple sum:
                    if 19 * 12 + 5 * 36 < 312:
                        continue
                    y0 = 0
                    thr0 = SCALE * B + D_ub
                    for y in range(12, -1, -1):
                        if L[y] <= thr0:
                            y0 = y
                            break
                    # Minimum possible sum of 3 indices for budget >= 312
                    need_123 = ceil_div(312 - 19 * y0, 5)
                    if need_123 > 36:
                        continue
                    q = [max(0, (L[y] - D_ub + SCALE - 1) // SCALE) for y in range(13)]
                    cap = 2 * A + B
                    hit = False
                    for y1 in range(13):
                        q1 = q[y1]
                        if q1 > cap:
                            continue
                        for y2 in range(y1, 13):
                            q12 = q1 + q[y2]
                            if q12 > cap:
                                continue
                            y3_min = max(y2, need_123 - y1 - y2)
                            if y3_min <= 12 and q12 + q[y3_min] <= cap:
                                hit = True
                                break
                        if hit:
                            break
                    if hit:
                        exc_list.append((n_val, A, B, w))
        ok(len(exc_list) == exp_exc, f"exceptional count {exp_exc}")
        for n_val, A, B, w in exc_list:
            v_lo_self, _ = u_bounds(w, n_val, C_num, C_den)
            rem_ub = M_BIG - v_lo_self
            max_w = -1
            for wp in range(0, 39 * n_val):
                v_lo_p, _ = u_bounds(wp, n_val, C_num, C_den)
                if v_lo_p < rem_ub:
                    max_w = wp
            best_r0 = Q(0, 1)
            for Bp in range(0, max_w // 12 + 1):
                v_lo_p, _ = u_bounds(12 * Bp, n_val, C_num, C_den)
                r0 = Q((1 << Bp) * M_BIG, (1 << (3 * n_val)) * v_lo_p)
                if r0 > best_r0:
                    best_r0 = r0
            bound0 = Q(1 << B, 1 << (3 * n_val)) + Q(rem_ub, M_BIG) * best_r0
            best_r1 = Q(0, 1)
            for Bp in range(0, max_w // 12 + 1):
                for Ap in range(0, (max_w - 12 * Bp) // 5 + 1):
                    v_lo_p, _ = u_bounds(5 * Ap + 12 * Bp, n_val, C_num, C_den)
                    r1 = Q((1 << (Ap + Bp)) * M_BIG, (1 << (3 * n_val)) * v_lo_p)
                    if r1 > best_r1:
                        best_r1 = r1
            bound1 = Q(1 << ((2 * A + B) // 3), 1 << (3 * n_val)) + Q(rem_ub, M_BIG) * best_r1
            ok(min(bound0, bound1) < 1, f"small-width exc ({n_val},{A},{B})")

    caps_54 = []
    for a, b in ((5, 27), (12, 24), (22, 20), (34, 15)):
        ok(5 * (6 * a) + 12 * (6 * b) <= 2100 < 39 * 54, "n=54 cost")
        caps_54.append(shore_caps([b] * 6 + [a] * 6))
    ok_54, wit_54 = passes_all_odd_lipschitz_weighted(caps_54, 54, (1, 1, 1))
    ok(ok_54 and wit_54 is None and 2100 * 7 + 40 < 39 * 378, "n=54/378 barrier")

    # --- Unconditional H <= 5 bound: 201/50 n - 24/25 (172 exact Farkas duals) ---
    def solve_lp_and_dual(c, A, b):
        m = len(A)
        n = len(c)
        art_rows = [i for i in range(m) if b[i] < 0]
        n_art = len(art_rows)
        tot_vars = n + m + n_art
        tab = []
        basis = []
        art_idx = n + m
        for i in range(m):
            row = [Q(0, 1)] * (tot_vars + 1)
            if b[i] >= 0:
                for j in range(n):
                    row[j] = Q(A[i][j], 1)
                row[n + i] = Q(1, 1)
                row[-1] = b[i] if isinstance(b[i], Q) else Q(b[i], 1)
                basis.append(n + i)
            else:
                for j in range(n):
                    row[j] = -Q(A[i][j], 1)
                row[n + i] = Q(-1, 1)
                row[art_idx] = Q(1, 1)
                row[-1] = -(b[i] if isinstance(b[i], Q) else Q(b[i], 1))
                basis.append(art_idx)
                art_idx += 1
            tab.append(row)

        def pivot(pr, pc):
            pv = tab[pr][pc]
            piv_row = [fdiv(v, pv) for v in tab[pr]]
            tab[pr] = piv_row
            nz = [j for j, val in enumerate(piv_row) if val != 0]
            for i in range(len(tab)):
                if i != pr and tab[i][pc] != 0:
                    f = tab[i][pc]
                    ri = tab[i]
                    for j in nz:
                        ri[j] -= f * piv_row[j]
            basis[pr] = pc

        def run_simplex(obj_row, allowed_cols):
            tab.append(obj_row)
            while True:
                last = tab[-1]
                pc = -1
                for j in range(allowed_cols):
                    if last[j] < 0:
                        pc = j
                        break
                if pc == -1:
                    break
                pr = -1
                best_ratio = None
                for i in range(m):
                    if tab[i][pc] > 0:
                        ratio = fdiv(tab[i][-1], tab[i][pc])
                        if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[pr]):
                            best_ratio = ratio
                            pr = i
                assert pr != -1
                pivot(pr, pc)
            return tab.pop()

        if n_art > 0:
            obj1 = [Q(0, 1)] * (tot_vars + 1)
            for j in range(n + m, tot_vars):
                obj1[j] = Q(1, 1)
            for i in range(m):
                if basis[i] >= n + m:
                    for j in range(tot_vars + 1):
                        obj1[j] -= tab[i][j]
            res1 = run_simplex(obj1, tot_vars)
            if res1[-1] < 0:
                return ("INFEAS", [res1[n + i] for i in range(m)])
            for i in range(m):
                if basis[i] >= n + m:
                    for j in range(n + m):
                        if tab[i][j] != 0:
                            pivot(i, j)
                            break

        obj2 = [-Q(c[j], 1) for j in range(n)] + [Q(0, 1)] * (m + n_art + 1)
        for i in range(m):
            if basis[i] < n:
                f = obj2[basis[i]]
                if f != 0:
                    ti = tab[i]
                    for j in range(tot_vars + 1):
                        obj2[j] -= f * ti[j]
        res2 = run_simplex(obj2, n + m)
        return ("OPT", res2[-1], [res2[n + i] for i in range(m)])

    def build_pair_constrs(t, g, h, n_vars):
        k, l = [idx for idx in range(4) if idx not in (g, h)]
        specs = [
            ({t: 1}, 2), ({t: 1, g: -1}, -1), ({t: 1, h: -1}, -1), ({t: 1, g: -1, h: -1}, -4),
            ({t: 1, k: -2}, 0), ({t: 1, l: -2}, 0), ({t: 1, g: -1, k: -1}, -2),
            ({t: 1, g: -1, l: -1}, -2), ({t: 1, h: -1, k: -1}, -2), ({t: 1, h: -1, l: -1}, -2),
        ]
        out = []
        for coeffs, rhs in specs:
            r = [0] * n_vars
            for idx, val in coeffs.items():
                r[idx] = val
            out.append((r, Q(rhs, 1)))
        return out

    def build_half23_constrs(t, n_vars):
        specs = [
            ({t: 1}, 1), ({t: 1, 2: -1}, -2), ({t: 1, 0: -1}, 0), ({t: 1, 1: -1}, 0),
            ({t: 1, 3: -1}, -1), ({t: 1, 2: -1, 3: -1}, -4), ({t: 1, 3: -1, 0: -1}, -2), ({t: 1, 3: -1, 1: -1}, -2),
        ]
        out = []
        for coeffs, rhs in specs:
            r = [0] * n_vars
            for idx, val in coeffs.items():
                r[idx] = val
            out.append((r, Q(rhs, 1)))
        return out

    def certify_lemma(pairs, include_half23, c0, c1, extra_constrs=None):
        n_terms = len(pairs) + (1 if include_half23 else 0)
        n_opt = 0
        n_infeas = 0
        for mask in range(1, 1 << n_terms):
            act = [i for i in range(n_terms) if (mask >> i) & 1]
            n_vars = 4 + len(act)
            A = [[1, 1, 1, 1] + [0] * len(act)]
            b0 = [Q(8, 1)]
            if extra_constrs:
                for coeffs, rhs in extra_constrs:
                    r = [0] * n_vars
                    for idx, val in coeffs.items():
                        r[idx] = val
                    A.append(r)
                    b0.append(Q(rhs, 1))
            for pos, term_i in enumerate(act):
                t_idx = 4 + pos
                constrs = (build_pair_constrs(t_idx, pairs[term_i][0], pairs[term_i][1], n_vars)
                           if term_i < len(pairs) else build_half23_constrs(t_idx, n_vars))
                for r, rhs in constrs:
                    A.append(r)
                    b0.append(rhs)
            c = [0, 0, 0, 0] + [1] * len(act)
            b_mid = list(b0)
            b_mid[0] = Q(81, 10)
            res = solve_lp_and_dual(c, A, b_mid)
            if res[0] == "INFEAS":
                b_hi = list(b0)
                b_hi[0] = Q(41, 5)
                res_hi = solve_lp_and_dual(c, A, b_hi)
                ok(res_hi[0] == "INFEAS", "Farkas infeas")
                v = res_hi[1]
                ok(all(vi >= 0 for vi in v), "v >= 0")
                for j in range(n_vars):
                    ok(sum(v[i] * A[i][j] for i in range(len(A))) >= 0, "v^T A >= 0")
                ok(sum(v[i] * b_hi[i] for i in range(len(A))) < 0, "v^T b < 0")
                n_infeas += 1
            else:
                _, _, u = res
                ok(all(ui >= 0 for ui in u), "u >= 0")
                for j in range(n_vars):
                    ok(sum(u[i] * A[i][j] for i in range(len(A))) >= c[j], "u^T A >= c")
                val_0 = sum(u[i] * b0[i] for i in range(len(A)))
                ok(val_0 <= c0 and val_0 + u[0] * Q(1, 5) <= c0 + c1 * Q(1, 5), "dual obj bound")
                n_opt += 1
        ok(n_opt + n_infeas == (1 << n_terms) - 1, "all subsets")
        return n_opt, n_infeas

    all6 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    cross4 = [(0, 2), (0, 3), (1, 2), (1, 3)]
    ok(certify_lemma(all6, False, Q(3, 1), Q(3, 2)) == (63, 0), "Lemma all6")
    ok(certify_lemma(cross4, False, Q(2, 1), Q(1, 1)) == (15, 0), "Lemma cross4")
    ok(certify_lemma(cross4, True, Q(8, 3), Q(4, 3)) == (31, 0), "Lemma half")
    ok(certify_lemma(all6, False, Q(2, 1), Q(2, 1),
                     extra_constrs=[({0: -1}, -3), ({1: -1}, -1), ({2: -1}, -1), ({3: -1}, -1)]) == (55, 8),
       "Lemma ep")

    ok(ipow(3, 5) < (1 << 8), "log2(3/2) < 3/5")
    S_c2_const, S_c2_err = Q(4, 1) + fdiv(Q(1, 25), 2), fdiv(Q(48, 25), 2)
    S_c1_const, S_c1_err = Q(4, 1) + fdiv(Q(2, 19), 2), fdiv(Q(192, 95), 2)
    S_c3_const, S_c3_err = Q(4, 1) + fdiv(Q(2, 7), 2), fdiv(Q(64, 35), 2)
    ok(S_c2_const == Q(201, 50) and S_c2_err == Q(24, 25), "Case 2 exact")
    ok(S_c1_const == Q(77, 19) and S_c1_err == Q(96, 95), "Case 1 exact")
    ok(2 * (S_c1_const - S_c2_const) > (S_c1_err - S_c2_err), "Case 1 dominates n>=2")
    ok(S_c3_const == Q(29, 7) and S_c3_err == Q(32, 35), "Case 3 exact")
    ok(S_c3_const > S_c2_const and S_c3_err < S_c2_err, "Case 3 dominates n>=1")
    ok(S_c2_const * 49 - S_c2_err > 4 * 49 and S_c2_const - Q(4, 1) < Q(1, 10), "n>=49 strict > 4")

    def row_to_edges(row):
        S = sum(row)
        widths = []
        for g, h in EDGE_CUTS:
            num = 3 * (row[g] + row[h]) - S
            ok(num >= 0 and num % 12 == 0, "valid edge width")
            widths.append(num // 12)
        return widths

    # Refutation of 45n/11 5-profile family at n = 44 via explicit odd 1-Lipschitz function
    ref_rows = [(132, 64, 64, 100), (64, 132, 64, 100), (64, 64, 132, 100), (76, 76, 76, 132), (112, 112, 112, 24)]
    ref_caps = [shore_caps(row_to_edges(r)) for r in ref_rows]
    ok_ref, wit_ref = passes_all_odd_lipschitz_weighted(ref_caps, 44, (1, 1, 1))
    ok((not ok_ref) and wit_ref is not None, "45n/11 defeated")
    for i in range(5):
        for j in range(5):
            bi, bj = wit_ref[i], wit_ref[j]
            ok(ref_caps[i][bi] + ref_caps[j][bj] + 2 <= 44 * (abs(bi[0] + bj[0]) + abs(bi[1] + bj[1]) + abs(bi[2] + bj[2])),
               "pairwise margin +1/44")
    all27 = list(product((-1, 0, 1), repeat=3))

    def L_val(x):
        return max(
            Q(ref_caps[j][wit_ref[j]] + 1, 44) - (abs(x[0] - wit_ref[j][0]) + abs(x[1] - wit_ref[j][1]) + abs(x[2] - wit_ref[j][2]))
            for j in range(5)
        )

    f_map = {x: fdiv(L_val(x) - L_val((-x[0], -x[1], -x[2])), 2) for x in all27}
    for x in all27:
        ok(f_map[x] == -f_map[(-x[0], -x[1], -x[2])], "f odd")
        for y in all27:
            ok(abs(f_map[x] - f_map[y]) <= abs(x[0] - y[0]) + abs(x[1] - y[1]) + abs(x[2] - y[2]), "f 1-Lip")
    for j in range(5):
        ok(f_map[wit_ref[j]] >= Q(ref_caps[j][wit_ref[j]] + 1, 44), "f beats profile j")

    # Explicit n = 16, cost 66 = 33n/8 5-profile barrier
    n16_rows = [(48, 24, 24, 36), (24, 48, 24, 36), (24, 24, 48, 36), (28, 28, 28, 48), (40, 40, 40, 12)]
    n16_edges = [row_to_edges(r) for r in n16_rows]
    ok(all(sum(ew) == 66 and all(x >= 0 for x in ew) for ew in n16_edges), "n=16 cost 66")
    ok_n16, wit_n16 = passes_all_odd_lipschitz_weighted([shore_caps(ew) for ew in n16_edges], 16, (1, 1, 1))
    ok(ok_n16 and wit_n16 is None and 33 * 33 < 18 * 8 * 8, "n=16 33n/8 barrier")

    # 3x2x2x3 non-submodular F_2 tensor: r_A r_D = 9 > 8 = r_AB r_AC
    u1 = [[1, 0], [0, 1], [1, 1]]
    u2 = [[0, 1], [1, 0], [0, 0]]
    v1 = [[1, 0, 0], [0, 1, 0]]
    v2 = [[1, 0, 0], [0, 0, 1]]
    T = [[[[(u1[a][b] * v1[c][d]) ^ (u2[a][b] * v2[c][d]) for d in range(3)] for c in range(2)] for b in range(2)] for a in range(3)]
    rA = rank_f2_bitrows([sum((T[a][b][c][d] << (6 * b + 3 * c + d)) for b in range(2) for c in range(2) for d in range(3)) for a in range(3)])
    rD = rank_f2_bitrows([sum((T[a][b][c][d] << (4 * a + 2 * b + c)) for a in range(3) for b in range(2) for c in range(2)) for d in range(3)])
    rAB = rank_f2_bitrows([sum((T[a][b][c][d] << (3 * c + d)) for c in range(2) for d in range(3)) for a in range(3) for b in range(2)])
    rAC = rank_f2_bitrows([sum((T[a][b][c][d] << (3 * b + d)) for b in range(2) for d in range(3)) for a in range(3) for c in range(2)])
    ok((rA, rD, rAB, rAC) == (3, 3, 2, 4) and rA * rD == 9 > 8 == rAB * rAC, "non-submodular F_2 tensor")

    print(f"[I.3] PASS: {TAG_COUNTS['[I.3]']} checks (octahedron 39n, Q_2(4,4,1), 201n/50-24/25, 172 Farkas duals, barriers).")


# ==============================================================================
# Shared Part II Finite-Field & Ternary Matrix Helpers
# ==============================================================================

def mul3(c, x):
    return tuple((c * b) % 3 for b in x)


def up3(x, k):
    return (x[0], x[1], (x[2] + k) % 3)


def outer3(x, y, c=1):
    return tuple((c * s * t) % 3 for s in x for t in y)


def add3(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def sub3(a, b):
    return tuple((x - y) % 3 for x, y in zip(a, b))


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


def factors3(x):
    k = next(i for i in range(9) if x[i])
    ly = mul3(x[k], (x[k % 3], x[k % 3 + 3], x[k % 3 + 6]))
    ry = (x[3 * (k // 3)], x[3 * (k // 3) + 1], x[3 * (k // 3) + 2])
    assert outer3(ly, ry) == x
    return ly, ry


def normalize3(x):
    lead = next(a % 3 for a in x if a % 3)
    return tuple((lead * a) % 3 for a in x)


def dot3(u, v):
    return sum(a * b for a, b in zip(u, v)) % 3


def rk2_f3(m):
    if (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % 3:
        return 2
    return 1 if any(m[r][c] % 3 for r in range(2) for c in range(2)) else 0


def mul2_f3(a, b):
    return (
        ((a[0][0] * b[0][0] + a[0][1] * b[1][0]) % 3, (a[0][0] * b[0][1] + a[0][1] * b[1][1]) % 3),
        ((a[1][0] * b[0][0] + a[1][1] * b[1][0]) % 3, (a[1][0] * b[0][1] + a[1][1] * b[1][1]) % 3),
    )


def span_set_f2(basis):
    s = {0}
    for v in basis:
        s |= {x ^ v for x in s}
    return s


def dot_f2(x, y):
    return (x & y).bit_count() & 1


def mat_vec_f2(mat, v):
    res = 0
    for i, row in enumerate(mat):
        if dot_f2(row, v):
            res |= 1 << i
    return res


def mul_f8(a, b):
    t = 0
    while b:
        if b & 1:
            t ^= a
        a <<= 1
        if a >= 8:
            a ^= 11
        b >>= 1
    return t


POW8 = [1]
for _ in range(6):
    POW8.append(mul_f8(POW8[-1], 2))
INV8 = [0] * 8
for _a in range(1, 8):
    for _b in range(1, 8):
        if mul_f8(_a, _b) == 1:
            INV8[_a] = _b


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
                f = m[i][col]
                m[i] = [m[i][j] ^ mul_f8(f, m[r][j]) for j in range(nc)]
        r += 1
    return r


def mul_f64(a, b):
    t = 0
    while b:
        if b & 1:
            t ^= a
        a <<= 1
        if a >= 64:
            a ^= 67
        b >>= 1
    return t


INV64 = [0] * 64
for _a in range(1, 64):
    for _b in range(1, 64):
        if mul_f64(_a, _b) == 1:
            INV64[_a] = _b
            break


E_V, F_V, H_V = (1, 0, 0), (0, 1, 0), (0, 0, 1)
G_V, W_V = (1, 1, 1), (1, 2, 1)
H_MAT = outer3(H_V, H_V)


def gap3(x, y):
    return rk3(sub3(add3(H_MAT, x), y))


def sep3(x, y):
    return all(minor2_3(u, v) != 0 for u, v in zip(factors3(x), factors3(y)))


def share3(x, y):
    return sum(1 for u, v in zip(factors3(x), factors3(y)) if u in (v, mul3(2, v)))


def corners3(p, q, r, s):
    for a, d, b, c in product(range(3), repeat=4):
        if a == d or b == c:
            continue
        A, D, B, F = up3(p, a), up3(p, d), up3(q, b), up3(q, c)
        if det3_vecs(r, A, B) or det3_vecs(r, D, F) or det3_vecs(s, A, F) or det3_vecs(s, D, B):
            continue
        assert all(det3_vecs(*v) != 0 for v in combinations((A, D, B, F), 3))
        yield A, D, B, F


def direct4(p, q, r, s):
    if not all(sep3(i, j) for i, j in combinations((p, q, r, s), 2)):
        return False
    u, v = zip(*(factors3(t) for t in (p, q, r, s)))
    for xs, ys in product(corners3(*u), corners3(*v)):
        if all(any(gap3(z, outer3(x, y, b)) == 1 for b in (1, 2))
               for x, y, z in zip(xs, ys, (p, p, q, q))):
            return True
    return False


def paired4(p, q, r, s):
    for x, y in product((E_V, F_V, G_V, W_V), repeat=2):
        if not all(sep3(outer3(x, y), u) for u in (p, q, r, s)):
            continue
        for a, b in product(range(3), repeat=2):
            for sc in (1, 2):
                t = outer3(up3(x, a), up3(y, b), sc)
                if direct4(p, q, r, t) and direct4(p, q, s, t):
                    return True
    return False


def paired_row_cost(ra, rb, ca, cb):
    if sep3(ca, cb):
        for x, y in product((E_V, F_V, G_V, W_V), repeat=2):
            if not all(sep3(outer3(x, y), u) for u in (ra, ca, cb)):
                continue
            for a, b in product(range(3), repeat=2):
                for sc in (1, 2):
                    rs = outer3(up3(x, a), up3(y, b), sc)
                    if direct4(ra, rs, ca, cb) and direct4(rb, rs, ca, cb):
                        return 2
        raise AssertionError("no 2-step row witness")
    for x, y in product((E_V, F_V, G_V, W_V), repeat=2):
        if not all(sep3(outer3(x, y), u) for u in (ra, ca, cb)):
            continue
        for a, b in product(range(3), repeat=2):
            for sc in (1, 2):
                cs = outer3(up3(x, a), up3(y, b), sc)
                try:
                    if paired_row_cost(ra, rb, ca, cs) == 2 and paired_row_cost(ra, rb, cb, cs) == 2:
                        return 4
                except AssertionError:
                    pass
    raise AssertionError("no 4-step row witness")


def paired_col_cost(ra, rb, ca, cb):
    if sep3(ra, rb):
        for x, y in product((E_V, F_V, G_V, W_V), repeat=2):
            if not all(sep3(outer3(x, y), u) for u in (ca, ra, rb)):
                continue
            for a, b in product(range(3), repeat=2):
                for sc in (1, 2):
                    cs = outer3(up3(x, a), up3(y, b), sc)
                    if direct4(ra, rb, ca, cs) and direct4(ra, rb, cb, cs):
                        return 2
        raise AssertionError("no 2-step col witness")
    for x, y in product((E_V, F_V, G_V, W_V), repeat=2):
        if not all(sep3(outer3(x, y), u) for u in (ca, ra, rb)):
            continue
        for a, b in product(range(3), repeat=2):
            for sc in (1, 2):
                rs = outer3(up3(x, a), up3(y, b), sc)
                try:
                    if paired_col_cost(ra, rs, ca, cb) == 2 and paired_col_cost(rb, rs, ca, cb) == 2:
                        return 4
                except AssertionError:
                    pass
    raise AssertionError("no 4-step col witness")


# ==============================================================================
# [II.1] Three-Interval Geometry, Algebra A_5 & 55-Matrix Polarity Completion
# ==============================================================================

def verify_II1_three_intervals_and_A5():
    set_tag("[II.1]")
    pg2 = sorted({normalize3(v) for v in product(range(3), repeat=3) if v != (0, 0, 0)})
    ok(len(pg2) == 13, "PG(2,3) size 13")
    I3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    Z3 = (0,) * 9
    I2_3 = mul3(2, I3)

    P_list = []
    P_map = {}
    L_list = []
    L_map = {}
    for p in pg2:
        for q in pg2:
            d = dot3(q, p)
            if d != 0:
                P = outer3(p, q, d)
                ok(rk3(P) == 1 and rk3(sub3(I3, P)) == 2, "rank-1 idem")
                P_list.append((p, q, P))
                P_map[(p, q)] = P
                L = sub3(I3, outer3(q, p, d))
                ok(rk3(L) == 2 and rk3(sub3(I3, L)) == 1, "rank-2 idem")
                L_list.append((p, q, L))
                L_map[(p, q)] = L
    ok(len(P_list) == 117 and len(L_list) == 117, "117 + 117 idems")

    int_0_I = {Z3, I3} | {P for _, _, P in P_list} | {L for _, _, L in L_list}
    int_0_2I = {mul3(2, X) for X in int_0_I}
    int_I_2I = {add3(I3, X) for X in int_0_I}
    ok(len(int_0_I) == 236 and len(int_0_2I) == 236 and len(int_I_2I) == 236, "236 each")
    ok(len(int_0_I | int_0_2I | int_I_2I) == 705, "705 total sites")

    opp_count = 0
    semi_count = 0
    inc_count = 0
    for l, m, L in L_list:
        for p, q, P in P_list:
            lp = dot3(l, p) != 0
            mq = dot3(m, q) != 0
            ok(rk3(sub3(L, mul3(2, P))) == (3 if (lp and mq) else 2), "rk(L-2P)")
            if lp and mq:
                opp_count += 1
            elif lp ^ mq:
                semi_count += 1
            else:
                inc_count += 1
    ok((opp_count, semi_count, inc_count) == (6669, 5616, 1404), "13,689 pair counts")

    P0 = P_map[((1, 0, 0), (1, 0, 0))]
    P0_2 = mul3(2, P0)
    ok(rk3(sub3(I3, P0_2)) == 3 and rk3(sub3(I2_3, P0_2)) == 2 and rk3(P0_2) == 1, "2P0 ranks")
    rk1_nbs = [P for _, _, P in P_list if rk3(sub3(P, P0_2)) == 1]
    ok(len(rk1_nbs) == 17 and P0 in rk1_nbs, "17 rk-1 neighbors")
    ok(sum(1 for _, _, L in L_list if rk3(sub3(L, P0_2)) == 3) == 57, "57 opposite")
    ok(sum(1 for l, m, _ in L_list if (dot3(l, (1, 0, 0)) != 0) ^ (dot3(m, (1, 0, 0)) != 0)) == 48, "48 semi")
    ok(sum(1 for l, m, _ in L_list if dot3(l, (1, 0, 0)) == 0 and dot3(m, (1, 0, 0)) == 0) == 12, "12 inc")

    max_noniso = 0
    for a, b, c, d, e, f in product(range(3), repeat=6):
        cnt = sum(1 for x0, x1, x2 in pg2
                  if (a * x0 * x0 + b * x1 * x1 + c * x2 * x2 + 2 * d * x0 * x1 + 2 * e * x0 * x2 + 2 * f * x1 * x2) % 3 != 0)
        if cnt > max_noniso:
            max_noniso = cnt
    ok(max_noniso == 12, "12/13 polarity ceiling")

    def apply3(mat, v):
        return tuple(sum(mat[r][c] * v[c] for c in range(3)) % 3 for r in range(3))

    M_pol = ((1, 0, 0), (0, 1, 0), (0, 2, 1))
    MinvT = ((1, 0, 0), (0, 1, 1), (0, 0, 1))
    pts12 = [x for x in pg2 if dot3(x, apply3(M_pol, x)) != 0]
    lns12 = [y for y in pg2 if dot3(y, apply3(MinvT, y)) != 0]
    ok(len(pts12) == 12 and len(lns12) == 12, "12 pts + 12 lns")
    x_star = next(x for x in pg2 if x not in pts12)
    y_star = next(y for y in pg2 if y not in lns12)
    ok(x_star == (0, 1, 2) and y_star == (0, 1, 1) and dot3(x_star, y_star) == 0, "omitted incident pair")
    P12 = {x: P_map[(x, normalize3(apply3(M_pol, x)))] for x in pts12}
    Q12 = {y: L_map[(y, normalize3(apply3(MinvT, y)))] for y in lns12}
    inc_2p = set()
    noninc_2p = set()
    for x in pts12:
        for y in lns12:
            r1 = rk3(sub3(Q12[y], P12[x]))
            r2 = rk3(sub3(Q12[y], mul3(2, P12[x])))
            if dot3(y, x) == 0:
                ok(r1 == 1, "inc rk 1")
                inc_2p.add(r2)
            else:
                ok(r1 == 3 and r2 == 3, "noninc rk 3")
                noninc_2p.add(r2)
    ok(sum(1 for x in pts12 for y in lns12 if dot3(y, x) != 0) == 99, "99 non-incidences")
    ok(noninc_2p == {3} and inc_2p == {2}, "2P cross ranks")
    ok(sum(1 for y1 in lns12 for y2 in lns12 if y1 != y2 and rk3(sub3(Q12[y1], mul3(2, Q12[y2]))) == 3) == 126,
       "126/132 opposite line pairs")

    X_star = outer3(x_star, y_star, 1)
    ok(rk3(X_star) == 1 and rk3(sub3(I3, X_star)) == 3 and rk3(sub3(I2_3, X_star)) == 3, "X* ranks")
    for y in lns12:
        ok(rk3(sub3(Q12[y], X_star)) == (2 if dot3(y, x_star) == 0 else 3), "Q - X*")
    for x in pts12:
        ok(rk3(sub3(P12[x], X_star)) == 2, "P - X*")

    Y_star = (0, 2, 2, 1, 1, 1, 2, 2, 2)
    ok(rk3(Y_star) == 2 and rk3(sub3(I3, Y_star)) == 3 and rk3(sub3(I2_3, Y_star)) == 3, "Y* ranks")
    for x in pts12:
        inc = dot3(y_star, x) == 0
        ok(rk3(sub3(Y_star, P12[x])) == (1 if inc else 3), "Y* - P")
        ok(rk3(sub3(Y_star, mul3(2, P12[x]))) == (2 if inc else 3), "Y* - 2P")
    all55 = ({Z3, I3, I2_3}
             | set(P12.values()) | {mul3(2, X) for X in P12.values()}
             | set(Q12.values()) | {mul3(2, X) for X in Q12.values()}
             | {X_star, mul3(2, X_star), Y_star, mul3(2, Y_star)})
    ok(len(all55) == 55, "55-matrix completion")

    # {0, P, 2P} non-embedding over all 19,683 matrices in M_3(F_3)
    E11 = (1, 0, 0, 0, 0, 0, 0, 0, 0)
    E11_2 = (2, 0, 0, 0, 0, 0, 0, 0, 0)
    common_gl = sum(1 for entries in product(range(3), repeat=9)
                    if rk3(entries) == 3 and rk3(sub3(entries, E11)) == 2 and rk3(sub3(entries, E11_2)) == 2)
    ok(common_gl == 0, "0 common intervals")

    # Universal 5-dim F_2-algebra A_5 regular representation
    def mm5(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(5)) & 1 for j in range(5)] for i in range(5)]

    def ma5(A, B):
        return [[A[i][j] ^ B[i][j] for j in range(5)] for i in range(5)]

    I5 = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
    Z5 = [[0] * 5 for _ in range(5)]
    Le = [[0] * 5 for _ in range(5)]
    Le[1][0] = Le[1][1] = Le[3][2] = Le[3][3] = 1
    Le[2][4] = Le[3][4] = Le[4][4] = 1
    Lf = [[0] * 5 for _ in range(5)]
    Lf[2][0] = Lf[4][1] = Lf[2][2] = Lf[4][4] = 1
    Lf[1][3] = Lf[3][3] = Lf[4][3] = 1
    ok(mm5(Le, Le) == Le and mm5(Lf, Lf) == Lf, "idempotents")
    ok(mm5(mm5(ma5(I5, Le), Lf), ma5(I5, Le)) == Z5, "(1+e)f(1+e)=0")
    ok(mm5(mm5(ma5(I5, Lf), Le), ma5(I5, Lf)) == Z5, "(1+f)e(1+f)=0")
    epf = ma5(Le, Lf)
    ok(mm5(mm5(epf, epf), epf) == Z5, "(e+f)^3=0")
    mats5 = [I5, Le, Lf, mm5(Le, Lf), mm5(Lf, Le)]
    ok(f2_rank_insert([sum(M[r][c] << (5 * r + c) for r in range(5) for c in range(5)) for M in mats5]) == 5, "dim A_5 = 5")

    # Distributive self-coupling witness (sigma = 0, c = 4, a = 2)
    N_ex = [0b1001, 0b0010, 0b0010, 0b0000]
    for v in range(16):
        ok(mat_vec_f2(N_ex, mat_vec_f2(N_ex, v)) == mat_vec_f2(N_ex, v), "N_ex idempotent")
    HP_ex = span_set_f2([1, 2])
    KP_ex = span_set_f2([4, 8])
    imN = {mat_vec_f2(N_ex, v) for v in range(16)}
    kerN = {v for v in range(16) if mat_vec_f2(N_ex, v) == 0}
    imgKP = {mat_vec_f2(N_ex, v) for v in KP_ex}
    ok(len(imN) == 4 and len(kerN) == 4 and imgKP == (HP_ex & imN) and len(imgKP) == 2 and len(KP_ex & kerN) == 2,
       "distributive self-coupling")

    print(f"[II.1] PASS: {TAG_COUNTS['[II.1]']} checks (705 sites, 12/13 polarity, 55 matrices, A_5 dim 5).")


# ==============================================================================
# [II.2] 237-Site F_64 Extension, Grid Moments, 17-Site F_2^{14}, & Thm 6.2
# ==============================================================================

def verify_II2_boundaries_and_collinear():
    set_tag("[II.2]")

    def eval_f64(x, y):
        t = 0
        for a, b in zip(x, y):
            t ^= mul_f64(a, b)
        return t

    cube = (1, 58, 59)
    X = ((25, 16, 2, 3), (54, 14, 55, 44), (5, 22, 53, 31))
    S = ((0, 0), (49, 26), (26, 43))
    Y = ((25, 3), (7, 54), (31, 52))
    Z = ((0, 1, 9, 0), (25, 2, 0, 31), (43, 4, 23, 55))
    U = ((1, 1), (0, 53), (2, 45))
    Id, O = (1, 0, 0, 1), (0, 0, 0, 0)

    def seed(a, b, c, d=(0, 0), r=0):
        rows = []
        for i in range(2):
            v = [k[2 * i + j] for k in (a, b, c) for j in range(2)] + [d[i]]
            rows.append(tuple(mul_f64(e, cube[(r * w) % 3]) for e, w in zip(v, (0, 1, 0, 1, 0, 1, 2))))
        return rows

    point = {(1, 0, 0): seed(Id, O, O)}
    line = {(0, 0, 1): seed(O, O, Id)}
    for j in range(3):
        a = (cube[j], 0, 0, cube[j])
        b = (S[j][0], 0, 0, S[j][1])
        point[normalize3((j, 1, 0))] = seed(a, Id, O)
        line[normalize3((0, 1, (-j) % 3))] = seed(O, Id, b)
        for t in range(3):
            point[normalize3((t, j, 1))] = seed(X[j], b, Id, Y[j], t)
            line[normalize3((1, (-j) % 3, (-t) % 3))] = seed(Id, a, Z[j], U[j], (-t) % 3)
    pts = sorted(point.keys())
    ok(len(pts) == 13 and len(line) == 13, "13 pts + 13 lns F_64")
    for p in pts:
        for l in pts:
            A, B = point[p], line[l]
            m00 = eval_f64(A[0], B[0])
            m01 = eval_f64(A[0], B[1])
            m10 = eval_f64(A[1], B[0])
            m11 = eval_f64(A[1], B[1])
            if dot3(p, l) == 0:
                ok((m00, m01, m10, m11) == (0, 0, 0, 0), "F_64 incidence")
            else:
                ok((mul_f64(m00, m11) ^ mul_f64(m01, m10)) != 0, "F_64 non-incidence")

    diag_g = (1, 2, 3, 4, 5, 6, 7)
    diag_ginv = tuple(INV64[x] for x in diag_g)
    for p in pts:
        A = point[p]
        g00 = eval_f64(tuple(mul_f64(A[0][i], diag_g[i]) for i in range(7)), A[0])
        g01 = eval_f64(tuple(mul_f64(A[0][i], diag_g[i]) for i in range(7)), A[1])
        g11 = eval_f64(tuple(mul_f64(A[1][i], diag_g[i]) for i in range(7)), A[1])
        ok((mul_f64(g00, g11) ^ mul_f64(g01, g01)) != 0, "A_p G-nondeg")
    for l in pts:
        B = line[l]
        g00 = eval_f64(tuple(mul_f64(B[0][i], diag_ginv[i]) for i in range(7)), B[0])
        g01 = eval_f64(tuple(mul_f64(B[0][i], diag_ginv[i]) for i in range(7)), B[1])
        g11 = eval_f64(tuple(mul_f64(B[1][i], diag_ginv[i]) for i in range(7)), B[1])
        ok((mul_f64(g00, g11) ^ mul_f64(g01, g01)) != 0, "B_l G^{-1}-nondeg")

    # Exact 3x3 grid moments (c = 294)
    blocks = ({0, 1}, {2, 3}, {4, 5})
    tot = {k: 0 for k in ("c", "a", "h", "u", "t", "tau", "k", "r", "w_grid", "ell", "v")}
    for s2 in combinations(range(7), 2):
        xs = [sum(1 for x in s2 if x in b) for b in blocks]
        for s6 in combinations(range(7), 6):
            ys = [sum(1 for x in s6 if x in b) for b in blocks]
            for swap in (False, True):
                g = [[1 if ((xs[i] + ys[j] >= 3) if not swap else (xs[j] + ys[i] >= 3)) else 0
                      for j in range(3)] for i in range(3)]
                tot["c"] += 1
                tot["a"] += g[0][0]
                tot["h"] += g[0][0] & g[0][1]
                tot["u"] += g[0][0] & g[1][1]
                tot["t"] += g[0][0] & g[1][1] & g[2][2]
                tot["tau"] += g[0][0] & g[1][1] & g[1][2]
                tot["k"] += g[0][0] & g[0][1] & g[1][0]
                tot["r"] += g[0][0] & g[0][1] & g[0][2]
                tot["w_grid"] += g[0][0] & g[0][1] & g[0][2] & g[1][0]
                tot["ell"] += g[0][0] & g[0][1] & g[1][0] & g[1][1]
                tot["v"] += g[0][0] & g[0][1] & g[1][0] & g[1][2]
    ok(tot == {"c": 294, "a": 114, "h": 57, "u": 24, "t": 0,
               "tau": 4, "k": 24, "r": 17, "w_grid": 4, "ell": 24, "v": 4}, "c=294 moments")
    ok(tot["tau"] + tot["k"] == 28 != tot["u"] and 2 * tot["v"] == 8 != tot["tau"], "center-shift violated")
    ok(Q(tot["c"], tot["a"]) == Q(49, 19), "49/19 ratio")

    # 17-site F_2^{14} placement & 64-transvection rigidity
    pts6 = ((1, 2, 4), (4, 8, 16), (1, 8, 32), (7, 24, 40), (9, 18, 4), (1, 34, 12), (9, 50, 12))
    lns7 = ((8, 16, 32, 64), (4, 2, 16, 64), (2, 1, 32, 64), (5, 2, 48, 64),
            (12, 16, 34, 64), (9, 18, 32, 64), (13, 22, 35, 64))
    inc_sets = ({1, 2, 3}, {0, 1, 4}, {0, 2, 5}, {0, 3, 6}, {1, 5, 6}, {2, 4, 6}, {4, 5})
    HP = [span_set_f2(p) for p in pts6]
    HL = [span_set_f2(l) for l in lns7]
    for i in range(7):
        for j in range(7):
            ok(len(HP[i] & HL[j]) == (4 if i in inc_sets[j] else 1), "F_2^7 inc")
        for k in range(i + 1, 7):
            ok(len(HP[i] & HP[k]) == 2, "F_2^7 pt inter")

    G_good = [30, 69, 79, 102, 127, 115, 74]
    ok(f2_rank_insert(G_good) == 7, "G_good invertible")

    def perp_set(basis, gmat):
        eqs = [mat_vec_f2(gmat, u) for u in basis]
        return {v for v in range(128) if all(dot_f2(v, eq) == 0 for eq in eqs)}

    KP = [perp_set(p, G_good) for p in pts6]
    KL = [perp_set(l, G_good) for l in lns7]
    for i in range(7):
        ok(len(KP[i]) == 16 and len(KP[i] & HP[i]) == 1, "KP comp")
        ok(len(KL[i]) == 8 and len(KL[i] & HL[i]) == 1, "KL comp")
        for j in range(7):
            ok(len(KL[j] & KP[i]) == (4 if i in inc_sets[j] else 1), "KL cap KP")

    cands_H2 = []
    for i in range(7):
        p0, p1, p2 = pts6[i]
        ci = []
        for mask in range(8):
            sp = span_set_f2((p0 ^ (64 if mask & 1 else 0), p1 ^ (64 if mask & 2 else 0), p2 ^ (64 if mask & 4 else 0)))
            ok(all(len(sp & HL[j]) == (4 if i in inc_sets[j] else 1) for j in range(7)), "cand H2 inc")
            ci.append(sp)
        cands_H2.append(ci)
    valid_7 = 0
    for m0, m1, m2 in product(range(8), repeat=3):
        s0, s1, s2 = cands_H2[0][m0], cands_H2[1][m1], cands_H2[2][m2]
        if len(s0 & s1) != 2 or len(s0 & s2) != 2 or len(s1 & s2) != 2:
            continue
        ok_counts = [[m for m in range(8)
                      if len(cands_H2[i][m] & s0) == 2 and len(cands_H2[i][m] & s1) == 2 and len(cands_H2[i][m] & s2) == 2]
                     for i in range(3, 7)]
        for m3, m4, m5, m6 in product(*ok_counts):
            ss = [cands_H2[3][m3], cands_H2[4][m4], cands_H2[5][m5], cands_H2[6][m6]]
            if all(len(ss[a] & ss[b]) == 2 for a, b in combinations(range(4), 2)):
                valid_7 += 1
    ok(valid_7 == 64, "64 transvections")

    c_col_1 = len(HP[0] & HP[1] & HP[4] & HL[1]).bit_length() - 1
    c_col_2 = len(HP[0] & HP[2] & HP[5] & HL[2]).bit_length() - 1
    ok(c_col_1 == 1 and c_col_2 == 1, "c_col = 1")
    V1_m6 = HL[4] & HL[0]
    S1_m6 = {a ^ b for a in HP[4] for b in HP[0]} & HL[0]
    f_V1_S1 = (len(V1_m6).bit_length() - 1) - (len(V1_m6 & S1_m6).bit_length() - 1)
    theta_m6 = 3 - f_V1_S1
    ok(f_V1_S1 == 1 and theta_m6 == 2 and 3 + 2 * c_col_1 <= 11 and 3 + theta_m6 + c_col_1 <= 11, "Thm 6.2 on M_6+L_1")

    inter_pts = set()
    for i, k in combinations(range(7), 2):
        inter_pts |= (HP[i] & HP[k]) - {0}
    ok(len(inter_pts) == 13 and f2_rank_insert(list(inter_pts)) == 6, "13 vectors span M_6")

    print(f"[II.2] PASS: {TAG_COUNTS['[II.2]']} checks (237-site F_64, moments, 17-site F_2^14, Thm 6.2).")


# ==============================================================================
# [II.3] Border-2 Bound & All 6 stab(h) / 5 Transpose Off-Geodesic Orbits
# ==============================================================================

def verify_II3_border2_and_orbits():
    set_tag("[II.3]")

    # Border-2 9x9 contact matrix
    C = [
        outer3(E_V, E_V, 2), outer3(F_V, F_V, 1), outer3(G_V, G_V, 1), outer3(W_V, W_V, 2),
        outer3(F_V, W_V, 1), outer3(W_V, F_V, 1),
    ]
    R = [
        outer3(E_V, up3(E_V, 2), 2), outer3(F_V, F_V, 1), outer3(G_V, G_V, 1), outer3(W_V, W_V, 2),
        outer3(F_V, W_V, 1), outer3(W_V, F_V, 1),
    ]
    for p, d, a, y in ((E_V, 1, 2, 2), (F_V, 1, 1, 0), (G_V, 2, 1, 0)):
        C.append(outer3(up3(p, d), up3(p, d), (-a) % 3))
        R.append(outer3(up3(p, d), up3(p, (y - d) % 3), (a - d * (y - d)) % 3))

    for i, j in product(range(9), repeat=2):
        l = sum(1 for x, y in zip(factors3(R[i]), factors3(C[j])) if minor2_3(x, y) != 0)
        ok(gap3(R[i], C[j]) == 1 + l, "border2 gap table")
        ok((l == 0) == (i == j or {i, j} in ({0, 6}, {1, 7}, {2, 8})), "border2 l=0")
        ok((l == 1) == ((i in (4, 5) and j in (1, 3, 7)) or (j in (4, 5) and i in (1, 3, 7))), "border2 l=1")

    for quad in ((0, 1, 2, 3), (0, 2, 4, 5)):
        for i, j in combinations(quad, 2):
            k, l = [r for r in quad if r not in (i, j)]
            ok(direct4(R[i], R[j], C[k], C[l]), "border2 direct4")

    def cancel_cost_row(rj, r3, ci, ci6, rlist):
        if sep3(rj, r3) and paired4(rj, r3, ci, ci6):
            return 2
        for rm in rlist:
            if sep3(rm, rj) and sep3(rm, r3) and sep3(rm, ci):
                if paired4(rj, rm, ci, ci6) and paired4(rm, r3, ci, ci6):
                    return 4
        raise AssertionError("no cancellation witness")

    s_costs = []
    mixed_counts = []
    for rows, cols in ((R, C), ([mul3(2, x) for x in C], [mul3(2, x) for x in R])):
        for side in (0, 1):
            U = [factors3(t)[side] for t in cols]
            ok(all(det3_vecs(*v) != 0 for v in combinations([H_V] + U[:3], 3)), "quad gen pos")
            for i in range(3):
                j, k = [m for m in range(3) if m != i]
                ok(det3_vecs(H_V, U[i], U[i + 6]) == 0 and det3_vecs(U[j], U[k], U[i + 6]) == 0, "quad diag")
        for k, j in product((4, 5), (1, 3)):
            ok(share3(rows[k], rows[j]) == 1, "common quotient")
        ok(sep3(rows[3], cols[1]) and sep3(rows[3], cols[7]), "row 3 sep cols 1,7")
        tot_s = 0
        nd_2 = 0
        nd_4 = 0
        nmix = 0
        for i, j in product(range(3), range(9)):
            if j == 3:
                continue
            l = sum(1 for x, y in zip(factors3(rows[j]), factors3(cols[i])) if minor2_3(x, y) != 0)
            if l == 2:
                c = cancel_cost_row(rows[j], rows[3], cols[i], cols[i + 6], rows)
                tot_s += c
                if c == 2:
                    nd_2 += 1
                else:
                    nd_4 += 1
            elif l == 1:
                ok(i == 1 and j in (4, 5), "only 2 mixed")
                nmix += 1
        ok((nd_2, nd_4, tot_s, nmix) == (12, 4, 40, 2), "border2 cancel tally")
        s_costs.append(tot_s)
        mixed_counts.append(nmix)
    c_tau = 4 + sum(mixed_counts)
    c_s = 12 + sum(s_costs)
    ok((1 + c_s, c_tau, 9 * c_s - 20) == (93, 8, 808), "93w + 8 tau >= u + 808t")

    # Noncommutative GL_2(F_2) block-elimination sanity test on border2 6x6
    gl2 = [((a, b), (c, d)) for a, b, c, d in product((0, 1), repeat=4) if (a & d) ^ (b & c)]
    ok(len(gl2) == 6, "|GL_2(F_2)| = 6")

    def mm2(A, B):
        return (
            ((A[0][0] & B[0][0]) ^ (A[0][1] & B[1][0]), (A[0][0] & B[0][1]) ^ (A[0][1] & B[1][1])),
            ((A[1][0] & B[0][0]) ^ (A[1][1] & B[1][0]), (A[1][0] & B[0][1]) ^ (A[1][1] & B[1][1])),
        )

    B_g = [gl2[k] for k in (1, 2, 3, 4, 5, 0)]
    C_g = [gl2[k] for k in (2, 5, 1, 0, 4, 3)]
    for T in gl2:
        rows12 = []
        for i in range(6):
            blk_row = []
            for j in range(6):
                l = sum(1 for x, y in zip(factors3(R[i]), factors3(C[j])) if minor2_3(x, y) != 0)
                if l == 2:
                    blk = mm2(B_g[i], mm2(T, C_g[j])) if (i in (4, 5) and j in (0, 2)) else mm2(B_g[i], C_g[j])
                else:
                    blk = ((0, 0), (0, 0))
                blk_row.append(blk)
            for rr in (0, 1):
                mask = 0
                for j in range(6):
                    for cc in (0, 1):
                        if blk_row[j][rr][cc]:
                            mask |= 1 << (2 * j + cc)
                rows12.append(mask)
        ok(f2_rank_insert(rows12) == 12, "border2 GL_2(F_2) full rank")

    # Classify all 198 off-geodesic pairs in M_2(F_3)
    def matP2(s, a, b):
        return (((s * 1) % 3, (s * b) % 3), ((s * a) % 3, (s * a * b) % 3))

    h2 = ((0, 0), (0, 1))
    mats2 = [(s, a, b, matP2(s, a, b)) for s in (1, 2) for a in range(3) for b in range(3)]
    stab2 = [(((a, 0), (b, c)), ((d, e), (0, c)))
             for a in (1, 2) for b in range(3) for c in (1, 2) for d in (1, 2) for e in range(3)]
    ok(len(stab2) == 72, "|stab(h)| = 72")
    pairs198 = []
    for i, (_, _, _, Qm) in enumerate(mats2):
        L = (((h2[0][0] + Qm[0][0]) % 3, (h2[0][1] + Qm[0][1]) % 3),
             ((h2[1][0] + Qm[1][0]) % 3, (h2[1][1] + Qm[1][1]) % 3))
        for j, (_, _, _, Pm) in enumerate(mats2):
            D = (((L[0][0] - Pm[0][0]) % 3, (L[0][1] - Pm[0][1]) % 3),
                 ((L[1][0] - Pm[1][0]) % 3, (L[1][1] - Pm[1][1]) % 3))
            if rk2_f3(D) == 2:
                pairs198.append((i, j, L, Pm))
    ok(len(pairs198) == 198, "198 off-geodesic pairs")

    seen = set()
    orbits = []
    for _, _, L, Pm in pairs198:
        if (L, Pm) in seen:
            continue
        orb = {(mul2_f3(mul2_f3(Lm, L), Rm), mul2_f3(mul2_f3(Lm, Pm), Rm)) for Lm, Rm in stab2}
        seen |= orb
        orbits.append(orb)
    ok(sorted(len(o) for o in orbits) == [18, 36, 36, 36, 36, 36], "orbit sizes")

    pair_to_orb = {}
    for idx, orb in enumerate(orbits):
        for i, j, L, Pm in pairs198:
            if (L, Pm) in orb:
                pair_to_orb[(i, j)] = idx

    def tr2(M):
        return ((M[0][0], M[1][0]), (M[0][1], M[1][1]))

    t_map = []
    for orb in orbits:
        L, Pm = next(iter(orb))
        t_map.append(next(k for k, o in enumerate(orbits) if (tr2(L), tr2(Pm)) in o))
    ok(sum(1 for i, j in enumerate(t_map) if i == j) == 4, "4 self-transpose + 1 pair = 5")

    # Identify canonical properties of each orbit by trace and nilpotency
    for o, orb in enumerate(orbits):
        L, Pm = next(iter(orb))
        detL = (L[0][0] * L[1][1] - L[0][1] * L[1][0]) % 3
        invL = ((L[1][1] * detL) % 3, ((-L[0][1]) * detL) % 3), (((-L[1][0]) * detL) % 3, (L[0][0] * detL) % 3)
        LP = mul2_f3(invL, Pm)
        tr_lp = (LP[0][0] + LP[1][1]) % 3
        ok(tr_lp in (0, 2), "tr(L^{-1} P) in {0, 2}")

        # 4x4 upper-triangular block certifying 4 eta_o <= a + 6t
        def find_tri4(rem_r, rem_c, ch):
            if len(ch) == 4:
                return ch
            if len(ch) + min(len(rem_r), len(rem_c)) < 4:
                return None
            for c in rem_c:
                nr = [rr for rr in rem_r if (rr, c) not in pair_to_orb]
                if len(ch) + 1 + len(nr) < 4:
                    continue
                cand_r = next((r for r in rem_r if pair_to_orb.get((r, c)) == o), None)
                if cand_r is not None:
                    res = find_tri4(nr, [cc for cc in rem_c if cc != c], ch + [(cand_r, c)])
                    if res is not None:
                        return res
            return None

        tri4 = find_tri4(list(range(18)), list(range(18)), [])
        ok(tri4 is not None, f"tri4 for orbit {o}")
        rs4 = [r for r, _ in tri4]
        cs4 = [c for _, c in tri4]
        for i4 in range(4):
            ok(pair_to_orb[(rs4[i4], cs4[i4])] == o, "tri4 diag")
            for j4 in range(i4):
                ok((rs4[i4], cs4[j4]) not in pair_to_orb, "tri4 lower rank t")

    # 11x11 Direction-3 coupling verified explicitly across ALL 6 stab(h) orbits (all 5 transpose orbits)
    C_base = [outer3(E_V, E_V, 2), outer3(F_V, F_V, 1), outer3(G_V, G_V, 1), outer3(W_V, W_V, 2),
              outer3(E_V, F_V, 2), outer3(F_V, E_V, 2)]
    R_base = [outer3(E_V, up3(E_V, 2), 2), outer3(F_V, F_V, 1), outer3(G_V, G_V, 1), outer3(W_V, W_V, 2),
              outer3(E_V, F_V, 2), outer3(F_V, up3(E_V, 2), 2)]
    for p, d, a, y in ((E_V, 1, 2, 2), (F_V, 1, 1, 0), (G_V, 2, 1, 0)):
        C_base.append(outer3(up3(p, d), up3(p, d), (-a) % 3))
        R_base.append(outer3(up3(p, d), up3(p, (y - d) % 3), (a - d * (y - d)) % 3))

    def liftW(s, a, b):
        return outer3(up3(W_V, a - 1), up3(W_V, b - 1), s)

    # Identify orbit indices dynamically from exact (r1, c1) pairs in mats2 coordinates
    # so the check is independent of set-iteration order!
    mat_idx = {(s, a, b): idx for idx, (s, a, b, _) in enumerate(mats2)}
    covered_orbs = set()
    for r0_t, c0_t, r1_t, r2_t, c1_t, c2_t in (
        ((1, 0, 1), (1, 1, 1), (1, 1, 0), (1, 1, 1), (1, 2, 1), (1, 0, 0)),
        ((1, 0, 1), (1, 1, 1), (1, 1, 0), (1, 2, 1), (1, 0, 1), (1, 0, 0)),
        ((1, 0, 0), (2, 1, 1), (2, 0, 1), (2, 1, 0), (1, 0, 1), (1, 1, 0)),
        ((1, 0, 0), (2, 1, 1), (2, 0, 1), (2, 1, 1), (1, 0, 2), (1, 1, 0)),
        ((1, 0, 0), (2, 1, 1), (2, 1, 0), (2, 1, 1), (1, 2, 0), (1, 0, 1)),
        ((1, 0, 0), (2, 1, 1), (2, 1, 1), (2, 1, 2), (1, 0, 0), (1, 2, 0)),
    ):
        o1 = pair_to_orb[(mat_idx[r1_t], mat_idx[c1_t])]
        o2 = pair_to_orb[(mat_idx[r2_t], mat_idx[c2_t])]
        ok(o1 == o2, "corner diagonal same orbit")
        covered_orbs.add(o1)
        r3, c3 = liftW(*r0_t), liftW(*c0_t)
        r1, r2 = liftW(*r1_t), liftW(*r2_t)
        c1, c2 = liftW(*c1_t), liftW(*c2_t)
        R_o = R_base[:]
        C_o = C_base[:]
        R_o[3] = r3
        C_o[3] = c3
        ok([[gap3(rx, cx) for cx in (c3, c1, c2)] for rx in (r3, r1, r2)] == [[1, 1, 1], [1, 2, 1], [1, 1, 2]],
           "3x3 corner gap matrix")
        for quad in ((0, 1, 2, 3), (2, 3, 4, 5)):
            for i, j in combinations(quad, 2):
                k, l = [x for x in quad if x not in (i, j)]
                ok(direct4(R_o[i], R_o[j], C_o[k], C_o[l]), "11x11 direct4")
        for rows, cols in ((R_o, C_o), ([mul3(2, x) for x in C_o], [mul3(2, x) for x in R_o])):
            nd = 0
            for i, j in product(range(3), range(9)):
                if j != 3 and sep3(rows[j], cols[i]):
                    ok(paired4(rows[j], rows[3], cols[i], cols[i + 6]), "11x11 base paired4")
                    nd += 1
            ok(nd == 14, "14 base paired4")
        s_row = sum(paired_row_cost(R_o[3], rx, C_o[2], C_o[j]) for rx in (r1, r2) for j in (0, 1, 4, 5))
        s_col = sum(paired_col_cost(R_o[2], R_o[i], C_o[3], cx) for cx in (c1, c2) for i in (0, 1, 4, 5))
        s_dB = sum(paired_row_cost(R_o[3], rx, C_o[i], C_o[i + 6]) for rx in (r1, r2) for i in (0, 1, 2))
        s_dBp = sum(paired_col_cost(R_o[i], R_o[i + 6], C_o[3], cx) for cx in (c1, c2) for i in (0, 1, 2))
        ok((s_row, s_col, s_dB, s_dBp) == (16, 16, 24, 24), "11x11 witness costs")
        s_tot = 68 + s_row + s_col + s_dB + s_dBp
        ok((1 + s_tot, 12, 2, 9 * s_tot - 26) == (149, 12, 2, 1306), "149w + 12 tau >= u + 2 eta_o + 1306t")
    ok(covered_orbs == set(range(6)), "all 6 stab(h) orbits covered")

    # Also verify canonical opposite-sign witness (c1 = -r1, c2 = -r2) explicitly
    r1_op = outer3((1, 2, 0), (1, 2, 1), 1)
    c1_op = outer3((1, 2, 0), (2, 1, 2), 1)
    r2_op = outer3((1, 2, 0), (2, 1, 1), 1)
    c2_op = outer3((1, 2, 0), (1, 2, 2), 1)
    ok(c1_op == mul3(2, r1_op) and c2_op == mul3(2, r2_op), "canonical c_m = -r_m")
    R_op = R_base[:]
    C_op = C_base[:]
    R_op[3] = outer3((1, 2, 1), (1, 2, 2), 1)
    C_op[3] = outer3((1, 2, 1), (1, 2, 1), 1)
    ok([[gap3(rx, cx) for cx in (C_op[3], c1_op, c2_op)] for rx in (R_op[3], r1_op, r2_op)] == [[1, 1, 1], [1, 2, 1], [1, 1, 2]],
       "canonical opposite-sign corner")

    print(f"[II.3] PASS: {TAG_COUNTS['[II.3]']} checks (border2 93w+8tau, all 6 stab(h) orbits, Thms 7.2-7.3).")


# ==============================================================================
# [II.4] Graph Map psi, 12-Twist S_16 Barrier (all 4,096+4,096), & Soundness
# ==============================================================================

def verify_II4_psi_twists_and_soundness():
    set_tag("[II.4]")

    I3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    mE11 = (2, 0, 0, 0, 0, 0, 0, 0, 0)
    Q11 = (0, 0, 0, 0, 1, 0, 0, 0, 1)
    Q22 = (1, 0, 0, 0, 0, 0, 0, 0, 1)
    ok(rk3(sub3(I3, mE11)) == 3 and rk3(sub3(Q11, mE11)) == 3 and rk3(sub3(Q22, mE11)) == 2, "-E11 vs Q11,Q22")
    for i, j in product(range(3), repeat=2):
        Eij = tuple(1 if k == 3 * i + j else 0 for k in range(9))
        ok(rk3(sub3(Eij, mE11)) == (1 if (i == 0 or j == 0) else 2), "-E11 vs Eij")
    ok(rk3((0, 0, 1, 0, 1, 0, 1, 0, 0)) == 3, "transversal rk 3")

    # 130 surviving 3x3 grid masks at a = 11u, t = 0
    def has_trans(M):
        return any(M[0][p[0]] and M[1][p[1]] and M[2][p[2]]
                   for p in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)))

    def has_alt(M):
        for r1, r2 in combinations(range(3), 2):
            for c1, c2 in combinations(range(3), 2):
                a, b, c, d = M[r1][c1], M[r1][c2], M[r2][c1], M[r2][c2]
                if (a and d and not b and not c) or (b and c and not a and not d):
                    return True
        return False

    def sh_name(M):
        rw = tuple(sorted((sum(M[i]) for i in range(3)), reverse=True))
        cw = tuple(sorted((sum(M[i][j] for i in range(3)) for j in range(3)), reverse=True))
        s = "".join(str(x) for x in max(rw, cw) if x > 0)
        return s if s else "0"

    surviving = {}
    for bits in range(512):
        M = [[(bits >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        if not has_trans(M) and not has_alt(M):
            sh = sh_name(M)
            if sh != "32":
                surviving[bits] = sh
    ok(len(surviving) == 130, "130 surviving masks")

    W_tot = {
        "0": (1, 0, 0, 0), "1": (0, 1, 0, 0), "2": (0, -4, 3, 0), "21": (0, 4, 0, 0),
        "3": (0, 0, 0, 1), "22": (9, 0, 0, 0), "31": (0, -4, 6, 0), "311": (0, 1, 0, 0), "33": (0, 0, 1, 0),
    }
    counts = {sh: sum(1 for v in surviving.values() if v == sh) for sh in W_tot}
    ok(counts == {"0": 1, "1": 9, "2": 18, "21": 36, "3": 6, "22": 9, "31": 36, "311": 9, "33": 6}, "mask counts")
    w_mask = {b: tuple(x * Q(1, counts[sh]) for x in W_tot[sh]) for b, sh in surviving.items()}

    def sum_w(pred):
        acc = [Q(0)] * 4
        for b, w in w_mask.items():
            if pred(b):
                for idx in range(4):
                    acc[idx] += w[idx]
        return tuple(acc)

    def bit(b, i, j):
        return (b >> (3 * i + j)) & 1

    ok(sum_w(lambda b: bit(b, 0, 0) == 1 and bit(b, 1, 1) == 1) == (Q(1), Q(0), Q(1), Q(0)), "u = q0 + h0")
    ok(sum_w(lambda b: bit(b, 0, 0) == 1 and bit(b, 1, 1) == 1 and bit(b, 1, 2) == 1) == (Q(0), Q(0), Q(1, 3), Q(0)), "tau = h0/3")

    b1_list = [b for b in surviving if bit(b, 0, 0) == 1]
    b0_list = [b for b in surviving if bit(b, 0, 0) == 0]
    dom_eta = [b for b in b1_list if bit(b, 2, 2) == 1]
    tgt_eta = [b for b in b0_list if bit(b, 1, 1) == 1 and bit(b, 2, 2) == 1]
    ok(sum_w(lambda b: b in dom_eta and any((b0 & (b & ~1)) == (b & ~1) for b0 in tgt_eta)) == (Q(0), Q(0), Q(2, 3), Q(0)),
       "eta_2 target weight 2 tau")
    ok(sum_w(lambda b: b in b1_list and not any((b0 & (b & ~1)) == (b & ~1) for b0 in b0_list)) == (Q(0), Q(-1, 3), Q(4, 3), Q(0)),
       "forced ker psi = 4 tau - g0/3")
    for b in b1_list:
        if surviving[b] == "33":
            ok(not any((b0 & (b & ~1)) == (b & ~1) for b0 in b0_list), "33 atom annihilated")

    # 12-twist structural barrier on S_16 (Z_7 rank 101, F_2 rank 100, all 4,096 + 4,096 subsets)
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
    eqs2 = []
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
                r2 = [0] * 144
                r2[edge_idx[(q1, p1)]] = r2[edge_idx[(q2, p1)]] = r2[edge_idx[(q2, p2)]] = r2[edge_idx[(q1, p2)]] = 1
                eqs2.append(r2)
    ok(len(eqs7) == 144, "144 4-rook eqs")

    M7, pivs7 = rref_mod(eqs7, 144, 7)
    _, pivs2 = rref_mod(eqs2, 144, 2)
    ok(len(pivs7) == 101 and len(pivs2) == 100, "Z_7 rank 101, F_2 rank 100")

    piv_cols = {c for _, c in pivs7}
    null_basis = []
    for fc in [c for c in range(144) if c not in piv_cols]:
        vec = [0] * 144
        vec[fc] = 1
        for r, pc in pivs7:
            vec[pc] = (-M7[r][fc]) % 7
        null_basis.append(vec)
    gauge = ([[1 if edges[e][0] == q else 0 for e in range(144)] for q in range(16)]
             + [[1 if edges[e][1] == p else 0 for e in range(144)] for p in range(15)])
    ok(len(rref_mod(gauge, 144, 7)[1]) == 31, "31-dim gauge")
    true_twists = []
    cur = [r[:] for r in gauge]
    crk = 31
    for vec in null_basis:
        _, pp = rref_mod(cur + [vec], 144, 7)
        if len(pp) > crk:
            true_twists.append(vec)
            cur.append(vec)
            crk = len(pp)
    ok(len(true_twists) == 12, "12 gauge-invariant twists")
    for tw in true_twists:
        for eq in eqs7:
            ok(sum(eq[e] * tw[e] for e in range(144)) % 7 == 0, "twist satisfies 4-rook eq")

    coeff_list = [[0] * 12] + [[1 if j == i else 0 for j in range(12)] for i in range(12)]
    state = 2026187
    for _ in range(300):
        c = []
        for _j in range(12):
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            c.append((state >> 8) % 7)
        coeff_list.append(c)
    twist_mats = []
    for coeffs in coeff_list:
        logs = [sum(coeffs[k] * true_twists[k][e] for k in range(12)) % 7 for e in range(144)]
        twist_mats.append([[POW8[logs[edge_idx[(q, p)]]] if (q, p) in edge_idx else 0 for p in range(16)] for q in range(16)])

    def min_rk_sym(sub):
        return min(rank_f8([[M[q][p] for p in sub] for q in sub]) for M in twist_mats)

    K0 = [(0, 0), (1, 1), (2, 2), (3, 3)]
    K0_idx = [c2i[c] for c in K0]
    ok(min_rk_sym([c2i[c] for c in K0 + [(1, 3), (3, 1)]]) == 6, "border2 rk 6")
    ok(min_rk_sym([c2i[c] for c in K0 + [(0, 3), (1, 2), (2, 1), (3, 0)]]) == 6, "S_K01 8->6")
    ok(min_rk_sym([c2i[c] for c in K0 + [(1, 3), (2, 3), (3, 0), (3, 2)]]) == 6, "S_win 8->6")
    border6 = [c2i[c] for c in [(0, 3), (1, 3), (2, 3), (3, 0), (3, 1), (3, 2)]]
    ok(min_rk_sym(K0_idx + border6) == 8, "border6 10->8")
    ok(min_rk_sym(K0_idx + border6 + [c2i[(2, 1)]]) == 10, "top11 rk 10")
    ok(min_rk_sym(list(range(16))) == 14, "S_16 16->14")

    other12 = [i for i in range(16) if i not in K0_idx]

    def mix_cnt(q, p):
        qc, qr = cells[q]
        pc, pr = cells[p]
        return 1 if ((qc == pc) ^ (qr == pr)) else 0

    mB_row = [sum(mix_cnt(q, p) for p in K0_idx[:3]) for q in range(16)]
    mBp_col = [sum(mix_cnt(p, q) for p in K0_idx[:3]) for q in range(16)]
    bound_5_16 = Q(5, 16)
    sym_best = Q(0, 1)
    for mask in range(1 << 12):
        sub = K0_idx + [other12[b] for b in range(12) if (mask >> b) & 1]
        mb = sum(mB_row[q] for q in sub) + sum(mBp_col[q] for q in sub)
        if mb == 0:
            continue
        r_ub = len(sub)
        if Q(r_ub - 5, mb) > bound_5_16:
            for M in twist_mats:
                rk = rank_f8([[M[q][p] for p in sub] for q in sub])
                if rk < r_ub:
                    r_ub = rk
                    if Q(r_ub - 5, mb) <= bound_5_16:
                        break
        ratio = Q(r_ub - 5, mb)
        if ratio > sym_best:
            sym_best = ratio
        ok(ratio <= bound_5_16, "sym subset <= 5/16")
    ok(sym_best == bound_5_16, "sym max == 5/16")

    asym_best = Q(0, 1)
    for mr in range(64):
        R_s = K0_idx + [border6[b] for b in range(6) if (mr >> b) & 1]
        mb1 = sum(mB_row[q] for q in R_s)
        for mc in range(64):
            C_s = K0_idx + [border6[b] for b in range(6) if (mc >> b) & 1]
            mb = mb1 + sum(mBp_col[p] for p in C_s)
            if mb == 0:
                continue
            r_ub = min(len(R_s), len(C_s))
            if Q(r_ub - 5, mb) > bound_5_16:
                for M in twist_mats:
                    rk = rank_f8([[M[q][p] for p in C_s] for q in R_s])
                    if rk < r_ub:
                        r_ub = rk
                        if Q(r_ub - 5, mb) <= bound_5_16:
                            break
            ratio = Q(r_ub - 5, mb)
            if ratio > asym_best:
                asym_best = ratio
            ok(ratio <= bound_5_16, "asym border6 subset <= 5/16")
    ok(asym_best <= bound_5_16, "asym max <= 5/16")

    # Machin & arcsin(1/3) rational brackets for pi/arccos(1/3) and (a/u)_Gauss
    def atan_bounds(inv_x, n_terms):
        s = Q(0)
        for k in range(n_terms):
            term = Q(1, (2 * k + 1) * ipow(inv_x, 2 * k + 1))
            s = s + term if (k % 2 == 0) else s - term
        nxt = Q(1, (2 * n_terms + 1) * ipow(inv_x, 2 * n_terms + 1))
        return (s, s + nxt) if (n_terms % 2 == 0) else (s - nxt, s)

    a5_lo, a5_hi = atan_bounds(5, 16)
    a239_lo, a239_hi = atan_bounds(239, 8)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    as_lo = Q(0)
    binom = 1
    for k in range(18):
        as_lo += Q(binom, ipow(4, k) * (2 * k + 1) * ipow(3, 2 * k + 1))
        binom = (binom * (2 * k + 2) * (2 * k + 1)) // ((k + 1) * (k + 1))
    as_hi = as_lo + Q(binom, ipow(4, 18) * 37 * ipow(3, 37)) * Q(9, 8)
    acos_lo = pi_lo * Q(1, 2) - as_hi
    acos_hi = pi_hi * Q(1, 2) - as_lo
    R_lo = pi_lo * qinv(acos_hi)
    R_hi = pi_hi * qinv(acos_lo)
    ok(Q(2552149, 1000000) < R_lo < R_hi < Q(2552151, 1000000), "pi/arccos(1/3) bracket")
    au_lo = 2 * qinv(3 - R_lo)
    au_hi = 2 * qinv(3 - R_hi)
    ok(Q(446577, 100000) < au_lo < au_hi < Q(446578, 100000), "(a/u)_Gauss bracket")

    # Clifford & benchmark ratio soundness
    a_c, u_c, t_c, tau_c, eta_c, ccol_c = Q(4), Q(2), Q(1), Q(1), Q(1), Q(0)
    w_c = 11 * u_c - a_c
    ok(a_c + 10 * t_c + 2 * ccol_c <= 11 * u_c, "Clifford Thm 6.2")
    ok(93 * w_c + 8 * tau_c >= u_c + 808 * t_c, "Clifford Thm 7.1")
    ok(4 * eta_c == a_c and 4 * eta_c <= a_c + 6 * t_c, "Clifford Thm 7.2 exact")
    ok(149 * w_c + 12 * tau_c >= u_c + 2 * eta_c + 1306 * t_c, "Clifford Thm 7.3")
    ok(eta_c <= 2 * tau_c + Q(3, 2) * t_c, "Clifford Thm 8.1")
    ok(24 * tau_c <= 8 * u_c + 17 * t_c, "Clifford tau ceiling")
    ok(Q(2, 1) < Q(7, 3) < Q(234853614217029, ipow(10, 14)) < Q(234853614217030, ipow(10, 14))
       < Q(131072, 55589) < R_lo < R_hi < Q(49, 19) < Q(31, 11), "benchmark ratio chain")

    print(f"[II.4] PASS: {TAG_COUNTS['[II.4]']} checks (psi 130 masks, 12 twists, 4,096+4,096 <= 5/16, brackets).")


# ==============================================================================
# [III.1] Five-Site Uniform Two-Term Binary Sums (Finite, Asymptotic & Splits)
# ==============================================================================

def verify_III1_five_site():
    set_tag("[III.1]")

    # Classical baseline sanity check (96 at m=9, 1368 at m=13)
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
        ok(U < d, "baseline excluded")

    # Exact d-interval finite floors: m=9 (d in [2,158]) and m=13 (d in [2,2666])
    def OI_fin_range(d1, s, blo, bhi):
        bhi_c = min(bhi, d1)
        C = d1 * (d1 - 1) // 2
        J = (d1 - 1) * (d1 - 1) // 4
        mid = (d1 + 1) // 2
        O = min(C, bhi_c * (bhi_c - 1)) if bhi_c >= 1 else 0
        if s >= 2:
            if bhi_c <= d1 // s:
                sp = bhi_c
            elif blo >= d1 // s:
                sp = (d1 - blo) // (s - 1)
            else:
                sp = d1 // s
            O = min(O, sp * (sp - 1) if sp >= 1 else 0)
            sp2 = d1 // s
            O = min(O, sp2 * (sp2 - 1) if sp2 >= 1 else 0)
        if s == 1:
            bm = mid if blo <= mid <= bhi_c else (bhi_c if bhi_c < mid else blo)
            I = min(J, max(0, (bm - 1) * (d1 - bm)))
        else:
            cap = min(bhi_c, (d1 - blo) // (s - 1))
            lo, hi = 0, max(0, cap)
            while lo < hi:
                m = (lo + hi) // 2
                sv = m * (m - 1) if m >= 1 else 0
                rem = d1 - blo - (s - 2) * m
                jv = (rem - 1) * (rem - 1) // 4 if rem >= 1 else 0
                if sv < jv:
                    lo = m + 1
                else:
                    hi = m

            def mn(x):
                sv = x * (x - 1) if x >= 1 else 0
                rem = d1 - blo - (s - 2) * x
                jv = (rem - 1) * (rem - 1) // 4 if rem >= 1 else 0
                return sv if sv < jv else jv

            I = mn(lo)
            if lo > 0:
                v2 = mn(lo - 1)
                if v2 > I:
                    I = v2
        return O, I

    def bal_fin(n, d1, O, bh, rh, c_lo, c_hi, D2):
        if c_lo > c_hi:
            return 0
        if c_lo == 0:
            v1_0 = (n * O + bh * d1) // (n * (n - bh))
            v2_0 = (n * O + rh * (n * n + d1)) // (n * (n - rh))
            ans0 = v1_0 if v1_0 < v2_0 else v2_0
            return ans0 if c_hi == 0 else max(ans0, bal_fin(n, d1, O, bh, rh, 1, c_hi, D2))
        c0 = max(c_lo, min(c_hi, isqrt((D2 * rh * (n - bh)) // (bh * (n - rh)))))
        v1 = (n * O + bh * (c0 + d1)) // (n * (n - bh))
        e0 = min(n * n, D2 // c0)
        v2 = (n * O + rh * (e0 + d1)) // (n * (n - rh))
        return v1 if v1 > v2 else v2

    def coupled_p_range(n, d1, b1_lo, b1_hi, b2_lo, b2_hi, U, p_cap):
        D2 = n * n * (2 + 2 * U + 2 * d1)
        Delta = isqrt(D2)
        b1_hi = min(b1_hi, d1)
        b2_hi = min(b2_hi, d1)
        r2_hi = min(b2_hi, d1 + 1 - b2_lo)
        c_max = min(n * n, Delta)
        best_p = 0
        c_a1 = n * (n - b2_hi - b1_hi) - 1

        def alpha(s, c):
            return (s * c + n * min(d1, s * b1_hi)) // (n - b2_hi)

        def c_th(s):
            rem = n * (n - b2_hi - b1_hi) - n * min(d1, (s - 1) * b1_hi) - 1
            return -1 if rem < 0 else rem // s

        for orient in (0, 1):
            bh = b2_hi if orient == 0 else r2_hi
            rh = r2_hi if orient == 0 else b2_hi
            prev_hi = c_max
            if c_a1 < prev_hi:
                lo = max(0, c_a1 + 1)
                O1, I1 = OI_fin_range(d1, 1, b1_lo, b1_hi)
                vI = (n * I1 + b2_hi * (prev_hi + d1)) // (n * (n - b2_hi))
                if vI > best_p and p_cap > best_p:
                    vO = bal_fin(n, d1, O1, bh, rh, lo, prev_hi, D2)
                    best_p = max(best_p, min(p_cap, vO, vI))
                prev_hi = lo - 1
            s = 1
            while prev_hi >= 0 and s <= 200:
                ct = c_th(s + 1)
                lo = max(0, ct + 1)
                if lo <= prev_hi:
                    Os, Is = OI_fin_range(d1, s, b1_lo, b1_hi)
                    vI = (n * Is + b2_hi * (prev_hi + d1)) // (n * (n - b2_hi))
                    if vI > best_p and p_cap > best_p:
                        vO = (bal_fin(n, d1, Os, bh, rh, lo, prev_hi, D2)
                              if alpha(s, prev_hi) < n else (n * Os + b2_hi * (prev_hi + d1)) // (n * (n - b2_hi)))
                        best_p = max(best_p, min(p_cap, vO, vI))
                    prev_hi = lo - 1
                if ct < 0:
                    break
                s += 1
            if prev_hi >= 0:
                ok(prev_hi <= c_th(201), "s=200 valid")
                Os, Is = OI_fin_range(d1, 200, b1_lo, b1_hi)
                vI = (n * Is + b2_hi * (prev_hi + d1)) // (n * (n - b2_hi))
                if vI > best_p and p_cap > best_p:
                    vO = (bal_fin(n, d1, Os, bh, rh, 0, prev_hi, D2)
                          if alpha(200, prev_hi) < n else (n * Os + b2_hi * (prev_hi + d1)) // (n * (n - b2_hi)))
                    best_p = max(best_p, min(p_cap, vO, vI))
        return best_p

    def check_box_range(n, d0, d1, a0, a1, b0, b1, U0):
        a1c = min(a1, d1)
        b1c = min(b1, d1)
        if a0 > a1c or b0 > b1c:
            return True
        C = d1 * (d1 - 1) // 2
        J = (d1 - 1) * (d1 - 1) // 4
        mid = (d1 + 1) // 2
        O1_0 = min(C, a1c * (a1c - 1)) if a1c >= 1 else 0
        O2_0 = min(C, b1c * (b1c - 1)) if b1c >= 1 else 0
        bm1 = mid if a0 <= mid <= a1c else (a1c if a1c < mid else a0)
        bm2 = mid if b0 <= mid <= b1c else (b1c if b1c < mid else b0)
        I1_0 = min(J, max(0, (bm1 - 1) * (d1 - bm1)))
        I2_0 = min(J, max(0, (bm2 - 1) * (d1 - bm2)))
        l1 = bm1 * (d1 + 1 - bm1)
        l2 = bm2 * (d1 + 1 - bm2)
        s1 = n * (d1 + 1) - 2 * l1
        s2 = n * (d1 + 1) - 2 * l2
        ok(s1 > 0 and s2 > 0, "positive denominator")
        U = U0
        while U >= d0:
            D1 = n * n + 1 + 3 * U + 2 * (d1 + O1_0)
            D2 = n * n + 1 + 3 * U + 2 * (d1 + O2_0)
            pc1 = (O1_0 * s2 + D1 * l2) // (n * s2)
            pc2 = (O2_0 * s1 + D2 * l1) // (n * s1)
            p1 = coupled_p_range(n, d1, a0, a1c, b0, b1c, U, pc1)
            p2 = coupled_p_range(n, d1, b0, b1c, a0, a1c, U, pc2)
            nU = min(
                1 + p1 * p2,
                1 + (p2 * O1_0 + p1 * I2_0) // n,
                1 + (p2 * I1_0 + p1 * O2_0) // n,
                1 + (n * (p2 * I1_0 + p1 * I2_0) + O1_0 * O2_0) // (n * n),
            )
            Delta = isqrt(n * n * (2 + 2 * U + 2 * d1))
            if (Delta + n * a1c) < n * (n - b1c) and (Delta + n * b1c) < n * (n - a1c):
                nU = min(
                    nU, p1 * p2,
                    (p2 * O1_0 + p1 * I2_0) // n,
                    (p2 * I1_0 + p1 * O2_0) // n,
                    (n * (p2 * I1_0 + p1 * I2_0) + O1_0 * O2_0) // (n * n),
                    max(p1, p2) * (min(O1_0 + I2_0, I1_0 + O2_0) // n),
                )
            if nU >= U:
                return False
            U = nU
        return True

    def exclude_range(n, d0, d1):
        ok(2 * (d1 + 1) <= n, "monotonicity condition d1+1 <= n/2")
        C = d1 * (d1 - 1) // 2
        J = (d1 - 1) * (d1 - 1) // 4
        U0 = 1 + ((d1 + 1) // 2 + C // n) * ((C + J) // n)
        stack = [(1, d1, 1, d1)]
        while stack:
            a0, a1, b0, b1 = stack.pop()
            if a0 > b1:
                continue
            if check_box_range(n, d0, d1, a0, a1, b0, b1, U0):
                continue
            if a0 == a1 and b0 == b1:
                return False, (a0, b0)
            if a1 - a0 >= b1 - b0:
                m = (a0 + a1) // 2
                stack.append((a0, m, b0, b1))
                stack.append((m + 1, a1, b0, b1))
            else:
                m = (b0 + b1) // 2
                stack.append((a0, a1, b0, m))
                stack.append((a0, a1, m + 1, b1))
        return True, None

    # m = 9 (n = 512): exact contiguous cover of [2, 158] + surviving witness at d = 159
    ivs_9 = [(2, 70), (71, 149), (150, 158)]
    ok(ivs_9[0][0] == 2 and ivs_9[-1][1] == 158, "m=9 range endpoints")
    for idx in range(len(ivs_9) - 1):
        ok(ivs_9[idx][1] + 1 == ivs_9[idx + 1][0], "m=9 contiguous")
    for d0, d1 in ivs_9:
        res_ok, _ = exclude_range(512, d0, d1)
        ok(res_ok, f"m=9 [{d0},{d1}]")
    ok_159, wit_159 = exclude_range(512, 159, 159)
    ok((not ok_159) and wit_159 == (154, 154), "m=9 first witness (154,154)")

    # m = 13 (n = 8,192): exact contiguous cover of [2, 2666] + surviving witness at d = 2,667
    ivs_13 = [(2, 489), (490, 1997), (1998, 2604), (2605, 2666)]
    ok(ivs_13[0][0] == 2 and ivs_13[-1][1] == 2666, "m=13 range endpoints")
    for idx in range(len(ivs_13) - 1):
        ok(ivs_13[idx][1] + 1 == ivs_13[idx + 1][0], "m=13 contiguous")
    for d0, d1 in ivs_13:
        res_ok, _ = exclude_range(8192, d0, d1)
        ok(res_ok, f"m=13 [{d0},{d1}]")
    ok_2667, wit_2667 = exclude_range(8192, 2667, 2667)
    ok((not ok_2667) and wit_2667 == (2663, 2663), "m=13 first witness (2663,2663)")

    # Asymptotic floor liminf d / n >= 41/125 = 0.328 (pure scaled integer, outward rounded)
    S = ipow(10, 12)
    q = 3281 * (S // 10000)
    ok(q * 10000 == 3281 * S and Q(41, 125) < Q(3281, 10000), "q_eff > 41/125")
    v_cut = S // ipow(10, 7)
    ok(v_cut * ipow(10, 7) == S, "v_cut exact")
    h_cut = isqrt_hi(2001 * v_cut * S, 1000)
    ok(2 * h_cut <= S - 3 * q, "small-v s >= 2")
    sv_cut = isqrt_hi(v_cut * S, 1)
    sqrt2_hi = isqrt_hi(2001 * S * S, 1000)
    a_c = ceil_div(2001 * q * q * S, 1000 * (S - 3 * q) * (S - 3 * q))
    b_c = ceil_div(sqrt2_hi * q, S - q)
    ok(ceil_div(a_c * sv_cut, S) + b_c < S, "small-v factor < 1")
    ok(2 * q < S - q and Q(6562, 6719) < 1, "intermediate regime factor < 1")
    # Also confirm u <= 21 threshold: 1 + (6562/6719)^2 * 22 < 22
    ok(1 + Q(6562 * 6562 * 22, 6719 * 6719) < 22, "u >= 22 beats +1")

    def OI_iv(s, blo, bhi):
        O = min(ceil_div(q * q, 2 * S), ceil_div(bhi * bhi, S))
        if s >= 2:
            if bhi * s <= q:
                sp = bhi
            elif blo * s >= q:
                sp = ceil_div(q - blo, s - 1)
            else:
                sp = ceil_div(q, s)
            O = min(O, ceil_div(sp * sp, S))
        if s == 1:
            mid = q // 2
            bm = mid if blo <= mid <= bhi else (bhi if bhi < mid else blo)
            I = min(ceil_div(q * q, 4 * S), ceil_div(bm * (q - bm), S))
        else:
            peak = ceil_div(q, s + 1)
            if bhi * (s + 1) <= q:
                sp = bhi
            elif blo * (s + 1) >= q:
                sp = ceil_div(q - blo, s)
            else:
                sp = peak
            I = min(ceil_div(sp * sp, S), ceil_div(peak * peak, S))
        return O, I

    def bal_iv(O, bh, rh, lo, hi, D2):
        if lo > hi:
            return 0
        if bh == 0 or rh == 0:
            return O
        if lo == 0:
            c_end = min(hi, D2)
            v1 = ceil_div(O * S + bh * c_end, S - bh)
            v2 = ceil_div((O + rh) * S, S - rh)
            ans0 = v1 if v1 < v2 else v2
            return ans0 if hi <= D2 else max(ans0, bal_iv(O, bh, rh, D2, hi, D2))
        c0 = max(lo, min(hi, isqrt_hi(D2 * rh * (S - bh) * S, bh * (S - rh))))
        f0 = ceil_div(O * S + bh * c0, S - bh)
        e0 = min(S, ceil_div(D2 * S, c0))
        g0 = ceil_div(O * S + rh * e0, S - rh)
        return f0 if f0 > g0 else g0

    def p_asym(b1_lo, b1_hi, b2_lo, b2_hi, Delta, D2, p_cap):
        r2_hi = min(b2_hi, q - b2_lo)
        c_a1 = max(0, S - b1_hi - b2_hi)
        denom = S - b2_hi

        def alpha_ge_S(s, c):
            return (s * c + min(q, s * b1_hi)) >= denom

        def c_th_num(s):
            return S - b2_hi - b1_hi - min(q, (s - 1) * b1_hi) - 1

        best = 0
        c_max = min(S, Delta)
        for orient in (0, 1):
            bh = b2_hi if orient == 0 else r2_hi
            rh = r2_hi if orient == 0 else b2_hi
            prev = c_max
            if S - b1_hi - b2_hi < prev:
                lo = c_a1
                O1, I1 = OI_iv(1, b1_lo, b1_hi)
                vI = ceil_div(I1 * S + b2_hi * prev, denom)
                if vI > best and p_cap > best:
                    vO = bal_iv(O1, bh, rh, lo, prev, D2)
                    val = min(p_cap, vO, vI)
                    if val > best:
                        best = val
                prev = lo
            s = 1
            while prev > 0 and s <= 150:
                num = c_th_num(s + 1)
                lo = 0 if num <= 0 else num // (s + 1)
                if lo <= prev:
                    Os, Is = OI_iv(s, b1_lo, b1_hi)
                    vI = ceil_div(Is * S + b2_hi * prev, denom)
                    if vI > best and p_cap > best:
                        vO = (bal_iv(Os, bh, rh, lo, prev, D2)
                              if not alpha_ge_S(s, prev) else ceil_div(Os * S + b2_hi * prev, denom))
                        val = min(p_cap, vO, vI)
                        if val > best:
                            best = val
                    prev = lo
                if num <= 0:
                    break
                s += 1
            if prev > 0:
                ok(prev <= c_th_num(151) // 151, "asym s=150 valid")
                Os, Is = OI_iv(150, b1_lo, b1_hi)
                vI = ceil_div(Is * S + b2_hi * prev, denom)
                if vI > best and p_cap > best:
                    vO = (bal_iv(Os, bh, rh, 0, prev, D2)
                          if not alpha_ge_S(150, prev) else ceil_div(Os * S + b2_hi * prev, denom))
                    val = min(p_cap, vO, vI)
                    if val > best:
                        best = val
        return best

    v0 = ceil_div(3 * (S + q) * q * q * q, 8 * S * S * S) + S // ipow(10, 5)
    stack = [(0, q, 0, q)]
    visited = 0
    while stack:
        a0, a1, b0, b1 = stack.pop()
        if a0 > b1:
            continue
        visited += 1
        ok(visited <= 1500, "box budget")
        O1, I1 = OI_iv(1, a0, a1)
        O2, I2 = OI_iv(1, b0, b1)
        bm1 = q // 2 if a0 <= q // 2 <= a1 else (a1 if a1 < q // 2 else a0)
        bm2 = q // 2 if b0 <= q // 2 <= b1 else (b1 if b1 < q // 2 else b0)
        l1 = ceil_div(bm1 * (q - bm1), S)
        l2 = ceil_div(bm2 * (q - bm2), S)
        s1 = q - 2 * l1
        s2 = q - 2 * l2
        ok(s1 > 0 and s2 > 0, "asym s_k > 0")
        v = v0
        excl = False
        for _ in range(250):
            D1 = ceil_div(10001 * S, 10000) + 3 * v + 2 * O1
            D2c = ceil_div(10001 * S, 10000) + 3 * v + 2 * O2
            pc1 = O1 + ceil_div(l2 * D1, s2)
            pc2 = O2 + ceil_div(l1 * D2c, s1)
            D2 = ceil_div(2001 * v, 1000)
            Delta = isqrt_hi(D2 * S, 1)
            p1 = p_asym(a0, a1, b0, b1, Delta, D2, pc1)
            p2 = p_asym(b0, b1, a0, a1, Delta, D2, pc2)
            vn = min(
                ceil_div(p1 * p2, S),
                ceil_div(p2 * O1 + p1 * I2, S),
                ceil_div(p2 * I1 + p1 * O2, S),
                ceil_div(p2 * I1 + p1 * I2, S) + ceil_div(O1 * O2, S),
                ceil_div(max(p1, p2) * min(O1 + I2, I1 + O2), S),
            )
            if vn <= v_cut:
                excl = True
                break
            if vn * 1000 >= v * 999:
                break
            v = vn
        if excl:
            continue
        ok((a1 - a0) * 2000 > q or (b1 - b0) * 2000 > q, f"box survived {(a0, a1, b0, b1)}")
        if a1 - a0 >= b1 - b0:
            m = (a0 + a1) // 2
            stack.append((a0, m, b0, b1))
            stack.append((m, a1, b0, b1))
        else:
            m = (b0 + b1) // 2
            stack.append((a0, a1, b0, m))
            stack.append((a0, a1, m, b1))
    ok(visited > 0, "asym bulk verified")

    # Shared-kernel bound, K=1 d_5 threshold m >= 18, and char-2 R_{k,1} counterexample
    ok(ipow(20 * 17 - 18, 2) <= 360 * 17 * 17 and ipow(20 * 18 - 18, 2) > 360 * 18 * 18, "d_5 m>=18")
    ok(10 * 18 * 18 - 180 * 18 + 81 == 81 and 20 * 18 - 180 == 180, "d_5 derivative")
    for n in (2, 4, 8):
        for p1 in range(n + 1):
            for q1 in range(n + 1):
                ok(2 * (p1 * (n - q1) + q1 * (n - p1)) == n * n - ipow(n - p1 - q1, 2) + ipow(p1 - q1, 2),
                   "u+d counterexample identity")
                ok(16 * p1 * q1 * (n - p1) * (n - q1) <= ipow(n, 4), "ud <= n^4/16")
                if 16 * p1 * q1 * (n - p1) * (n - q1) == ipow(n, 4):
                    ok(2 * p1 == n and 2 * q1 == n, "equality iff n/2")

    def mat_vec(M, x, y):
        return sum(M[i][j] * x[i] * y[j] for i in range(3) for j in range(3)) & 1

    A_basis = [
        ((1, 0, 0), (0, 0, 0), (0, 0, 0)),
        ((0, 1, 0), (0, 0, 0), (0, 0, 0)),
        ((0, 0, 0), (1, 0, 0), (0, 1, 0)),
        ((0, 0, 0), (0, 1, 0), (1, 0, 0)),
    ]
    f_bad = ((0, 0, 0), (0, 0, 0), (1, 1, 0))
    for mask in range(1, 16):
        comb_m = [[sum(A_basis[b][i][j] for b in range(4) if (mask >> b) & 1) & 1 for j in range(3)] for i in range(3)]
        ok(any(comb_m[0]) or any(comb_m[1]), "e1, e2 detect A")
    ok((not any(f_bad[0])) and (not any(f_bad[1])), "f_bad zero on e1, e2")
    for x in product((0, 1), repeat=3):
        for y in product((0, 1), repeat=3):
            if all(mat_vec(M, x, y) == 0 for M in A_basis):
                ok(mat_vec(f_bad, x, y) == 0, "f_bad zero on rank-1 zeros")
    for mask in range(16):
        comb_t = tuple(tuple(sum(A_basis[b][i][j] for b in range(4) if (mask >> b) & 1) & 1 for j in range(3)) for i in range(3))
        ok(f_bad != comb_t, "f_bad not in A")

    print(f"[III.1] PASS: {TAG_COUNTS['[III.1]']} checks (m=9 d>=159, m=13 d>=2,667, liminf>=41/125 [{visited} boxes], splits).")


# ==============================================================================
# [III.2] Eight-Site Two-Term (26, 36) All-Singular Defect Ceilings & Families
# ==============================================================================

def verify_III2_eight_site():
    set_tag("[III.2]")
    R7 = range(1, 8)

    def C_cost(d):
        return 3 * d - 6 if d >= 4 else 3 * d

    def c_of(d, v):
        return min(512, 3 * d - 44 * v, C_cost(d) - v)

    u_cache = {}

    def U_scaled(a, b, g, d):
        key = (a, b, g, d)
        if key in u_cache:
            return u_cache[key]
        r, s, t = 8 - a, 8 - b, 8 - g
        best = 0
        for vi in range(d // 15 + 1):
            ci = c_of(d, vi)
            if ci < 0:
                continue
            u = min(
                3 * ci + 21 * vi,
                2 * ci + r * s * t + 21 * vi,
                ci + 8 * (r * s + r * t + s * t) - r * s * t + 21 * vi,
                64 * (r + s + t) + 21 * vi,
            )
            if u > best:
                best = u
        u_cache[key] = best
        return best

    def UL_frac(a, b, g, d):
        return Q(U_scaled(a, b, g, d), 1) - Q(64 * d * (a + b), a * b * g)

    def max_excess(F4, d_lo, d_hi, alpha=Q(0, 1)):
        best = None
        for a, b, g in combinations_with_replacement(R7, 3):
            hi = min(d_hi, a * b * g)
            if hi < d_lo:
                continue
            fee = Q(F4[a] + F4[b] + F4[g], 4)
            for d in range(d_lo, hi + 1):
                val = UL_frac(a, b, g, d) + alpha * d - fee
                if best is None or val > best:
                    best = val
        return best

    F_min = (0, -375, -275, -91, 0, 91, 275, 375)
    F_max = (0, -263, -147, -85, 0, 85, 147, 263)
    F_b7 = (0, -262, -146, -87, 0, 87, 146, 262)
    F_sum = (0, -421, -301, -156, 0, 156, 301, 421)
    for F4 in (F_min, F_max, F_b7, F_sum):
        ok(all(F4[x] + F4[8 - x] == 0 for x in R7) and all(F4[x] <= F4[x + 1] for x in range(1, 7)), "odd fee")

    ok(6 * max_excess(F_min, 34, 343) + 2 * max_excess(F_min, 41, 343) == Q(-42, 5), "d_min <= 33")
    w_all = max_excess(F_max, 4, 343)
    ok(6 * w_all + max_excess(F_max, 41, 343) + max_excess(F_max, 163, 343) == Q(-39, 35), "d_max <= 162")
    ok(6 * max_excess(F_b7, 4, 343) + 2 * max_excess(F_b7, 116, 343) == Q(-1, 70), "min branch max <= 115")
    a_ab = Q(19, 10)
    ok((6 * w_all + 2 * max_excess(F_max, 41, 162, a_ab)) * qinv(a_ab) < Q(248, 1), "max_A + max_B <= 247")
    a_sum = Q(43, 20)
    ok((6 * max_excess(F_sum, 4, 343, a_sum) + 2 * max_excess(F_sum, 41, 343, a_sum)) * qinv(a_sum) < Q(487, 1),
       "sum d_i <= 486")

    P_fee = (0, -56, -56, 0, 0, 0, 56, 56)
    best_lt = None
    best_ge = None
    for a, b, g in combinations_with_replacement(R7, 3):
        if b * g > 18:
            continue
        fee = Q(P_fee[a] + P_fee[b] + P_fee[g], 4)
        for d in range(4, a * b * g + 1):
            ex = UL_frac(a, b, g, d) - fee
            if d < 41 and (best_lt is None or ex > best_lt):
                best_lt = ex
            if d >= 41 and (best_ge is None or ex > best_ge):
                best_ge = ex
    ok(6 * best_lt + 2 * best_ge < 0, "bg >= 20")

    pair_B_cache = {}
    pair_eb_cache = {}
    tdp_cache = {}
    maxd_cache = {}

    def pair_B(p, q, A, B, t):
        key = (p, q, A, B, t)
        if key in pair_B_cache:
            return pair_B_cache[key]
        val = p * q if t <= 0 else min(p * q, max(p, q) * ((A + B) // t), (A * q + B * p) // t)
        pair_B_cache[key] = val
        return val

    def pair_eb(p, q, A, B, t):
        key = (p, q, A, B, t)
        if key in pair_eb_cache:
            return pair_eb_cache[key]
        if t <= 0:
            val = p * q
        elif t > 128:
            val = 0
        else:
            best = pair_B(p, q, A, B, t)
            for h1 in range(max(0, t - 65), min(64, t - 1) + 1):
                h2 = t - 1 - h1
                if h2 > 64:
                    continue
                ph = 0 if h1 + 1 > 64 else min(p, A // (h1 + 1))
                qh = 0 if h2 + 1 > 64 else min(q, B // (h2 + 1))
                cand = ph * q + qh * p - ph * qh
                if cand < best:
                    best = cand
            val = best
        pair_eb_cache[key] = val
        return val

    def triple_dp_exact(ni, c, v):
        key = (ni, c, v)
        if key in tdp_cache:
            return tdp_cache[key]
        n1, n2, n3 = ni
        T = 128 - (v[0] + v[1] + v[2])
        best = n1 * n2 * n3
        for h, k, l in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
            best = min(best, ni[l] * pair_eb(ni[h], ni[k], c[h], c[k], 64 - v[l]))
        if best < 4:
            tdp_cache[key] = best
            return best
        for h, k, l in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            nh, nk, nl = ni[h], ni[k], ni[l]
            ch, ck, cl = c[h], c[k], c[l]
            vh, vk, vl = v[h], v[k], v[l]
            f = [0] * 65
            for x in range(65):
                val = pair_eb(nk, nl, ck, cl, max(64 - vh, T - x))
                if x < 64 - vl:
                    val = min(val, nl * (ck // (64 - vl - x)))
                if x < 64 - vk:
                    val = min(val, nk * (cl // (64 - vk - x)))
                f[x] = val
            cap = min(ch, 64 * nh)
            dp = [f[0]] * (cap + 1)
            for _ in range(nh - 1):
                ndp = [d0 + f[0] for d0 in dp]
                for b in range(cap + 1):
                    base = dp[b]
                    mx = min(64, cap - b)
                    for x in range(1, mx + 1):
                        nv = base + f[x]
                        if nv > ndp[b + x]:
                            ndp[b + x] = nv
                dp = ndp
            ans = max(dp[cap - x] + f[x] for x in range(min(64, cap) + 1))
            if ans < best:
                best = ans
            if best < 4:
                tdp_cache[key] = best
                return best
        tdp_cache[key] = best
        return best

    def cv_list(dh):
        out = [(min(512, C_cost(dh)), 0)]
        for vh in range(1, dh // 15 + 1):
            ch = c_of(dh, vh)
            if ch >= 0:
                out.append((ch, vh))
        return out

    def max_d_exact(ni, nd):
        key = (ni, nd)
        if key in maxd_cache:
            return maxd_cache[key]
        l0, l1, l2 = cv_list(nd[0]), cv_list(nd[1]), cv_list(nd[2])
        best = 0
        for c0, v0 in l0:
            for c1, v1 in l1:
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
        maxd_cache[key] = best
        return best

    def UL_shortfall_frac(ns, d_i, d_nbrs):
        order = sorted((0, 1, 2), key=lambda r: ns[r])
        a, b, g = ns[order[0]], ns[order[1]], ns[order[2]]
        c0 = min(512 + d_nbrs[order[0]] // 15, C_cost(d_nbrs[order[0]]))
        c1 = min(512 + d_nbrs[order[1]] // 15, C_cost(d_nbrs[order[1]]))
        U = U_scaled(a, b, g, d_i)
        L0 = Q(64 * d_i * (a + b), a * b * g)
        s0 = max(Q(0, 1), Q(64 * d_i, b * g) - Q(c0, 1))
        s1 = max(Q(0, 1), Q(64 * d_i, a * g) - Q(c1, 1))
        return Q(U, 1) - (L0 + Q(g - a, a) * s0 + Q(g - b, b) * s1)

    def U_M_frac(ns_out, d_i, p_in):
        r, s, t = 8 - ns_out[0], 8 - ns_out[1], 8 - ns_out[2]
        p0, p1, p2 = p_in
        regions = sorted((
            (p0 + p1 + p2, r * s * t), (p0 + p1, r * s * (8 - t)),
            (p0 + p2, r * (8 - s) * t), (p1 + p2, (8 - r) * s * t),
            (p0, r * (8 - s) * (8 - t)), (p1, (8 - r) * s * (8 - t)),
            (p2, (8 - r) * (8 - s) * t),
        ), reverse=True)
        rem = min(512, C_cost(d_i))
        tot = Q(0, 1)
        for w, sz in regions:
            if w <= 0 or rem <= 0:
                break
            take = min(rem, sz)
            tot += w * take
            rem -= take
        return tot

    def L_M_frac(ns_out, d_i, d_nbrs, p_out):
        n0, n1, n2 = ns_out
        l0, l1, l2 = cv_list(d_nbrs[0]), cv_list(d_nbrs[1]), cv_list(d_nbrs[2])
        ks = [(k0, k1, k2) for k0 in range(1, n0 + 1) for k1 in range(1, n1 + 1) for k2 in range(1, n2 + 1) if k0 * k1 * k2 >= d_i]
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
                        bp = (Q((64 - v0) * d_i, K), Q((64 - v1) * d_i, K), Q((64 - v2) * d_i, K))
                        if (hi[0] < lo[0] or hi[1] < lo[1] or hi[2] < lo[2]
                                or hi[0] + hi[1] + hi[2] < bs
                                or hi[1] + hi[2] < bp[0] or hi[0] + hi[2] < bp[1] or hi[0] + hi[1] < bp[2]):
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

    # Regression checks for pair_eb and triple_dp_exact
    for p, q in ((2, 2), (2, 3)):
        for A in (0, 20, 60, 100):
            for B in (0, 30, 64, 120):
                for t in (55, 64, 65):
                    ub = pair_eb(p, q, A, B, t)
                    for xs in ((A // p,) * p, (min(64, A),) + (0,) * (p - 1)):
                        if sum(xs) <= A and all(0 <= x <= 64 for x in xs):
                            for ys in ((B // q,) * q, (min(64, B),) + (0,) * (q - 1)):
                                if sum(ys) <= B and all(0 <= y <= 64 for y in ys):
                                    ok(sum(1 for x in xs for y in ys if x + y >= t) <= ub, "pair_eb reg")
    for x0 in range(0, 65, 16):
        for x1 in range(x0, 65, 16):
            for y0 in range(0, 65, 16):
                for y1 in range(y0, 65, 16):
                    ok(sum(1 for x in (x0, x1) for y in (y0, y1) if x + y >= 64) <= pair_eb(2, 2, x0 + x1, y0 + y1, 64),
                       "pair_eb grid")
    for x0, x1 in ((0, 64), (32, 32), (60, 60)):
        for y0, y1 in ((0, 64), (32, 32), (64, 64)):
            for z0, z1 in ((0, 64), (32, 32), (64, 64)):
                cnt = sum(1 for x in (x0, x1) for y in (y0, y1) for z in (z0, z1)
                          if x + y + z >= 128 and x + y >= 64 and x + z >= 64 and y + z >= 64)
                ok(cnt <= triple_dp_exact((2, 2, 2), (x0 + x1, y0 + y1, z0 + z1), (0, 0, 0)), "triple_dp reg")

    # Regular dual pairs (0 survivors)
    reg_surv = 0
    for a, b, g in combinations_with_replacement(R7, 3):
        hi1 = min(a * b * g, 162)
        if hi1 < 41:
            continue
        r, s, t = 8 - a, 8 - b, 8 - g
        hi2 = min(r * s * t, 162)
        if hi2 < 4:
            continue
        if max(UL_frac(a, b, g, d) for d in range(41, hi1 + 1)) + max(UL_frac(r, s, t, d) for d in range(4, hi2 + 1)) < 0:
            continue
        u1, u2 = hi1, hi2
        while True:
            nu1 = min(hi1, max_d_exact((a, b, g), (u2, u2, u2)))
            nu2 = min(hi2, max_d_exact((r, s, t), (u1, u1, u1)))
            if nu1 == u1 and nu2 == u2:
                break
            u1, u2 = nu1, nu2
        if u1 < 41 or u2 < 4:
            continue
        if any(UL_shortfall_frac((a, b, g), d1, (u2, u2, u2)) + UL_shortfall_frac((r, s, t), d2, (u1, u1, u1)) >= 0
               for d1 in range(41, u1 + 1) for d2 in range(4, u2 + 1)):
            reg_surv += 1
    ok(reg_surv == 0, "regular dual pairs excluded")

    # Shortfall-first exclusion of 4*(2,4,4,d_sm) + 4*(4,4,6,D)
    for d_sm in range(4, 33):
        for D in range(41, 97):
            if 4 * (UL_shortfall_frac((4, 4, 6), D, (D, D, d_sm)) + UL_shortfall_frac((2, 4, 4), d_sm, (D, D, d_sm))) < 0:
                continue
            ok(D > max_d_exact((6, 4, 4), (d_sm, D, D)) or d_sm > max_d_exact((2, 4, 4), (D, D, d_sm)),
               f"4+4 survived at ({d_sm},{D})")

    # Shortfall-first exclusion of 2*(2,2,4,d_0) + 4*(4,4,6,D) + 2*(4,4,4,D_2)
    for d0 in range(4, 17):
        for D in range(41, 97):
            cands = [D2 for D2 in range(4, 65)
                     if (2 * UL_shortfall_frac((2, 2, 4), d0, (D, D, D2))
                         + 4 * UL_shortfall_frac((4, 4, 6), D, (d0, D, D2))
                         + 2 * UL_shortfall_frac((4, 4, 4), D2, (d0, D, D))) >= 0]
            if not cands:
                continue
            if D > max_d_exact((6, 4, 4), (d0, D, 64)):
                continue
            u2 = min(64, max_d_exact((4, 4, 4), (d0, D, D)))
            for D2 in cands:
                if D2 > u2:
                    break
                ok(D > max_d_exact((6, 4, 4), (d0, D, D2)) or d0 > max_d_exact((2, 2, 4), (D, D, D2)),
                   f"2+4+2 survived at ({d0},{D},{D2})")

    # 4:4:2:2 cycle peak (4, 14, 81, 85)
    u5 = U_M_frac((4, 4, 7), 81, (1, 1, 0))
    l5 = L_M_frac((4, 4, 7), 81, (85, 85, 4), (1, 1, 0))
    u6 = U_M_frac((4, 4, 6), 85, (1, 1, 0))
    l6 = L_M_frac((4, 4, 6), 85, (81, 81, 14), (1, 1, 0))
    ok(4 * ((u5 - l5) + (u6 - l6)) == Q(-9220, 21), "mark-overlap -9220/21")
    s_cb = (
        4 * UL_shortfall_frac((4, 4, 7), 81, (85, 85, 4))
        + 4 * UL_shortfall_frac((4, 4, 6), 85, (81, 81, 14))
        + 2 * UL_shortfall_frac((2, 2, 6), 14, (85, 85, 4))
        + 2 * UL_shortfall_frac((1, 1, 5), 4, (81, 81, 14))
    )
    ok(s_cb == Q(-68, 35), "shortfall -68/35")

    print(f"[III.2] PASS: {TAG_COUNTS['[III.2]']} checks (T8 defect ceilings, DP regressions, family exclusions).")


def main():
    run_self_audit()
    verify_I1_lp_saturation()
    verify_I2_ranks_and_exterior()
    verify_I3_octahedron()
    verify_II1_three_intervals_and_A5()
    verify_II2_boundaries_and_collinear()
    verify_II3_border2_and_orbits()
    verify_II4_psi_twists_and_soundness()
    verify_III1_five_site()
    verify_III2_eight_site()
    print("-" * 60)
    print(f"checks run: {CHECKS}, failures: {FAILURES}")
    for tag, cnt in TAG_COUNTS.items():
        print(f"  {tag:8s}: {cnt}")
    if FAILURES != 0:
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
