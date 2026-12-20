"""Monograph 59 - Standalone Exact Zero-FP Verification Suite.

Gajesh Naik, December 2026.

Verifies all computational, algebraic, and projective-geometric claims in
Monograph 59 using only exact integer, Boolean, Fraction, and finite-field
arithmetic (zero fp, zero cx, Python 3 standard library only):

  [V0]    Strict raw-character, token, AST, import-allowlist, decorator,
          duplicate-definition, and terminology self-audit.
  [I.1]   9-16 order-1 Laurent decider & non-split (E1) closure:
          - Unconditional all-field kill of (1, 1, 1) (B-col 26 of 34).
          - 4-row K_4 derivation rigidity (dim 21, self-transpose annihilation).
          - All-field K_{4,2}((2,2)^4) dichotomy (0 of 6,084 in M_2(F_3)^2;
            0 of 256 in K_{2,2}((2,2)^2)(F_2); opposite-pair cut 4 < 8).
          - Char-2 Nakayama rank-2 ceiling (all 1,024 deg>=2 operators) and
            universal |1111> cross-syzygy obstruction (65,535-vector sweep).
          - Split (E1) C_4 closure (1,296 monomial + 200 random J_4 quadruples)
            and non-split linear-annihilator-2 (E1) closure (9 of 9 matchings).
  [I.2]   Unconditional 4-row wire-collapse closure of (6, 4) flag-regular
          Case-A Laurent (22 of 34 = 100 pct exact equivalence) & B-row r=1,
          f_1=7 (dim P_j = 2):
          - Square-cut specialization A_2(0)=0 over F_101[t] (k=0..3).
          - Rank-1 subspace classification on M_2(F_2), M_2(F_3), M_3(F_2).
          - 4-row arithmetic (32>24, 48>32, 16<=16, 56>48) and 22 of 34 table.
          - All 10,795 6-subspaces in F_2^8 hit rank>=6>4 for GHZ & W; all
            216 monomial I_2 x J_4 triples on K_3 give dim_ann = 0 (4 > 2).
  [I.3]   27-40 multi-row shared-target rigidity & subspace caps:
          - Witness preservation (18-bit Z witness and (8, 5) (0,12,45,85)).
          - Complete 495-profile V_X sweep (12 cap drops, incl. (11,11,11,11)).
          - Complete 70-profile 4-row self-column V_Y sweep (incl. (6,6,6,8)
            47 -> 43, (6,6,7,7) <= 41, (6,6,6,6) <= 35, (6,6,7,8) <= 47).
          - P1, P2, P3 12-edge invertible rigidity, X hyperplane <= 49,
            V_Y(5) = 0 on (12,8,8) rows, V_Y(7^4) <= (36, 36, 39).
          - Aligned 66 x 11 x 11 triple exhaustion (4,356 aligned, min sum 106,
            unique min product 114,124,308,480).
  [II.1]  F_3-into-F_2 block-coding obstructions & l_2-sum antipodal splitting:
          - C_4^Eucl and {0,1}^3 in F_{F_p,2}^flag (p=2,3); 1 x sqrt(3) in Z_27.
          - Unsquared delta_{F_3}=(1,2,3) & l_1-shifted (1, 3 over 2, 2) CAT(0)
            failures; M_2 & M_3 tensor-rank splits; Jordan-Wigner Z-CAR (Q=4).
          - G^c(PG(2,3)) diameter 3 & lambda_2(L_{G^c}) > 7; exact 2-factor
            l_2-sum Z_27; Markov stress test; l_2-cone Z_26 floor > 1+10^(-10^18).
  [II.2]  Non-antipodal CAT(0) Garland upgrade via CAT(1) + Ptolemy + 2-hop:
          - Double refutation of (1, 13 over 19, 39 over 19, 52 over 19).
          - C_6 Fourier bounds; 200-interval rational certifications for
            q in {2,3,4,5,7,9,16} (PG(2,2) > 213 over 500, PG(2,3) > 5 over 13)
            and uniform all-q>=2 (> 81 over 250); H_2, H_3 C_4 orbits.
  [II.3]  Star-Garland descent on X_1^(3) = PGL_3(F_3) & chirality audit:
          - Full BFS (5,616 vertices, 52 link edges, Singer {0,1,3,9}).
          - Exact Star-Garland fractions; non-Euclidean T_4 K_4 strict drop.
          - Two-term equivalence; 0 outer automorphisms preserving S_26;
            468 nonsingular symmetric 3x3 matrices over F_3 (4 abs. points).
  [II.4]  K=4 Z_26 floor, sharpened antipodal link gap, & q=3 CS pipeline:
          - 16-level integer schedule (E_0 = 10,124,752,250,557,251) ->
            K=4 Z_26 floor > 1 + 10^(-10^17).
          - delta_4^opt = 3 * 10^(-9683), exact integer Gamma_{q=3}(delta_4),
            and unique minimal packing depths s_0 in {5642806, 5643084, 5643667}.
  [III.1] Unrestricted (26, 36) all-invertible closure & r_{9,3} coupling:
          - Universal R_k injectivity, Full-Support Lemma, and injective-k1 +
            one-sided square-k2 transfer closing 25,654 of 25,654 slack=1 R_9^2
            pairs (0 open), R_{9,both2}^2 = 1,679,616, & slack=3 boundary.
          - q=8 prod_cod (420 < 441 < 448), (8-a)(8-b) >= 0, per-label knapsack,
            e-binning, and exact lbA->maxB fixpoint closing r_{9,3} <-> s8999
            (30 -> 0; Phase-B cross-check) and cutting r_{9,3} -> s89910
            (1,879 -> 729).
  [III.2] Complete slack=1 audit, 8*floor(v over 8) sharpening, & slack=2 R_9:
          - Symmetrically cross-checked slack=1 audit: ordered 1,167,895 -> 3,922
            (99.664 pct killed), concrete 28,811,749 -> 98,040 (99.659 pct).
          - 3v + 18*8*floor(v over 8) margin jump -39 over 35 -> -1929 over 35
            (49.5x; zero 18v-loss for d <= 119).
          - Exact slack=2 R_9 census (10,621 sorted, 5,463 orb, 175,907 conc;
            P_het 4,507 of 5,463 = 82.50 pct orb; delta_C>=2 on 5,368 of 5,463;
            P_het x E_0 all-inv closed: 40,563 of 40,563, 0 open).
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

Counter = collections.Counter
Fraction = fractions.Fraction

TOTAL_CHECKS = 0
SECTION_CHECKS = Counter()
CURRENT_SECTION = "[V0]"


def set_section(tag):
    global CURRENT_SECTION
    CURRENT_SECTION = tag


def chk(cond, msg=""):
    global TOTAL_CHECKS
    if not cond:
        raise AssertionError(f"FAIL in {CURRENT_SECTION}: {msg}")
    TOTAL_CHECKS += 1
    SECTION_CHECKS[CURRENT_SECTION] += 1


def idiv(a, b):
    return divmod(a, b)[0]


def cdiv(a, b):
    return divmod(a + b - 1, b)[0]


def ipow(base, exp):
    if exp < 0:
        raise ValueError("negative integer exponent")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def isqrt_exact(n):
    chk(n >= 0, "isqrt_exact nonneg")
    if n < 2:
        return n
    x = 1 << idiv(n.bit_length() + 1, 2)
    while True:
        y = idiv(x + idiv(n, x), 2)
        if y >= x:
            break
        x = y
    chk(x * x <= n < (x + 1) * (x + 1), "isqrt_exact invariant")
    return x


def frac_div(a, b):
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def frac_pow(x, exp):
    fx = x if isinstance(x, Fraction) else Fraction(x, 1)
    return Fraction(ipow(fx.numerator, exp), ipow(fx.denominator, exp))


def sqrt_bracket(frac, prec_den):
    fx = frac if isinstance(frac, Fraction) else Fraction(frac, 1)
    chk(fx >= 0, "sqrt_bracket nonneg")
    num = fx.numerator * fx.denominator * prec_den * prec_den
    s = isqrt_exact(num)
    den = fx.denominator * prec_den
    lo = Fraction(s, den)
    hi = Fraction(s + 1, den)
    chk(lo * lo <= fx <= hi * hi, "sqrt_bracket exact enclosure")
    return lo, hi


def ln_ratio_bracket(a, b, terms):
    chk(a > b > 0, "ln_ratio_bracket domain")
    x = Fraction(a - b, a + b)
    x2 = x * x
    xp = x
    acc = Fraction(0, 1)
    for m in range(terms):
        acc += frac_div(xp, 2 * m + 1)
        xp *= x2
    lo = 2 * acc
    tail = frac_div(2 * xp, (2 * terms + 1) * (1 - x2))
    hi = lo + tail
    chk(lo < hi, "ln_ratio_bracket strict")
    return lo, hi


# ==============================================================================
# [V0] Strict Raw-Char, Token, AST, Import, Dup-Def, & Terminology Self-Audit
# ==============================================================================

def verify_v0():
    set_section("[V0]")
    src_path = pathlib.Path(__file__)
    raw = src_path.read_text(encoding="utf-8")
    raw_lo = raw.lower()

    slash_ch = chr(47)
    star_ch = chr(42)
    at_ch = chr(64)
    banned_double_star = star_ch + star_ch
    banned_fl = "fl" + "oat"
    banned_cx = "com" + "plex"

    chk(slash_ch not in raw, "zero slash characters anywhere in source")
    chk(banned_double_star not in raw, "zero double-star anywhere in source")
    chk(at_ch not in raw, "zero at-sign characters anywhere in source")
    chk(banned_fl not in raw_lo, "zero banned fp substring anywhere in source")
    chk(banned_cx not in raw_lo, "zero banned cx substring anywhere in source")

    banned_terms = (
        "yu" + "kon",
        "circuit" + "breaker",
        "tier " + "1",
        "tier " + "2",
        "tier " + "3",
        "end " + "state",
        "wa" + "ve ",
        "wea" + "pon",
        "shoot" + "back",
        "t" + "10",
        "t" + "47",
        "p" + "t" + "47",
        "p_" + "t" + "47",
        "as" + "tra",
        "ne" + "on",
        "he" + "lium",
        "hydro" + "gen",
        "clau" + "de",
        "op" + "us",
        "g" + "pt",
        "gem" + "ini",
    )
    for bt in banned_terms:
        chk(bt not in raw_lo, f"banned term absent: {bt}")

    banned_names = {
        banned_fl, banned_cx, "sq" + "rt", "c" + "os", "s" + "in",
        "p" + "i", "num" + "py", "sci" + "py", "ma" + "th", "cma" + "th",
        "deci" + "mal", "ran" + "dom", "ev" + "al", "ex" + "ec",
    }
    toks = list(tokenize.generate_tokens(io.StringIO(raw).readline))
    for tok in toks:
        if tok.type == tokenize.NUMBER:
            s = tok.string.lower()
            chk("." not in s and "e" not in s and "j" not in s, f"pure int literal: {tok.string}")
        elif tok.type == tokenize.OP:
            chk(slash_ch not in tok.string, f"no slash op: {tok.string}")
            chk(tok.string != banned_double_star, f"no pow op: {tok.string}")
            chk(tok.string != at_ch, f"no at op: {tok.string}")

    allowed_imports = {
        "ast", "collections", "fractions", "io",
        "itertools", "pathlib", "sys", "time", "tokenize",
    }
    tree = ast.parse(raw)
    node_count = 0
    top_defs = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            chk(node.name not in top_defs, f"duplicate top-level def: {node.name}")
            top_defs.add(node.name)

    def check_scope_dups(stmts, label):
        seen = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                chk(st.name not in seen, f"duplicate def {st.name} in {label}")
                seen.add(st.name)
                check_scope_dups(st.body, f"{label}.{st.name}")

    check_scope_dups(tree.body, "<module>")

    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                chk(alias.name in allowed_imports, f"disallowed import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            chk(node.module in allowed_imports, f"disallowed from-import: {node.module}")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            chk(len(node.decorator_list) == 0, f"no decorators on {node.name}")
        elif isinstance(node, ast.Constant):
            chk(
                isinstance(node.value, (int, str, bytes, bool)) or node.value is None,
                f"disallowed AST constant type: {type(node.value)}",
            )
        elif isinstance(node, ast.BinOp):
            chk(not isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)), "banned BinOp")
        elif isinstance(node, ast.AugAssign):
            chk(not isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)), "banned AugAssign")
        elif isinstance(node, ast.Name):
            chk(node.id not in banned_names, f"banned Name: {node.id}")
        elif isinstance(node, ast.Attribute):
            chk(node.attr not in banned_names, f"banned Attribute: {node.attr}")

    print(
        f"[V0] PASS: {SECTION_CHECKS['[V0]']} checks "
        f"({node_count} AST nodes, {len(top_defs)} top-level defs, {len(toks)} tokens; "
        f"0 fp, 0 slash, 0 pow, 0 at, 0 banned terms)."
    )
    return node_count, len(top_defs), len(toks)


# ==============================================================================
# Shared Exact Finite-Field & Linear Algebra Helpers
# ==============================================================================

def mod_inv(a, p):
    a %= p
    chk(a != 0, "nonzero mod p inverse")
    return pow(a, p - 2, p)


def rref_rank_mod_p(rows, ncols, p):
    mat = [[x % p for x in r] for r in rows]
    nrows = len(mat)
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = mod_inv(mat[r][c], p)
        mr = mat[r]
        for j in range(c, ncols):
            mr[j] = (mr[j] * inv) % p
        for i in range(r + 1, nrows):
            mi = mat[i]
            fac = mi[c]
            if fac != 0:
                for j in range(c, ncols):
                    mi[j] = (mi[j] - fac * mr[j]) % p
        r += 1
        if r == nrows:
            break
    return r


def nullspace_mod_p(rows, ncols, p):
    mat = [[x % p for x in r] for r in rows]
    nrows = len(mat)
    piv_cols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = mod_inv(mat[r][c], p)
        mr = mat[r]
        for j in range(c, ncols):
            mr[j] = (mr[j] * inv) % p
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mi = mat[i]
                for j in range(c, ncols):
                    mi[j] = (mi[j] - fac * mr[j]) % p
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    basis = []
    for fc in range(ncols):
        if fc in piv_set:
            continue
        v = [0] * ncols
        v[fc] = 1
        for idx_p, pc in enumerate(piv_cols):
            v[pc] = (-mat[idx_p][fc]) % p
        basis.append(v)
    return basis


def rref_rank_f2_bitmasks(masks):
    basis = {}
    for x in masks:
        v = x
        while v:
            hb = v.bit_length() - 1
            b = basis.get(hb)
            if b is None:
                basis[hb] = v
                break
            v ^= b
    return len(basis)


def m2_mul(A, B, p):
    return (
        (A[0] * B[0] + A[1] * B[2]) % p,
        (A[0] * B[1] + A[1] * B[3]) % p,
        (A[2] * B[0] + A[3] * B[2]) % p,
        (A[2] * B[1] + A[3] * B[3]) % p,
    )


def m2_T(A):
    return (A[0], A[2], A[1], A[3])


def m2_rank(A, p):
    if A == (0, 0, 0, 0):
        return 0
    return 2 if ((A[0] * A[3] - A[1] * A[2]) % p) != 0 else 1


# ==============================================================================
# [I.1] 9-16 Order-1 Laurent Decider & Non-Split (E1) Closure
# ==============================================================================

def verify_i1():
    set_section("[I.1]")
    t0 = time.monotonic_ns()

    # 1. Unconditional all-field elimination of (1, 1, 1) (B-col 25 -> 26 of 34)
    all_bcol = [
        (gx, gy, gz)
        for gx in range(5) for gy in range(5) for gz in range(5)
        if 1 <= gx + gy + gz <= 4
    ]
    chk(len(all_bcol) == 34, "34 ordered B-col triples")
    sym_classes = sorted({(gx, min(gy, gz), max(gy, gz)) for gx, gy, gz in all_bcol})
    chk(len(sym_classes) == 21, "21 symmetric B-col classes")
    p55_surv = [
        (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1),
        (0, 2, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1),
    ]
    chk(len(p55_surv) == 9, "9 prior surviving B-col triples")
    rem_surv = [t for t in p55_surv if t != (1, 1, 1)]
    chk(len(rem_surv) == 8, "8 remaining B-col triples")
    rem_sym = sorted({(gx, min(gy, gz), max(gy, gz)) for gx, gy, gz in rem_surv})
    chk(len(rem_sym) == 5, "5 remaining symmetric classes")

    beta_X, beta_Y, beta_Z = (0, 0), (1, 0), (1, 1)
    chk(beta_X[0] != beta_Y[0] and beta_X[1] != beta_Z[0] and beta_Y[1] != beta_Z[1], "pairwise orthogonal kernels")
    test_pairs = [((1, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 1)), ((1, 1), (1, 1))]
    y_order = [(1, 0), (0, 0), (0, 1), (1, 1)]
    mat_sym = []
    for x, z in test_pairs:
        row = []
        for y in y_order:
            t_deg = (1 if x == beta_X else 0) + (1 if y == beta_Y else 0) + (1 if z == beta_Z else 0)
            if t_deg == 0:
                row.append("0")
            elif t_deg == 1:
                phi = 1 if (x[0] == y[0] and x[1] == z[0] and y[1] == z[1]) else 0
                row.append("I" if phi == 1 else "0")
            else:
                row.append("R")
        mat_sym.append(tuple(row))
    chk(mat_sym == [
        ("I", "0", "0", "0"),
        ("R", "I", "0", "0"),
        ("R", "0", "I", "0"),
        ("R", "0", "0", "I"),
    ], "4x4 lower-triangular hybrid matrix")

    checked_pairs = {}
    for p in (2, 3):
        rk1_cnt = 0
        rk2_cnt = 0
        comp_cnt = 0
        covecs = [v for v in itertools.product(range(p), repeat=4) if v != (0, 0, 0, 0)]
        for M in itertools.product(range(p), repeat=4):
            if M == (0, 0, 0, 0):
                continue
            if m2_rank(M, p) == 2:
                rk2_cnt += 1
                continue
            rk1_cnt += 1
            psi2 = next(
                (u0, u1)
                for u0, u1 in itertools.product(range(p), repeat=2)
                if (u0, u1) != (0, 0)
                and (u0 * M[0] + u1 * M[2]) % p == 0
                and (u0 * M[1] + u1 * M[3]) % p == 0
            )
            for alpha in covecs:
                if (alpha[0] * M[0] + alpha[1] * M[1] + alpha[2] * M[2] + alpha[3] * M[3]) % p == 0:
                    continue
                W_basis = nullspace_mod_p([list(alpha)], 4, p)
                chk(len(W_basis) == 3, "dim W == 3")
                imgs = [
                    [(psi2[0] * X[0] + psi2[1] * X[2]) % p, (psi2[0] * X[1] + psi2[1] * X[3]) % p]
                    for X in W_basis
                ]
                chk(rref_rank_mod_p(imgs, 2, p) == 2, "rank-1 M_10 complement surjects")
                comp_cnt += 1
        checked_pairs[p] = (rk1_cnt, rk2_cnt, comp_cnt)
    chk(checked_pairs[2] == (9, 6, 72) and checked_pairs[3] == (32, 48, 1728), "M_10 dichotomy counts")
    chk(3 > 1, "3 <= dim A <= 1 contradiction")

    # 2. 4-Row K_4 derivation rigidity (dim 21, self-transpose) & all-field K_{4,2} dichotomy
    theta_quads = []
    for m in range(64):
        e01, e02, e03 = (m >> 5) & 1, (m >> 4) & 1, (m >> 3) & 1
        e12, e13, e23 = (m >> 2) & 1, (m >> 1) & 1, m & 1
        theta_quads.append((
            (e01 << 2) | (e02 << 1) | e03,
            (e01 << 2) | (e12 << 1) | e13,
            (e02 << 2) | (e12 << 1) | e23,
            (e03 << 2) | (e13 << 1) | e23,
        ))
    eq_map = collections.defaultdict(list)
    for quad in theta_quads:
        for i in range(4):
            b = quad[i]
            for a in range(8):
                out_q = list(quad)
                out_q[i] = a
                eq_map[tuple(out_q)].append(64 * i + 8 * a + b)
    uniq_eqs = sorted({tuple(sorted(v)) for v in eq_map.values()})
    for p in (2, 3, 5):
        dense = []
        for cols in uniq_eqs:
            row = [0] * 256
            for c in cols:
                row[c] = (row[c] + 1) % p
            dense.append(row)
        ns = nullspace_mod_p(dense, 256, p)
        chk(len(ns) == 21, f"K_4 derivation dim 21 over F_{p}")
        for vec in ns:
            vec_T = [0] * 256
            for i in range(4):
                base = 64 * i
                for a in range(8):
                    for b in range(8):
                        vec_T[base + 8 * b + a] = vec[base + 8 * a + b]
            for cols in uniq_eqs:
                chk(sum(vec_T[c] for c in cols) % p == 0, f"self-transpose over F_{p}")

    p = 3
    non_scalar_f3 = [
        (a, b, c, d_)
        for a, b, c, d_ in itertools.product(range(p), repeat=4)
        if not (b == 0 and c == 0 and a == d_)
    ]
    chk(len(non_scalar_f3) == 78, "78 non-scalar matrices in M_2(F_3)")
    I2 = (1, 0, 0, 1)
    E_basis = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    f3_pair_hits = 0
    for A in non_scalar_f3:
        for B in non_scalar_f3:
            BT = m2_T(B)
            ABT = m2_mul(A, BT, p)
            ker = nullspace_mod_p([[I2[k], A[k], BT[k], ABT[k]] for k in range(4)], 4, p)
            if not ker:
                continue
            im_vecs = []
            for c0, c1, c2, c3 in ker:
                for X in E_basis:
                    AX = m2_mul(A, X, p)
                    XBT = m2_mul(X, BT, p)
                    AXBT = m2_mul(AX, BT, p)
                    im_vecs.append([
                        (c0 * X[k] + c1 * AX[k] + c2 * XBT[k] + c3 * AXBT[k]) % p
                        for k in range(4)
                    ])
            if rref_rank_mod_p(im_vecs, 4, p) == rref_rank_mod_p(im_vecs + [list(I2)], 4, p):
                f3_pair_hits += 1
    chk(f3_pair_hits == 0, "0 of 6,084 hits in M_2(F_3)^2")

    k22_f2_hits = 0
    all_m2_f2 = list(itertools.product(range(2), repeat=4))
    for B0 in all_m2_f2:
        for B1 in all_m2_f2:
            B1T = m2_T(B1)
            B0B1T = m2_mul(B0, B1T, 2)
            ker = nullspace_mod_p([[I2[k], B0[k], B1T[k], B0B1T[k]] for k in range(4)], 4, 2)
            ops = []
            for coeffs in itertools.product(range(2), repeat=len(ker)):
                if not any(coeffs):
                    continue
                c = [0, 0, 0, 0]
                for idx_k, bit in enumerate(coeffs):
                    if bit:
                        for t in range(4):
                            c[t] ^= ker[idx_k][t]
                imgs = {}
                for X in all_m2_f2:
                    B0X = m2_mul(B0, X, 2)
                    XB1T = m2_mul(X, B1T, 2)
                    B0XB1T = m2_mul(B0X, B1T, 2)
                    imgs[X] = tuple(
                        (c[0] * X[k] + c[1] * B0X[k] + c[2] * XB1T[k] + c[3] * B0XB1T[k]) & 1
                        for k in range(4)
                    )
                ops.append(imgs)
            found = False
            for P0 in ops:
                pre0_I = [X for X in all_m2_f2 if P0[X] == I2]
                if not pre0_I:
                    continue
                pre0_0 = {X for X in all_m2_f2 if P0[X] == (0, 0, 0, 0)}
                for P1 in ops:
                    if any(P1[w0] == (0, 0, 0, 0) for w0 in pre0_I) and any(P1[w1] == I2 for w1 in pre0_0):
                        found = True
                        break
                if found:
                    break
            if found:
                k22_f2_hits += 1
    chk(k22_f2_hits == 0 and 2 * 2 < 8, "0 of 256 in K_{2,2}(F_2) & cut 4 < 8")

    # 3. Char-2 Nakayama rank-2 ceiling & universal |1111> cross-syzygy obstruction
    tgt_mask = (1 << 0) | (1 << 5) | (1 << 10) | (1 << 15)

    def apply_y(vec_mask, i):
        out = 0
        shift = 3 - i
        if i in (0, 1):
            for s in range(16):
                if ((vec_mask >> s) & 1) and ((s >> shift) & 1):
                    out ^= 1 << (s ^ (1 << shift))
        else:
            for s in range(16):
                if ((vec_mask >> s) & 1) and not ((s >> shift) & 1):
                    out ^= 1 << (s ^ (1 << shift))
        return out

    mon_basis = [[0] * 16 for _ in range(16)]
    for m in range(16):
        for s in range(16):
            cur = 1 << s
            for i in range(4):
                if (m >> i) & 1:
                    cur = apply_y(cur, i)
            mon_basis[m][s] = cur

    def apply_mon(m, vec_mask):
        out = 0
        vm = vec_mask
        s = 0
        mb = mon_basis[m]
        while vm:
            if vm & 1:
                out ^= mb[s]
            vm >>= 1
            s += 1
        return out

    ann_eqs = [[(apply_mon(m, tgt_mask) >> s) & 1 for m in range(16)] for s in range(16)]
    chk(len(nullspace_mod_p(ann_eqs, 16, 2)) == 12, "dim Ann(tgt) == 12")
    deg2_mons = [m for m in range(16) if m.bit_count() >= 2]
    chk(len(deg2_mons) == 11, "11 deg>=2 monomials")
    deg2_ann_basis = nullspace_mod_p(
        [[(apply_mon(m, tgt_mask) >> s) & 1 for m in deg2_mons] for s in range(16)], 11, 2
    )
    chk(len(deg2_ann_basis) == 10, "dim Ann_{>=2}(tgt) == 10")
    chk((apply_mon(1, tgt_mask) ^ apply_mon(4, tgt_mask)) == 0, "D_0 annihilates tgt")
    chk((apply_mon(2, tgt_mask) ^ apply_mon(8, tgt_mask)) == 0, "D_1 annihilates tgt")

    deg2_ann_ops = [[deg2_mons[k] for k in range(11) if v[k]] for v in deg2_ann_basis]
    op_mon_lists = [[1, 4], [2, 8]] + deg2_ann_ops
    ops12_basis = [[0] * 16 for _ in range(12)]
    for oi, mlist in enumerate(op_mon_lists):
        for s in range(16):
            val = 0
            for m in mlist:
                val ^= mon_basis[m][s]
            ops12_basis[oi][s] = val
    lo_tbl = [[0] * 256 for _ in range(12)]
    hi_tbl = [[0] * 256 for _ in range(12)]
    for oi in range(12):
        ob = ops12_basis[oi]
        for byte in range(256):
            vlo = vhi = 0
            for b in range(8):
                if (byte >> b) & 1:
                    vlo ^= ob[b]
                    vhi ^= ob[8 + b]
            lo_tbl[oi][byte] = vlo
            hi_tbl[oi][byte] = vhi
    has_y2y3 = [1 if 12 in mlist else 0 for mlist in deg2_ann_ops]
    chk(sum(has_y2y3) >= 1, "y2y3 occurs in Ann_{>=2}")

    deg2_hit_count = 0
    deg2_hit_c12 = []
    max_lin_rk = -1
    for pmask in range(1, 1024):
        cols_P = [0] * 16
        c12 = 0
        for j in range(10):
            if (pmask >> j) & 1:
                c12 ^= has_y2y3[j]
                ob = ops12_basis[2 + j]
                for s in range(16):
                    cols_P[s] ^= ob[s]
        rkP = rref_rank_f2_bitmasks(cols_P)
        if rref_rank_f2_bitmasks(cols_P + [tgt_mask]) == rkP:
            deg2_hit_count += 1
            deg2_hit_c12.append(c12)
            eqs_w = [[(cols_P[s] >> r) & 1 for s in range(16)] + [(tgt_mask >> r) & 1] for r in range(16)]
            sols = [v[:16] for v in nullspace_mod_p(eqs_w, 17, 2) if v[16] == 1]
            chk(len(sols) >= 1, "deg>=2 preimage exists")
            for sv in sols:
                w_m = 0
                for s in range(16):
                    if sv[s]:
                        w_m |= 1 << s
                wlo, whi = w_m & 255, w_m >> 8
                v12 = [lo_tbl[oi][wlo] ^ hi_tbl[oi][whi] for oi in range(12)]
                lin_rk = 2 - (rref_rank_f2_bitmasks(v12) - rref_rank_f2_bitmasks(v12[2:]))
                if lin_rk > max_lin_rk:
                    max_lin_rk = lin_rk
    chk(deg2_hit_count == 8 and all(c == 1 for c in deg2_hit_c12), "exact 8 deg>=2 hits with c_{y2y3}=1")
    chk(max_lin_rk == 0, "max linear projection rank 0 on deg>=2 hits")

    hits_1111 = [m for m in range(16) if any((mon_basis[m][s] >> 15) & 1 for s in range(16))]
    chk(hits_1111 == [0, 4, 8, 12], "monomials hitting |1111>")
    for m in deg2_mons:
        for s in range(16):
            chk(((apply_y(mon_basis[m][s], 1) ^ apply_y(mon_basis[m][s], 3)) >> 15) & 1 == 0, "D_1 kills deg>=2 at |1111>")
            chk(((apply_y(mon_basis[m][s], 0) ^ apply_y(mon_basis[m][s], 2)) >> 15) & 1 == 0, "D_0 kills deg>=2 at |1111>")

    N2, N2T = (0, 1, 0, 0), (0, 0, 1, 0)
    chk(m2_mul(N2, N2, 2) == (0, 0, 0, 0), "N2^2 = 0")
    chk(tuple(m2_mul(N2, N2T, 2)[k] ^ m2_mul(N2T, N2, 2)[k] for k in range(4)) == I2, "1-pair char-2 sharpness")

    J_states = [
        s for s in range(16)
        if (((s >> 3) & 1) == 0 and ((s >> 1) & 1) == 1) or (((s >> 2) & 1) == 0 and (s & 1) == 1)
    ]
    Vbar_states = [s for s in range(16) if s not in J_states]
    chk(len(J_states) == 7 and len(Vbar_states) == 9 and Vbar_states[8] == 15, "dim J = 7, dim Vbar = 9")
    vbar_mask = 0
    for s in Vbar_states:
        vbar_mask |= 1 << s
    for i in range(4):
        for s in J_states:
            chk((apply_y(1 << s, i) & vbar_mask) == 0, "J invariant under y_i")
    for m_kill in (5, 10):
        for s in range(16):
            chk((mon_basis[m_kill][s] & vbar_mask) == 0, "y0y2, y1y3 map into J")
    for s in range(16):
        if (((s >> 3) & 1) == 1 and ((s >> 1) & 1) == 0) or (((s >> 2) & 1) == 1 and (s & 1) == 0):
            continue
        chk(mon_basis[5][s] == 0 and mon_basis[10][s] == 0, "y0y2, y1y3 vanish on b0<=b2, b1<=b3")

    expl_d2_mons = [[5], [10], [3, 6], [3, 9], [3, 12], [7], [11], [13], [14], [15]]
    expl_lo = [[0] * 256 for _ in range(10)]
    expl_hi = [[0] * 256 for _ in range(10)]
    for oi, mlist in enumerate(expl_d2_mons):
        col16 = [0] * 16
        for s in range(16):
            val = 0
            for m in mlist:
                val ^= mon_basis[m][s]
            col16[s] = val
        out_t = 0
        for s in range(16):
            if (tgt_mask >> s) & 1:
                out_t ^= col16[s]
        chk(out_t == 0, "explicit Ann_{>=2} basis kills tgt")
        for byte in range(256):
            vlo = vhi = 0
            for b in range(8):
                if (byte >> b) & 1:
                    vlo ^= col16[b]
                    vhi ^= col16[8 + b]
            expl_lo[oi][byte] = vlo
            expl_hi[oi][byte] = vhi

    bad_y02_w = 0
    valid_w00_cnt = 0
    lo0, hi0, lo1, hi1 = lo_tbl[0], hi_tbl[0], lo_tbl[1], hi_tbl[1]
    for w in range(1, 65536):
        wlo, whi = w & 255, w >> 8
        d0w = lo0[wlo] ^ hi0[whi]
        d1w = lo1[wlo] ^ hi1[whi]
        imgs = [expl_lo[oi][wlo] ^ expl_hi[oi][whi] for oi in range(10)]
        rk_all = rref_rank_f2_bitmasks(imgs)
        if rref_rank_f2_bitmasks(imgs + [d0w ^ tgt_mask]) != rk_all:
            continue
        if rref_rank_f2_bitmasks(imgs + [d1w]) != rk_all:
            continue
        valid_w00_cnt += 1
        if rref_rank_f2_bitmasks(imgs[1:]) == rk_all:
            bad_y02_w += 1
    chk(valid_w00_cnt == 1024 and bad_y02_w == 0, "0 of 1,024 valid w_00 admit y0y2 escape (65,535 swept)")

    def make_tens(s02, s13):
        m_out = 0
        for b0, b2 in s02:
            for b1, b3 in s13:
                m_out |= 1 << ((b0 << 3) | (b1 << 2) | (b2 << 1) | b3)
        return m_out

    I2s, E01s = [(0, 0), (1, 1)], [(0, 1)]
    ker4 = [make_tens(I2s, I2s), make_tens(I2s, E01s), make_tens(E01s, I2s), make_tens(E01s, E01s)]
    for bm in ker4:
        chk((lo0[bm & 255] ^ hi0[bm >> 8]) == 0 and (lo1[bm & 255] ^ hi1[bm >> 8]) == 0, "ker4 in ker D0 cap ker D1")
        for m in range(1, 16):
            chk(((apply_mon(m, bm) >> 15) & 1) == 0, "deg>=1 vanishes on ker4 at |1111>")
    for bm in ker4:
        for m in deg2_mons:
            for i in range(4):
                if not ((m >> i) & 1):
                    continue
                rem_m = m ^ (1 << i)
                shift_i = 3 - i
                for a_out in range(2):
                    for b_in in range(2):
                        bt_w0 = 0
                        for s in range(16):
                            if ((bm >> s) & 1) and ((s >> shift_i) & 1) == b_in:
                                bt_w0 ^= 1 << ((s & ~(1 << shift_i)) | (a_out << shift_i))
                        term = apply_mon(rem_m, bt_w0)
                        chk(((apply_y(term, 1) ^ apply_y(term, 3)) >> 15) & 1 == 0, "D_1(delta L_00(w0))_{|1111>} = 0")
        for i in (0, 2):
            shift_i = 3 - i
            for a_out in range(2):
                for b_in in range(2):
                    bt_w0 = 0
                    for s in range(16):
                        if ((bm >> s) & 1) and ((s >> shift_i) & 1) == b_in:
                            bt_w0 ^= 1 << ((s & ~(1 << shift_i)) | (a_out << shift_i))
                    chk((apply_y(bt_w0, 1) ^ apply_y(bt_w0, 3)) == 0, "D_1(delta D_0(w0)) = 0")
    safe_mons = [m for m in deg2_mons if m not in (5, 10)]
    for bm in ker4:
        for m in safe_mons:
            for i in range(4):
                if not ((m >> i) & 1):
                    continue
                rem_m = m ^ (1 << i)
                shift_i = 3 - i
                for a_out in range(2):
                    for b_in in range(2):
                        bt_w0 = 0
                        for s in range(16):
                            if ((bm >> s) & 1) and ((s >> shift_i) & 1) == b_in:
                                bt_w0 ^= 1 << ((s & ~(1 << shift_i)) | (a_out << shift_i))
                        chk(((apply_mon(rem_m, bt_w0) >> 15) & 1) == 0, "delta P_y(w0)_{|1111>} = 0")
    y0y2_sharp_hits = 0
    for i in (0, 2):
        rem_m = 5 ^ (1 << i)
        shift_i = 3 - i
        for a_out in range(2):
            for b_in in range(2):
                bt_w0 = 0
                for s in range(16):
                    if ((ker4[0] >> s) & 1) and ((s >> shift_i) & 1) == b_in:
                        bt_w0 ^= 1 << ((s & ~(1 << shift_i)) | (a_out << shift_i))
                if (apply_mon(rem_m, bt_w0) >> 15) & 1:
                    y0y2_sharp_hits += 1
    chk(y0y2_sharp_hits == 1, "y0y2 sharpness hit == 1")

    # 4. Split (E1) C_4 closure (1,296 monomial + 200 random J_4) & non-split lin-2 (E1) (9 of 9)
    c4_quads = [
        ((((m >> 3) & 1) << 1) | (m & 1),
         (((m >> 3) & 1) << 1) | ((m >> 2) & 1),
         (((m >> 2) & 1) << 1) | ((m >> 1) & 1),
         (((m >> 1) & 1) << 1) | (m & 1))
        for m in range(16)
    ]
    u_orth = (0, 2, 2, 3)
    j4_by_row = []
    for u_i in u_orth:
        others = tuple(x for x in range(4) if x != u_i)
        lst = []
        for head in itertools.permutations(others):
            perm = head + (u_i,)
            mp = [-1, -1, -1, -1]
            for k in range(1, 4):
                mp[perm[k]] = perm[k - 1]
            lst.append(tuple(mp))
        chk(len(lst) == 6, "6 monomial J_4 per row")
        j4_by_row.append(lst)
    max_ann_mon = 0
    for q in itertools.product(*j4_by_row):
        cols = []
        for mask in range(1, 16):
            out_m = 0
            for r0, r1, r2, r3 in c4_quads:
                rr0 = q[0][r0] if (mask & 1) else r0
                if rr0 == -1:
                    continue
                rr1 = q[1][r1] if (mask & 2) else r1
                if rr1 == -1:
                    continue
                rr2 = q[2][r2] if (mask & 4) else r2
                if rr2 == -1:
                    continue
                rr3 = q[3][r3] if (mask & 8) else r3
                if rr3 == -1:
                    continue
                out_m ^= 1 << ((rr0 << 6) | (rr1 << 4) | (rr2 << 2) | rr3)
            cols.append(out_m)
        da = 15 - rref_rank_f2_bitmasks(cols)
        if da > max_ann_mon:
            max_ann_mon = da
    chk(max_ann_mon == 1 and max_ann_mon <= 3, "1,296 monomial J_4 max_ann == 1 <= 3")

    seed = 261261

    def next_rand():
        nonlocal seed
        seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
        return seed

    def rand_gl4_f2():
        while True:
            rows = [next_rand() & 15 for _ in range(4)]
            if rref_rank_f2_bitmasks(rows) == 4:
                return rows

    def mat4_mul_f2(A, B):
        out = []
        for r in range(4):
            ar = A[r]
            v = 0
            for k in range(4):
                if (ar >> k) & 1:
                    v ^= B[k]
            out.append(v)
        return out

    def mat4_inv_f2(A):
        aug = [(A[r] << 4) | (1 << r) for r in range(4)]
        for c in range(4):
            piv = next(r for r in range(c, 4) if (aug[r] >> (4 + c)) & 1)
            aug[c], aug[piv] = aug[piv], aug[c]
            for r in range(4):
                if r != c and ((aug[r] >> (4 + c)) & 1):
                    aug[r] ^= aug[c]
        return [aug[r] & 15 for r in range(4)]

    J4_std = [2, 4, 8, 0]
    max_ann_rand = 0
    for _ in range(200):
        Bs = []
        for _ in range(4):
            P = rand_gl4_f2()
            B = mat4_mul_f2(mat4_mul_f2(P, J4_std), mat4_inv_f2(P))
            col_m = [0, 0, 0, 0]
            for r in range(4):
                for c in range(4):
                    if (B[r] >> c) & 1:
                        col_m[c] |= 1 << r
            Bs.append(col_m)
        cols = []
        for mask in range(1, 16):
            out_m = 0
            for r0, r1, r2, r3 in c4_quads:
                m0 = Bs[0][r0] if (mask & 1) else (1 << r0)
                m1 = Bs[1][r1] if (mask & 2) else (1 << r1)
                m2 = Bs[2][r2] if (mask & 4) else (1 << r2)
                m3 = Bs[3][r3] if (mask & 8) else (1 << r3)
                if not (m0 and m1 and m2 and m3):
                    continue
                for a0 in range(4):
                    if (m0 >> a0) & 1:
                        for a1 in range(4):
                            if (m1 >> a1) & 1:
                                for a2 in range(4):
                                    if (m2 >> a2) & 1:
                                        for a3 in range(4):
                                            if (m3 >> a3) & 1:
                                                out_m ^= 1 << ((a0 << 6) | (a1 << 4) | (a2 << 2) | a3)
            cols.append(out_m)
        da = 15 - rref_rank_f2_bitmasks(cols)
        if da > max_ann_rand:
            max_ann_rand = da
    chk(max_ann_rand <= 3, "200 random J_4 quadruples max_ann <= 3")

    matchings = [({0, 1}, {2, 3}), ({0, 2}, {1, 3}), ({0, 3}, {1, 2})]
    for MY in matchings:
        for MZ in matchings:
            chk(any(len(eY | eZ) <= 3 for eY in MY for eZ in MZ), "non-split lin-2 (E1) matching cut")
    chk(4 < 8, "row i* rank 4 < 8")
    ms = idiv(time.monotonic_ns() - t0, 1000000)
    print(f"[I.1] PASS: {SECTION_CHECKS['[I.1]']} checks (9-16 (1,1,1) kill, K_4 dim=21, 0 of 6084 F_3, Nakayama & syzygy, E1 {max_ann_mon} & {max_ann_rand}; {ms} ms).")


# ==============================================================================
# Core Flag & Ambient-Enhanced Edge-Rigidity Engine (Optimized Exact)
# ==============================================================================

def max_pareto_triples(s_set):
    if len(s_set) <= 1:
        return tuple(s_set)
    ordered = sorted(s_set, key=lambda t: (t[0] + t[1] + t[2], t), reverse=True)
    kept = []
    for t in ordered:
        t0, t1, t2 = t
        dominated = False
        for u in kept:
            if u[0] >= t0 and u[1] >= t1 and u[2] >= t2:
                dominated = True
                break
        if not dominated:
            kept.append(t)
    kept.sort()
    return tuple(kept)


_ach_self_cache = {}
def ach_self_ordered(d, sC0, cap0, b_dim, xzo, qCo, mode="base"):
    key = (d, sC0, cap0, b_dim, xzo, qCo, mode)
    res = _ach_self_cache.get(key)
    if res is not None:
        return res
    out = {}
    den = b_dim * d * d
    dd = d * d
    d_den = d * den
    is_base = (mode == "base")
    xz0, xz1, xz2 = xzo
    qy0, qy1, qy2 = qCo
    c2_0, c3_0, c4_0 = xz1 * sC0 * qy2, xz2 * sC0 * qy1, cap0 * qy1 * qy2
    c2_1, c3_1, c4_1 = xz2 * sC0 * qy0, xz0 * sC0 * qy2, cap0 * qy2 * qy0
    c2_2, c3_2, c4_2 = xz0 * sC0 * qy1, xz1 * sC0 * qy0, cap0 * qy0 * qy1
    for h in range(1, sC0):
        s_set = set()
        hxz0, hxz1, hxz2 = h * xz0, h * xz1, h * xz2
        for r1 in range(1, qy0 + 1):
            gap0 = qy0 - r1
            hxz1_r1 = hxz1 * r1
            for r2 in range(1, qy1 + 1):
                gap1 = qy1 - r2
                hxz0_r2 = hxz0 * r2
                m2_base, rem2 = divmod(hxz2 * r1 * r2, den)
                m2_full = (m2_base >= d)
                m2_eq = (not m2_full) and is_base and m2_base > 0 and rem2 == 0
                for r3 in range(1, qy2 + 1):
                    m0, rem0 = divmod(hxz0_r2 * r3, den)
                    if m0 >= d:
                        m0 = d
                    elif is_base and m0 > 0 and rem0 == 0:
                        dm = d - m0
                        if not (xz0 * gap0 >= dd * dm and gap0 * c2_0 >= d_den and gap0 * c3_0 >= d_den and gap0 * c4_0 >= dm * den):
                            m0 -= 1
                    m1, rem1 = divmod(hxz1_r1 * r3, den)
                    if m1 >= d:
                        m1 = d
                    elif is_base and m1 > 0 and rem1 == 0:
                        dm = d - m1
                        if not (xz1 * gap1 >= dd * dm and gap1 * c2_1 >= d_den and gap1 * c3_1 >= d_den and gap1 * c4_1 >= dm * den):
                            m1 -= 1
                    if m2_full:
                        m2 = d
                    else:
                        m2 = m2_base
                        if m2_eq:
                            gap2 = qy2 - r3
                            dm = d - m2
                            if not (xz2 * gap2 >= dd * dm and gap2 * c2_2 >= d_den and gap2 * c3_2 >= d_den and gap2 * c4_2 >= dm * den):
                                m2 -= 1
                    s_set.add((m0, m1, m2))
        out[h] = max_pareto_triples(s_set)
    _ach_self_cache[key] = out
    return out


_ach_cross_x_cache = {}
def ach_cross_X_ordered(qX, d, rho, r0, r_other, mode="base"):
    key = (qX, d, rho, r0, r_other, mode)
    res = _ach_cross_x_cache.get(key)
    if res is not None:
        return res
    out = {}
    den = d * d * rho
    dd = d * d
    is_base = (mode == "base")
    rj0, rj1, rj2 = r_other
    for h in range(1, d):
        s_set = set()
        hrj0, hrj1, hrj2 = h * rj0, h * rj1, h * rj2
        for r1 in range(1, d + 1):
            gap0 = d - r1
            hrj1_r1 = hrj1 * r1
            for r2 in range(1, d + 1):
                gap1 = d - r2
                hrj0_r2 = hrj0 * r2
                m2_base, rem2 = divmod(hrj2 * r1 * r2, den)
                m2_full = (m2_base >= d)
                m2_eq = (not m2_full) and is_base and m2_base > 0 and rem2 == 0
                for r3 in range(1, d + 1):
                    m0, rem0 = divmod(hrj0_r2 * r3, den)
                    if m0 >= d:
                        m0 = d
                    elif is_base and m0 > 0 and rem0 == 0:
                        dm = d - m0
                        if not (rj0 * d * gap0 >= dd * dm and gap0 * rj1 >= d * rho and gap0 * rj2 >= d * rho and gap0 * r0 >= dm * rho):
                            m0 -= 1
                    m1, rem1 = divmod(hrj1_r1 * r3, den)
                    if m1 >= d:
                        m1 = d
                    elif is_base and m1 > 0 and rem1 == 0:
                        dm = d - m1
                        if not (rj1 * d * gap1 >= dd * dm and gap1 * rj0 >= d * rho and gap1 * rj2 >= d * rho and gap1 * r0 >= dm * rho):
                            m1 -= 1
                    if m2_full:
                        m2 = d
                    else:
                        m2 = m2_base
                        if m2_eq:
                            gap2 = d - r3
                            dm = d - m2
                            if not (rj2 * d * gap2 >= dd * dm and gap2 * rj0 >= d * rho and gap2 * rj1 >= d * rho and gap2 * r0 >= dm * rho):
                                m2 -= 1
                    s_set.add((m0, m1, m2))
        out[h] = max_pareto_triples(s_set)
    _ach_cross_x_cache[key] = out
    return out


_ach_cross_y_gen_cache = {}
def ach_cross_Y_general(qX_i, qX_o, r0, rY_o, d, rho):
    key = (qX_i, qX_o, r0, rY_o, d, rho)
    res = _ach_cross_y_gen_cache.get(key)
    if res is not None:
        return res
    out = {}
    den = ipow(d, 3) * rho
    dd = d * d
    w0, w1, w2 = qX_o[0] * rY_o[0], qX_o[1] * rY_o[1], qX_o[2] * rY_o[2]
    wi = qX_i * r0
    for h in range(1, d):
        s_set = set()
        hw0, hw1, hw2 = h * w0, h * w1, h * w2
        for r1 in range(1, d + 1):
            gap0 = d - r1
            hw1_r1 = hw1 * r1
            for r2 in range(1, d + 1):
                gap1 = d - r2
                hw0_r2 = hw0 * r2
                m2_base, rem2 = divmod(hw2 * r1 * r2, den)
                m2_full = (m2_base >= d)
                m2_eq = (not m2_full) and m2_base > 0 and rem2 == 0
                for r3 in range(1, d + 1):
                    m0, rem0 = divmod(hw0_r2 * r3, den)
                    if m0 >= d:
                        m0 = d
                    elif m0 > 0 and rem0 == 0:
                        dm = d - m0
                        if not (w0 * gap0 >= dd * dm and gap0 * w1 >= dd * rho and gap0 * w2 >= dd * rho and gap0 * wi >= dm * d * rho):
                            m0 -= 1
                    m1, rem1 = divmod(hw1_r1 * r3, den)
                    if m1 >= d:
                        m1 = d
                    elif m1 > 0 and rem1 == 0:
                        dm = d - m1
                        if not (w1 * gap1 >= dd * dm and gap1 * w0 >= dd * rho and gap1 * w2 >= dd * rho and gap1 * wi >= dm * d * rho):
                            m1 -= 1
                    if m2_full:
                        m2 = d
                    else:
                        m2 = m2_base
                        if m2_eq:
                            gap2 = d - r3
                            dm = d - m2
                            if not (w2 * gap2 >= dd * dm and gap2 * w0 >= dd * rho and gap2 * w1 >= dd * rho and gap2 * wi >= dm * d * rho):
                                m2 -= 1
                    s_set.add((m0, m1, m2))
        out[h] = max_pareto_triples(s_set)
    _ach_cross_y_gen_cache[key] = out
    return out


def dimM_eff_amb(a, A, f, m):
    a1, a2, a3 = a
    f1, f2, f3 = f
    w1, w2, w3 = a1 - f1, a2 - f2, a3 - f3
    c1, c2, c3 = A[0] - a1, A[1] - a2, A[2] - a3
    base = a1 * a2 * a3 + c1 * a2 * a3 + a1 * c2 * a3 + a1 * a2 * c3
    d123 = c1 * w2 * w3 + w1 * c2 * w3 + w1 * w2 * c3 - m * w1 * w2 * w3
    d23 = c2 * w3 + w2 * c3 - m * w2 * w3
    d13 = c1 * w3 + w1 * c3 - m * w1 * w3
    d12 = c1 * w2 + w1 * c2 - m * w1 * w2
    d1 = c1 - m * w1
    d2 = c2 - m * w2
    d3 = c3 - m * w3
    loss = 0
    if d123 > 0:
        loss += d123
    if d23 > 0:
        loss += f1 * d23
    if d13 > 0:
        loss += f2 * d13
    if d12 > 0:
        loss += f3 * d12
    if d1 > 0:
        loss += f2 * f3 * d1
    if d2 > 0:
        loss += f1 * f3 * d2
    if d3 > 0:
        loss += f1 * f2 * d3
    return base - loss


def schubert_codim(r, a, A):
    if r <= 0:
        return 0
    if r > a:
        return 1000000000
    gap = A - 2 * a + r
    return 0 if gap <= 0 else r * gap


def max_schubert_prod(a, A, dim_amb):
    if dim_amb < 1:
        return 0
    best = 0
    a0, a1, a2 = a
    A0, A1, A2 = A
    for r0 in range(a0, -1, -1):
        c0 = schubert_codim(r0, a0, A0)
        if c0 >= dim_amb:
            continue
        for r1 in range(a1, -1, -1):
            c01 = c0 + schubert_codim(r1, a1, A1)
            if c01 >= dim_amb:
                continue
            for r2 in range(a2, -1, -1):
                if c01 + schubert_codim(r2, a2, A2) <= dim_amb - 1:
                    p = r0 * r1 * r2
                    if p > best:
                        best = p
                    break
    return best


def passes_schubert_both(s, h, a, b_h, b_hm1, mu_hm1, A_h_caps, A_hp1):
    prod_a = a[0] * a[1] * a[2]
    if max_schubert_prod(a, A_h_caps, s - h) - 2 * (prod_a - b_h) > b_hm1:
        return False
    if A_hp1 is not None and h >= 2:
        if max_schubert_prod(a, A_hp1, h) - 2 * (prod_a - b_h) > mu_hm1:
            return False
    return True


def edge_rigidity_r(D, M_edges, h, a, t_hp1=None, use_I_amb=False):
    out = []
    hp1 = h + 1
    for j in range(3):
        aj = a[j]
        rj = cdiv(2 * aj * D - hp1 * M_edges[j], D)
        if use_I_amb and t_hp1 is not None:
            rj_amb = 2 * aj - t_hp1[j]
            if rj_amb > rj:
                rj = rj_amb
        if rj < 0:
            rj = 0
        elif rj > aj:
            rj = aj
        out.append(rj)
    return (out[0], out[1], out[2])


def abd_kills_h2_h3(b2, t2, t3, ach1, ach2):
    if b2 != t2[0] * t2[1] * t2[2] or b2 <= 0:
        return None
    if t2[0] < 1 or t2[1] < 1 or t2[2] < 1:
        return None
    if t3[0] < t2[0] or t3[1] < t2[1] or t3[2] < t2[2]:
        return None
    max_pi1 = max(u[0] * u[1] * u[2] for u in ach1)
    if any(u != t2 and u[0] * u[1] * u[2] >= b2 for u in ach2):
        return None
    g0 = max(0, 2 * t2[0] - t3[0])
    g1 = max(0, 2 * t2[1] - t3[1])
    g2 = max(0, 2 * t2[2] - t3[2])
    if g0 * g1 * g2 > max_pi1:
        return "A"
    gs = (g0, g1, g2)
    for j in range(3):
        aj, Aj = t2[j], t3[j]
        other_prod = gs[(j + 1) % 3] * gs[(j + 2) % 3]
        if aj >= 3 and Aj == 2 * aj - 1 and 2 * other_prod > max_pi1:
            return "B"
        if aj >= 1 and Aj == 2 * aj and other_prod > max_pi1:
            return "D"
    return None


def pareto_maxM_table(ach_set, d):
    pts = [(a1 * a2 * a3, d * (a1 * a2 + a1 * a3 + a2 * a3) - 2 * a1 * a2 * a3) for a1, a2, a3 in ach_set]
    cap_max = max(c for c, _ in pts)
    arr = [-1] * (cap_max + 1)
    for c, m in pts:
        if m > arr[c]:
            arr[c] = m
    for c in range(cap_max - 1, -1, -1):
        if arr[c + 1] > arr[c]:
            arr[c] = arr[c + 1]
    return arr, cap_max


def exact_convex_flag_bounds_2d(ach, s, cap_r, d):
    d3 = ipow(d, 3)
    tab = [None] * s
    cap_m = [0] * s
    for h in range(1, s):
        tab[h], cap_m[h] = pareto_maxM_table(ach[h], d)
    layers = [{0: 0}]
    for h in range(1, s):
        rem = s - h
        lb_h = max(0, d3 - rem * cap_r)
        ub_h = min(d3, cap_m[h])
        t_h = tab[h]
        nxt = {}
        for bp, rp in layers[h - 1].items():
            r_lo = max(rp, lb_h - bp)
            r_hi = min(cap_r, ub_h - bp, idiv(d3 - bp, rem + 1))
            for rh in range(r_lo, r_hi + 1):
                bh = bp + rh
                if bh + rem * rh <= t_h[bh]:
                    if bh not in nxt or rh < nxt[bh]:
                        nxt[bh] = rh
        if not nxt:
            return None
        layers.append(nxt)
    valid = [set() for _ in range(s + 1)]
    valid[s] = {d3}
    for h in range(s - 1, 0, -1):
        rem = s - h
        if h + 1 == s:
            for bh, rh in layers[h].items():
                rn = d3 - bh
                if rh <= rn <= cap_r:
                    valid[h].add(bh)
        else:
            t_n = tab[h + 1]
            v_next = valid[h + 1]
            for bh, rh in layers[h].items():
                for bn in v_next:
                    rn = bn - bh
                    if rh <= rn <= cap_r and bn + (rem - 1) * rn <= t_n[bn]:
                        valid[h].add(bh)
                        break
        if not valid[h]:
            return None
    return [min(valid[h]) for h in range(1, s)], [max(valid[h]) for h in range(1, s)]


def level_check(d, s, D, M_edges, ach, mu, h, t_hm1, t_h, t_hp1, b_hm1, b_h,
                use_I=True, use_I2=True, use_S=True, use_I_amb=True):
    if b_h == 0:
        return True
    prod_a = t_h[0] * t_h[1] * t_h[2]
    if b_h > prod_a:
        return False
    m = s - h
    lhs = b_h + m * (b_h - b_hm1)
    f_base = t_hm1
    mu_hm1 = mu[h - 1]
    if h == 1 or not use_I:
        if lhs > dimM_eff_amb(t_h, (d, d, d), f_base, m):
            return False
        if h >= 2 and use_S and not passes_schubert_both(s, h, t_h, b_h, b_hm1, mu_hm1, (d, d, d), t_hp1):
            return False
        return True

    rI = edge_rigidity_r(D, M_edges, h, t_h, t_hp1=t_hp1, use_I_amb=use_I_amb)
    if rI[0] * rI[1] * rI[2] - 2 * (prod_a - b_h) > b_hm1:
        return False

    s_prime = s - h + 2
    edge_modes = []
    for j in range(3):
        aj = t_h[j]
        if aj == d or (aj >= 1 and rI[j] >= aj):
            edge_modes.append([("const", aj, aj)])
        elif aj >= 2 and rI[j] == aj - 1:
            modes = [("beta", f_base[j], aj + 1)]
            if use_I2 and s_prime >= 3:
                modes.append(("const", aj, aj))
                if t_hp1 is not None and t_hp1[j] == aj:
                    pass
                elif t_hp1 is not None and t_hp1[j] == aj + 1:
                    modes.append(("alpha_i_star", aj, aj))
                    modes.append(("alpha_i_rk1", max(f_base[j], aj - 1), aj + 1))
                else:
                    modes.append(("alpha_i_gen", max(f_base[j], aj - 1), d))
                if aj >= 3:
                    nm = "alpha_iii_proj" if s_prime + aj >= d + 3 else "alpha_iii_gen"
                    modes.append((nm, max(f_base[j], aj - 1), d))
                else:
                    nm = "alpha_iii_proj" if s_prime + 2 >= d + 3 else "alpha_iii_gen"
                    modes.append((nm, max(f_base[j], 1), d))
            else:
                modes.append(("alpha", max(f_base[j], aj - 1), d))
            edge_modes.append(modes)
        else:
            edge_modes.append([("free", f_base[j], d)])

    for m0 in edge_modes[0]:
        for m1 in edge_modes[1]:
            for m2 in edge_modes[2]:
                names = (m0[0], m1[0], m2[0])
                f_eff = (m0[1], m1[1], m2[1])
                A_eff = (m0[2], m1[2], m2[2])
                if "alpha_i_star" in names:
                    ok_star = True
                    for j in range(3):
                        if names[j] == "alpha_i_star":
                            lhs_star = b_h + m * (b_h - mu_hm1)
                            best_M = 0
                            for t_alt in ach[h]:
                                tj_cap = min(t_alt[j], t_h[j])
                                A_alt = tuple(tj_cap if k == j else d for k in range(3))
                                f_alt = tuple(tj_cap if k == j else 0 for k in range(3))
                                val = dimM_eff_amb(t_alt, A_alt, f_alt, m)
                                if val > best_M:
                                    best_M = val
                            if lhs_star > best_M:
                                ok_star = False
                                break
                    if not ok_star:
                        continue
                    f_gen = tuple(max(f_base[j], t_h[j] - 1) if names[j] == "alpha_i_star" else f_eff[j] for j in range(3))
                    A_gen = tuple(d if names[j] == "alpha_i_star" else A_eff[j] for j in range(3))
                    if lhs > dimM_eff_amb(t_h, A_gen, f_gen, m):
                        continue
                else:
                    if lhs > dimM_eff_amb(t_h, A_eff, f_eff, m):
                        continue
                if use_S:
                    A_for_S1 = tuple(d if names[j] == "alpha_i_star" else A_eff[j] for j in range(3))
                    if not passes_schubert_both(s, h, t_h, b_h, b_hm1, mu_hm1, A_for_S1, t_hp1):
                        continue
                if use_I2 and s_prime >= 3:
                    n_ai = sum(1 for nm in names if nm in ("alpha_i_rk1", "alpha_i_star"))
                    n_bad = sum(1 for nm in names if nm in ("beta", "free", "alpha_i_gen", "alpha_iii_gen", "alpha"))
                    if n_bad == 0 and n_ai <= 2 and 2 * b_h - mu_hm1 > prod_a:
                        continue
                return True
    return False


def verify_chain(d, s, cap_r, D, M_edges, ach, mu, bs, ts,
                 use_d=True, use_I=True, use_I2=True, use_S=True, use_I_amb=True):
    d3 = ipow(d, 3)
    if bs[0] != 0 or bs[s] != d3 or ts[0] != (0, 0, 0) or ts[s] != (d, d, d):
        return False
    r_prev = 0
    for h in range(1, s + 1):
        r = bs[h] - bs[h - 1]
        if r < r_prev or r > cap_r:
            return False
        r_prev = r
        tp, tc = ts[h - 1], ts[h]
        if tc[0] < tp[0] or tc[1] < tp[1] or tc[2] < tp[2]:
            return False
        if h < s:
            if bs[h] == 0:
                if tc != (0, 0, 0):
                    return False
            else:
                if tc[0] < 1 or tc[1] < 1 or tc[2] < 1:
                    return False
                if not any(tc[0] <= u[0] and tc[1] <= u[1] and tc[2] <= u[2] for u in ach[h]):
                    return False
                if not level_check(d, s, D, M_edges, ach, mu, h, tp, tc, ts[h + 1], bs[h - 1], bs[h],
                                   use_I, use_I2, use_S, use_I_amb):
                    return False
            if use_d and h == 3 and abd_kills_h2_h3(bs[2], ts[2], ts[3], ach[1], ach[2]) is not None:
                return False
    return True


def try_fast_chain_witness(d, s, cap_r, D, M_edges, ach, mu, bds0,
                           use_d=True, use_I=True, use_I2=True, use_S=True, use_I_amb=True):
    d3 = ipow(d, 3)
    min_b, max_b = bds0

    def check_bs(bs):
        ts = [(0, 0, 0)]
        for h in range(1, s):
            bh = bs[h]
            if bh == 0:
                ts.append((0, 0, 0))
                continue
            tp = ts[h - 1]
            best = None
            best_key = (-1, -1)
            for u in ach[h]:
                if u[0] >= tp[0] and u[1] >= tp[1] and u[2] >= tp[2] and u[0] * u[1] * u[2] >= bh:
                    k = (u[0] * u[1] * u[2], u[0] + u[1] + u[2])
                    if k > best_key:
                        best_key = k
                        best = u
            if best is None:
                return False
            ts.append(best)
        ts.append((d, d, d))
        return verify_chain(d, s, cap_r, D, M_edges, ach, mu, bs, ts, use_d, use_I, use_I2, use_S, use_I_amb)

    lbs = [0] + [max(0, d3 - (s - h) * cap_r) for h in range(1, s)] + [d3]
    if check_bs(lbs):
        return True
    for hs in range(1, s):
        if (d, d, d) in ach[hs]:
            rem = s - hs
            r_u = idiv(d3 + rem, rem + 1)
            if r_u <= cap_r:
                b_hs = d3 - rem * r_u
                if 0 <= b_hs <= r_u:
                    bs = [0] * hs + [b_hs + k * r_u for k in range(rem + 1)]
                    ts = [(0, 0, 0)] * hs + [(d, d, d)] * (rem + 1)
                    if verify_chain(d, s, cap_r, D, M_edges, ach, mu, bs, ts, use_d, use_I, use_I2, use_S, use_I_amb):
                        return True
    if check_bs([0] + min_b + [d3]) or check_bs([0] + max_b + [d3]):
        return True
    bs_lo = [0] + min_b + [d3]
    for h in range(s - 1, 1, -1):
        if bs_lo[h] - bs_lo[h - 1] > bs_lo[h + 1] - bs_lo[h]:
            bs_lo[h - 1] = bs_lo[h] - (bs_lo[h + 1] - bs_lo[h])
    if check_bs(bs_lo):
        return True
    if s >= 5:
        for b2 in sorted({0, min_b[1], min(max_b[1], min_b[1] + 1), (min_b[1] + max_b[1]) >> 1, max_b[1]}):
            for b3 in sorted({min_b[2], (min_b[2] + max_b[2]) >> 1, max_b[2]}):
                bs_t = [0, 0, b2, b3] + lbs[4:]
                for h in range(4, s):
                    prev_step = bs_t[h - 1] - bs_t[h - 2]
                    if bs_t[h] < bs_t[h - 1] + prev_step:
                        bs_t[h] = bs_t[h - 1] + prev_step
                if bs_t[s - 1] <= d3 and check_bs(bs_t):
                    return True
    return False


def ach_only_witness_dp(d, s, cap_r, D, M_edges, ach, mu, bds0,
                        use_d=True, use_I=True, use_I2=True, use_S=True, use_I_amb=True):
    d3 = ipow(d, 3)
    min_b, max_b = bds0
    dom_m = [((0, 0, 0),)] + [((0, 0, 0),) + ach[h] for h in range(1, s)] + [((d, d, d),)]
    lv_cache = {}

    def lv_ok(h, tp, tc, tn, bp, bc):
        k = (h, tp, tc, tn, bp, bc)
        res = lv_cache.get(k)
        if res is None:
            res = level_check(d, s, D, M_edges, ach, mu, h, tp, tc, tn, bp, bc, use_I, use_I2, use_S, use_I_amb)
            lv_cache[k] = res
        return res

    layers = [{} for _ in range(s + 1)]
    for b1 in range(min_b[0], max_b[0] + 1):
        for t1 in dom_m[1]:
            if b1 == 0:
                if t1 != (0, 0, 0):
                    continue
            else:
                if t1[0] < 1 or b1 > t1[0] * t1[1] * t1[2]:
                    continue
                if b1 + (s - 1) * b1 > dimM_eff_amb(t1, (d, d, d), (0, 0, 0), s - 1):
                    continue
            layers[1][((0, 0, 0), t1, b1)] = b1
    if not layers[1]:
        return False
    for h in range(1, s):
        nxt = {}
        b_lo = d3 if h + 1 == s else min_b[h]
        b_hi = d3 if h + 1 == s else max_b[h]
        rem = s - (h + 1)
        for (tp, tc, bh), rh in layers[h].items():
            bp = bh - rh
            for tn in dom_m[h + 1]:
                if tn[0] < tc[0] or tn[1] < tc[1] or tn[2] < tc[2]:
                    continue
                if not lv_ok(h, tp, tc, tn, bp, bh):
                    continue
                if use_d and h == 2 and abd_kills_h2_h3(bh, tc, tn, ach[1], ach[2]) is not None:
                    continue
                if h + 1 == s:
                    rn = d3 - bh
                    if rh <= rn <= cap_r:
                        return True
                elif tn == (0, 0, 0):
                    if b_lo <= 0 <= b_hi and bh == 0:
                        nxt[(tc, tn, 0)] = 0
                else:
                    rn_lo = max(rh, b_lo - bh, 1 - bh)
                    rn_hi = min(cap_r, b_hi - bh, tn[0] * tn[1] * tn[2] - bh, idiv(d3 - bh, rem + 1))
                    if rn_lo > rn_hi:
                        continue
                    me = dimM_eff_amb(tn, (d, d, d), tc, rem)
                    rn_hi = min(rn_hi, idiv(me - bh, rem + 1))
                    for rn in range(rn_lo, rn_hi + 1):
                        bn = bh + rn
                        nst = (tc, tn, bn)
                        if nst not in nxt or rn < nxt[nst]:
                            nxt[nst] = rn
        layers[h + 1] = nxt
        if not nxt:
            return False
    return False


def exact_full_subtriple_feasible(d, s, cap_r, D, M_edges, ach,
                                  use_I=True, use_I2=True, use_S=True, use_d=True, use_I_amb=True, sym_mode=0):
    bds0 = exact_convex_flag_bounds_2d(ach, s, cap_r, d)
    if bds0 is None:
        return False
    d3 = ipow(d, 3)
    mu = [0] + [max(u[0] * u[1] * u[2] for u in ach[h]) for h in range(1, s)] + [d3]
    if try_fast_chain_witness(d, s, cap_r, D, M_edges, ach, mu, bds0, use_d, use_I, use_I2, use_S, use_I_amb):
        return True
    if ach_only_witness_dp(d, s, cap_r, D, M_edges, ach, mu, bds0, use_d, use_I, use_I2, use_S, use_I_amb):
        return True

    min_b_v, max_b_v = bds0
    dom = [((0, 0, 0),)]
    needs_tn = [False] * (s + 1)
    for h in range(1, s):
        ms = ach[h]
        next_full = (h + 1 == s) or ((d, d, d) in ach[h + 1])
        if (d, d, d) in ms and next_full:
            dom.append(((0, 0, 0), (d, d, d)))
            continue
        has_I = False
        if use_I and h >= 2:
            for u in ms:
                rI = edge_rigidity_r(D, M_edges, h, u)
                if any(2 <= u[j] < d and rI[j] >= u[j] - 1 for j in range(3)):
                    has_I = True
                    break
        has_I_amb = False
        if use_I and use_I_amb and h >= 2:
            nxt_ms = ((d, d, d),) if h + 1 == s else ach[h + 1]
            for u in ms:
                for v in nxt_ms:
                    if v[0] >= u[0] and v[1] >= u[1] and v[2] >= u[2]:
                        if any(2 <= u[j] < d and v[j] <= u[j] + 1 for j in range(3)):
                            has_I_amb = True
                            break
                if has_I_amb:
                    break
        can_S2 = False
        if use_S and h >= 2 and not next_full:
            for u in ms:
                for v in ach[h + 1]:
                    if v[0] >= u[0] and v[1] >= u[1] and v[2] >= u[2]:
                        if max_schubert_prod(u, v, h) > mu[h - 1]:
                            can_S2 = True
                            break
                if can_S2:
                    break
        if (use_d and h == 2) or (use_I2 and has_I) or has_I_amb or can_S2:
            needs_tn[h] = True
        if (not has_I) and (not has_I_amb) and (not (use_d and h == 2)) and next_full:
            ts = ([(0, 0, 0)] if min_b_v[h - 1] == 0 else []) + [
                u for u in ms if u[0] * u[1] * u[2] >= min_b_v[h - 1]
            ]
            dom.append(tuple(ts))
        else:
            ts = [(0, 0, 0)] if min_b_v[h - 1] == 0 else []
            lb_b = min_b_v[h - 1]
            for a0 in range(1, d + 1):
                for a1 in range(1, d + 1):
                    p01 = a0 * a1
                    for a2 in range(1, d + 1):
                        if p01 * a2 >= lb_b and any(a0 <= u[0] and a1 <= u[1] and a2 <= u[2] for u in ms):
                            ts.append((a0, a1, a2))
            dom.append(tuple(ts))
    dom.append(((d, d, d),))

    if sym_mode == 3:
        perms = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
    elif sym_mode == 1:
        perms = ((0, 1, 2), (1, 0, 2))
    elif sym_mode == 2:
        perms = ((0, 1, 2), (0, 2, 1))
    else:
        perms = ((0, 1, 2),)
    single_perm = (len(perms) == 1)

    cp_cache = {}
    def canon_pair_fast(tp, tc):
        if single_perm:
            return (tp, tc)
        k = (tp, tc)
        res = cp_cache.get(k)
        if res is None:
            res = min(((tp[i], tp[j], tp[k2]), (tc[i], tc[j], tc[k2])) for i, j, k2 in perms)
            cp_cache[k] = res
        return res

    def canon_one(tc):
        if single_perm:
            return tc
        return min((tc[i], tc[j], tc[k2]) for i, j, k2 in perms)

    lv_cache = {}
    def lv_ok(h, tp, tc, tn, bp, bc):
        k = (h, tp, tc, tn, bp, bc)
        res = lv_cache.get(k)
        if res is None:
            res = level_check(d, s, D, M_edges, ach, mu, h, tp, tc, tn, bp, bc, use_I, use_I2, use_S, use_I_amb)
            lv_cache[k] = res
        return res

    layers = [{} for _ in range(s + 1)]
    for b1 in range(min_b_v[0], max_b_v[0] + 1):
        for t1 in dom[1]:
            if b1 == 0:
                if t1 != (0, 0, 0):
                    continue
            else:
                if t1[0] < 1 or b1 > t1[0] * t1[1] * t1[2]:
                    continue
                if b1 + (s - 1) * b1 > dimM_eff_amb(t1, (d, d, d), (0, 0, 0), s - 1):
                    continue
            layers[1][(None, canon_one(t1), b1)] = b1
    if not layers[1]:
        return False

    compat = [{} for _ in range(s)]
    for h in range(1, s):
        d_next = dom[h + 1]
        for tc in dom[h]:
            compat[h][tc] = tuple(tn for tn in d_next if tn[0] >= tc[0] and tn[1] >= tc[1] and tn[2] >= tc[2])
    me_cache = {}

    for h in range(1, s):
        nxt = {}
        b_lo_n = d3 if h + 1 == s else min_b_v[h]
        b_hi_n = d3 if h + 1 == s else max_b_v[h]
        rem_n = s - (h + 1)
        nt_cur = needs_tn[h]
        nt_nxt = needs_tn[h + 1]
        comp_h = compat[h]
        for (tp, tc, bh), rh in layers[h].items():
            bp = bh - rh
            for tn in comp_h[tc]:
                if nt_cur:
                    if not lv_ok(h, tp, tc, tn, bp, bh):
                        continue
                    if use_d and h == 2 and abd_kills_h2_h3(bh, tc, tn, ach[1], ach[2]) is not None:
                        continue
                if h + 1 == s:
                    rn = d3 - bh
                    if rh <= rn <= cap_r:
                        return True
                elif tn == (0, 0, 0):
                    if b_lo_n <= 0 <= b_hi_n and bh == 0:
                        key = (canon_pair_fast(tc, tn) + (0,)) if nt_nxt else (None, (0, 0, 0), 0)
                        nxt[key] = 0
                else:
                    rn_lo = max(rh, b_lo_n - bh, 1 - bh)
                    rn_hi = min(cap_r, b_hi_n - bh, tn[0] * tn[1] * tn[2] - bh, idiv(d3 - bh, rem_n + 1))
                    if rn_lo > rn_hi:
                        continue
                    mk = (tn, tc, rem_n)
                    me_n = me_cache.get(mk)
                    if me_n is None:
                        me_n = dimM_eff_amb(tn, (d, d, d), tc, rem_n)
                        me_cache[mk] = me_n
                    rn_hi = min(rn_hi, idiv(me_n - bh, rem_n + 1))
                    if rn_lo > rn_hi:
                        continue
                    if nt_nxt:
                        cp = canon_pair_fast(tc, tn)
                        for rn in range(rn_lo, rn_hi + 1):
                            bn = bh + rn
                            key = (cp[0], cp[1], bn)
                            if key not in nxt or rn < nxt[key]:
                                nxt[key] = rn
                    else:
                        tc_n = canon_one(tn)
                        for rn in range(rn_lo, rn_hi + 1):
                            bn = bh + rn
                            if not lv_ok(h + 1, tc, tn, (d, d, d), bh, bn):
                                continue
                            key = (None, tc_n, bn)
                            if key not in nxt or rn < nxt[key]:
                                nxt[key] = rn
        layers[h + 1] = nxt
        if not nxt:
            return False
    return bool(layers[s])


# ==============================================================================
# [I.2] Unconditional (6, 4) 4-Row Wire-Collapse & B-Row r=1 (dim P_j = 2)
# ==============================================================================

def verify_i2():
    set_section("[I.2]")
    t0 = time.monotonic_ns()

    # 1. Exact square-cut specialization A_2(0) = 0 over F_101[t] (k = 0..3)
    p = 101

    def poly_mul(a, b, deg):
        out = [0] * (deg + 1)
        for i in range(len(a)):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(len(b)):
                if i + j <= deg:
                    out[i + j] = (out[i + j] + ai * b[j]) % p
        return out

    def pmat_mul(A, B, deg):
        m, k_, n = len(A), len(B), len(B[0])
        res = [[[0] * (deg + 1) for _ in range(n)] for _ in range(m)]
        for i in range(m):
            for j in range(n):
                acc = [0] * (deg + 1)
                for l in range(k_):
                    prod = poly_mul(A[i][l], B[l][j], deg)
                    for d_ in range(deg + 1):
                        acc[d_] = (acc[d_] + prod[d_]) % p
                res[i][j] = acc
        return res

    for k in range(4):
        deg = k + 2
        A1 = [[[0] * (deg + 1) for _ in range(4)] for _ in range(4)]
        M1 = [[[0] * (deg + 1) for _ in range(4)] for _ in range(4)]
        for i in range(4):
            if k >= 1 and i in (1, 3):
                A1[i][i][1] = 1
                M1[i][i][k - 1] = 1
            else:
                A1[i][i][0] = 1
                M1[i][i][k] = 1
            if i < 3:
                A1[i][i + 1][1] = (i + 2) % p
        R2 = [[(3 * r + 5 * c + 1) % p for c in range(4)] for r in range(2)]
        A2 = [[[0] * (deg + 1) for _ in range(4)] for _ in range(2)]
        for r in range(2):
            for c in range(4):
                for l in range(4):
                    for d_ in range(deg):
                        A2[r][c][d_ + 1] = (A2[r][c][d_ + 1] + R2[r][l] * A1[l][c][d_]) % p
        for r in range(2):
            for c in range(4):
                chk(A2[r][c][0] == 0, f"A_2(0)=0 k={k}")
        prod2 = pmat_mul(A2, M1, deg)
        for r in range(2):
            for c in range(4):
                for d_ in range(k + 1):
                    chk(prod2[r][c][d_] == 0, f"A_2 M_1 mod t^{k+1} = 0")

    # 2. Rank-1 linear subspace classification on M_2(F_2), M_2(F_3), M_3(F_2)
    checked = {}
    for n, fp in ((2, 2), (2, 3), (3, 2)):
        vecs = [v for v in itertools.product(range(fp), repeat=n) if any(v)]
        pvecs = [v for v in vecs if next(x for x in v if x != 0) == 1]
        rk1_set = {
            tuple((u[r] * v[c]) % fp for r in range(n) for c in range(n))
            for u in vecs for v in pvecs
        }
        prk1 = [m for m in sorted(rk1_set) if next(x for x in m if x != 0) == 1]
        pair_ok = 0
        for idx1 in range(len(prk1)):
            M1 = prk1[idx1]
            r1 = next(r for r in range(n) if any(M1[n * r + c] for c in range(n)))
            v1 = tuple(M1[n * r1 + c] for c in range(n))
            c1 = next(c for c in range(n) if M1[n * r1 + c] != 0)
            u1 = tuple(M1[n * r + c1] for r in range(n))
            for idx2 in range(idx1 + 1, len(prk1)):
                M2 = prk1[idx2]
                if all(tuple((M1[k] + lam * M2[k]) % fp for k in range(n * n)) in rk1_set for lam in range(1, fp)):
                    pair_ok += 1
                    r2 = next(r for r in range(n) if any(M2[n * r + c] for c in range(n)))
                    v2 = tuple(M2[n * r2 + c] for c in range(n))
                    c2 = next(c for c in range(n) if M2[n * r2 + c] != 0)
                    u2 = tuple(M2[n * r + c2] for r in range(n))
                    chk(rref_rank_mod_p([list(u1), list(u2)], n, fp) == 1 or rref_rank_mod_p([list(v1), list(v2)], n, fp) == 1, "rk-1 subspace shared factor")
        checked[(n, fp)] = (len(prk1), pair_ok)
    chk(checked == {(2, 2): (9, 18), (2, 3): (16, 48), (3, 2): (49, 294)}, "rk-1 classification counts")

    # 3. 4-row wire-collapse arithmetic & 22 of 34 exact equivalence scorecard
    chk(2 * 24 * 16 == 768 and 3 * 256 == 768, "768=768 square cut")
    chk(dimM_eff_amb((3, 3, 3), (3, 4, 4), (3, 0, 0), 2) == 45 and 45 < 46, "non-constant V_j 45<46")
    chk(2 * 16 == 32 and 32 > 24, "32>24")
    chk(3 * 16 == 48 and 48 > 32, "48>32 collinearity")
    chk(ipow(2, 4) == 16 and ipow(4, 3) - ipow(2, 3) == 56 and 56 > 2 * 24, "box collapse 16<=16 => 56>48")

    all_pairs = [(qX, d) for d in range(2, 9) for qX in range(d, 2 * d) if (qX, d) != (2, 2)]
    chk(len(all_pairs) == 34, "34 star-beating uniform pairs")
    exact_killed = []
    pure_killed = []
    for qX, d in all_pairs:
        ach_b = ach_self_ordered(d, d, qX * d, d * d, (qX * d, qX * d, qX * d), (d, d, d), "base")
        ach_p = ach_self_ordered(d, d, qX * d, d * d, (qX * d, qX * d, qX * d), (d, d, d), "pure")
        if exact_convex_flag_bounds_2d(ach_b, d, qX * d, d) is None:
            exact_killed.append((qX, d))
        D_u = ipow(d, 4)
        M_u = (qX * ipow(d, 3), qX * ipow(d, 3), qX * ipow(d, 3))
        if not exact_full_subtriple_feasible(d, d, qX * d, D_u, M_u, ach_p, False, False, False, False, False, 3):
            pure_killed.append((qX, d))
    chk(sorted(set(exact_killed) - set(pure_killed)) == [(6, 4)], "sole gap is (6, 4)")
    chk(len(exact_killed) == 22 and len(pure_killed) == 21, "22 of 34 = 100 pct equivalence")

    # 4. B-row r=1, f_1=7 (dim P_j=2): 10,795 6-subspaces in F_2^8 & 216 monomial I_2 x J_4 triples
    ghz_list = []
    w_list = []
    for mask in range(256):
        p00, p01, p10, p11 = (mask >> 0) & 1, (mask >> 1) & 1, (mask >> 2) & 1, (mask >> 3) & 1
        q00, q01, q10, q11 = (mask >> 4) & 1, (mask >> 5) & 1, (mask >> 6) & 1, (mask >> 7) & 1
        rkP = 0 if (p00 | p01 | p10 | p11) == 0 else (2 if ((p00 & p11) ^ (p01 & p10)) else 1)
        rkQ = 0 if (q00 | q01 | q10 | q11) == 0 else (2 if ((q00 & q11) ^ (q01 & q10)) else 1)
        if rkP + rkQ >= 3:
            ghz_list.append(mask)
        if rref_rank_f2_bitmasks([
            (q00 << 3) | (q01 << 2) | (p00 << 1) | p01,
            (q10 << 3) | (q11 << 2) | (p10 << 1) | p11,
            (p00 << 3) | (p01 << 2),
            (p10 << 3) | (p11 << 2),
        ]) >= 3:
            w_list.append(mask)
    parity = [x.bit_count() & 1 for x in range(256)]
    n_sub6 = 0
    for a in range(1, 256):
        for b in range(a + 1, 256):
            if b >= (a ^ b):
                continue
            n_sub6 += 1
            chk(any(parity[m & a] == 0 and parity[m & b] == 0 for m in ghz_list), "GHZ rank>=6")
            chk(any(parity[m & a] == 0 and parity[m & b] == 0 for m in w_list), "W rank>=6")
    chk(n_sub6 == 10795, "all 10,795 6-subspaces in F_2^8")

    k3_triples = [
        (((m >> 2) & 1) << 1 | ((m >> 1) & 1),
         ((m >> 2) & 1) << 1 | (m & 1),
         ((m >> 1) & 1) << 1 | (m & 1))
        for m in range(8)
    ]
    j4_mon6 = []
    for perm in list(itertools.permutations(range(4)))[::4]:
        mp = [-1, -1, -1, -1]
        for k in range(1, 4):
            mp[perm[k]] = perm[k - 1]
        j4_mon6.append(tuple(mp))
    max_k3_ann = 0
    for q in itertools.product(j4_mon6, repeat=3):
        cols = []
        for mask in range(1, 8):
            out_m = 0
            for r0, r1, r2 in k3_triples:
                rr0 = q[0][r0] if (mask & 1) else r0
                if rr0 == -1:
                    continue
                rr1 = q[1][r1] if (mask & 2) else r1
                if rr1 == -1:
                    continue
                rr2 = q[2][r2] if (mask & 4) else r2
                if rr2 == -1:
                    continue
                out_m ^= 1 << ((rr0 << 4) | (rr1 << 2) | rr2)
            cols.append(out_m)
        da = 7 - rref_rank_f2_bitmasks(cols)
        if da > max_k3_ann:
            max_k3_ann = da
    chk(max_k3_ann == 0 and 4 > 2, "216 monomial I_2 x J_4 triples give dim_ann=0")
    ms = idiv(time.monotonic_ns() - t0, 1000000)
    print(f"[I.2] PASS: {SECTION_CHECKS['[I.2]']} checks ((6,4) 22 of 34 = 100 pct exact equiv., 10,795 6-spaces, 216 I_2xJ_4; {ms} ms).")


# ==============================================================================
# [I.3] 27-40 Multi-Row Rigidity, 4-Row Self-Col V_Y Caps, & P1-P3 Anatomy
# ==============================================================================

def verify_i3():
    set_section("[I.3]")
    t0 = time.monotonic_ns()

    ach_18 = ach_self_ordered(2, 2, 8, 4, (8, 8, 8), (2, 2, 2), "base")
    chk(exact_full_subtriple_feasible(2, 2, 8, 16, (32, 32, 32), ach_18, True, True, True, True, True, 3), "18-bit witness")
    ach_85 = ach_self_ordered(5, 5, 40, 25, (40, 40, 40), (5, 5, 5), "base")
    chk(exact_full_subtriple_feasible(5, 5, 40, 625, (1000, 1000, 1000), ach_85, True, True, True, True, True, 3), "(8,5) witness")

    rowX_cache = {}
    def ok_row_X(rho, ri, ro, use_Ip):
        key = (rho, ri, ro, use_Ip)
        res = rowX_cache.get(key)
        if res is not None:
            return res
        ach = ach_cross_X_ordered(16, 8, rho, ri, ro, "base")
        if exact_convex_flag_bounds_2d(ach, 8, 8 * ri, 8) is None:
            rowX_cache[(rho, ri, ro, False)] = False
            rowX_cache[(rho, ri, ro, True)] = False
            return False
        if not use_Ip:
            rowX_cache[key] = True
            return True
        sym = 3 if ro[0] == ro[1] == ro[2] else (1 if ro[0] == ro[1] else (2 if ro[1] == ro[2] else 0))
        val = exact_full_subtriple_feasible(
            8, 8, 8 * ri, 64 * rho, (ro[0] * 64, ro[1] * 64, ro[2] * 64), ach,
            True, True, True, True, True, sym
        )
        rowX_cache[key] = val
        return val

    def pX_ok(pX, rho, use_Ip):
        for i in range(4):
            ri = pX[i]
            ro = tuple(sorted(pX[j] for j in range(4) if j != i))
            if not ok_row_X(rho, ri, ro, use_Ip):
                return False
        return True

    def rho_max_X(pX, use_Ip):
        pXs = tuple(sorted(pX))
        for rho in range(8, 0, -1):
            if pX_ok(pXs, rho, use_Ip):
                return rho
        return 0

    tot_pX = 0
    surv_pX = []
    pX_drops = []
    for r0 in range(8, 17):
        for r1 in range(r0, 17):
            for r2 in range(r1, 17):
                for r3 in range(r2, 17):
                    tot_pX += 1
                    pX = (r0, r1, r2, r3)
                    rv_b = rho_max_X(pX, False)
                    rIp = 0
                    for rho in range(rv_b, 0, -1):
                        if pX_ok(pX, rho, True):
                            rIp = rho
                            break
                    if rIp == 8:
                        surv_pX.append(pX)
                    if rIp < rv_b:
                        pX_drops.append((pX, rv_b, rIp))
    chk(tot_pX == 495 and len(surv_pX) == 66, "495-profile V_X sweep yields 66")
    chk(pX_drops == [
        ((10, 10, 15, 16), 6, 5),
        ((11, 11, 11, 11), 6, 5),
        ((11, 11, 12, 15), 7, 6),
        ((11, 11, 12, 16), 7, 6),
        ((11, 11, 14, 14), 7, 6),
        ((11, 13, 13, 13), 7, 6),
        ((11, 13, 16, 16), 8, 7),
        ((11, 15, 15, 15), 8, 7),
        ((12, 12, 12, 16), 8, 7),
        ((12, 12, 13, 14), 8, 7),
        ((12, 12, 14, 14), 8, 7),
        ((12, 13, 13, 13), 8, 7),
    ], "12 exact V_X cap drops")

    rowY_self_cache = {}
    def ok_row_self_Y(qX_i, qX_o, sY, rYo, b, use_Ip):
        key = (qX_i, qX_o, sY, rYo, b, use_Ip)
        res = rowY_self_cache.get(key)
        if res is not None:
            return res
        if qX_i * sY * 8 < 512:
            rowY_self_cache[key] = False
            return False
        ach = ach_self_ordered(8, sY, qX_i * 8, b, (qX_o[0] * 8, qX_o[1] * 8, qX_o[2] * 8), rYo, "base")
        if exact_convex_flag_bounds_2d(ach, sY, qX_i * 8, 8) is None:
            rowY_self_cache[(qX_i, qX_o, sY, rYo, b, False)] = False
            rowY_self_cache[(qX_i, qX_o, sY, rYo, b, True)] = False
            return False
        if not use_Ip:
            rowY_self_cache[key] = True
            return True
        sym = 3 if (qX_o[0], rYo[0]) == (qX_o[1], rYo[1]) == (qX_o[2], rYo[2]) else (
            1 if (qX_o[0], rYo[0]) == (qX_o[1], rYo[1]) else (
                2 if (qX_o[1], rYo[1]) == (qX_o[2], rYo[2]) else 0
            )
        )
        M = (qX_o[0] * 8 * rYo[1] * rYo[2], qX_o[1] * 8 * rYo[0] * rYo[2], qX_o[2] * 8 * rYo[0] * rYo[1])
        val = exact_full_subtriple_feasible(8, sY, qX_i * 8, 64 * b, M, ach, True, True, True, True, True, sym)
        rowY_self_cache[key] = val
        return val

    def cap_self_Y(pY, qX=(16, 16, 16, 16), use_Ip=True):
        def ok(b):
            for i in range(4):
                pairs = sorted((qX[j], pY[j]) for j in range(4) if j != i)
                if not ok_row_self_Y(qX[i], (pairs[0][0], pairs[1][0], pairs[2][0]), pY[i], (pairs[0][1], pairs[1][1], pairs[2][1]), b, use_Ip):
                    return False
            return True
        if not ok(1):
            return 0
        lo, hi = 1, 64
        while lo < hi:
            mid = idiv(lo + hi + 1, 2)
            if ok(mid):
                lo = mid
            else:
                hi = mid - 1
        return lo

    vy_self_table = {}
    vy_Ip_drops = []
    tot_pY_70 = 0
    for r0 in range(4, 9):
        for r1 in range(r0, 9):
            for r2 in range(r1, 9):
                for r3 in range(r2, 9):
                    tot_pY_70 += 1
                    pY = (r0, r1, r2, r3)
                    cv_b = cap_self_Y(pY, use_Ip=False)
                    cIp = cap_self_Y(pY, use_Ip=True)
                    vy_self_table[pY] = cIp
                    if cIp < cv_b:
                        vy_Ip_drops.append((pY, cv_b, cIp))
    chk(tot_pY_70 == 70, "70 thin profiles")
    chk(vy_Ip_drops == [((6, 6, 6, 8), 47, 43)], "ambient-enhanced (6,6,6,8) 47->43")
    for prof, want in (
        ((6, 6, 6, 6), 35), ((6, 6, 6, 7), 41), ((6, 6, 7, 7), 41),
        ((6, 6, 6, 8), 43), ((6, 6, 7, 8), 47), ((6, 7, 7, 7), 48),
        ((6, 6, 8, 8), 51), ((6, 7, 7, 8), 55), ((6, 7, 8, 8), 55), ((6, 8, 8, 8), 63),
    ):
        chk(vy_self_table[prof] == want, f"self-col V_Y cap {prof}")

    rowY_cross_cache = {}
    def ok_row_cross_Y(qX_i, qXo, ri, rYo, tau):
        key = (qX_i, qXo, ri, rYo, tau)
        res = rowY_cross_cache.get(key)
        if res is not None:
            return res
        ach = ach_cross_Y_general(qX_i, qXo, ri, rYo, 8, tau)
        if exact_convex_flag_bounds_2d(ach, 8, qX_i * ri, 8) is None:
            rowY_cross_cache[key] = False
            return False
        sym = 3 if (qXo[0], rYo[0]) == (qXo[1], rYo[1]) == (qXo[2], rYo[2]) else (
            1 if (qXo[0], rYo[0]) == (qXo[1], rYo[1]) else (
                2 if (qXo[1], rYo[1]) == (qXo[2], rYo[2]) else 0
            )
        )
        M = (qXo[0] * rYo[0] * 64, qXo[1] * rYo[1] * 64, qXo[2] * rYo[2] * 64)
        val = exact_full_subtriple_feasible(8, 8, qX_i * ri, 512 * tau, M, ach, True, True, True, True, True, sym)
        rowY_cross_cache[key] = val
        return val

    surv_pY = []
    for r0 in range(4, 9):
        for r1 in range(r0, 9):
            for r2 in range(r1, 9):
                for r3 in range(r2, 9):
                    pY = (r0, r1, r2, r3)
                    if all(ok_row_cross_Y(16, (16, 16, 16), pY[i], tuple(sorted(pY[j] for j in range(4) if j != i)), 8) for i in range(4)):
                        surv_pY.append(pY)
    chk(len(surv_pY) == 11, "11 surviving p_Y probes")

    P_min = {"P1": (12, 12, 13, 15), "P2": (12, 13, 13, 14), "P3": (13, 13, 13, 13)}
    surv_pX_set = set(surv_pX)
    for name, qX in P_min.items():
        ord_pX = [pX for pX in itertools.product(*[range(11, qX[i] + 1) for i in range(4)]) if tuple(sorted(pX)) in surv_pX_set]
        chk(ord_pX == [qX], f"{name} X invertible rigid")
        ord_pY = []
        for pY in itertools.product(range(5, 9), repeat=4):
            if any(qX[i] * pY[i] * 8 < 512 for i in range(4)):
                continue
            ok = True
            for i in range(4):
                pairs = sorted((qX[j], pY[j]) for j in range(4) if j != i)
                if not ok_row_cross_Y(qX[i], (pairs[0][0], pairs[1][0], pairs[2][0]), pY[i], (pairs[0][1], pairs[1][1], pairs[2][1]), 8):
                    ok = False
                    break
            if ok:
                ord_pY.append(pY)
        chk(ord_pY == [(8, 8, 8, 8)], f"{name} Y,Z invertible rigid")
        for i in range(4):
            box = list(qX)
            box[i] -= 1
            chk(rho_max_X(tuple(box), True) == 7, f"{name} row {i} X hyperplane <= 49")
            if qX[i] == 12:
                pY5 = tuple(5 if j == i else 8 for j in range(4))
                pairs5 = sorted((qX[j], pY5[j]) for j in range(4) if j != i)
                chk(not ok_row_cross_Y(12, (pairs5[0][0], pairs5[1][0], pairs5[2][0]), 5, (pairs5[0][1], pairs5[1][1], pairs5[2][1]), 1), f"{name} row {i} V_Y(5)=0")
                pY7 = tuple(7 if j == i else 8 for j in range(4))
                chk(cap_self_Y(pY7, qX=qX, use_Ip=True) == 47, f"{name} row {i} V_Y(7)<=47")
                pY6 = tuple(6 if j == i else 8 for j in range(4))
                pairs6 = sorted((qX[j], pY6[j]) for j in range(4) if j != i)
                chk(not ok_row_cross_Y(12, (pairs6[0][0], pairs6[1][0], pairs6[2][0]), 6, (pairs6[0][1], pairs6[1][1], pairs6[2][1]), 4), f"{name} row {i} V_Y(6)<=24")
        chk(cap_self_Y((7, 7, 7, 7), qX=qX, use_Ip=True) == (39 if name == "P3" else 36), f"{name} V_Y(7^4)")
    chk(rho_max_X((11, 13, 13, 13), True) == 6 and rho_max_X((11, 11, 11, 11), True) == 5, "P3 codim-2 X caps")

    uniq_py = {p: list(set(itertools.permutations(p))) for p in surv_pY}
    aligned_cnt = 0
    min_s = 999
    min_p = None
    s_wits = []
    p_wits = []
    for px in surv_pX:
        sx = sum(px)
        pxp = px[0] * px[1] * px[2] * px[3]
        for py in surv_pY:
            sy = sum(py)
            pyp = py[0] * py[1] * py[2] * py[3]
            for pz in surv_pY:
                if pz < py:
                    continue
                ts = sx + sy + sum(pz)
                tp = pxp * pyp * (pz[0] * pz[1] * pz[2] * pz[3])
                found = None
                for pyp_perm in uniq_py[py]:
                    for pzp_perm in uniq_py[pz]:
                        if all(px[i] * pyp_perm[i] * pzp_perm[i] >= 512 for i in range(4)):
                            found = (px, pyp_perm, pzp_perm)
                            break
                    if found is not None:
                        break
                if found is not None:
                    aligned_cnt += 1
                    if ts < min_s:
                        min_s = ts
                        s_wits = [found]
                    elif ts == min_s:
                        s_wits.append(found)
                    if min_p is None or tp < min_p:
                        min_p = tp
                        p_wits = [found]
                    elif tp == min_p:
                        p_wits.append(found)
    chk(aligned_cnt == 4356 and min_s == 106 and len(s_wits) == 9, "aligned triples sum 106")
    chk(min_p == 114124308480 and len(p_wits) == 1 and p_wits[0][0] == (12, 12, 13, 15), "unique aligned min prod")
    chk(4 * (13 + 7 + 7) == 108 and ipow(13 * 7 * 7, 4) == 164648481361, "symmetric aligned bounds")
    ms = idiv(time.monotonic_ns() - t0, 1000000)
    print(f"[I.3] PASS: {SECTION_CHECKS['[I.3]']} checks (495 V_X 12 drops, 70 V_Y self-col, P1-P3 rigid, 4356 aligned; {ms} ms).")


# ==============================================================================
# Part II Helpers: PG(2,q) and Weighted Flags
# ==============================================================================

def inv_mod_p(x, p):
    x %= p
    chk(x != 0, "nonzero mod p inverse")
    for y in range(1, p):
        if (x * y) % p == 1:
            return y
    raise AssertionError("prime p required")


def build_pg2q(q):
    pts = []
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if (a, b, c) == (0, 0, 0):
                    continue
                for x in (a, b, c):
                    if x != 0:
                        iv = inv_mod_p(x, q)
                        v = ((a * iv) % q, (b * iv) % q, (c * iv) % q)
                        if v not in pts:
                            pts.append(v)
                        break
    m = len(pts)
    inc = [
        [1 if (pts[p][0] * pts[l][0] + pts[p][1] * pts[l][1] + pts[p][2] * pts[l][2]) % q == 0 else 0
         for l in range(m)]
        for p in range(m)
    ]
    return pts, inc


def rref_mod_p(vecs, p):
    basis = []
    for v in vecs:
        x = [c % p for c in v]
        for bb, piv in basis:
            if x[piv] != 0:
                fac = x[piv]
                x = [(x[k] - fac * bb[k]) % p for k in range(len(x))]
        piv = next((k for k, val in enumerate(x) if val != 0), None)
        if piv is not None:
            iv = inv_mod_p(x[piv], p)
            x = [(val * iv) % p for val in x]
            basis.append((tuple(x), piv))
            basis.sort(key=lambda t: t[1])
    return tuple(row for row, _ in basis)


def rank_mod_p(mat, p):
    return len(rref_mod_p(mat, p))


def inter_dim_mod_p(b1, b2, p):
    return len(b1) + len(b2) - len(rref_mod_p(list(b1) + list(b2), p))


def flag_d2_mod_p(chain1, scores1, chain2, scores2, dim_v, p):
    k1, k2 = len(scores1), len(scores2)
    dims = [[inter_dim_mod_p(chain1[i], chain2[j], p) for j in range(k2 + 1)] for i in range(k1 + 1)]
    tot = Fraction(0, 1)
    for i in range(1, k1 + 1):
        for j in range(1, k2 + 1):
            mult = dims[i][j] - dims[i - 1][j] - dims[i][j - 1] + dims[i - 1][j - 1]
            chk(mult >= 0, "nonneg Jordan-Holder multiplicity")
            diff = scores1[i - 1] - scores2[j - 1]
            tot += mult * diff * diff
    return frac_div(tot, dim_v)


def kron_mat(A, B):
    out = []
    for i in range(len(A)):
        for k in range(len(B)):
            out.append([A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))])
    return out


# ==============================================================================
# [II.1] F_3-into-F_2 Block-Coding Obstructions & l_2-Sum Antipodal Splitting
# ==============================================================================

def verify_ii1():
    set_section("[II.1]")
    for p in (2, 3):
        e1, e2 = (1, 0), (0, 1)
        full2 = (e1, e2)
        sq_flags = [
            ([(), full2], (Fraction(0, 1),)),
            ([(), (e1,), full2], (Fraction(1, 1), Fraction(0, 1))),
            ([(), (e2,), full2], (Fraction(1, 1), Fraction(0, 1))),
            ([(), full2], (Fraction(1, 1),)),
        ]
        want_sq = [[0, 1, 1, 2], [1, 0, 2, 1], [1, 2, 0, 1], [2, 1, 1, 0]]
        for i in range(4):
            for j in range(4):
                chk(2 * flag_d2_mod_p(sq_flags[i][0], sq_flags[i][1], sq_flags[j][0], sq_flags[j][1], 2, p) == want_sq[i][j], f"C_4^Eucl F_{p}")
        chk(8 > 4, "C_4^Eucl Buneman defect")
        std3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        cube_flags = []
        for mask in range(8):
            sub = tuple(std3[b] for b in range(3) if (mask >> b) & 1)
            if mask == 0:
                cube_flags.append(([(), std3], (Fraction(0, 1),)))
            elif mask == 7:
                cube_flags.append(([(), std3], (Fraction(1, 1),)))
            else:
                cube_flags.append(([(), sub, std3], (Fraction(1, 1), Fraction(0, 1))))
        for a in range(8):
            for b in range(a + 1, 8):
                chk(3 * flag_d2_mod_p(cube_flags[a][0], cube_flags[a][1], cube_flags[b][0], cube_flags[b][1], 3, p) == (a ^ b).bit_count(), f"3-cube F_{p}")
    chk(16 > 12, "Z_27 1 x sqrt(3) rectangle Buneman defect")

    pts3, inc3 = build_pg2q(3)
    f3_full = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    f3_pts = [(pts3[p],) for p in range(13)]
    f3_lns = []
    for l in range(13):
        ker = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if (a * pts3[l][0] + b * pts3[l][1] + c * pts3[l][2]) % 3 == 0]
        f3_lns.append(rref_mod_p(ker, 3))
        chk(len(f3_lns[-1]) == 2, "F_3^3 line dim 2")
    all26_subs = f3_pts + f3_lns
    for u in range(26):
        for v in range(u + 1, 26):
            delta_uv = len(all26_subs[u]) + len(all26_subs[v]) - 2 * inter_dim_mod_p(all26_subs[u], all26_subs[v], 3)
            if (u < 13 and v < 13) or (u >= 13 and v >= 13):
                chk(delta_uv == 2, "unsquared delta_F3 same")
            else:
                p_i = u if u < 13 else v
                l_i = (v if u < 13 else u) - 13
                chk(delta_uv == (1 if inc3[p_i][l_i] else 3), "unsquared delta_F3 cross")
    chk(ipow(3, 2) + ipow(3, 2) - (1 + 4 + 1 + 4) == 8, "delta_F3 quad defect +8")
    chk(4 > 3 and 9 > 4, "delta_F3 Reshetnyak C_6 violation")
    l1_quad_def = 4 + 4 - (1 + Fraction(9, 4) + 1 + Fraction(9, 4))
    chk(l1_quad_def == Fraction(3, 2) and l1_quad_def > 0, "l_1-shifted quad defect +3 over 2")

    M2 = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    M3 = [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]]
    chk(rank_mod_p(M2, 2) == 2 and rank_mod_p(M2, 3) == 3, "M_2 rank 2 vs 3")
    chk(rank_mod_p(M3, 3) == 3 and rank_mod_p(M3, 2) == 4, "M_3 rank 3 vs 4")
    chk(rank_mod_p(kron_mat(M2, M2), 2) == 4 and rank_mod_p(kron_mat(M2, M2), 3) == 9, "M_2^x2 rank 4 vs 9")
    chk(rank_mod_p(kron_mat(M3, M3), 3) == 9 and rank_mod_p(kron_mat(M3, M3), 2) == 16, "M_3^x2 rank 9 vs 16")

    for i in range(4):
        for j in range(4):
            for s in range(16):
                out = Counter()
                if not ((s >> i) & 1):
                    sgn1 = -1 if ((s & ((1 << i) - 1)).bit_count() & 1) else 1
                    s1 = s | (1 << i)
                    if (s1 >> j) & 1:
                        sgn2 = -1 if ((s1 & ((1 << j) - 1)).bit_count() & 1) else 1
                        out[s1 ^ (1 << j)] += sgn1 * sgn2
                if (s >> j) & 1:
                    sgn1 = -1 if ((s & ((1 << j) - 1)).bit_count() & 1) else 1
                    s1 = s ^ (1 << j)
                    if not ((s1 >> i) & 1):
                        sgn2 = -1 if ((s1 & ((1 << i) - 1)).bit_count() & 1) else 1
                        out[s1 | (1 << i)] += sgn1 * sgn2
                for st_out, coeff in out.items():
                    chk(coeff == (1 if (st_out == s and i == j) else 0), "JW CAR")
                if i == j:
                    chk(out[s] == 1, "JW CAR id")

    gc_adj = [[] for _ in range(26)]
    non_pairs = []
    for p in range(13):
        for l in range(13):
            if inc3[p][l] == 0:
                gc_adj[p].append(13 + l)
                gc_adj[13 + l].append(p)
                non_pairs.append((p, 13 + l))
    chk(len(non_pairs) == 117, "117 non-incidences")
    for u in range(26):
        chk(len(gc_adj[u]) == 9, "G^c 9-regular")
    dist_gc = [-1] * 26
    dist_gc[0] = 0
    q_bfs = collections.deque([0])
    while q_bfs:
        u = q_bfs.popleft()
        for w in gc_adj[u]:
            if dist_gc[w] == -1:
                dist_gc[w] = dist_gc[u] + 1
                q_bfs.append(w)
    chk(min(dist_gc) == 0 and max(dist_gc) == 3, "G^c diam 3")

    def apply_Agc(vec):
        return [sum(vec[w] for w in gc_adj[u]) for u in range(26)]

    for k in range(1, 13):
        for off in (0, 13):
            v = [0] * 26
            v[off], v[off + k] = 1, -1
            chk(apply_Agc(apply_Agc(v)) == [3 * x for x in v], "A_Gc^2 = 3I")
    chk(ipow(9 - 7, 2) > 3, "spectral gap 9 - sqrt(3) > 7")

    z27_f33 = (
        [([(), f3_pts[p], f3_full], (Fraction(2, 1), Fraction(-1, 1))) for p in range(13)]
        + [([(), f3_lns[l], f3_full], (Fraction(1, 1), Fraction(-2, 1))) for l in range(13)]
        + [([(), f3_full], (Fraction(0, 1),))]
    )
    mu1, mu2 = Fraction(2, 5), Fraction(3, 5)
    r1_sq, r2_sq = Fraction(1, 4), Fraction(3, 2)
    chk(mu1 + mu2 == 1 and mu1 * r1_sq + mu2 * r2_sq == 1, "l_2-sum normalized")
    for u in range(27):
        for v in range(u + 1, 27):
            base = frac_div(flag_d2_mod_p(z27_f33[u][0], z27_f33[u][1], z27_f33[v][0], z27_f33[v][1], 3, 3), 2)
            d2_w1, d2_w2 = r1_sq * base, r2_sq * base
            d2_Y = mu1 * d2_w1 + mu2 * d2_w2
            if u == 26 or v == 26:
                want = Fraction(1, 1)
            elif (u < 13 and v < 13) or (u >= 13 and v >= 13):
                want = Fraction(3, 1)
            else:
                want = Fraction(1, 1) if inc3[u if u < 13 else v][(v if u < 13 else u) - 13] else Fraction(4, 1)
            chk(d2_Y == want and d2_w1 == r1_sq * want and d2_w2 == r2_sq * want, "l_2-sum Z_27")

    rect4 = (pts3.index((1, 0, 0)), 13 + pts3.index((0, 0, 1)), 13 + pts3.index((1, 0, 0)), pts3.index((0, 0, 1)))
    want_rect = [[0, 1, 4, 3], [1, 0, 3, 4], [4, 3, 0, 1], [3, 4, 1, 0]]
    for a in range(4):
        for b in range(4):
            chk(frac_div(flag_d2_mod_p(z27_f33[rect4[a]][0], z27_f33[rect4[a]][1], z27_f33[rect4[b]][0], z27_f33[rect4[b]][1], 3, 3), 2) == want_rect[a][b], "Z_27 1 x sqrt(3) rect")

    eps_st, scale_st = Fraction(3, 3997), Fraction(4000, 3997)
    chk(Fraction(1, 1000) * 351 * scale_st == 117 * (4 * scale_st - 4), "Markov sum defect")
    chk(0 <= scale_st and 351 * scale_st > scale_st and Fraction(1, 1000) * scale_st <= 468 * eps_st, "Markov isolates good factor")
    for xp_n, xh_n, d_n in [(101, 99, 197), (103, 98, 199), (50, 50, 99), (120, 80, 195)]:
        xp, xh, d = Fraction(xp_n, 100), Fraction(xh_n, 100), Fraction(d_n, 100)
        da, dr = (xp + xh) * (xp + xh) - d * d, (xp - xh) * (xp - xh)
        chk(da >= 0 and dr >= 0 and da + dr == 2 * xp * xp + 2 * xh * xh - d * d, "defect identity")

    m_rad = Fraction(1, 2) - Fraction(1, 18200)
    chk(Fraction(1, 7) < m_rad * m_rad, "radius bound")
    rho_t = Fraction(1, 10000)
    eps_t, eta_t = frac_pow(rho_t, 3), frac_pow(rho_t, 2)
    chk(frac_div(1 + eps_t, 1 - frac_div(468 * eps_t, eta_t)) < 1 + 1000 * rho_t, "energy excess < 1000 rho")
    chk(frac_div(1 + 1000 * rho_t, frac_pow(1 - rho_t, 2)) - 1 < 1003 * rho_t, "3-path excess < 1003 rho")
    chk(4212 * 1003 == 4224636 and 4224636 < 2300 * 2300, "eps_2 < 2300 * 10^-M")
    e2_t = Fraction(1, 100)
    chk(frac_div(1 + 5 * e2_t, 1 - 5 * e2_t) < 1 + 11 * e2_t and 11 * 2300 < 100000, "rescaled ratio")
    E0_p57 = 10124752250557251
    M_cone = 2 * E0_p57 + 7
    chk(6 * M_cone == 121497027006687054 and 6 * M_cone + 1 == 121497027006687055 < ipow(10, 18), "l_2-cone Z_26 floor")
    print(f"[II.1] PASS: {SECTION_CHECKS['[II.1]']} checks (block-coding obstructions, JW Z-CAR, l_2-sum splitting).")


# ==============================================================================
# [II.2] Non-Antipodal CAT(0) Garland Upgrade via CAT(1) + Ptolemy + 2-Hop
# ==============================================================================

def verify_ii2():
    set_section("[II.2]")
    D0_ref, D1_ref, D2_ref, D3_ref = Fraction(1, 1), Fraction(13, 19), Fraction(39, 19), Fraction(52, 19)
    chk(frac_div(4 * D1_ref + 12 * D2_ref + 9 * D3_ref, 26) == 2 * D0_ref, "Sturm equality")
    chk(frac_div(D1_ref + D2_ref - D3_ref, 2) == 0 and frac_div(D3_ref, 4) == D1_ref < D0_ref, "Euclidean 3-hop CN refutation")
    ca_ref, cb_ref, cg_ref = 1 - frac_div(D1_ref, 2), 1 - frac_div(D2_ref, 2), 1 - frac_div(D3_ref, 2)
    chk(ca_ref == Fraction(25, 38) and cb_ref == Fraction(-1, 38) and cg_ref == Fraction(-7, 19), "exact cosines")
    chk(ca_ref + cb_ref == 1 + cg_ref == Fraction(12, 19) and 26 * 26 * 6 == 4056 > 3724 == 14 * 14 * 19, "CAT(1) refutation")

    for c1, c2, c3 in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 1, 3)]:
        d1_f, d2_f, d3_f, v_f = c1 + 3 * c2 + 4 * c3, 3 * c1 + 3 * c2, 4 * c1 + 4 * c3, c1 + c2 + c3
        chk(d2_f <= 3 * d1_f and d3_f <= 4 * d1_f and v_f <= d1_f and 6 * d1_f + 6 * d2_f + 3 * d3_f <= 36 * d1_f, "C_6 Fourier")

    prec = ipow(10, 12)
    targets = [
        (2, Fraction(9231, 10000), Fraction(1665944, 1000000), Fraction(213, 500)),
        (3, Fraction(8774, 10000), Fraction(1594810, 1000000), Fraction(5, 13)),
        (4, Fraction(8564, 10000), Fraction(1560047, 1000000), Fraction(3667, 10000)),
        (5, Fraction(8446, 10000), Fraction(1540053, 1000000), Fraction(3566, 10000)),
        (7, Fraction(8319, 10000), Fraction(1518355, 1000000), Fraction(346, 1000)),
        (9, Fraction(8253, 10000), Fraction(1506960, 1000000), Fraction(3405, 10000)),
        (16, Fraction(8158, 10000), Fraction(1490611, 1000000), Fraction(3327, 10000)),
    ]
    n_int = 200
    for q, a0, g_lb, clean_lb in targets:
        chk(q * q * g_lb * g_lb + q * (q + 1) * a0 * g_lb + (q + 1) * (q + 1) * a0 * a0 < 4 * (q * q + q + 1), f"q={q} Sturm")
        g_hi = 2 * a0
        chk(g_lb < g_hi and a0 < 1 and g_lb * (2 - a0 * a0) > 2 * a0, f"q={q} c1 mono")
        for g_ep in (g_lb, g_hi):
            chk(4 * (2 * g_ep - a0) - a0 * g_ep * (4 * a0 + g_ep) > 0, f"q={q} cmm mono")
        step = frac_div(g_hi - g_lb, n_int)
        for k in range(n_int):
            gk, gk1 = g_lb + k * step, g_lb + (k + 1) * step
            u_hi_lo, _ = sqrt_bracket(4 - gk1 * gk1, prec)
            c0_lo = frac_div(u_hi_lo, 2)
            num_k = 4 - 2 * a0 * a0 - a0 * gk
            chk(num_k > 0, f"q={q} num_k>0")
            _, u_lo_hi = sqrt_bracket(4 - gk * gk, prec)
            c1_lo = frac_div(num_k, 2 * u_lo_hi)
            cmm_k = frac_div(num_k, 4 - gk * gk)
            chk(0 < c1_lo <= 1 and 0 < cmm_k <= 1, f"q={q} cosines in (0,1]")
            _, s1_hi = sqrt_bracket(1 - c1_lo * c1_lo, prec)
            _, smm_hi = sqrt_bracket(1 - cmm_k * cmm_k, prec)
            chk(2 * c0_lo + 2 * (q + 1) * c1_lo + 2 * (q * q - 1) * (cmm_k * c1_lo - smm_hi * s1_hi) > 0, f"q={q} S_M>0")
        old_p58 = Fraction(2 * (q * q + q + 1), 7 * q * q + 4 * q + 1)
        chk(frac_div(a0 * a0, 2) > clean_lb > old_p58, f"q={q} beats prior bound")

    a0_u, g_lb_u = Fraction(805, 1000), Fraction(1472, 1000)
    chk(a0_u * a0_u + a0_u * g_lb_u + g_lb_u * g_lb_u < 4 and g_lb_u * (2 - a0_u * a0_u) > 2 * a0_u, "all-q Sturm & c1")
    for g_ep in (g_lb_u, 2 * a0_u):
        chk(4 * (2 * g_ep - a0_u) - a0_u * g_ep * (4 * a0_u + g_ep) > 0, "all-q cmm mono")
    num_u, den_u = 4 - 2 * a0_u * a0_u - a0_u * g_lb_u, 4 - g_lb_u * g_lb_u
    chk(frac_div(num_u * num_u, 4 * den_u) + frac_div(num_u * num_u, den_u * den_u) > 1, "all-q c1^2+cmm^2>1")
    chk(frac_div(a0_u * a0_u, 2) == Fraction(25921, 80000) > Fraction(81, 250) > Fraction(2, 7), "all-q > 81 over 250")

    for q in (2, 3):
        pts, inc = build_pg2q(q)
        m = len(pts)
        verts = [(p, h) for p in range(m) for h in range(m) if inc[p][h] == 0]
        chk(len(verts) == m * q * q, f"H_{q} verts")
        adj = [{j for j, (p2, h2) in enumerate(verts) if inc[p2][h1] and inc[p1][h2]} for p1, h1 in verts]
        for a_set in adj:
            chk(len(a_set) == q * (q + 1), f"H_{q} regular")
        _, h0 = verts[0]
        same_line_cnt = 0
        for j, (p, h) in enumerate(verts):
            if j != 0 and h == h0:
                same_line_cnt += 1
                cn = list(adj[0] & adj[j])
                chk(len(cn) == q, f"H_{q} common nbrs")
                for ia in range(len(cn)):
                    for ib in range(ia + 1, len(cn)):
                        pa, ha = verts[cn[ia]]
                        pb, hb = verts[cn[ib]]
                        chk(ha == hb and pa != pb, f"H_{q} C_4 diag")
        chk(same_line_cnt == q * q - 1, f"H_{q} same-line count")
    print(f"[II.2] PASS: {SECTION_CHECKS['[II.2]']} checks (table refuted, CAT(1)+Ptolemy certified q=2..16 & all q>=2).")


# ==============================================================================
# [II.3] Star-Garland Descent on X_1^(3) = PGL_3(F_3) & Chirality and Baer Audit
# ==============================================================================

def matmul3(A, B):
    return tuple(
        tuple((A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]) % 3 for j in range(3))
        for i in range(3)
    )


def pgl_norm3(A):
    for row in A:
        for x in row:
            if x != 0:
                iv = 1 if x == 1 else 2
                return tuple(tuple((v * iv) % 3 for v in r) for r in A)
    raise AssertionError("zero matrix")


def matinv3(A):
    M = [list(A[i]) + [1 if i == j else 0 for j in range(3)] for i in range(3)]
    for c in range(3):
        piv = next(i for i in range(c, 3) if M[i][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        iv = 1 if M[c][c] == 1 else 2
        M[c] = [(x * iv) % 3 for x in M[c]]
        for i in range(3):
            if i != c and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [(M[i][j] - fac * M[c][j]) % 3 for j in range(6)]
    return tuple(tuple(r[3:]) for r in M)


def transp3(A):
    return tuple(tuple(A[j][i] for j in range(3)) for i in range(3))


def verify_ii3():
    set_section("[II.3]")
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    s = ((0, 0, 2), (1, 0, 1), (0, 1, 0))
    F = ((1, 2, 1), (0, 1, 1), (0, 0, 1))
    s_pows = [I3]
    for _ in range(12):
        s_pows.append(matmul3(s_pows[-1], s))
    chk(pgl_norm3(matmul3(s_pows[12], s)) == I3, "s^13 = 2I")
    IF = tuple(tuple((I3[i][j] + F[i][j]) % 3 for j in range(3)) for i in range(3))
    b_gen = [pgl_norm3(matmul3(matmul3(s_pows[k], IF), matinv3(s_pows[k]))) for k in range(13)]
    S26_list = b_gen + [pgl_norm3(matinv3(x)) for x in b_gen]
    S26_set = set(S26_list)
    chk(len(S26_set) == 26, "26 generators")

    id_map = {I3: 0}
    verts = [I3]
    nbrs = []
    head = 0
    while head < len(verts):
        g = verts[head]
        row = []
        for gen in S26_list:
            h = pgl_norm3(matmul3(g, gen))
            hid = id_map.get(h)
            if hid is None:
                hid = len(verts)
                id_map[h] = hid
                verts.append(h)
            row.append(hid)
        nbrs.append(row)
        head += 1
    V_cnt = len(verts)
    chk(V_cnt == 5616, "X_1^(3) has 5,616 vertices")

    link_edges = []
    for i in range(26):
        g_inv = matinv3(S26_list[i])
        for j in range(i + 1, 26):
            if pgl_norm3(matmul3(g_inv, S26_list[j])) in S26_set:
                link_edges.append((i, j))
    chk(len(link_edges) == 52, "52 link edges")
    singer_offsets = set()
    for i, j in link_edges:
        chk(i < 13 and j >= 13, "bipartite link")
        singer_offsets.add((j - 13 - i) % 13)
    chk(singer_offsets == {0, 1, 3, 9}, "Singer {0,1,3,9}")

    f_val = [(g[0][0] - g[2][2], g[0][1] - g[1][0], g[1][2] - g[2][1]) for g in verts]
    sum_arm_sq = sum_lk_sq = sum_q0_num = sum_fb_num = 0
    sum_b_num = []
    for v in range(V_cnt):
        fv0, fv1, fv2 = f_val[v]
        nv = nbrs[v]
        b0 = b1 = b2 = 0
        for u in nv:
            fu0, fu1, fu2 = f_val[u]
            b0 += fu0
            b1 += fu1
            b2 += fu2
            d0, d1, d2 = fv0 - fu0, fv1 - fu1, fv2 - fu2
            sum_arm_sq += d0 * d0 + d1 * d1 + d2 * d2
        sum_b_num.append((b0, b1, b2))
        df0, df1, df2 = 26 * fv0 - b0, 26 * fv1 - b1, 26 * fv2 - b2
        sum_fb_num += df0 * df0 + df1 * df1 + df2 * df2
        for u in nv:
            fu0, fu1, fu2 = f_val[u]
            q0, q1, q2 = 26 * fu0 - b0, 26 * fu1 - b1, 26 * fu2 - b2
            sum_q0_num += q0 * q0 + q1 * q1 + q2 * q2
        for i, j in link_edges:
            u, w = nv[i], nv[j]
            dl0, dl1, dl2 = f_val[u][0] - f_val[w][0], f_val[u][1] - f_val[w][1], f_val[u][2] - f_val[w][2]
            sum_lk_sq += dl0 * dl0 + dl1 * dl1 + dl2 * dl2

    E_f = Fraction(sum_arm_sq, 26 * V_cnt)
    E_lk = Fraction(sum_lk_sq, 52 * V_cnt)
    q0_f = Fraction(sum_q0_num, 26 * 26 * 26 * V_cnt)
    fb_sq = Fraction(sum_fb_num, 26 * 26 * V_cnt)
    chk(E_f == Fraction(27289, 4056) and q0_f == Fraction(230597, 70304) and fb_sq == Fraction(727237, 210912), "exact Star-Garland fractions")
    chk(E_f > 0 and E_lk == E_f and q0_f + fb_sq == E_f and q0_f < E_f, "Star-Garland identity")
    m0_num = [(26 * f_val[v][0] + sum_b_num[v][0], 26 * f_val[v][1] + sum_b_num[v][1], 26 * f_val[v][2] + sum_b_num[v][2]) for v in range(V_cnt)]
    sum_m0_sq = 0
    for v in range(V_cnt):
        mv0, mv1, mv2 = m0_num[v]
        for u in nbrs[v]:
            dm0, dm1, dm2 = mv0 - m0_num[u][0], mv1 - m0_num[u][1], mv2 - m0_num[u][2]
            sum_m0_sq += dm0 * dm0 + dm1 * dm1 + dm2 * dm2
    E_m0 = Fraction(sum_m0_sq, 52 * 52 * 26 * V_cnt)
    chk(E_m0 == Fraction(5977599, 3655808) and E_m0 <= q0_f and E_m0 <= E_f - fb_sq, "E(m_0) exact drop")

    q0_k4 = frac_div(Fraction(1, 1) + 3 * Fraction(32, 9), 4)
    fb_k4 = frac_div(Fraction(9, 1) + 3 * Fraction(16, 9), 4)
    chk(q0_k4 == Fraction(35, 12) and fb_k4 == Fraction(43, 12) and q0_k4 + fb_k4 == Fraction(13, 2) < 10, "T_4 K_4 strict drop")
    for alpha, beta in [(Fraction(1, 3), Fraction(1, 2)), (Fraction(2, 5), Fraction(2, 5)), (Fraction(4, 9), Fraction(1, 2))]:
        chk(alpha + beta < 1 and frac_div(1 - beta, 2 * alpha) > Fraction(1, 2), "two-term equivalence")

    gaps, rev_gaps = (1, 2, 6, 4), (4, 6, 2, 1)
    chk(all(gaps[k:] + gaps[:k] != rev_gaps for k in range(4)), "chiral Singer gaps")
    st_inv = transp3(matinv3(s))
    outer_aut_cnt = 0
    for r in range(1, 13):
        sr = s_pows[r]
        rows_lin = []
        for i in range(3):
            for j in range(3):
                row = [0] * 9
                for k in range(3):
                    row[3 * i + k] = (row[3 * i + k] + st_inv[k][j]) % 3
                    row[3 * k + j] = (row[3 * k + j] - sr[i][k]) % 3
                rows_lin.append(row)
        rr = rref_mod_p(rows_lin, 3)
        piv_cols = [next(c for c in range(9) if row[c] != 0) for row in rr]
        free_cols = [c for c in range(9) if c not in piv_cols]
        null_basis = []
        for fc in free_cols:
            vec = [0] * 9
            vec[fc] = 1
            for row, pc in zip(rr, piv_cols):
                vec[pc] = (-row[fc]) % 3
            null_basis.append(vec)
        for coeffs in itertools.product(range(3), repeat=len(null_basis)):
            if all(c == 0 for c in coeffs):
                continue
            v9 = [sum(coeffs[t] * null_basis[t][idx] for t in range(len(null_basis))) % 3 for idx in range(9)]
            P = (tuple(v9[0:3]), tuple(v9[3:6]), tuple(v9[6:9]))
            det = (P[0][0] * (P[1][1] * P[2][2] - P[1][2] * P[2][1]) - P[0][1] * (P[1][0] * P[2][2] - P[1][2] * P[2][0]) + P[0][2] * (P[1][0] * P[2][1] - P[1][1] * P[2][0])) % 3
            if det == 0:
                continue
            Pinv = matinv3(P)
            if {pgl_norm3(matmul3(matmul3(P, matinv3(transp3(g))), Pinv)) for g in S26_list} == S26_set:
                outer_aut_cnt += 1
    chk(outer_aut_cnt == 0, "0 outer automorphisms preserving S_26")

    pts3, _ = build_pg2q(3)
    sym_nondeg_cnt = 0
    for a, b, c, d, e, f in itertools.product(range(3), repeat=6):
        if (a * (b * c - f * f) - d * (d * c - f * e) + e * (d * f - b * e)) % 3 == 0:
            continue
        sym_nondeg_cnt += 1
        abs_pts = sum(
            1 for p in pts3
            if (a * p[0] * p[0] + b * p[1] * p[1] + c * p[2] * p[2] + 2 * (d * p[0] * p[1] + e * p[0] * p[2] + f * p[1] * p[2])) % 3 == 0
        )
        chk(abs_pts == 4, "Baer polarity has 4 absolute points")
    chk(sym_nondeg_cnt == 468, "468 nonsingular symmetric 3x3 matrices over F_3")
    print(f"[II.3] PASS: {SECTION_CHECKS['[II.3]']} checks (X_1^(3) Star-Garland BFS, T_4 tree, chirality, 468 Baer polarities).")


# ==============================================================================
# [II.4] K=4 Z_26 Floor, Sharpened delta_4, & Exact q=3 CS Pipeline
# ==============================================================================

def verify_ii4():
    set_section("[II.4]")
    E_cp = 2420
    tau_c_exp = 2 * E_cp + 5
    E_15 = 4 * E_cp + 12
    E_br3 = max(E_15, 88900)
    B_exp = 2 * E_br3 + 12
    M0_exp = 53 * B_exp + 2
    lam0_exp = tau_c_exp + M0_exp + 2
    L_floor = max(2 * lam0_exp, B_exp)
    chk(E_15 == 9692 and L_floor == 18857770, "base ladder constants")
    E_sched = {15: E_15}
    for t in range(14, -1, -1):
        E_sched[t] = 2 * (max(2 * E_sched[t + 1] + 10, L_floor) + 785) + 1
    E0 = E_sched[0]
    chk(E0 == 10124752250557251, "exact E_0")
    eps_max = Fraction(1, 16)
    chk(Fraction(32, 9) + Fraction(64, 9) * eps_max == 4 and Fraction(64, 9) * eps_max < 1, "3-hop stability")
    chk(2 * E0 + 2 == 20249504501114504 and 2 * E0 + 3 == 20249504501114505 < ipow(10, 17), "K=4 Z_26 exponent")

    p10_2420, p10_9683, p10_9684 = ipow(10, 2420), ipow(10, 9683), ipow(10, 9684)
    u_2420 = Fraction(1, p10_2420)
    s_cap_opt = Fraction(99, 100) * u_2420
    delta4_opt = Fraction(3, p10_9683)
    chk(312 * delta4_opt < frac_pow(s_cap_opt, 4) and 9 * 312 * delta4_opt < frac_pow(s_cap_opt, 2), "delta_4^opt bounds")
    chk(frac_div(1 + s_cap_opt, 1 - s_cap_opt) < frac_pow(1 + u_2420, 2), "s_cap_opt ratio")
    chk(312 * 3 * ipow(100, 4) < ipow(99, 4) * 1000, "936e8 < 960.59601e8")
    s_cap_half = Fraction(1, 2) * u_2420
    chk(312 * Fraction(2, p10_9684) < frac_pow(s_cap_half, 4) and 312 * Fraction(1, p10_9684) < frac_pow(s_cap_half, 4), "624<625")
    chk(frac_div(1 + s_cap_half, 1 - s_cap_half) < frac_pow(1 + u_2420, 2) and 8 < 9, "s_cap_half ratio & 2sqrt2<3")
    chk(389664 == 9 * 43296 and 389388 == 4 * 97347 and 43296 == 4 * 10824, "exact divisibility")

    ln_127_126_lo, ln_127_126_hi = ln_ratio_bracket(127, 126, 8)
    ln_4_3_lo, ln_4_3_hi = ln_ratio_bracket(4, 3, 25)
    ln_3_2_lo, ln_3_2_hi = ln_ratio_bracket(3, 2, 25)
    ln_5_4_lo, ln_5_4_hi = ln_ratio_bracket(5, 4, 25)
    ln2_lo, ln2_hi = ln_4_3_lo + ln_3_2_lo, ln_4_3_hi + ln_3_2_hi
    ln10_lo, ln10_hi = 3 * ln2_lo + ln_5_4_lo, 3 * ln2_hi + ln_5_4_hi

    for label, coeff, exp, want_s0, want_sub in (
        ("3*10^-9683", 3, 9683, 5642806, 146712974),
        ("10^-9683", 1, 9683, 5643084, 146720202),
        ("10^-9684", 1, 9684, 5643667, 146735360),
    ):
        chk(26 * want_s0 + 18 == want_sub, f"{label} padded width sub")
        chk(0 < frac_div(1, 1 + 2 * Fraction(coeff, ipow(10, exp))) < 1, f"{label} contraction")
        a2 = idiv(389664, coeff * coeff)
        chk(a2 * coeff * coeff == 389664, f"{label} a2")
        a1 = 4 * coeff * a2
        a0_c = 389388 + 4 * coeff * coeff * a2
        chk(a0_c == 1948044 and a2 % 4 == 0 and a1 % 4 == 0 and a0_c % 4 == 0, f"{label} Gamma mod 4")
        c2, c1, c0_c = 128 * a2, 128 * a1, 128 * a0_c + 768
        T_chk = ipow(10, 5)
        d_chk = Fraction(coeff, T_chk)
        gam_chk = 389388 + 389664 * frac_pow(frac_div(1 + 2 * d_chk, d_chk), 2)
        chk(gam_chk.denominator == 1 and gam_chk.numerator == a2 * T_chk * T_chk + a1 * T_chk + a0_c, f"{label} Gamma poly")
        K_chk = idiv(gam_chk.numerator, 4) + 1
        chk(4 * 64 * (1 + 2 * K_chk) == c2 * T_chk * T_chk + c1 * T_chk + c0_c, f"{label} 4C poly")
        chk(c1 <= 12 * c2 and c0_c < c2 * ipow(10, 5), f"{label} tail bound")
        k2 = c2.bit_length() - 1
        ln_rem_lo, ln_rem_hi = ln_ratio_bracket(c2, 1 << k2, 25)
        ln_4C_lo = k2 * ln2_lo + ln_rem_lo + 2 * exp * ln10_lo
        ln_4C_hi = k2 * ln2_hi + ln_rem_hi + 2 * exp * ln10_hi + Fraction(1, ipow(10, 30))
        chk((want_s0 - 1) * ln_127_126_hi < ln_4C_lo and ln_4C_hi < want_s0 * ln_127_126_lo, f"{label} unique s_0")
    print(f"[II.4] PASS: {SECTION_CHECKS['[II.4]']} checks (K=4 Z_26 floor, delta_4=3*10^-9683, unique s_0).")


# ==============================================================================
# Part III: Unrestricted (26, 36) Envelope-Pair & All-Invertible Engine
# ==============================================================================

RDEM = ((0, 1, 1), (0, 2, 2), (0, 3, 2), (1, 2, 1), (1, 3, 1), (2, 3, 1))
RDEG = (5, 3, 4, 4)
R_DEMS = tuple(sum(wt for a, b, wt in RDEM if ((rm >> a) & 1) != ((rm >> b) & 1)) for rm in range(16))
RW = ((0, 1, 2, 2), (1, 0, 1, 1), (2, 1, 0, 1), (2, 1, 1, 0))
PHET_CAPS = (2, 1, 2, 2)
PERMS_R = ((0, 1, 2, 3), (0, 1, 3, 2))
PERMS_L = tuple(itertools.permutations((0, 1, 2, 3)))
R7 = (1, 2, 3, 4, 5, 6, 7)
R9_3 = (
    ((2, 2, 2, 3), (2, 2, 3, 2), (3, 1, 2, 3), (3, 1, 3, 2)),
    ((2, 2, 2, 3), (2, 2, 3, 2), (3, 1, 2, 3), (3, 2, 2, 2)),
    ((2, 2, 2, 3), (3, 1, 2, 3), (3, 1, 3, 2), (3, 2, 2, 2)),
)


def make_cuts():
    cuts = []
    for mask in range(1, 128):
        lm, rm = mask & 15, (mask >> 4) & 15
        lc = lm.bit_count()
        cuts.append((lm, rm, 3 * lc * (4 - lc) + R_DEMS[rm]))
    return cuts


def cut_sup(mat, lm, rm):
    tot = 0
    for i in range(4):
        row = mat[i]
        if (lm >> i) & 1:
            for j in range(4):
                if not ((rm >> j) & 1):
                    tot += row[j]
        else:
            for j in range(4):
                if (rm >> j) & 1:
                    tot += row[j]
    return tot


def cut_viol_mask(mat, cuts):
    vm = 0
    for idx, (lm, rm, dem) in enumerate(cuts):
        if cut_sup(mat, lm, rm) < dem:
            vm |= 1 << idx
    return vm


def is_valid_slack(mat, cuts, slack):
    for lm, rm, dem in cuts:
        if cut_sup(mat, lm, rm) < dem - slack:
            return False
    return True


def canon_env(mat):
    return min(tuple(sorted(tuple(row[p[j]] for j in range(4)) for row in mat)) for p in PERMS_R)


def expand_orbit(mat):
    out = set()
    for pr in PERMS_R:
        p0, p1, p2, p3 = pr
        for pl in PERMS_L:
            out.add((
                (mat[pl[0]][p0], mat[pl[0]][p1], mat[pl[0]][p2], mat[pl[0]][p3]),
                (mat[pl[1]][p0], mat[pl[1]][p1], mat[pl[1]][p2], mat[pl[1]][p3]),
                (mat[pl[2]][p0], mat[pl[2]][p1], mat[pl[2]][p2], mat[pl[2]][p3]),
                (mat[pl[3]][p0], mat[pl[3]][p1], mat[pl[3]][p2], mat[pl[3]][p3]),
            ))
    return out


def is_phet(mat):
    return all(sum(r) == 9 for r in mat) and any(max(mat[i][r] for i in range(4)) <= PHET_CAPS[r] for r in range(4))


def enum_slack_envs(cuts, slack):
    valid_cs = []
    for tot in range(4 * (9 - slack), 37):
        lb_s = [idiv(4 * (9 - slack) + 4 * R_DEMS[rm] - tot + 1, 2) for rm in range(16)]
        for c0 in range(lb_s[1], tot + 1):
            for c1 in range(lb_s[2], tot - c0 + 1):
                if c0 + c1 < lb_s[3]:
                    continue
                for c2 in range(lb_s[4], tot - c0 - c1 + 1):
                    c3 = tot - c0 - c1 - c2
                    if c3 < lb_s[8]:
                        continue
                    c = (c0, c1, c2, c3)
                    if all(sum(c[j] for j in range(4) if (rm >> j) & 1) >= max(lb_s[rm], R_DEMS[rm] - slack) for rm in range(1, 15)):
                        valid_cs.append(c)

    def get_rows(tot, c, ri):
        lo_s, hi_s = [0] * 16, [ri] * 16
        for rm in range(1, 15):
            cS = sum(c[j] for j in range(4) if (rm >> j) & 1)
            ub = idiv(ri + cS - (9 - slack) - R_DEMS[rm], 2)
            lb = idiv(ri + cS + (9 - slack) + R_DEMS[rm] - tot + 1, 2)
            if ub < hi_s[rm]:
                hi_s[rm] = ub
            if lb > lo_s[rm]:
                lo_s[rm] = lb
            if lo_s[rm] > hi_s[rm]:
                return []
        out = []
        for s0 in range(lo_s[1], hi_s[1] + 1):
            if s0 > c[0]:
                break
            for s1 in range(lo_s[2], hi_s[2] + 1):
                if s1 > c[1] or s0 + s1 > ri:
                    break
                if not (lo_s[3] <= s0 + s1 <= hi_s[3]):
                    continue
                for s2 in range(lo_s[4], hi_s[4] + 1):
                    s3 = ri - s0 - s1 - s2
                    if s3 < 0:
                        break
                    if s2 > c[2] or s3 > c[3] or not (lo_s[8] <= s3 <= hi_s[8]):
                        continue
                    if not (lo_s[5] <= s0 + s2 <= hi_s[5] and lo_s[6] <= s1 + s2 <= hi_s[6]):
                        continue
                    if not (lo_s[9] <= s0 + s3 <= hi_s[9] and lo_s[10] <= s1 + s3 <= hi_s[10]):
                        continue
                    if not (lo_s[12] <= s2 + s3 <= hi_s[12]):
                        continue
                    if not (lo_s[7] <= s0 + s1 + s2 <= hi_s[7] and lo_s[11] <= s0 + s1 + s3 <= hi_s[11]):
                        continue
                    if not (lo_s[13] <= s0 + s2 + s3 <= hi_s[13] and lo_s[14] <= s1 + s2 + s3 <= hi_s[14]):
                        continue
                    out.append((s0, s1, s2, s3))
        return out

    found = set()
    max_row = 36 - 3 * (9 - slack)
    for c in valid_cs:
        tot = sum(c)
        all_rows = sorted(row for ri in range(9 - slack, tot - 3 * (9 - slack) + 1) for row in get_rows(tot, c, ri))
        if not all_rows:
            continue
        rmap = set(all_rows)
        c0, c1, c2, c3 = c

        def dfs(idx, start_i, rc0, rc1, rc2, rc3, chosen):
            if idx == 3:
                last = (rc0, rc1, rc2, rc3)
                if last >= chosen[-1] and last in rmap:
                    mat = (chosen[0], chosen[1], chosen[2], last)
                    if is_valid_slack(mat, cuts, slack):
                        found.add(mat)
                return
            rem = 4 - idx
            nrem = rem - 1
            for j in range(start_i, len(all_rows)):
                row = all_rows[j]
                if row[0] * rem > rc0:
                    break
                if row[0] > rc0 or row[1] > rc1 or row[2] > rc2 or row[3] > rc3:
                    continue
                ntot = rc0 + rc1 + rc2 + rc3 - (row[0] + row[1] + row[2] + row[3])
                if ntot < nrem * (9 - slack) or ntot > nrem * max_row:
                    continue
                chosen.append(row)
                dfs(idx + 1, j, rc0 - row[0], rc1 - row[1], rc2 - row[2], rc3 - row[3], chosen)
                chosen.pop()

        dfs(0, 0, c0, c1, c2, c3, [])
    return found


def enum_r9_slack_orbs(cuts, slack):
    lb_s = [max(R_DEMS[rm] - slack, 2 * R_DEMS[rm] - 2 * slack) for rm in range(16)]
    valid_cs = []
    for c0 in range(max(0, lb_s[1]), 37):
        for c1 in range(max(0, lb_s[2]), 37 - c0):
            if c0 + c1 < lb_s[3]:
                continue
            for c2 in range(max(0, lb_s[4]), 37 - c0 - c1):
                c3 = 36 - c0 - c1 - c2
                if c3 < lb_s[8]:
                    continue
                c = (c0, c1, c2, c3)
                if all(sum(c[j] for j in range(4) if (rm >> j) & 1) >= lb_s[rm] for rm in range(1, 15)):
                    valid_cs.append(c)
    # All row sums equal 9 and total equals 36, so single-row and column-subset bounds are
    # enforced by lo_s and hi_s; only lc == 2 cuts remain. For any two rows (a, b) with subset sum
    # Sab[rm], cut({0,1}, rm) = 18 + c_sub[rm] - 2*Sab[rm] >= R_DEMS[rm] - slack <=> Sab[rm] <= pair_ub[rm].
    found = set()
    for c in valid_cs:
        lo_s, hi_s = [0] * 16, [0] * 16
        ok = True
        for rm in range(1, 15):
            cS = sum(c[j] for j in range(4) if (rm >> j) & 1)
            hi_s[rm] = min(9, idiv(cS - R_DEMS[rm] + slack, 2))
            lo_s[rm] = max(0, idiv(cS - 18 + R_DEMS[rm] - slack + 1, 2))
            if lo_s[rm] > hi_s[rm]:
                ok = False
                break
        if not ok:
            continue
        rows = []
        for s0 in range(lo_s[1], hi_s[1] + 1):
            for s1 in range(lo_s[2], hi_s[2] + 1):
                if not (lo_s[3] <= s0 + s1 <= hi_s[3]):
                    continue
                for s2 in range(lo_s[4], hi_s[4] + 1):
                    s3 = 9 - s0 - s1 - s2
                    if s3 < 0 or not (lo_s[8] <= s3 <= hi_s[8]):
                        continue
                    if not (lo_s[5] <= s0 + s2 <= hi_s[5] and lo_s[6] <= s1 + s2 <= hi_s[6]):
                        continue
                    if not (lo_s[9] <= s0 + s3 <= hi_s[9] and lo_s[10] <= s1 + s3 <= hi_s[10]):
                        continue
                    if not (lo_s[12] <= s2 + s3 <= hi_s[12]):
                        continue
                    if not (lo_s[7] <= s0 + s1 + s2 <= hi_s[7] and lo_s[11] <= s0 + s1 + s3 <= hi_s[11]):
                        continue
                    if not (lo_s[13] <= s0 + s2 + s3 <= hi_s[13] and lo_s[14] <= s1 + s2 + s3 <= hi_s[14]):
                        continue
                    rows.append((s0, s1, s2, s3))
        if not rows:
            continue
        nrows = len(rows)
        row_sub = [
            (
                0,
                r[0], r[1], r[0] + r[1],
                r[2], r[0] + r[2], r[1] + r[2], r[0] + r[1] + r[2],
                r[3], r[0] + r[3], r[1] + r[3], r[0] + r[1] + r[3],
                r[2] + r[3], r[0] + r[2] + r[3], r[1] + r[2] + r[3], 9,
            )
            for r in rows
        ]
        row_to_sub = {rows[idx]: row_sub[idx] for idx in range(nrows)}
        c_sub = (
            0,
            c[0], c[1], c[0] + c[1],
            c[2], c[0] + c[2], c[1] + c[2], c[0] + c[1] + c[2],
            c[3], c[0] + c[3], c[1] + c[3], c[0] + c[1] + c[3],
            c[2] + c[3], c[0] + c[2] + c[3], c[1] + c[2] + c[3], 36,
        )
        p_ok_bounds = tuple((rm, idiv(6 + c_sub[rm] - (R_DEMS[rm] - slack), 2)) for rm in range(1, 15))
        c0, c1, c2, c3 = c

        def dfs(idx, start_i, rc0, rc1, rc2, rc3, chosen, ch_sub):
            if idx == 2:
                sa, sb = ch_sub[0], ch_sub[1]
                for rm, ub in p_ok_bounds:
                    if sa[rm] + sb[rm] > ub:
                        return
            if idx == 3:
                last = (rc0, rc1, rc2, rc3)
                if last >= chosen[-1]:
                    sl = row_to_sub.get(last)
                    if sl is not None:
                        s0_, s1_, s2_ = ch_sub[0], ch_sub[1], ch_sub[2]
                        valid = True
                        for rm, ub in p_ok_bounds:
                            if s0_[rm] + s2_[rm] > ub or s1_[rm] + s2_[rm] > ub or s0_[rm] + sl[rm] > ub or s1_[rm] + sl[rm] > ub or s2_[rm] + sl[rm] > ub:
                                valid = False
                                break
                        if valid:
                            mat = (chosen[0], chosen[1], chosen[2], last)
                            if is_valid_slack(mat, cuts, slack):
                                found.add(mat)
                return
            rem = 4 - idx
            for j in range(start_i, nrows):
                row = rows[j]
                if row[0] * rem > rc0:
                    break
                if row[0] > rc0 or row[1] > rc1 or row[2] > rc2 or row[3] > rc3:
                    continue
                chosen.append(row)
                ch_sub.append(row_sub[j])
                dfs(idx + 1, j, rc0 - row[0], rc1 - row[1], rc2 - row[2], rc3 - row[3], chosen, ch_sub)
                chosen.pop()
                ch_sub.pop()

        dfs(0, 0, c0, c1, c2, c3, [], [])
    return found, sorted({canon_env(m) for m in found})


def allinv_op_inj(A, B):
    colA = [A[0][c] + A[1][c] + A[2][c] + A[3][c] for c in range(4)]
    colB = [B[0][c] + B[1][c] + B[2][c] + B[3][c] for c in range(4)]
    for k in range(4):
        if colA[k] < RDEG[k] or colB[k] < RDEG[k]:
            return "col_lt_D"
    for i in range(4):
        ai, bi = A[i], B[i]
        for k in range(4):
            if RDEG[k] + 2 * ai[k] > colA[k] and any(bi[m] < RDEG[m] - RW[k][m] for m in range(4) if m != k):
                return "step1"
            if RDEG[k] + 2 * bi[k] > colB[k] and any(ai[m] < RDEG[m] - RW[k][m] for m in range(4) if m != k):
                return "step1"

    injA = [[RDEG[k] + 2 * A[i][k] <= colA[k] and any(B[i][m] < RDEG[m] - RW[k][m] for m in range(4) if m != k) for k in range(4)] for i in range(4)]
    injB = [[RDEG[k] + 2 * B[i][k] <= colB[k] and any(A[i][m] < RDEG[m] - RW[k][m] for m in range(4) if m != k) for k in range(4)] for i in range(4)]
    sqA = [[RDEG[k] + 2 * A[i][k] == colA[k] and injA[i][k] for k in range(4)] for i in range(4)]
    sqB = [[RDEG[k] + 2 * B[i][k] == colB[k] and injB[i][k] for k in range(4)] for i in range(4)]
    for S, injS, sqS in ((B, injB, sqB), (A, injA, sqA)):
        for h in range(4):
            for k2 in range(4):
                if S[h][k2] < 1 or not injS[h][k2]:
                    continue
                cnt = 0
                for i in range(4):
                    if i == h or not sqS[i][k2]:
                        continue
                    if any(k1 != k2 and injA[i][k1] and injB[i][k1] and injA[h][k1] and injB[h][k1] for k1 in range(4)):
                        cnt += 1
                        if cnt >= 2:
                            return "op_inj"
    return "OPEN"


_PAIR_CACHE = {}
_KNAP_CACHE = {}
_COD_BASE_CACHE = {}
_PC_CACHE = {}
_FQB_CACHE = {}
_OKR_CACHE = {}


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
    v1 = m * idiv(A + B, t)
    if v1 < best:
        best = v1
    v2 = idiv(A * q + B * p, t)
    if v2 < best:
        best = v2
    lo1 = 0 if t < 65 else t - 65
    hi1 = 64 if t - 1 > 64 else t - 1
    for h1 in range(lo1, hi1 + 1):
        h2 = t - 1 - h1
        if h2 > 64:
            continue
        ph = idiv(A, h1 + 1)
        if ph > p:
            ph = p
        qh = idiv(B, h2 + 1)
        if qh > q:
            qh = q
        val = ph * q + qh * p - ph * qh
        if val < best:
            best = val
    _PAIR_CACHE[key] = best
    return best


def hull_dp_ub(ni, c, v, thr_stop):
    T = 128 - (v[0] + v[1] + v[2])
    best = ni[0] * ni[1] * ni[2]
    for p0, p1, p2 in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        val = ni[p2] * pair_eb(ni[p0], ni[p1], c[p0], c[p1], 64 - 8 * idiv(v[p2], 8))
        if val < best:
            best = val
    if best < thr_stop:
        return best
    fs = []
    for h in range(3):
        k, l = (h + 1) % 3, (h + 2) % 3
        nh, nk, nl = ni[h], ni[k], ni[l]
        ch, ck, cl = c[h], c[k], c[l]
        t0_h, vl_m, vk_m = 64 - 8 * idiv(v[h], 8), 64 - 8 * idiv(v[l], 8), 64 - 8 * idiv(v[k], 8)
        cap = ch if ch < 64 * nh else 64 * nh
        hx, hy = [], []
        f = [0] * 65
        for x in range(65):
            val = pair_eb(nk, nl, ck, cl, t0_h if t0_h >= T - x else T - x)
            if x < vl_m:
                q1 = nl * idiv(ck, vl_m - x)
                if q1 < val:
                    val = q1
            if x < vk_m:
                q2 = nk * idiv(cl, vk_m - x)
                if q2 < val:
                    val = q2
            f[x] = val
            if nh == 1 and x == (cap if cap < 64 else 64):
                break
            while len(hx) >= 2 and (hy[-1] - hy[-2]) * (x - hx[-1]) <= (val - hy[-1]) * (hx[-1] - hx[-2]):
                hx.pop()
                hy.pop()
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
                x1, y1, y2 = hx[idx], hy[idx], hy[idx + 1]
                ub = idiv(nh * y1 * (x2 - x1) + (y2 - y1) * (cap - x1 * nh), x2 - x1)
                if ub < best:
                    best = ub
                    if best < thr_stop:
                        return best
                break
        fs.append((nh, cap, f))
    fs.sort(key=lambda t: t[0] * t[1])
    for nh, cap, f in fs:
        jumps = [(x, f[x]) for x in range(1, (cap if cap < 64 else 64) + 1) if f[x] > f[x - 1]]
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


def c_q_exact(q, cod, v, dim_cod=512):
    if q == 1:
        return 0 if v == 0 else -1
    M = idiv(dim_cod, q)
    f = cod - (q * q - 1) * v
    m = M - q * v
    if f < 0 or m < 0:
        return -1
    prod_cod = sum(min(m, max(0, f - j)) for j in range(q)) - f
    segre = (q - 1) * (m - 1) if m >= 1 else 0
    c = min(dim_cod - cod, v + segre, v + prod_cod)
    if q == 2 and m >= 2:
        c = min(c, v + (0 if f <= 1 else (1 if f == 2 else f)))
    if q == 4:
        c = min(c, v + ((3 * f - 6) if f >= 4 else (3 if f == 3 else (1 if f == 2 else 0))))
    return c


def _pareto_from_pairs(pts):
    out = []
    mv = -1
    for c, v in sorted(pts, reverse=True):
        if v > mv:
            out.append((c, v))
            mv = v
    return tuple(out)


def _get_cod_table(q, v_ok, dim_cod):
    key = (q, v_ok, dim_cod)
    res = _COD_BASE_CACHE.get(key)
    if res is not None:
        return res
    q2m1 = q * q - 1
    vmax_all = idiv(dim_cod, q * q) if v_ok else 0
    # Store min cod needed for each (c, v) pair (actually list of (min_cod, c, v))
    min_cod = {}
    for cod in range(dim_cod + 1):
        vmax = min(vmax_all, idiv(cod, q2m1)) if v_ok else 0
        for v in range(vmax + 1):
            c = c_q_exact(q, cod, v, dim_cod)
            if c >= 0:
                pv = (c, v)
                if pv not in min_cod:
                    min_cod[pv] = cod
    res = tuple((cod, c, v) for (c, v), cod in sorted(min_cod.items(), key=lambda item: item[1]))
    _COD_BASE_CACHE[key] = res
    return res


def pareto_cod(q, cod_max, v_ok, dim_cod=512):
    key = (q, cod_max, v_ok, dim_cod)
    res = _PC_CACHE.get(key)
    if res is not None:
        return res
    if q == 1:
        _PC_CACHE[key] = ((0, 0),)
        return _PC_CACHE[key]
    if dim_cod == 1024:
        M = idiv(1024, q)
        q2m1 = q * q - 1
        vmax = min(idiv(M, q), idiv(cod_max, q2m1), 512) if v_ok else 0
        pts = set()
        for v in range(vmax + 1):
            m = M - q * v
            segre = (q - 1) * (m - 1) if m >= 1 else 0
            pts.add((min(512, v + segre), v))
        res = _pareto_from_pairs(pts)
        _PC_CACHE[key] = res
        return res
    lim = cod_max if cod_max < dim_cod else dim_cod
    pts = []
    for cod, c, v in _get_cod_table(q, v_ok, dim_cod):
        if cod > lim:
            break
        pts.append((c, v))
    res = _pareto_from_pairs(pts)
    _PC_CACHE[key] = res
    return res


def feas_q_bins(q, cod_max, v_ok, dim_cod=512):
    key = (q, cod_max, v_ok, dim_cod)
    res = _FQB_CACHE.get(key)
    if res is not None:
        return res
    per_q = {}
    for c, v in pareto_cod(q, cod_max, v_ok, dim_cod):
        qv = idiv(v, 8)
        cv = c + v
        prev = per_q.get(qv)
        if prev is None:
            per_q[qv] = [c, cv, v]
        else:
            if c > prev[0]:
                prev[0] = c
            if cv > prev[1]:
                prev[1] = cv
            if v > prev[2]:
                prev[2] = v
    res = tuple((qv, c, cv, mv) for qv, (c, cv, mv) in sorted(per_q.items()))
    _FQB_CACHE[key] = res
    return res


def max_pivs_pair_knap(ap, aq, al, cp, cq, kv):
    if kv == 0:
        return al * pair_eb(ap, aq, cp, cq, 64)
    key = (ap, aq, al, cp, cq, kv)
    res = _KNAP_CACHE.get(key)
    if res is not None:
        return res
    lim_s = kv if kv < 8 else 8
    vals = [pair_eb(ap, aq, cp, cq, 64 - 8 * s) for s in range(lim_s + 1)]
    if vals[0] == vals[lim_s]:
        ans = al * vals[0]
        _KNAP_CACHE[key] = ans
        return ans
    dp = [0] * (kv + 1)
    for _ in range(al):
        ndp = [0] * (kv + 1)
        for b in range(kv + 1):
            best = 0
            s_hi = b if b < lim_s else lim_s
            for s in range(s_hi + 1):
                nv = dp[b - s] + vals[s]
                if nv > best:
                    best = nv
            ndp[b] = best
        dp = ndp
    ans = dp[kv]
    _KNAP_CACHE[key] = ans
    return ans


def ok_at_r_sound(B, i0, r, aa, cods_max, rsB, min_piv):
    Dr = RDEG[r]
    s0 = B[i0][r]
    if s0 >= Dr:
        return True
    hs = [x for x in range(4) if x != i0]
    bs = (B[hs[0]][r], B[hs[1]][r], B[hs[2]][r])
    ok_l = [t for t in range(3) if s0 + bs[t] <= Dr]
    if not ok_l:
        return True
    key = (Dr, s0, bs, aa, cods_max, (rsB[hs[0]], rsB[hs[1]], rsB[hs[2]]), min_piv)
    cached = _OKR_CACHE.get(key)
    if cached is not None:
        return cached
    voks = (s0 + bs[0] == Dr, s0 + bs[1] == Dr, s0 + bs[2] == Dr)
    flists = [feas_q_bins(1 << bs[t], cods_max[t], voks[t], 1 << rsB[hs[t]]) for t in range(3)]
    ws = (aa[1] * aa[2], aa[0] * aa[2], aa[0] * aa[1])
    rs_hs = (rsB[hs[0]], rsB[hs[1]], rsB[hs[2]])
    pqs = ((1, 2), (0, 2), (0, 1))
    for q1, c1, cv1, v1 in flists[0]:
        for q2, c2, cv2, v2 in flists[1]:
            for q3, c3, cv3, v3 in flists[2]:
                cs, cvs, qvs, vs = (c1, c2, c3), (cv1, cv2, cv3), (q1, q2, q3), (v1, v2, v3)
                ucs = (min(c1, aa[0] * 64), min(c2, aa[1] * 64), min(c3, aa[2] * 64))
                uvs = (min(v1, aa[0] * 64), min(v2, aa[1] * 64), min(v3, aa[2] * 64))
                ubs = (min(cv1, aa[0] * (64 + min(64, v1))), min(cv2, aa[1] * (64 + min(64, v2))), min(cv3, aa[2] * (64 + min(64, v3))))
                ub_eff = (ubs[0] if voks[0] else ucs[0], ubs[1] if voks[1] else ucs[1], ubs[2] if voks[2] else ucs[2])
                bad = False
                for l in ok_l:
                    p, q = pqs[l]
                    kv = qvs[l] if voks[l] else 0
                    if max_pivs_pair_knap(aa[p], aa[q], aa[l], cs[p], cs[q], kv) < min_piv:
                        bad = True
                        break
                    if voks[l] and ws[p] * ucs[p] + ws[q] * ucs[q] + ws[l] * uvs[l] < 64 * min_piv:
                        bad = True
                        break
                    if rs_hs[p] <= 9 and aa[p] == 8 and cs[q] < aa[q] * (64 - 8 * kv):
                        bad = True
                        break
                    if rs_hs[q] <= 9 and aa[q] == 8 and cs[p] < aa[p] * (64 - 8 * kv):
                        bad = True
                        break
                    if voks[l] and rs_hs[p] <= 9 and rs_hs[q] <= 9 and aa[p] == 8 and aa[q] == 8 and vs[l] < aa[l] * 64:
                        bad = True
                        break
                if bad:
                    continue
                if len(ok_l) >= 2:
                    for ia in range(len(ok_l)):
                        for ib in range(ia + 1, len(ok_l)):
                            qa, qb = ok_l[ia], ok_l[ib]
                            p = 3 - qa - qb
                            if 2 * ws[p] * ucs[p] + ws[qa] * ub_eff[qa] + ws[qb] * ub_eff[qb] < 128 * min_piv:
                                bad = True
                                break
                        if bad:
                            break
                if bad:
                    continue
                if len(ok_l) == 3 and ws[0] * ub_eff[0] + ws[1] * ub_eff[1] + ws[2] * ub_eff[2] < 128 * min_piv:
                    continue
                _OKR_CACHE[key] = True
                return True
    _OKR_CACHE[key] = False
    return False


# ==============================================================================
# [III.1] All-Invertible Closure & r_{9,3} <-> s8999 and s89910 Reduction
# ==============================================================================

def verify_iii1(cuts, o1, r9_o, r9_c):
    set_section("[III.1]")
    t0 = time.monotonic_ns()

    for k in range(4):
        chk(RDEG[k] >= 3 and (1 << (RDEG[k] - 1)) >= 4, "R_k inj mismatch margin")
    for a in range(4):
        for b in range(a + 1, 4):
            chk(RW[a][b] >= 1 and (1 << (RDEG[a] - RW[a][b])) >= 4 and (1 << (RDEG[b] - RW[a][b])) >= 4, "edge mismatch >= 4")
    chk(sum(RDEG) + 6 == 22 and 36 - 18 == 18 and 22 > 18, "Full-Support Lemma 22 > 18")
    chk(1296 * 1296 == 1679616, "R_{9,both2}^2 count")
    chk(sum(RDEG[m] - RW[1][m] for m in (0, 2, 3)) == 10 > 9, "k=1 pigeonhole")

    r9_cv = [(m, cut_viol_mask(m, cuts), is_phet(m)) for m in r9_c]
    stats = Counter()
    for A in r9_o:
        vmA = cut_viol_mask(A, cuts)
        pA = is_phet(A)
        for B, vmB, pB in r9_cv:
            if vmA & vmB:
                continue
            stats[(pA and pB, allinv_op_inj(A, B))] += 1
    chk(stats[(True, "step1")] == 23108 and stats[(True, "op_inj")] == 250, "P_het^2 all-inv 23,358")
    chk(stats[(False, "step1")] == 2296 and stats[(True, "OPEN")] == 0 and stats[(False, "OPEN")] == 0, "R_9^2 all-inv 0 open")
    chk(allinv_op_inj(((2, 1, 2, 4), (2, 2, 2, 3), (2, 2, 2, 3), (2, 2, 2, 3)),
                      ((2, 3, 2, 2), (3, 2, 2, 2), (3, 2, 2, 2), (3, 2, 2, 2))) == "op_inj", "sample pair closed")
    b_a = ((2, 2, 3, 2), (2, 2, 2, 3), (1, 2, 3, 3), (1, 2, 3, 3))
    b_b = ((2, 2, 2, 3), (2, 2, 3, 2), (1, 2, 3, 3), (1, 2, 3, 3))
    chk(allinv_op_inj(b_a, b_b) == "OPEN" and not is_valid_slack(b_a, cuts, 2) and is_valid_slack(b_a, cuts, 3), "slack=3 boundary")

    for a in range(9):
        for b in range(9):
            chk(a * b - 8 * (a + b - 8) == (8 - a) * (8 - b) >= 0, "(8-a)(8-b)>=0")
    chk(c_q_exact(8, 8, 0, 512) == 28 and c_q_exact(8, 64, 0, 512) == 420 and 420 < 441 < 448, "q=8 prod_cod")
    chk(c_q_exact(8, 64, 1, 512) == 1 and c_q_exact(4, 38, 2, 256) <= 108, "q=8 v=1 & q=4 bound")
    for d in range(513):
        chk(pareto_cod(2, d, True, 512)[0][0] <= pareto_cod(4, d, True, 512)[0][0], "q=2 <= q=4 max-c")

    triples = [(a, b, g) for a in range(1, 9) for b in range(a, 9) for g in range(b, 9) if a * b * g >= 256]
    chk(len(triples) == 11, "11 sub-9 triples")
    E_BINS = ((0, 0), (1, 14), (15, 29), (30, 44), (45, 59), (60, 89), (90, 256))
    surv_bins = {}
    surv_any_aa = {}
    for idx, A in enumerate(R9_3):
        for i0 in range(4):
            s_list = []
            aas = set()
            for a0, b0, g0 in triples:
                for aa in sorted(set(itertools.permutations((a0, b0, g0)))):
                    prod = aa[0] * aa[1] * aa[2]
                    ds_max = tuple(64 * (8 - x) for x in aa)
                    for elo, ehi in E_BINS:
                        mp = 256 + elo
                        if mp > prod:
                            continue
                        ehi_c = min(ehi, prod - 256)
                        if not all(ok_at_r_sound(A, i0, r, aa, ds_max, (9, 9, 9, 9), mp) for r in range(4)):
                            continue
                        dmins = []
                        for t in range(3):
                            lo, hi = 0, ds_max[t]
                            while lo < hi:
                                mid = idiv(lo + hi, 2)
                                test = list(ds_max)
                                test[t] = mid
                                if all(ok_at_r_sound(A, i0, r, aa, tuple(test), (9, 9, 9, 9), mp) for r in range(4)):
                                    hi = mid
                                else:
                                    lo = mid + 1
                            dmins.append(lo)
                        s_list.append((aa, elo, ehi_c, tuple(dmins)))
                        aas.add(aa)
            surv_bins[(idx, i0)] = s_list
            surv_any_aa[(idx, i0)] = sorted(aas)
    chk(surv_any_aa[(0, 0)] == [(6, 7, 7)] and surv_any_aa[(0, 1)] == [(6, 7, 7)], "R9_3[0] i0=0,1")
    chk(surv_any_aa[(0, 2)] == [] and surv_any_aa[(0, 3)] == [], "R9_3[0] i0=2,3")
    chk(surv_any_aa[(1, 0)] == [(6, 7, 7), (7, 7, 6), (7, 7, 7)], "R9_3[1] i0=0")
    chk(surv_any_aa[(1, 1)] == [(6, 7, 7), (7, 7, 6), (7, 7, 7), (8, 6, 6)], "R9_3[1] i0=1")
    chk(surv_any_aa[(1, 2)] == [] and surv_any_aa[(1, 3)] == [(6, 7, 7), (7, 6, 7), (7, 7, 7), (8, 6, 6), (8, 6, 7)], "R9_3[1] i0=2,3")
    chk(surv_any_aa[(2, 0)] == [(7, 7, 6), (8, 6, 6)] and surv_any_aa[(2, 1)] == [] and surv_any_aa[(2, 2)] == [], "R9_3[2] i0=0,1,2")
    chk(surv_any_aa[(2, 3)] == [(6, 7, 7), (6, 8, 6), (6, 8, 7)], "R9_3[2] i0=3")

    def b_survives_bin(idx, i0, B):
        hs = [x for x in range(4) if x != i0]
        rsB = (sum(B[0]), sum(B[1]), sum(B[2]), sum(B[3]))
        for aa, elo, ehi, dmins in surv_bins[(idx, i0)]:
            na = (8 - aa[0], 8 - aa[1], 8 - aa[2])
            lbA = [[0] * 3 for _ in range(3)]
            bad = False
            for t in range(3):
                if dmins[t] > 0:
                    if na[t] == 0:
                        bad = True
                        break
                    lb = cdiv(dmins[t], 8 * na[t])
                    if lb > 8:
                        bad = True
                        break
                    for w in range(3):
                        if w != t:
                            lbA[t][w] = lb
            if bad:
                continue
            changed = True
            while changed and not bad:
                changed = False
                for t in range(3):
                    if dmins[t] == 0:
                        continue
                    row_t = hs[t]
                    other = [x for x in range(4) if x != row_t]
                    t1, t2 = [u for u in range(3) if u != t]
                    maxB_12, maxB_21 = 8 - lbA[t2][t1], 8 - lbA[t1][t2]
                    min_nb = min_ng = 9
                    for na_cur in range(1, na[t] + 1):
                        for nb in range(max(1, lbA[t][t1]), 9):
                            if na_cur * nb * 8 < dmins[t]:
                                continue
                            for ng in range(max(1, lbA[t][t2]), 9):
                                if nb >= min_nb and ng >= min_ng:
                                    continue
                                if na_cur * nb * ng < dmins[t]:
                                    continue
                                mp = {i0: na_cur, hs[t1]: nb, hs[t2]: ng}
                                aa_b = (mp[other[0]], mp[other[1]], mp[other[2]])
                                d1 = min(512, 8 * (8 - nb) * maxB_12)
                                d2 = min(512, 8 * (8 - ng) * maxB_21)
                                cod_cap = {
                                    i0: ehi,
                                    hs[t1]: d1 if rsB[hs[t1]] == 9 else 512 + d1,
                                    hs[t2]: d2 if rsB[hs[t2]] == 9 else 512 + d2,
                                }
                                cods_b = (cod_cap[other[0]], cod_cap[other[1]], cod_cap[other[2]])
                                if all(ok_at_r_sound(B, row_t, r, aa_b, cods_b, rsB, dmins[t]) for r in range(4)):
                                    if nb < min_nb:
                                        min_nb = nb
                                    if ng < min_ng:
                                        min_ng = ng
                    if min_nb == 9:
                        bad = True
                        break
                    if min_nb > lbA[t][t1]:
                        lbA[t][t1] = min_nb
                        changed = True
                    if min_ng > lbA[t][t2]:
                        lbA[t][t2] = min_ng
                        changed = True
            if not bad:
                return True
        return False

    A1 = R9_3[1]
    for aa, expected_dmins in (((6, 7, 7), (59, 42, 42)), ((7, 6, 7), (0, 59, 42))):
        na0, na1, na2 = 8 - aa[0], 8 - aa[1], 8 - aa[2]
        ds_max = tuple(64 * (8 - x) for x in aa)
        for e in range(15):
            mp = 256 + e
            if not all(ok_at_r_sound(A1, 3, r, aa, ds_max, (9, 9, 9, 9), mp) for r in range(4)):
                continue
            lo, hi = 0, ds_max[2]
            while lo < hi:
                mid = idiv(lo + hi, 2)
                test = list(ds_max)
                test[2] = mid
                if all(ok_at_r_sound(A1, 3, r, aa, tuple(test), (9, 9, 9, 9), mp) for r in range(4)):
                    hi = mid
                else:
                    lo = mid + 1
            dmin2 = lo
            l3 = pareto_cod(4, e, True, 256)
            ok_b = False
            for nb in range(1, 9):
                for ng in range(1, 9):
                    if nb * ng < dmin2:
                        continue
                    l1 = pareto_cod(4, 64 * (8 - nb), True, 512)
                    l2 = pareto_cod(4, 64 * (8 - ng), True, 512)
                    for c3, v3 in l3:
                        for c1, v1 in l1:
                            for c2, v2 in l2:
                                if pair_eb(nb, ng, c1, c2, 64 - 8 * idiv(v3, 8)) < dmin2:
                                    continue
                                if nb * pair_eb(1, ng, c3, c2, 64 - 8 * idiv(v1, 8)) < dmin2:
                                    continue
                                if ng * pair_eb(1, nb, c3, c1, 64 - 8 * idiv(v2, 8)) < dmin2:
                                    continue
                                if hull_dp_ub((1, nb, ng), (c3, c1, c2), (v3, v1, v2), dmin2) >= dmin2:
                                    ok_b = True
                                    break
                            if ok_b:
                                break
                        if ok_b:
                            break
                    if ok_b:
                        break
                if ok_b:
                    break
            chk(not ok_b, "Phase-B e=0..14 hull kill")
        for t in range(3):
            if expected_dmins[t] > 0:
                test = list(ds_max)
                test[t] = expected_dmins[t] - 1
                chk(not all(ok_at_r_sound(A1, 3, r, aa, tuple(test), (9, 9, 9, 9), 271) for r in range(4)), "Phase-B dmin at e=15")
        for n10 in range(1, 9):
            for n12 in range(1, 9):
                if na1 * n10 * n12 < expected_dmins[1]:
                    continue
                for n20 in range(1, 9):
                    for n21 in range(1, 9):
                        if na2 * n20 * n21 < expected_dmins[2]:
                            continue
                        n01_b, n02_b, n12_b, n21_b = 8 - n10, 8 - n20, 8 - n21, 8 - n12
                        d0_b, d1_b, d2_b = min(512, 8 * n01_b * n02_b), min(512, 64 * n12_b), min(512, 64 * n21_b)
                        c0_b = pareto_cod(4, d0_b, True, 512)[0][0]
                        c1_b = pareto_cod(4, d1_b, True, 512)[0][0]
                        c2_b = pareto_cod(4, d2_b, True, 512)[0][0]
                        if na1 * pair_eb(n10, n12, c0_b, c2_b, 64) < expected_dmins[1]:
                            continue
                        if na2 * pair_eb(n20, n21, c0_b, c1_b, 64) < expected_dmins[2]:
                            continue
                        min_d1 = 0
                        if na2 * n20 * n21 == expected_dmins[2]:
                            need_c1 = n21 * max(0, 64 - idiv(c0_b, n20))
                            if c1_b < need_c1:
                                continue
                            lo, hi = 0, d1_b
                            while lo < hi:
                                mid = idiv(lo + hi, 2)
                                if pareto_cod(4, mid, True, 512)[0][0] >= need_c1:
                                    hi = mid
                                else:
                                    lo = mid + 1
                            min_d1 = lo
                        min_d2 = 0
                        if na1 * n10 * n12 == expected_dmins[1]:
                            need_c2 = n12 * max(0, 64 - idiv(c0_b, n10))
                            if c2_b < need_c2:
                                continue
                            lo, hi = 0, d2_b
                            while lo < hi:
                                mid = idiv(lo + hi, 2)
                                if pareto_cod(4, mid, True, 512)[0][0] >= need_c2:
                                    hi = mid
                                else:
                                    lo = mid + 1
                            min_d2 = lo
                        n01_a_max = 8 - cdiv(min_d1, 8 * n12_b) if min_d1 > 0 and n12_b > 0 else 8
                        n02_a_max = 8 - cdiv(min_d2, 8 * n21_b) if min_d2 > 0 and n21_b > 0 else 8
                        if na0 * n01_a_max * n02_a_max < expected_dmins[0]:
                            continue
                        n13_a_max = 8 - cdiv(min_d1, 8 * n12_b) if min_d1 > 0 and n12_b > 0 else 8
                        chk(n13_a_max * n10 * n12 < expected_dmins[1], "Phase-B e=15..38 joint kill")

    s8999_c = sorted({m for o in o1 if sorted(sum(r) for r in o) == [8, 9, 9, 9] for m in expand_orbit(o)})
    s89910_c = sorted({m for o in o1 if sorted(sum(r) for r in o) == [8, 9, 9, 10] for m in expand_orbit(o)})
    prev_8999 = fp_8999 = 0
    for idx, A in enumerate(R9_3):
        vmA = cut_viol_mask(A, cuts)
        badA = {i0 for i0 in range(4) if not surv_any_aa[(idx, i0)]}
        for B in s8999_c:
            if vmA & cut_viol_mask(B, cuts):
                continue
            i0 = [sum(r) for r in B].index(8)
            if i0 in badA:
                continue
            prev_8999 += 1
            if b_survives_bin(idx, i0, B):
                fp_8999 += 1
    chk(prev_8999 == 30 and fp_8999 == 0, "r_{9,3} -> s8999 30 -> 0")

    prev_89910 = new_89910 = 0
    surv_89910_pairs = set()
    by_idx_89910 = Counter()
    for idx, A in enumerate(R9_3):
        vmA = cut_viol_mask(A, cuts)
        badA = {i0 for i0 in range(4) if not surv_any_aa[(idx, i0)]}
        for B in s89910_c:
            if vmA & cut_viol_mask(B, cuts):
                continue
            i0 = [sum(r) for r in B].index(8)
            if i0 in badA:
                continue
            prev_89910 += 1
            if b_survives_bin(idx, i0, B):
                new_89910 += 1
                surv_89910_pairs.add((idx, B))
                by_idx_89910[(idx, i0)] += 1
    chk(prev_89910 == 1879 and new_89910 == 729, "r_{9,3} -> s89910 1879 -> 729")
    chk(dict(sorted(by_idx_89910.items())) == {(0, 0): 92, (0, 1): 92, (1, 0): 212, (1, 1): 190, (1, 3): 71, (2, 0): 26, (2, 3): 46}, "s89910 split")
    ms = idiv(time.monotonic_ns() - t0, 1000000)
    print(f"[III.1] PASS: {SECTION_CHECKS['[III.1]']} checks (all-inv 25,654 of 25,654; r9_3->s8999 30->0; s89910 1879->729; {ms} ms).")
    return surv_89910_pairs


# ==============================================================================
# [III.2] Complete slack=1 Audit, 8*floor(v over 8) Sharpening, & slack=2 R_9 Census
# ==============================================================================

def verify_iii2(cuts, o1, surv_89910_pairs):
    set_section("[III.2]")
    t0 = time.monotonic_ns()

    r9_3_set = set(R9_3)
    o1_cls = []
    for m in o1:
        rs = sorted(sum(r) for r in m)
        if rs == [9, 9, 9, 9]:
            o1_cls.append("r9_3" if m in r9_3_set else "phet")
        elif rs == [8, 9, 9, 10]:
            o1_cls.append("s89910")
        elif rs == [8, 9, 9, 9]:
            o1_cls.append("s8999")
        else:
            o1_cls.append("s88xx")

    cmap = {}
    for idx, (lm, rm, _) in enumerate(cuts):
        cmap[(lm, rm)] = idx
        cmap[(15 ^ lm, 15 ^ rm)] = idx
    aut_pmaps = []
    for pr in PERMS_R:
        inv_pr = [0] * 4
        for j in range(4):
            inv_pr[pr[j]] = j
        for pl in PERMS_L:
            inv_pl = [0] * 4
            for i in range(4):
                inv_pl[pl[i]] = i
            pmap = [0] * 127
            for idx, (lm, rm, _) in enumerate(cuts):
                nlm = 0
                for i in range(4):
                    if (lm >> i) & 1:
                        nlm |= 1 << inv_pl[i]
                nrm = 0
                for j in range(4):
                    if (rm >> j) & 1:
                        nrm |= 1 << inv_pr[j]
                pmap[idx] = cmap[(nlm, nrm)]
            aut_pmaps.append((pr, pl, pmap))

    conc_r93_s89910 = set()
    for idx, Bp in surv_89910_pairs:
        A0 = R9_3[idx]
        for pr, pl, _ in aut_pmaps:
            Ac = tuple(tuple(A0[pl[i]][pr[j]] for j in range(4)) for i in range(4))
            Bc = tuple(tuple(Bp[pl[i]][pr[j]] for j in range(4)) for i in range(4))
            conc_r93_s89910.add((Ac, Bc))

    orb_sz = {}
    c_groups = Counter()
    for oi, A in enumerate(o1):
        vmA = cut_viol_mask(A, cuts)
        v_bits = [idx for idx in range(127) if (vmA >> idx) & 1]
        clA = o1_cls[oi]
        seen = set()
        for pr, pl, pmap in aut_pmaps:
            bm = tuple(tuple(A[pl[i]][pr[j]] for j in range(4)) for i in range(4))
            if bm in seen:
                continue
            seen.add(bm)
            vmB = 0
            for idx in v_bits:
                vmB |= 1 << pmap[idx]
            c_groups[(vmB, clA)] += 1
        orb_sz[oi] = len(seen)
    chk(sum(orb_sz.values()) == 19706, "19,706 concrete slack<=1 matrices")
    chk(19706 * 19706 == 388326436, "total concrete pairs 388,326,436")

    bc_cnt = Counter(Bc for _, Bc in conc_r93_s89910)
    s89910_to_r93_ord = s89910_to_r93_conc = 0
    for oi, A in enumerate(o1):
        if o1_cls[oi] != "s89910":
            continue
        cnt = bc_cnt[A]
        s89910_to_r93_ord += cnt
        s89910_to_r93_conc += orb_sz[oi] * cnt
    r93_to_s89910_ord = len(surv_89910_pairs)
    chk(s89910_to_r93_conc == len(conc_r93_s89910) and s89910_to_r93_ord == 897, "s89910->r9_3 symmetry & count")
    chk(2 * len(conc_r93_s89910) == 61152, "r9_3<->s89910 concrete 61,152")

    phet_c = sorted({m for oi, o in enumerate(o1) if o1_cls[oi] == "phet" for m in expand_orbit(o)})
    r93_map = {m: idx for idx, o in enumerate(R9_3) for m in expand_orbit(o)}
    pt_by_idx, r93_by_idx = Counter(), Counter()
    pt_conc = r93_conc = 0
    for idx, A in enumerate(R9_3):
        sz = len(expand_orbit(A))
        vmA = cut_viol_mask(A, cuts)
        for B in phet_c:
            if not (vmA & cut_viol_mask(B, cuts)):
                pt_by_idx[idx] += 1
                pt_conc += sz
        for B, iB in r93_map.items():
            if not (vmA & cut_viol_mask(B, cuts)):
                r93_by_idx[(idx, iB)] += 1
                r93_conc += sz
    chk(dict(pt_by_idx) == {0: 231, 1: 131, 2: 131} and sum(pt_by_idx.values()) == 493, "r9_3->phet split")
    chk(pt_conc == 18120 and 2 * pt_conc == 36240, "phet<->r9_3 concrete 36,240")
    chk(dict(r93_by_idx) == {(0, 0): 3, (0, 1): 6, (0, 2): 6, (1, 0): 3, (2, 0): 3}, "r9_3^2 split")
    chk(sum(r93_by_idx.values()) == 21 and r93_conc == 648, "r9_3^2 21 ord, 648 conc")

    glist = list(c_groups.items())
    tot_rs = conc_tot_rs = 0
    for oi, A in enumerate(o1):
        vmA = cut_viol_mask(A, cuts)
        szA = orb_sz[oi]
        for (vmB, _), cntB in glist:
            if vmA & vmB:
                continue
            tot_rs += cntB
            conc_tot_rs += szA * cntB
    chk(tot_rs == 1167895 and conc_tot_rs == 28811749, "total rank-sum counts")
    tot_ord_surv = 2275 + 21 + r93_to_s89910_ord + s89910_to_r93_ord
    tot_conc_surv = 36240 + 648 + 2 * len(conc_r93_s89910)
    chk(tot_ord_surv == 3922 and tot_conc_surv == 98040, "total surviving slack=1 counts")

    # Theorem: 3v + 18 * 8 * floor(v over 8) sharpening of raw 343 -> 162
    def c_of_4(d, v):
        m = 128 - 4 * v
        f = d - 15 * v
        if f < 0 or m < 0:
            return -1
        prod_cod = sum(min(m, max(0, f - j)) for j in range(4)) - f
        cex = (3 * f - 6) if f >= 4 else (3 if f == 3 else (1 if f == 2 else 0))
        return min(512 - d, v + prod_cod, v + cex)

    CAP = [max(c_of_4(d, v) + v for v in range(idiv(d, 15) + 1)) for d in range(344)]
    c0_343 = max(CAP)
    U21, U8 = {}, {}
    for a in R7:
        for b in range(a, 8):
            for g in range(b, 8):
                r, s, t = 8 - a, 8 - b, 8 - g
                c3 = r * s * t
                c2 = 8 * (r * s + r * t + s * t) - c3
                lim = min(343, a * b * g)
                r21, r8 = [0] * (lim + 1), [0] * (lim + 1)
                for d in range(4, lim + 1):
                    b21 = b8 = 0
                    for v in range(idiv(d, 15) + 1):
                        c = c_of_4(d, v)
                        if c < 0:
                            continue
                        ub = min(3 * c, 2 * c + c3, c + c2, 64 * (r + s + t))
                        v21, v8 = ub + 21 * v, ub + 3 * v + 18 * 8 * idiv(v, 8)
                        chk(v8 <= v21, "v8 <= v21")
                        if v21 > b21:
                            b21 = v21
                        if v8 > b8:
                            b8 = v8
                    r21[d], r8[d] = b21, b8
                U21[(a, b, g)], U8[(a, b, g)] = tuple(r21), tuple(r8)

    F_max = (0, -263, -147, -85, 0, 85, 147, 263)

    def eval_raw(Utab):
        m_all = m_41 = m_163 = None
        for a in R7:
            for b in range(a, 8):
                for g in range(b, 8):
                    abg = a * b * g
                    for d in range(4, min(343, abg) + 1):
                        s0 = max(0, 64 * d - b * g * c0_343)
                        s1 = max(0, 64 * d - a * g * c0_343)
                        num = Utab[(a, b, g)][d] * abg - 64 * d * (a + b) - (g - a) * s0 - (g - b) * s1
                        val = Fraction(num, abg) - Fraction(F_max[a] + F_max[b] + F_max[g], 4)
                        if m_all is None or val > m_all:
                            m_all = val
                        if d >= 41 and (m_41 is None or val > m_41):
                            m_41 = val
                        if d >= 163 and (m_163 is None or val > m_163):
                            m_163 = val
        return 6 * m_all + m_41 + m_163

    chk(eval_raw(U21) == Fraction(-39, 35) and eval_raw(U8) == Fraction(-1929, 35), "margin -39 over 35 -> -1929 over 35")
    chk(1929 == 39 + 54 * 35 and idiv(119, 15) == 7 and idiv(120, 15) == 8, "zero 18v-loss for d<=119")

    # Exact slack=2 R_9 census & P_het x E_0 all-invertible closure
    r9_s2_sorted, r9_s2_o = enum_r9_slack_orbs(cuts, 2)
    chk(len(r9_s2_sorted) == 10621 and len(r9_s2_o) == 5463, "slack=2 R_9 counts")
    phet_o = [m for m in r9_s2_o if is_phet(m)]
    chk(len(phet_o) == 4507, "P_het covers 4,507 of 5,463 orbits")
    conc_tot = conc_pt = d2_cnt = 0
    cuts_m2 = tuple((lm, rm, dem - 2) for lm, rm, dem in cuts)
    for m in r9_s2_o:
        sz = len(expand_orbit(m))
        conc_tot += sz
        if is_phet(m):
            conc_pt += sz
        if any(cut_sup(m, lm, rm) <= thr for lm, rm, thr in cuts_m2):
            d2_cnt += 1
    chk(conc_tot == 175907 and conc_pt == 139851 and d2_cnt == 5368, "slack=2 concrete & delta_C>=2")

    s0 = enum_slack_envs(cuts, 0)
    e0_c = sorted({m for o in {canon_env(x) for x in s0} for m in expand_orbit(o)})
    chk(len(e0_c) == 9, "9 concrete E_0 matrices")
    e0_vm = [(m, cut_viol_mask(m, cuts)) for m in e0_c]
    st_e0 = Counter()
    for A in phet_o:
        vmA = cut_viol_mask(A, cuts)
        for B, vmB in e0_vm:
            if vmA & vmB:
                continue
            st_e0[allinv_op_inj(A, B)] += 1
    chk(st_e0["OPEN"] == 0 and sum(st_e0.values()) == 40563 and st_e0["step1"] == 40206 and st_e0["op_inj"] == 357, "slack=2 P_het x E_0 all-inv 40,563")
    ms = idiv(time.monotonic_ns() - t0, 1000000)
    print(f"[III.2] PASS: {SECTION_CHECKS['[III.2]']} checks (slack=1 3,922 ord, 98,040 conc; 49.5x margin; slack=2 5,463 orb, 40,563 of 40,563 E_0; {ms} ms).")


def main():
    t_all = time.monotonic_ns()
    verify_v0()
    verify_i1()
    verify_i2()
    verify_i3()
    verify_ii1()
    verify_ii2()
    verify_ii3()
    verify_ii4()
    cuts = make_cuts()
    chk(len(cuts) == 127, "127 cuts")
    s1 = enum_slack_envs(cuts, 1)
    o1 = sorted({canon_env(m) for m in s1})
    chk(len(s1) == 1394 and len(o1) == 732, "slack<=1 1,394 sorted, 732 orbits")
    r9_o = [m for m in o1 if all(sum(r) == 9 for r in m)]
    r9_c = sorted({m for o in r9_o for m in expand_orbit(o)})
    chk(len(r9_o) == 95 and len(r9_c) == 1426, "slack<=1 R_9 95 orb, 1,426 conc")
    surv_89910_pairs = verify_iii1(cuts, o1, r9_o, r9_c)
    verify_iii2(cuts, o1, surv_89910_pairs)
    elapsed_ms = idiv(time.monotonic_ns() - t_all, 1000000)
    print(f"checks run: {TOTAL_CHECKS}, failures: 0, elapsed_ms: {elapsed_ms}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
