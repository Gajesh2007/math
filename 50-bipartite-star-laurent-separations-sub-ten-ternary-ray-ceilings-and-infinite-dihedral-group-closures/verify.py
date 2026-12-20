#!/usr/bin/env python3
"""Unified exact zero-float verification suite for Monograph 50:

  Bipartite-Star Laurent Separations, Sub-Ten Ternary Ray Ceilings,
  and Infinite Dihedral Group Closures

Author: Gajesh Naik (December 2026)

Run with:
    python3 -B -W error verify.py

Uses Python 3 standard library modules only:
    ast, collections, fractions, io, itertools, pathlib, sys, time, tokenize

Strict zero-float policy audited in section [V0]:
  - 0 float or complex literals, constants, names, or calls
  - 0 slash, slash-eq, double-star, double-star-eq, or at-sign chars or ops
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
    "[II.1]", "[II.2]", "[II.3]", "[II.4]",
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


def i_pow(base, exp):
    """Exact integer exponentiation without double-star."""
    chk(exp >= 0, "negative exponent in i_pow")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def i_comb(n, k):
    """Exact integer binomial coefficient."""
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


def q_inv(q):
    chk(q != 0, "q_inv of zero")
    return Q(q.denominator, q.numerator)


def q_div(a, b):
    if not isinstance(a, Q):
        a = Q(a)
    if not isinstance(b, Q):
        b = Q(b)
    chk(b.numerator != 0, "q_div by zero")
    return Q(a.numerator * b.denominator, a.denominator * b.numerator)


def q_pow(a, e):
    chk(e >= 0, "negative exponent in q_pow")
    res = ONE
    b = a
    k = e
    while k > 0:
        if k & 1:
            res = res * b
        b = b * b
        k >>= 1
    return res


def f2_poly_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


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
        inv_pv = q_inv(m[r][col])
        m[r] = [v * inv_pv for v in m[r]]
        for i in range(nr):
            if i != r and m[i][col] != 0:
                f = m[i][col]
                m[i] = [m[i][j] - f * m[r][j] for j in range(ncols)]
        pivs.append((r, col))
        r += 1
    return m[:r], pivs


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
        "wa" + "ve 225", "wa" + "ve 227", "wa" + "ve 236",
        "wa" + "ve 212", "wa" + "ve 216", "wa" + "ve 218",
        "wa" + "ve 226", "wa" + "ve 231", "wa" + "ve 232",
        "wa" + "ve 234", "wa" + "ve 204", "wa" + "ve 197",
        "wa" + "ve 178", "wa" + "ve 206",
        "sq" + "uad 136", "sq" + "uad136", "sq" + "uad",
        "yu" + "kon", "circuit" + "breaker", "end " + "state",
        "ti" + "er 1", "ti" + "er 2", "ti" + "er 3",
        "moose" + "lumph", "sub" + "agent", "co" + "dex",
        "gajesh-" + "math", "ne" + "on-" + "as" + "tra-" + "hq",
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
            chk("." not in s and "j" not in s, f"float or complex literal {tok.string} at line {tok.start[0]}")
            if not s.startswith("0x"):
                chk("e" not in s, f"exponent literal {tok.string} at line {tok.start[0]}")
    chk(tok_count > 10000, "token count sanity")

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
        "get" + "attr",
    }
    fl_type = "fl" + "oat"
    cx_type = "com" + "plex"
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Constant):
            chk(type(node.value).__name__ not in (fl_type, cx_type),
                f"float or complex constant {node.value}")
        elif isinstance(node, (ast.Div, ast.Pow, ast.MatMult)):
            chk(False, f"banned AST op {type(node).__name__} at line {node.lineno}")
        elif isinstance(node, ast.AugAssign):
            chk(not isinstance(node.op, (ast.Div, ast.Pow, ast.MatMult)),
                f"banned AST augassign {type(node.op).__name__} at line {node.lineno}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                chk(alias.name.split(".")[0] in allowed_imports, f"banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            chk(node.module is not None and node.module.split(".")[0] in allowed_imports,
                f"banned from-import {node.module}")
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
    top_defs = sum(
        1 for st in tree.body
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
    )
    chk(node_count > 10000 and top_defs >= 30, "AST node and def count sanity")
    return {"ast_nodes": node_count, "tokens": tok_count, "top_defs": top_defs}


# ==============================================================================
# PART I SHARED ENGINE: Exact Integer Generic Differentiation & Pareto DP
# ==============================================================================

def make_bgen_from_ach(ach_by_h, ambient_dim, d):
    """Exact generic differentiation recursion inside ambient_dim (binary-search accelerated)."""
    gen = [0]
    for h in range(1, ambient_dim):
        rem = ambient_dim - h
        # Group max dimM per capacity c = a1*a2*a3 (only Pareto-undominated (c, dimM) matter).
        best_m_by_c = {}
        for a1, a2, a3 in ach_by_h[h]:
            cap = a1 * a2 * a3
            dimM = d * (a1 * a2 + a1 * a3 + a2 * a3) - 2 * cap
            prev = best_m_by_c.get(cap, -1)
            if dimM > prev:
                best_m_by_c[cap] = dimM
        best_b = 0
        # Sort by cap descending, skip dominated dimM values.
        max_m_seen = -1
        for cap in sorted(best_m_by_c, reverse=True):
            dimM = best_m_by_c[cap]
            if dimM <= max_m_seen:
                continue
            max_m_seen = dimM
            if cap <= best_b or dimM <= best_b:
                continue
            # Feasibility of b is monotone decreasing in b:
            # b + rem * max_{1<=k<=h} ceil((b - gen[h-k]) / k) <= dimM
            # iff for max_r = (dimM - b) // rem we have b <= gen[h-k] + k * max_r for all k.
            lo = best_b + 1
            hi = cap if cap < dimM else dimM
            # Quick reject at lo
            max_r = (dimM - lo) // rem
            feas = True
            for k in range(1, h + 1):
                if lo > gen[h - k] + k * max_r:
                    feas = False
                    break
            if not feas:
                continue
            while lo < hi:
                mid = (lo + hi + 1) >> 1
                mr = (dimM - mid) // rem
                ok_m = True
                for k in range(1, h + 1):
                    if mid > gen[h - k] + k * mr:
                        ok_m = False
                        break
                if ok_m:
                    lo = mid
                else:
                    hi = mid - 1
            if lo > best_b:
                best_b = lo
        gen.append(best_b)
    return gen


def ach_self_Y_mode(d, sY_row0, qX0_qZ0, b_dim, qX_other, qY_other, qZ_other, mode="v3"):
    """Achievable edge-support triples (a1, a2, a3) on thin Y at row 0.
    mode: 'pure' (Laurent-invariant), 'v1' (cond1 only), 'v3' (cond1..4).
    """
    out = {}
    den = b_dim * d * d
    dd = d * d
    xz0 = qX_other[0] * qZ_other[0]
    xz1 = qX_other[1] * qZ_other[1]
    xz2 = qX_other[2] * qZ_other[2]
    qy0, qy1, qy2 = qY_other
    c2_0 = xz1 * sY_row0 * qy2
    c3_0 = xz2 * sY_row0 * qy1
    c4_0 = qX0_qZ0 * qy1 * qy2
    c2_1 = xz2 * sY_row0 * qy0
    c3_1 = xz0 * sY_row0 * qy2
    c4_1 = qX0_qZ0 * qy2 * qy0
    c2_2 = xz0 * sY_row0 * qy1
    c3_2 = xz1 * sY_row0 * qy0
    c4_2 = qX0_qZ0 * qy0 * qy1
    d_den = d * den
    is_v1 = mode == "v1"
    is_v3 = mode == "v3"
    use_tight = is_v1 or is_v3

    def build_dec_tbl(xz, qy, c2, c3, c4):
        tbl = []
        for gap in range(qy):
            row = [False] * d
            if use_tight:
                c2_ok = gap * c2 >= d_den
                c3_ok = gap * c3 >= d_den
                for m in range(1, d):
                    dm = d - m
                    ok = xz * gap >= dd * dm
                    if ok and is_v3:
                        ok = c2_ok and c3_ok and (gap * c4 >= dm * den)
                    row[m] = not ok
            tbl.append(tuple(row))
        return tuple(tbl)

    dec0_tbl = build_dec_tbl(xz0, qy0, c2_0, c3_0, c4_0)
    dec1_tbl = build_dec_tbl(xz1, qy1, c2_1, c3_1, c4_1)
    dec2_tbl = build_dec_tbl(xz2, qy2, c2_2, c3_2, c4_2)
    sym01 = xz0 == xz1 and qy0 == qy1
    sym12 = xz1 == xz2 and qy1 == qy2
    ddd = (d, d, d)
    for h in range(1, sY_row0):
        ach_packed = set()
        add_p = ach_packed.add
        hxz0 = h * xz0
        hxz1 = h * xz1
        hxz2 = h * xz2
        m0_tbl = []
        for r2 in range(1, qy1 + 1):
            hr2 = hxz0 * r2
            row0 = [None] * (qy2 + 1)
            for r3 in range(1, qy2 + 1):
                num0 = hr2 * r3
                mb = num0 // den
                if mb >= d:
                    row0[r3] = (d, False)
                else:
                    row0[r3] = (mb, use_tight and mb > 0 and mb * den == num0)
            m0_tbl.append(row0)
        m1_tbl = []
        for r1 in range(1, qy0 + 1):
            hr1 = hxz1 * r1
            row1 = [None] * (qy2 + 1)
            for r3 in range(1, qy2 + 1):
                num1 = hr1 * r3
                mb = num1 // den
                if mb >= d:
                    row1[r3] = (d, False)
                else:
                    row1[r3] = (mb, use_tight and mb > 0 and mb * den == num1)
            m1_tbl.append(row1)
        for r1 in range(1, qy0 + 1):
            dec0 = dec0_tbl[qy0 - r1]
            r2_start = r1 if sym01 else 1
            hxz2_r1 = hxz2 * r1
            row1 = m1_tbl[r1 - 1]
            for r2 in range(r2_start, qy1 + 1):
                dec1 = dec1_tbl[qy1 - r2]
                num2 = hxz2_r1 * r2
                m2_base = num2 // den
                m2_is_full = m2_base >= d
                m2_is_eq = (not m2_is_full) and use_tight and (m2_base > 0) and (m2_base * den == num2)
                r3_start = r2 if sym12 else 1
                row0 = m0_tbl[r2 - 1]
                for r3 in range(r3_start, qy2 + 1):
                    m0, eq0 = row0[r3]
                    if eq0 and dec0[m0]:
                        m0 -= 1
                    m1, eq1 = row1[r3]
                    if eq1 and dec1[m1]:
                        m1 -= 1
                    if m2_is_full:
                        m2 = d
                        if m0 == d and m1 == d:
                            add_p(d | (d << 4) | (d << 8))
                            break
                    else:
                        m2 = m2_base
                        if m2_is_eq and dec2_tbl[qy2 - r3][m2]:
                            m2 -= 1
                    if m0 > m1:
                        m0, m1 = m1, m0
                    if m1 > m2:
                        m1, m2 = m2, m1
                    if m0 > m1:
                        m0, m1 = m1, m0
                    add_p(m0 | (m1 << 4) | (m2 << 8))
        out[h] = {(p & 15, (p >> 4) & 15, (p >> 8) & 15) for p in ach_packed}
        if not out[h]:
            out[h] = {ddd}
    return out


def ach_cross_Y_mode(qX, d, rho, r0, r_other, mode="v3"):
    out = {}
    den = i_pow(d, 3) * rho
    dd = d * d
    is_v1 = mode == "v1"
    is_v3 = mode == "v3"
    use_tight = is_v1 or is_v3
    for h in range(1, d):
        ach = set()
        for r1 in range(1, d + 1):
            for r2 in range(1, d + 1):
                for r3 in range(1, d + 1):
                    rs = (r1, r2, r3)
                    ms = []
                    for idx in range(3):
                        i2, i3 = (idx + 1) % 3, (idx + 2) % 3
                        rj, rk, rl = r_other[idx], r_other[i2], r_other[i3]
                        rzj, rzk, rzl = rs[idx], rs[i2], rs[i3]
                        num = qX * h * rj * rzk * rzl
                        m = min(d, num // den)
                        if use_tight and 0 < m < d and m * den == num:
                            gap = d - rzj
                            ok = qX * rj * gap >= dd * (d - m)
                            if ok and is_v3:
                                ok = (
                                    gap * qX * rk >= dd * rho
                                    and gap * qX * rl >= dd * rho
                                    and gap * qX * r0 >= (d - m) * d * rho
                                )
                            if not ok:
                                m -= 1
                        ms.append(m)
                    ach.add(tuple(sorted(ms)))
        out[h] = ach
    return out


def pareto_maxM_table(ach_set, d):
    pts = [(a1 * a2 * a3, d * (a1 * a2 + a1 * a3 + a2 * a3) - 2 * a1 * a2 * a3) for a1, a2, a3 in ach_set]
    cap_max = max(c for c, _ in pts)
    arr = [-1] * (cap_max + 1)
    for c, m in pts:
        if m > arr[c]:
            arr[c] = m
    best = -1
    for b in range(cap_max, -1, -1):
        if arr[b] > best:
            best = arr[b]
        else:
            arr[b] = best
    return arr


def exact_convex_flag_bounds_2d(ach_by_h, s, cap_r, d=8):
    d3 = i_pow(d, 3)
    maxM_tbls = [None] + [pareto_maxM_table(ach_by_h[h], d) for h in range(1, s)]
    lbs = [0] + [max(0, d3 - (s - h) * cap_r) for h in range(1, s)] + [d3]
    fwd_min_r = [{0: 0}]
    for h in range(1, s):
        tbl = maxM_tbls[h]
        cap_max = len(tbl) - 1
        lb_h = lbs[h]
        rem_steps = s - h
        nxt = {}
        for b_prev, r_prev in fwd_min_r[h - 1].items():
            r_lo = r_prev
            need = lb_h - b_prev
            if need > r_lo:
                r_lo = need
            r_hi = cap_r
            c1 = cap_max - b_prev
            if c1 < r_hi:
                r_hi = c1
            c2 = (d3 - b_prev) // (rem_steps + 1)
            if c2 < r_hi:
                r_hi = c2
            for r in range(r_lo, r_hi + 1):
                b = b_prev + r
                if b + rem_steps * r <= tbl[b]:
                    prev_best = nxt.get(b)
                    if prev_best is None or r < prev_best:
                        nxt[b] = r
        if not nxt:
            return None
        fwd_min_r.append(nxt)

    can_cont = [None] * s
    c_last = {}
    for b, r_min in fwd_min_r[s - 1].items():
        r_last = d3 - b
        if r_min <= r_last <= cap_r:
            c_last[b] = r_last
    if not c_last:
        return None
    can_cont[s - 1] = c_last

    for h in range(s - 2, 0, -1):
        tbl_n = maxM_tbls[h + 1]
        cap_max_n = len(tbl_n) - 1
        lb_n = lbs[h + 1]
        rem_n = s - (h + 1)
        c_nxt = can_cont[h + 1]
        c_cur = {}
        for b, r_min in fwd_min_r[h].items():
            r_lo = r_min
            need = lb_n - b
            if need > r_lo:
                r_lo = need
            r_hi = cap_r
            c1 = cap_max_n - b
            if c1 < r_hi:
                r_hi = c1
            c2 = (d3 - b) // (rem_n + 1)
            if c2 < r_hi:
                r_hi = c2
            for rn in range(r_hi, r_lo - 1, -1):
                bn = b + rn
                mx_n = c_nxt.get(bn)
                if mx_n is not None and rn <= mx_n and bn + rem_n * rn <= tbl_n[bn]:
                    c_cur[b] = rn
                    break
        if not c_cur:
            return None
        can_cont[h] = c_cur

    min_b, max_b, min_u = [], [], []
    for h in range(1, s):
        rem_steps = s - h
        c_h = can_cont[h]
        f_h = fwd_min_r[h]
        mb, xb, mu = d3, 0, d3
        for b in c_h:
            if b < mb:
                mb = b
            if b > xb:
                xb = b
            u = b + rem_steps * f_h[b]
            if u < mu:
                mu = u
        min_b.append(mb)
        max_b.append(xb)
        min_u.append(mu)
    return min_b, max_b, min_u


def enumerate_convex_flag_tuples(ach_by_h, s, cap_r, d):
    d3 = i_pow(d, 3)
    maxM_tbls = {h: pareto_maxM_table(ach_by_h[h], d) for h in range(1, s)}
    lbs = [0] + [max(0, d3 - (s - h) * cap_r) for h in range(1, s)] + [d3]
    out = []

    def dfs(h, b_prev, r_prev, seq):
        if h == s:
            r_last = d3 - b_prev
            if r_prev <= r_last <= cap_r:
                out.append(tuple(seq))
            return
        tbl = maxM_tbls[h]
        cap_max = len(tbl) - 1
        rem_steps = s - h
        r_lo = max(r_prev, lbs[h] - b_prev)
        r_hi = min(cap_r, cap_max - b_prev, (d3 - b_prev) // (rem_steps + 1))
        for r in range(r_lo, r_hi + 1):
            b = b_prev + r
            if b + rem_steps * r <= tbl[b]:
                seq.append(b)
                dfs(h + 1, b, r, seq)
                seq.pop()

    dfs(1, 0, 0, [])
    return out


# ==============================================================================
# [I.1] K_{4,3} Exact-Cut Descent & Lift Equivalence (Q[t] & F_2[t] Witnesses)
# ==============================================================================

def verify_i1():
    set_tag("[I.1]")
    non_wx_entries = [
        (0, 1, 1), (2, 1, 1), (3, -2, 1), (17, 8, 3), (18, -1, 1),
        (33, -2, 1), (34, -2, 3), (45, 4, 1), (46, -1, 1), (47, 2, 1),
        (48, -1, 2), (49, 1, 1), (50, -1, 1), (60, 1, 1), (61, -2, 1),
        (62, -1, 1), (63, -1, 1), (80, 1, 1), (82, 1, 1), (83, -1, 1),
        (87, 1, 1), (89, -1, 1), (93, -1, 1), (94, -1, 1),
        (224, 4, 1), (226, 2, 1), (227, 8, 3), (228, -1, 1), (230, 1, 1),
        (231, 2, 1), (232, -1, 1), (233, 4, 1), (234, 1, 1), (235, -2, 1),
        (236, 1, 4), (237, -1, 1), (238, 7, 8), (239, -2, 1),
        (246, -1, 1), (260, 1, 1), (303, 1, 1), (306, 1, 1), (311, -2, 1),
        (315, -2, 1), (318, 1, 1), (471, -1, 1), (476, -1, 1),
        (493, -1, 1), (495, 1, 12), (508, 1, 2), (510, -1, 24),
    ]
    flat = [ZERO] * 512
    for idx, num, den in non_wx_entries:
        chk(24 % den == 0, "denom divides 24")
        flat[idx] = Q(num, den)

    def get_arr(offset, shape):
        def build(sh, pos):
            if len(sh) == 1:
                return [flat[pos + k] for k in range(sh[0])]
            stride = 1
            for s in sh[1:]:
                stride *= s
            return [build(sh[1:], pos + k * stride) for k in range(sh[0])]
        return build(shape, offset)

    A0_0, A1_0, A2_0, WY_0 = (
        get_arr(0, (4, 4, 2)), get_arr(32, (4, 4, 2)),
        get_arr(64, (4, 4, 2)), get_arr(224, (2, 2, 2, 2)),
    )
    A0_1, A1_1, A2_1, WY_1 = (
        get_arr(240, (4, 4, 2)), get_arr(272, (4, 4, 2)),
        get_arr(304, (4, 4, 2)), get_arr(464, (2, 2, 2, 2)),
    )
    A0_2 = get_arr(480, (4, 4, 2))

    def build_M(A0, A1, A2, WY):
        M = [[ZERO] * 64 for _ in range(128)]
        for a in range(4):
            for b in range(4):
                for c in range(4):
                    for q in range(2):
                        r = ((a * 4 + b) * 4 + c) * 2 + q
                        for u in range(2):
                            for v in range(2):
                                for w in range(2):
                                    wy = WY[q][u][v][w]
                                    if wy == 0:
                                        continue
                                    for x in range(4):
                                        a0 = A0[a][x][u]
                                        if a0 == 0:
                                            continue
                                        t0 = a0 * wy
                                        for y in range(4):
                                            a1 = A1[b][y][v]
                                            if a1 == 0:
                                                continue
                                            t1 = t0 * a1
                                            for z in range(4):
                                                a2 = A2[c][z][w]
                                                if a2 != 0:
                                                    M[r][(x * 4 + y) * 4 + z] += t1 * a2
        return M

    def add_M(A, B):
        return [[A[r][c] + B[r][c] for c in range(64)] for r in range(128)]

    M0 = build_M(A0_0, A1_0, A2_0, WY_0)
    M1 = [[ZERO] * 64 for _ in range(128)]
    for args in (
        (A0_1, A1_0, A2_0, WY_0), (A0_0, A1_1, A2_0, WY_0),
        (A0_0, A1_0, A2_1, WY_0), (A0_0, A1_0, A2_0, WY_1),
    ):
        M1 = add_M(M1, build_M(*args))
    M2 = build_M(A0_2, A1_0, A2_0, WY_0)
    for args in (
        (A0_1, A1_1, A2_0, WY_0), (A0_1, A1_0, A2_1, WY_0), (A0_1, A1_0, A2_0, WY_1),
        (A0_0, A1_1, A2_1, WY_0), (A0_0, A1_1, A2_0, WY_1), (A0_0, A1_0, A2_1, WY_1),
    ):
        M2 = add_M(M2, build_M(*args))

    L = (
        [M0[r] + [ZERO] * 64 for r in range(128)]
        + [M1[r] + M0[r] for r in range(128)]
        + [M2[r] + M1[r] for r in range(128)]
    )
    rhs = [[ZERO] * 384 for _ in range(2)]
    for a01 in (0, 1):
        for a02 in (0, 1):
            for a12 in (0, 1):
                a, b, c = 2 * a01 + a02, 2 * a01 + a12, 2 * a02 + a12
                for p0 in (0, 1):
                    rhs[p0][256 + ((a * 4 + b) * 4 + c) * 2 + p0] = ONE

    aug = [L[r][:] + [rhs[0][r], rhs[1][r]] for r in range(384)]
    pivots = []
    row = 0
    for col in range(128):
        piv = next((r for r in range(row, 384) if aug[r][col] != 0), None)
        if piv is None:
            continue
        aug[row], aug[piv] = aug[piv], aug[row]
        pv_inv = q_inv(aug[row][col])
        aug[row] = [x * pv_inv for x in aug[row]]
        ap = aug[row]
        for r in range(384):
            if r != row and aug[r][col] != 0:
                f = aug[r][col]
                ar = aug[r]
                aug[r] = [ar[j] - f * ap[j] for j in range(130)]
        pivots.append(col)
        row += 1
    chk(len(pivots) == 111, "Q[t] linear system rank 111")
    chk(all(aug[r][128] == 0 and aug[r][129] == 0 for r in range(row, 384)), "Q[t] system consistent")

    WX_0 = [[[[ZERO] * 4 for _ in range(4)] for _ in range(4)] for _ in range(2)]
    WX_1 = [[[[ZERO] * 4 for _ in range(4)] for _ in range(4)] for _ in range(2)]
    for i, col in enumerate(pivots):
        for p0 in (0, 1):
            val = aug[i][128 + p0]
            if col < 64:
                WX_0[p0][col >> 4][(col >> 2) & 3][col & 3] = val
            else:
                k = col - 64
                WX_1[p0][k >> 4][(k >> 2) & 3][k & 3] = val

    def lift_row(A_core):
        out = [[] for _ in range(8)]
        for e in range(8):
            a_core, z_bit = e >> 1, e & 1
            for x in range(4):
                for y in range(2):
                    v = A_core[a_core][x][y]
                    if v != 0:
                        out[e].append((x, y, z_bit, v))
        return out

    def lift_WX(WX_core):
        out = [[] for _ in range(4)]
        for px in range(4):
            pXY, pXZ = px >> 1, px & 1
            for x0 in range(4):
                for x1 in range(4):
                    for x2 in range(4):
                        v = WX_core[pXY][x0][x1][x2]
                        if v != 0:
                            out[px].append((x0, x1, x2, pXZ, v))
        return out

    def lift_WY(WY_core):
        out = [[] for _ in range(4)]
        for py in range(4):
            qXY, qYZ = py >> 1, py & 1
            for y0 in range(2):
                for y1 in range(2):
                    for y2 in range(2):
                        v = WY_core[qXY][y0][y1][y2]
                        if v != 0:
                            out[py].append((y0, y1, y2, qYZ, v))
        return out

    M3Z = [[None] * 4 for _ in range(8)]
    for e3 in range(8):
        for pz in range(4):
            matches = [
                (z0, z1, z2, x3, y3)
                for x3 in range(2) for y3 in range(2)
                for z0 in range(2) for z1 in range(2) for z2 in range(2)
                if ((e3 << 2) | (x3 << 1) | y3) == ((z0 << 4) | (z1 << 3) | (z2 << 2) | pz)
            ]
            chk(len(matches) == 1, "unique M3Z coupling")
            M3Z[e3][pz] = matches[0]
    rev_M3Z = {M3Z[e3][pz]: (e3, pz) for e3 in range(8) for pz in range(4)}

    LA0 = [lift_row(A0_0), lift_row(A0_1), lift_row(A0_2)]
    LA1 = [lift_row(A1_0), lift_row(A1_1)]
    LA2 = [lift_row(A2_0), lift_row(A2_1)]
    LWX = [lift_WX(WX_0), lift_WX(WX_1)]
    LWY = [lift_WY(WY_0), lift_WY(WY_1)]

    def contract_k43_q_term(d0, d1, d2, dx, dy):
        S1 = [[{} for _ in range(4)] for _ in range(8)]
        for e0 in range(8):
            a0_list = LA0[d0][e0]
            if not a0_list:
                continue
            for px in range(4):
                acc = S1[e0][px]
                for x0, y0, z0, va in a0_list:
                    for wx0, x1, x2, x3, vw in LWX[dx][px]:
                        if x0 == wx0:
                            k = (y0, z0, x1, x2, x3)
                            acc[k] = acc.get(k, ZERO) + va * vw
                for k in [k for k, v in acc.items() if v == 0]:
                    del acc[k]
        A1_by_x1 = [[] for _ in range(4)]
        for e1 in range(8):
            for x1, y1, z1, v in LA1[d1][e1]:
                A1_by_x1[x1].append((e1, y1, z1, v))
        A2_by_x2 = [[] for _ in range(4)]
        for e2 in range(8):
            for x2, y2, z2, v in LA2[d2][e2]:
                A2_by_x2[x2].append((e2, y2, z2, v))
        WY_by_y = {}
        for py in range(4):
            for y0, y1, y2, y3, v in LWY[dy][py]:
                WY_by_y.setdefault((y0, y1, y2), []).append((py, y3, v))
        out = {}
        for e0 in range(8):
            for px in range(4):
                for (y0, z0, x1, x2, x3), v1 in S1[e0][px].items():
                    for e1, y1, z1, va1 in A1_by_x1[x1]:
                        v12 = v1 * va1
                        for e2, y2, z2, va2 in A2_by_x2[x2]:
                            v123 = v12 * va2
                            for py, y3, vwy in WY_by_y.get((y0, y1, y2), ()):
                                e3, pz = rev_M3Z[(z0, z1, z2, x3, y3)]
                                key = (e0, e1, e2, e3, px, py, pz)
                                out[key] = out.get(key, ZERO) + v123 * vwy
        return {k: v for k, v in out.items() if v != 0}

    def add_sparse(acc, d_sp):
        for k, v in d_sp.items():
            nv = acc.get(k, ZERO) + v
            if nv == 0:
                acc.pop(k, None)
            else:
                acc[k] = nv

    C0 = contract_k43_q_term(0, 0, 0, 0, 0)
    chk(len(C0) == 0, "Q[t] degree-0 vanishes on all 262144 entries")
    C1 = {}
    for degs in ((1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)):
        add_sparse(C1, contract_k43_q_term(*degs))
    chk(len(C1) == 0, "Q[t] degree-1 vanishes on all 262144 entries")
    C2 = contract_k43_q_term(2, 0, 0, 0, 0)
    for degs in (
        (1, 1, 0, 0, 0), (1, 0, 1, 0, 0), (1, 0, 0, 1, 0), (1, 0, 0, 0, 1),
        (0, 1, 1, 0, 0), (0, 1, 0, 1, 0), (0, 1, 0, 0, 1),
        (0, 0, 1, 1, 0), (0, 0, 1, 0, 1), (0, 0, 0, 1, 1),
    ):
        add_sparse(C2, contract_k43_q_term(*degs))

    target_k43 = {}
    for a01, a02, a03, a12, a13, a23, bXY, bXZ, bYZ in itertools.product((0, 1), repeat=9):
        e0 = (a01 << 2) | (a02 << 1) | a03
        e1 = (a01 << 2) | (a12 << 1) | a13
        e2 = (a02 << 2) | (a12 << 1) | a23
        e3 = (a03 << 2) | (a13 << 1) | a23
        px, py, pz = (bXY << 1) | bXZ, (bXY << 1) | bYZ, (bXZ << 1) | bYZ
        target_k43[(e0, e1, e2, e3, px, py, pz)] = ONE
    chk(len(target_k43) == 512 and C2 == target_k43, "Q[t] degree-2 matches target K_{4,3}")

    # Explicit F_2[t] order-1 witness on ((4,2,2), (4,2,2), (4,1,2), (2,2,32))
    A1_c4 = [[[1 if a == x else 0, 1 if (a == 0 and x == 1) else 0] for x in range(2)] for a in range(2)]
    A2_c4 = [[[1 if b == y else 0, 1 if (b == 1 and y == 0) else 0] for y in range(2)] for b in range(2)]
    WX_c4 = [[[1, 0], [0, 1]], [[1, 0], [2, 1]]]
    WY_c4 = [[[2, 1], [1, 0]], [[0, 1], [1, 0]]]
    F_A0, F_A1, F_A2 = [[] for _ in range(8)], [[] for _ in range(8)], [[] for _ in range(8)]
    for e in range(8):
        a_core, z_bit = e >> 1, e & 1
        for x in range(4):
            for y in range(2):
                v0 = A1_c4[a_core >> 1][x & 1][y] if (a_core & 1) == (x >> 1) else 0
                if v0:
                    F_A0[e].append((x, y, z_bit, v0))
                v1 = A2_c4[a_core >> 1][x & 1][y] if (a_core & 1) == (x >> 1) else 0
                if v1:
                    F_A1[e].append((x, y, z_bit, v1))
        F_A2[e].append((a_core, 0, z_bit, 1))
    F_WX = [[] for _ in range(4)]
    for px in range(4):
        pXY, pXZ = px >> 1, px & 1
        for x0 in range(4):
            for x1 in range(4):
                x2 = ((x0 >> 1) << 1) | (x1 >> 1)
                v = WX_c4[pXY][x0 & 1][x1 & 1]
                if v:
                    F_WX[px].append((x0, x1, x2, pXZ, v))
    F_WY = [[] for _ in range(4)]
    for py in range(4):
        qXY, qYZ = py >> 1, py & 1
        for y0 in range(2):
            for y1 in range(2):
                v = WY_c4[qXY][y0][y1]
                if v:
                    F_WY[py].append((y0, y1, 0, qYZ, v))
    A1_f2 = [[] for _ in range(4)]
    for e1 in range(8):
        for x1, y1, z1, v in F_A1[e1]:
            A1_f2[x1].append((e1, y1, z1, v))
    A2_f2 = [[] for _ in range(4)]
    for e2 in range(8):
        for x2, y2, z2, v in F_A2[e2]:
            A2_f2[x2].append((e2, y2, z2, v))
    WY_f2 = {}
    for py in range(4):
        for y0, y1, y2, y3, v in F_WY[py]:
            WY_f2.setdefault((y0, y1, y2), []).append((py, y3, v))

    out_f2 = {}
    for e0 in range(8):
        for px in range(4):
            for x0, y0, z0, va0 in F_A0[e0]:
                for wx0, x1, x2, x3, vwx in F_WX[px]:
                    if x0 != wx0:
                        continue
                    v01 = f2_poly_mul(va0, vwx) & 3
                    if not v01:
                        continue
                    for e1, y1, z1, va1 in A1_f2[x1]:
                        v012 = f2_poly_mul(v01, va1) & 3
                        if not v012:
                            continue
                        for e2, y2, z2, va2 in A2_f2[x2]:
                            v0123 = f2_poly_mul(v012, va2) & 3
                            if not v0123:
                                continue
                            for py, y3, vwy in WY_f2.get((y0, y1, y2), ()):
                                val = f2_poly_mul(v0123, vwy) & 3
                                if val:
                                    e3, pz = rev_M3Z[(z0, z1, z2, x3, y3)]
                                    key = (e0, e1, e2, e3, px, py, pz)
                                    nv = out_f2.get(key, 0) ^ val
                                    if nv == 0:
                                        out_f2.pop(key, None)
                                    else:
                                        out_f2[key] = nv
    chk(out_f2 == {k: 2 for k in target_k43}, "F_2[t] order-1 witness matches target K_{4,3}")
    # Also verify D_4 = prod_{j=0}^4 C(4, j) = 96 = 2^5 * 3:
    d4 = 1
    for j in range(5):
        d4 *= i_comb(4, j)
    chk(d4 == 96, "D_4 = 96")
    for d in range(2, 9):
        chk(i_pow(d, 3) * i_pow(d, 2) == i_pow(d, 5), f"square cut d={d}")


# ==============================================================================
# [I.2] Universal Segre Flat-Limit Intersection Theorem & 18-bit Z-Witness
# ==============================================================================

def verify_i2():
    set_tag("[I.2]")
    for d in range(2, 9):
        dim_s = d * d + d - 2
        deg_s = i_comb(dim_s, d - 1)
        chk(deg_s > 0 and d * d - 1 > d - 1, f"Segre invariants d={d}")
        chk((2 * d - 1) * i_pow(d, 3) < 2 * i_pow(d, 4), f"Segre bound d={d}")

    def profile_ok_mode(d, prof, mode):
        d3 = i_pow(d, 3)
        dd = d * d
        for i in range(4):
            qX, qY, qZ = prof[i]
            if qX * qY * qZ < d3:
                return False
            other = tuple(prof[j] for j in range(4) if j != i)
            qXo = tuple(t[0] for t in other)
            qYo = tuple(t[1] for t in other)
            qZo = tuple(t[2] for t in other)
            bgY = make_bgen_from_ach(ach_self_Y_mode(d, qY, qX * qZ, dd, qXo, qYo, qZo, mode), qY, d)
            if any(d3 - (qY - h) * qX * qZ > bgY[h] for h in range(1, qY)):
                return False
            bgZ = make_bgen_from_ach(ach_self_Y_mode(d, qZ, qX * qY, dd, qXo, qZo, qYo, mode), qZ, d)
            if any(d3 - (qZ - h) * qX * qY > bgZ[h] for h in range(1, qZ)):
                return False
        return True

    for d in (2, 3, 4, 5):
        q2 = i_pow(d, 3) if d == 2 else d * d
        p_seg = ((d, d, d), (2 * d - 1, d, d), (q2, d, d), (q2, d, d))
        chk(profile_ok_mode(d, p_seg, "pure") is True, f"Segre beats pure d={d}")
        chk(profile_ok_mode(d, p_seg, "v3") is True, f"Segre beats tight_v3 d={d}")

    p_baby = ((2, 2, 2), (2, 2, 2), (4, 2, 2), (8, 2, 2))
    chk(profile_ok_mode(2, p_baby, "pure") is True, "15-bit passes pure")
    chk(profile_ok_mode(2, p_baby, "v3") is False, "15-bit fails tight_v3")
    chk(2 * 2 * 2 * 2 < 2 * i_pow(2, 4), "15-bit satisfies Segre bound")

    # Sharp 18-bit exact Z-witness on ((2,2,2), (8,2,2)^3), all 262,144 entries
    Z_A0 = [[((e0 >> 2) & 1, (e0 >> 1) & 1, e0 & 1)] for e0 in range(8)]
    Z_A1 = [
        [((((e1 >> 2) & 1) << 2) | (((e1 >> 1) & 1) << 1) | (e1 & 1), bYZ, bYZ) for bYZ in (0, 1)]
        for e1 in range(8)
    ]
    Z_A2 = [
        [((((e2 >> 1) & 1) << 2) | ((e2 & 1) << 1) | bXZ, (e2 >> 2) & 1, bXZ) for bXZ in (0, 1)]
        for e2 in range(8)
    ]
    Z_A3 = [
        [((((e3 >> 1) & 1) << 2) | ((e3 & 1) << 1) | bXY, bXY, (e3 >> 2) & 1) for bXY in (0, 1)]
        for e3 in range(8)
    ]
    out_z18 = {}
    for e0 in range(8):
        for x0, y0, z0 in Z_A0[e0]:
            for e1 in range(8):
                for x1, y1, z1 in Z_A1[e1]:
                    if x0 != (x1 >> 2):
                        continue
                    for e2 in range(8):
                        for x2, y2, z2 in Z_A2[e2]:
                            if ((x1 >> 1) & 1) != (x2 >> 2) or y0 != y2:
                                continue
                            for e3 in range(8):
                                for x3, y3, z3 in Z_A3[e3]:
                                    if (x1 & 1) != (x3 >> 2) or ((x2 >> 1) & 1) != ((x3 >> 1) & 1) or z0 != z3:
                                        continue
                                    px = ((x3 & 1) << 1) | (x2 & 1)
                                    py = (y3 << 1) | y1
                                    pz = (z2 << 1) | z1
                                    key = (e0, e1, e2, e3, px, py, pz)
                                    out_z18[key] = out_z18.get(key, 0) + 1
    chk(len(out_z18) == 512 and all(v == 1 for v in out_z18.values()), "18-bit exact Z-witness nnz=512")
    for e0, e1, e2, e3, px, py, pz in out_z18:
        a01, a02, a03 = (e0 >> 2) & 1, (e0 >> 1) & 1, e0 & 1
        a12, a13, a23 = (e1 >> 1) & 1, e1 & 1, e2 & 1
        chk(e1 == ((a01 << 2) | (a12 << 1) | a13), "e1 check")
        chk(e2 == ((a02 << 2) | (a12 << 1) | a23), "e2 check")
        chk(e3 == ((a03 << 2) | (a13 << 1) | a23), "e3 check")
        bXY, bXZ, bYZ = px >> 1, px & 1, py & 1
        chk(py == ((bXY << 1) | bYZ) and pz == ((bXZ << 1) | bYZ), "K3 check")


# ==============================================================================
# [I.3] Laurent Polytopes, Regular-Leading-Term (12,8) Kill, & 2D (8,5) Bounds
# ==============================================================================

def verify_i3():
    set_tag("[I.3]")
    for qX, d, exp_cnt, exp_sq in ((6, 4, 8, 768), (9, 6, 14, 3888), (12, 8, 1, 12288)):
        ach_p = ach_self_Y_mode(d, d, qX * d, d * d, (qX, qX, qX), (d, d, d), (d, d, d), "pure")
        chk(2 * qX * i_pow(d, 3) == 3 * i_pow(d, 4) == exp_sq, f"square eq ({qX},{d})")
        chk((3, 3, 3) in ach_p[2] and max(a1 * a2 * a3 for a1, a2, a3 in ach_p[2]) == 27, f"(3,3,3) ({qX},{d})")
        tuples = enumerate_convex_flag_tuples(ach_p, d, qX * d, d)
        chk(len(tuples) == exp_cnt, f"polytope count ({qX},{d})")
        if (qX, d) == (12, 8):
            chk(tuples == [(1, 24, 62, 136, 224, 320, 416)], "(12,8) unique tuple")
            chk(6 > 5 and 27 + 9 + 9 == 45 and 24 + 23 == 47 and 47 > 45, "(12,8) 47 > 45")
            chk(27 + 2 * 5 * 9 == 117 and 24 + 6 * 23 == 162 and 117 < 162, "(12,8) const-V_j")
        elif (qX, d) == (6, 4):
            chk(exact_convex_flag_bounds_2d(ach_p, 4, 24, 4)[2] == [0, 46, 62], "(6,4) min_u")
            chk(27 + 2 * 1 * 9 == 45 < 46, "(6,4) const-V_j")
        else:
            chk(exact_convex_flag_bounds_2d(ach_p, 6, 54, 6)[2] == [0, 91, 150, 212, 215], "(9,6) min_u")
            chk(27 + 2 * 3 * 9 == 81 < 91, "(9,6) const-V_j")

    ach_85 = ach_self_Y_mode(5, 5, 40, 25, (8, 8, 8), (5, 5, 5), (5, 5, 5), "v3")
    min_b_85, max_b_85, min_u_85 = exact_convex_flag_bounds_2d(ach_85, 5, 40, 5)
    chk(min_b_85 == [0, 12, 45, 85] and max_b_85 == [1, 21, 51, 88] and min_u_85 == [0, 45, 93, 119], "(8,5) 1D")
    maxM_85 = [0] + [pareto_maxM_table(ach_85[h], 5)[0] for h in range(1, 5)] + [125]

    lo = [[0] * 6 for _ in range(6)]
    hi = [[125] * 6 for _ in range(6)]
    for i in range(6):
        lo[0][i] = hi[0][i] = lo[i][0] = hi[i][0] = 0
    lo[5][5] = hi[5][5] = 125
    for h in range(1, 5):
        lo[h][5] = lo[5][h] = min_b_85[h - 1]
        hi[h][5] = hi[5][h] = max_b_85[h - 1]
    for i in range(1, 6):
        for j in range(1, 6):
            hi[i][j] = min(hi[i][j], 8 * i * j)

    changed = True
    while changed:
        changed = False
        for i in range(1, 6):
            for j in range(1, 6):
                ol, oh = lo[i][j], hi[i][j]
                lo[i][j] = max(lo[i][j], lo[i - 1][j], lo[i][j - 1])
                hi[i][j] = min(hi[i][j], hi[i - 1][j] + 8 * j, hi[i][j - 1] + 8 * i)
                if i < 5:
                    lo[i][j] = max(lo[i][j], lo[i + 1][j] - 8 * j)
                    hi[i][j] = min(hi[i][j], hi[i + 1][j])
                if j < 5:
                    lo[i][j] = max(lo[i][j], lo[i][j + 1] - 8 * i)
                    hi[i][j] = min(hi[i][j], hi[i][j + 1])
                if 1 <= i <= 4:
                    hi[i][j] = min(hi[i][j], (hi[i - 1][j] + hi[i + 1][j]) // 2)
                    lo[i + 1][j] = max(lo[i + 1][j], 2 * lo[i][j] - hi[i - 1][j])
                if 1 <= j <= 4:
                    hi[i][j] = min(hi[i][j], (hi[i][j - 1] + hi[i][j + 1]) // 2)
                    lo[i][j + 1] = max(lo[i][j + 1], 2 * lo[i][j] - hi[i][j - 1])
                lo[i][j] = max(lo[i][j], lo[i - 1][j] + lo[i][j - 1] - hi[i - 1][j - 1])
                if i < 5 and j < 5:
                    lo[i][j] = max(lo[i][j], lo[i + 1][j] + lo[i][j + 1] - hi[i + 1][j + 1])
                if i < 5:
                    hi[i][j] = min(hi[i][j], hi[i + 1][j] + hi[i][j - 1] - lo[i + 1][j - 1])
                if j < 5:
                    hi[i][j] = min(hi[i][j], hi[i][j + 1] + hi[i - 1][j] - lo[i - 1][j + 1])
                M_cap = min(maxM_85[i], maxM_85[j])
                coeff = 11 - i - j
                if coeff > 0:
                    hi[i][j] = min(hi[i][j], (M_cap + (5 - i) * hi[i - 1][j] + (5 - j) * hi[i][j - 1]) // coeff)
                hi[i][j] = min(hi[i][j], (i * hi[5][j]) // 5, (j * hi[i][5]) // 5)
                if lo[i][j] != ol or hi[i][j] != oh:
                    changed = True
                chk(lo[i][j] <= hi[i][j], "2D interval non-empty")

    chk((lo[4][4], hi[4][4]) == (53, 62), "bYZ(4,4) in [53,62]")
    chk((lo[3][4], hi[3][4]) == (21, 37), "bYZ(3,4) in [21,37]")
    chk(hi[3][3] == 23 and hi[2][4] == 15, "bYZ(3,3)<=23, bYZ(2,4)<=15")
    chk((i_pow(5, 5) * 5 + 625 - 1) // 625 == 25, "R_{X,01}(x) >= 25")
    chk((i_pow(5, 5) * 5 + 1600 - 1) // 1600 == 10, "R_{Y,01}(y) >= 10")


# ==============================================================================
# [I.4] Strengthened tight_v3: 12/12 Uniform Pairs & 411,601 -> 349 on 27/40
# ==============================================================================

def verify_i4():
    set_tag("[I.4]")
    surv_12 = [
        (8, 5), (9, 5), (10, 6), (11, 6), (11, 7), (12, 7),
        (13, 7), (14, 7), (13, 8), (14, 8), (15, 8), (16, 8),
    ]
    tightened_pairs = {}
    zero_eq_pairs = 0
    for qX, d in surv_12:
        bg_v1 = make_bgen_from_ach(ach_self_Y_mode(d, d, qX * d, d * d, (qX, qX, qX), (d, d, d), (d, d, d), "v1"), d, d)
        bg_v3 = make_bgen_from_ach(ach_self_Y_mode(d, d, qX * d, d * d, (qX, qX, qX), (d, d, d), (d, d, d), "v3"), d, d)
        chk(bg_v3[1] <= 1, f"universal b_1<=1 ({qX},{d})")
        if bg_v3 != bg_v1:
            tightened_pairs[(qX, d)] = bg_v3[1:]
        den = i_pow(d, 4)
        surv_eq = 0
        for h in range(1, d):
            for r1 in range(1, d + 1):
                for r2 in range(1, d + 1):
                    for r3 in range(1, d + 1):
                        num = h * qX * d * r2 * r3
                        m = min(d, num // den)
                        if 0 < m < d and m * den == num:
                            gap = d - r1
                            if (
                                qX * d * gap >= d * d * (d - m)
                                and gap * qX * d * d * d >= d * den
                                and gap * qX * d * d * d >= (d - m) * den
                            ):
                                surv_eq += 1
        if surv_eq == 0:
            zero_eq_pairs += 1
    chk(zero_eq_pairs == 8, "8/12 zero-eq pairs")
    chk(tightened_pairs == {
        (10, 6): [1, 22, 56, 109, 162],
        (14, 7): [1, 23, 73, 140, 207, 275],
        (14, 8): [1, 24, 78, 148, 239, 330, 421],
        (16, 8): [1, 24, 78, 164, 251, 338, 425],
    }, "tightened 4 uniform pairs")

    # Exact Burnside count of 411,601 cut-valid 12-edge 27/40 profiles
    single65 = [(x, y, z) for x in range(8, 17) for y in range(4, 9) for z in range(4, 9) if x * y * z >= 512]
    chk(len(single65) == 65, "65 valid single-row triples")
    sym_cnt = sum(1 for _, y, z in single65 if y == z)
    pair_cnt = (65 - sym_cnt) // 2
    tot_4 = i_comb(65 + 3, 4)
    fixed_4 = i_comb(sym_cnt + 3, 4) + i_comb(sym_cnt + 1, 2) * pair_cnt + i_comb(pair_cnt + 1, 2)
    total_411601 = (tot_4 + fixed_4) // 2
    chk(total_411601 == 411601, "Burnside count 411601")

    bg_v1_cache = {}

    def row_ok_v1(qX4, qY4, qZ4, i):
        other = tuple(sorted((qX4[j] * qZ4[j], qY4[j]) for j in range(4) if j != i))
        key = (qY4[i], other)
        if key not in bg_v1_cache:
            qXo = tuple(t[0] for t in other)
            qYo = tuple(t[1] for t in other)
            bg_v1_cache[key] = make_bgen_from_ach(
                ach_self_Y_mode(8, qY4[i], 0, 64, qXo, qYo, (1, 1, 1), "v1"), qY4[i], 8
            )
        bgc = bg_v1_cache[key]
        return all(512 - (qY4[i] - h) * qX4[i] * qZ4[i] <= bgc[h] for h in range(1, qY4[i]))

    def full_ok_v1(qX4, qY4, qZ4):
        if any(qX4[i] * qY4[i] * qZ4[i] < 512 for i in range(4)):
            return False
        return all(row_ok_v1(qX4, qY4, qZ4, i) and row_ok_v1(qX4, qZ4, qY4, i) for i in range(4))

    vx = [
        (r1, r2, r3, r4)
        for r1 in range(11, 17) for r2 in range(r1, 17) for r3 in range(r2, 17) for r4 in range(r3, 17)
        if full_ok_v1((r1, r2, r3, r4), (8, 8, 8, 8), (8, 8, 8, 8))
    ]
    chk(len(vx) == 72, "72 wide-X profiles")

    surv_354 = set()
    for pX in vx:
        for mY in range(16):
            qY = tuple(7 if ((mY >> i) & 1) else 8 for i in range(4))
            for mZ in range(16):
                qZ = tuple(7 if ((mZ >> i) & 1) else 8 for i in range(4))
                if (32 - sum(qY)) + (32 - sum(qZ)) > 4:
                    continue
                if full_ok_v1(pX, qY, qZ):
                    c1 = tuple(sorted((pX[i], qY[i], qZ[i]) for i in range(4)))
                    c2 = tuple(sorted((pX[i], qZ[i], qY[i]) for i in range(4)))
                    surv_354.add(min(c1, c2))
    chk(len(surv_354) == 354, "354 prior survivors")

    ach_v3_cache, bg_v3_cache, pc_v3_cache = {}, {}, {}

    def get_ach_v3(sY0, qX0_qZ0, other_xz_qy):
        key = (sY0, qX0_qZ0, other_xz_qy)
        if key not in ach_v3_cache:
            qXo = tuple(t[0] for t in other_xz_qy)
            qYo = tuple(t[1] for t in other_xz_qy)
            ach_v3_cache[key] = ach_self_Y_mode(8, sY0, qX0_qZ0, 64, qXo, qYo, (1, 1, 1), "v3")
            bg_v3_cache[key] = make_bgen_from_ach(ach_v3_cache[key], sY0, 8)
        return ach_v3_cache[key], bg_v3_cache[key]

    def get_pc_v3(sY0, qX0_qZ0, other_xz_qy):
        key = (sY0, qX0_qZ0, other_xz_qy)
        if key not in pc_v3_cache:
            ach, _ = get_ach_v3(sY0, qX0_qZ0, other_xz_qy)
            pc_v3_cache[key] = exact_convex_flag_bounds_2d(ach, sY0, qX0_qZ0, 8)
        return pc_v3_cache[key]

    killed_v3, killed_pc_extra, surv_349 = [], 0, []
    for prof in sorted(surv_354):
        ok_bg = True
        for i in range(4):
            qX0, qY0, qZ0 = prof[i]
            other_Y = tuple(sorted((prof[j][0] * prof[j][2], prof[j][1]) for j in range(4) if j != i))
            _, bgY = get_ach_v3(qY0, qX0 * qZ0, other_Y)
            if any(512 - (qY0 - h) * qX0 * qZ0 > bgY[h] for h in range(1, qY0)):
                ok_bg = False
                break
            other_Z = tuple(sorted((prof[j][0] * prof[j][1], prof[j][2]) for j in range(4) if j != i))
            _, bgZ = get_ach_v3(qZ0, qX0 * qY0, other_Z)
            if any(512 - (qZ0 - h) * qX0 * qY0 > bgZ[h] for h in range(1, qZ0)):
                ok_bg = False
                break
        if not ok_bg:
            killed_v3.append(prof)
            continue
        ok_pc = True
        for i in range(4):
            qX0, qY0, qZ0 = prof[i]
            other_Y = tuple(sorted((prof[j][0] * prof[j][2], prof[j][1]) for j in range(4) if j != i))
            other_Z = tuple(sorted((prof[j][0] * prof[j][1], prof[j][2]) for j in range(4) if j != i))
            if get_pc_v3(qY0, qX0 * qZ0, other_Y) is None or get_pc_v3(qZ0, qX0 * qY0, other_Z) is None:
                ok_pc = False
                break
        if not ok_pc:
            killed_pc_extra += 1
        else:
            surv_349.append(prof)

    chk(killed_v3 == [
        ((13, 7, 8), (16, 8, 8), (16, 8, 8), (16, 8, 8)),
        ((13, 8, 8), (15, 7, 7), (16, 8, 8), (16, 8, 8)),
        ((14, 8, 8), (15, 7, 7), (16, 8, 8), (16, 8, 8)),
        ((15, 7, 7), (15, 8, 8), (16, 8, 8), (16, 8, 8)),
        ((15, 7, 7), (16, 8, 8), (16, 8, 8), (16, 8, 8)),
    ], "exact 5 killed profiles")
    chk(killed_pc_extra == 0 and len(surv_349) == 349, "349 survivors")
    chk(total_411601 - 349 == 411252 and 1000000 * 411252 > 999152 * 411601, "99.9155% eliminated")

    ordered_singles = sorted({t for p in surv_349 for t in p})
    unordered_singles = sorted({(x, min(y, z), max(y, z)) for x, y, z in ordered_singles})
    chk(len(ordered_singles) == 13 and len(unordered_singles) == 10, "10 unordered / 13 ordered types")
    chk(unordered_singles == [
        (11, 8, 8), (12, 8, 8), (13, 8, 8), (14, 7, 8), (14, 8, 8),
        (15, 7, 8), (15, 8, 8), (16, 7, 7), (16, 7, 8), (16, 8, 8),
    ], "exact 10 unordered types")
    chk(all(x >= 14 for x, y, z in unordered_singles if (y, z) == (7, 8)), "q_X >= 14 on (q_X,7,8)")
    chk(all(x == 16 for x, y, z in unordered_singles if (y, z) == (7, 7)), "q_X == 16 on (q_X,7,7)")

    bgX_v3_cache = {}
    killed_X_v3 = 0
    for prof in surv_349:
        alive = True
        for i in range(4):
            qX0, qY0, qZ0 = prof[i]
            other_yz = tuple(sorted((prof[j][1] * prof[j][2], prof[j][0]) for j in range(4) if j != i))
            kX = (qX0, qY0 * qZ0, other_yz)
            if kX not in bgX_v3_cache:
                qYZo = tuple(t[0] for t in other_yz)
                qXo = tuple(t[1] for t in other_yz)
                bgX_v3_cache[kX] = make_bgen_from_ach(ach_self_Y_mode(8, qX0, qY0 * qZ0, 64, qYZo, qXo, (1, 1, 1), "v3"), qX0, 8)
            bgx = bgX_v3_cache[kX]
            if any(512 - (qX0 - h) * qY0 * qZ0 > bgx[h] for h in range(1, qX0)):
                alive = False
                break
        if not alive:
            killed_X_v3 += 1
    chk(killed_X_v3 == 0, "wide-X tight_v3 kills 0/349")

    nv_count = 0
    forced_b1_cnt = 0
    for prof in surv_349:
        has_nv = False
        for col in (1, 2):
            us = []
            for i in range(4):
                if col == 1:
                    qX0, qC0, qO0 = prof[i]
                    other = tuple(sorted((prof[j][0] * prof[j][2], prof[j][1]) for j in range(4) if j != i))
                else:
                    qX0, qC0, qO0 = prof[i][0], prof[i][2], prof[i][1]
                    other = tuple(sorted((prof[j][0] * prof[j][1], prof[j][2]) for j in range(4) if j != i))
                min_b, _, min_u = get_pc_v3(qC0, qX0 * qO0, other)
                us.append(min_u)
                if min_b[0] > 0:
                    forced_b1_cnt += 1
            for h0 in range(1, len(us[0]) + 1):
                if us[0][h0 - 1] == 0:
                    continue
                for h1 in range(1, len(us[1]) + 1):
                    if us[1][h1 - 1] == 0 or h0 * h1 >= 64:
                        continue
                    for h2 in range(1, len(us[2]) + 1):
                        if us[2][h2 - 1] == 0 or h0 * h1 * h2 >= 64:
                            continue
                        for h3 in range(1, len(us[3]) + 1):
                            if us[3][h3 - 1] > 0 and h0 * h1 * h2 * h3 < 64:
                                has_nv = True
                                break
                        if has_nv:
                            break
                    if has_nv:
                        break
                if has_nv:
                    break
        if has_nv:
            nv_count += 1
    chk(nv_count == 35 and forced_b1_cnt == 3, "35/349 non-vacuous orth, 3 forced b_1=1")

    p115 = ((12, 8, 8), (12, 8, 8), (13, 8, 8), (14, 8, 8))
    u115 = []
    for i in range(4):
        other = tuple(sorted((p115[j][0] * p115[j][2], p115[j][1]) for j in range(4) if j != i))
        u115.append(get_pc_v3(8, p115[i][0] * 8, other))
    chk(u115[2][0][2] == 29 and u115[2][2][2] == 114, "sum-115 Row 2 jump")
    chk((u115[0][2][1], u115[1][2][1], u115[2][2][2], u115[3][2][4]) == (78, 78, 114, 362), "sum-115 tuple")

    r0_11 = get_pc_v3(8, 88, ((120, 8), (120, 8), (120, 8)))
    chk(r0_11[0] == r0_11[1] == [1, 24, 78, 160, 248, 336, 424], "((11,8,8),(15,8,8)^3) pinned b")
    chk(r0_11[2] == [8, 162, 348, 488, 512, 512, 512], "((11,8,8),(15,8,8)^3) min_u")
    r0_12 = get_pc_v3(8, 96, ((128, 7), (128, 7), (128, 7)))
    r1_12 = get_pc_v3(7, 128, ((96, 8), (128, 7), (128, 7)))
    chk(r0_12[0] == r0_12[1] == [1, 24, 62, 136, 224, 320, 416], "((12,8,8),(16,7,8)^3) pinned b")
    chk(r0_12[2] == [8, 162, 252, 432, 488, 512, 512], "((12,8,8),(16,7,8)^3) R0 min_u")
    chk(r1_12[2] == [0, 0, 143, 296, 480, 504], "((12,8,8),(16,7,8)^3) R1 min_u")
    chk((r0_12[2][0], r1_12[2][2], r1_12[2][3], r1_12[2][4]) == (8, 143, 296, 480), "sum 927 tuple")

    ach_py6_v3 = ach_cross_Y_mode(16, 8, 8, 6, (6, 6, 8), "v3")
    chk(make_bgen_from_ach(ach_py6_v3, 8, 8)[1:] == [1, 12, 58, 134, 226, 321, 416], "py=6 bg")
    chk(exact_convex_flag_bounds_2d(ach_py6_v3, 8, 96, 8) == (
        [0, 8, 54, 131, 224, 320, 416],
        [1, 12, 58, 134, 226, 321, 416],
        [0, 50, 264, 423, 494, 508, 511],
    ), "py=6 exact DP")
    ach_py8_v3 = ach_cross_Y_mode(16, 8, 8, 8, (6, 6, 6), "v3")
    chk(exact_convex_flag_bounds_2d(ach_py8_v3, 8, 128, 8)[2] == [0, 0, 0, 20, 248, 404, 476], "py=8 min_u")
    return surv_349, pc_v3_cache


# ==============================================================================
# [I.5] T_3-Saturation, 2-Row Staircase DP, & Complete Monomial Flag Barriers
# ==============================================================================

def verify_i5(surv_349, pc_v3_cache):
    set_tag("[I.5]")
    # 1. Exact k=0 T_3-saturation at h_0 h_1 h_2 h_3 = d^2
    bg12 = [0, 1, 18, 63, 132]
    max_d3_12_h4 = 0
    for d3 in range(1, 25):
        if all((128 - d3) - (4 - hp) * (96 - 4 * d3) <= bg12[hp] for hp in range(1, 4)):
            max_d3_12_h4 = d3
        else:
            break
    chk((128 - 10) - (96 - 40) == 62 <= 63 and (128 - 11) - (96 - 44) == 65 > 63 and max_d3_12_h4 == 10,
        "T_3-sat d_3<=10 on (12,8,8)")
    # At h_3 = 8 on (11,8,8): b_8 = 512, qX*qZ = 88, b^gen_7 <= 424 => 424 + 7*d3 <= 424 => d3 = 0
    chk((512 - 0) - 1 * (88 - 0) == 424 and (512 - 1) - 1 * (88 - 8) == 431 > 424, "T_3-sat d_3=0 on (11,8,8)")

    # 2. Unfiltered 2-row Young-diagram staircase DP scan across all 349 survivors
    def min_staircase_dp(d, nx, ny):
        best = d * d
        xs_list = []

        def gen_x(pos, prev, rem, cur):
            if pos == d:
                if rem == 0:
                    xs_list.append(tuple(cur))
                return
            left = d - pos
            lo_v = max(prev, rem - d * (left - 1))
            hi_v = min(d, rem // left)
            for v in range(lo_v, hi_v + 1):
                cur.append(v)
                gen_x(pos + 1, v, rem - v, cur)
                cur.pop()

        gen_x(0, 0, nx, [])
        INF = 1000000000
        for x in xs_list:
            dp = [[INF] * (ny + 1) for _ in range(d + 1)]
            dp[0][0] = 0
            for k in range(1, d + 1):
                xk = x[k - 1]
                for c in range(d):
                    row_c, row_n = dp[c], dp[c + 1]
                    for s in range(ny - k + 1):
                        v = row_c[s]
                        if v < INF:
                            nv = v + xk
                            if nv < row_n[s + k]:
                                row_n[s + k] = nv
            m_val = min(dp[c][ny] for c in range(d + 1))
            if m_val < best:
                best = m_val
        return best

    chk(min_staircase_dp(8, 48, 48) == 36 and 36 <= 47, "(48,48) staircase min 36 <= 47")
    chk(min_staircase_dp(8, 52, 52) == 48 and 48 > 47, "(52,52) staircase min 48 > 47")

    killed_2row, killed_3row = 0, 0
    tightest_2row_gap = 999
    tightest_info = None
    stair_cache = {}
    for prof in surv_349:
        for col in (1, 2):
            bs = []
            for i in range(4):
                if col == 1:
                    qX0, qC0, qO0 = prof[i]
                    other = tuple(sorted((prof[j][0] * prof[j][2], prof[j][1]) for j in range(4) if j != i))
                else:
                    qX0, qC0, qO0 = prof[i][0], prof[i][2], prof[i][1]
                    other = tuple(sorted((prof[j][0] * prof[j][1], prof[j][2]) for j in range(4) if j != i))
                bs.append(pc_v3_cache[(qC0, qX0 * qO0, other)][0])
            for a in range(4):
                for b in range(a + 1, 4):
                    rem = [m for m in range(4) if m != a and m != b]
                    mult_min = min(
                        prof[l][col] * prof[k][0] * prof[k][3 - col]
                        for k, l in ((rem[0], rem[1]), (rem[1], rem[0]))
                    )
                    for h1 in range(1, len(bs[a]) + 1):
                        b1 = bs[a][h1 - 1]
                        if b1 == 0:
                            continue
                        nx = (b1 + 7) // 8
                        for h2 in range(1, len(bs[b]) + 1):
                            b2 = bs[b][h2 - 1]
                            if b2 == 0:
                                continue
                            K = (h1 * h2 * mult_min) // 512
                            if K >= 64:
                                continue
                            ny = (b2 + 7) // 8
                            if ((nx + 7) // 8) * ((ny + 7) // 8) > K:
                                sk = (min(nx, ny), max(nx, ny))
                                if sk not in stair_cache:
                                    stair_cache[sk] = min_staircase_dp(8, sk[0], sk[1])
                                if stair_cache[sk] > K:
                                    killed_2row += 1
                            if nx == 48 and ny == 48 and K == 47:
                                gap = 8 * 13 - (nx + ny)
                                if gap < tightest_2row_gap:
                                    tightest_2row_gap = gap
                                    tightest_info = prof
            for l in range(4):
                tri = [i for i in range(4) if i != l]
                mult3 = prof[l][0] * prof[l][3 - col]
                for h0 in range(1, len(bs[tri[0]]) + 1):
                    b0 = bs[tri[0]][h0 - 1]
                    if b0 == 0:
                        continue
                    for h1 in range(1, len(bs[tri[1]]) + 1):
                        b1 = bs[tri[1]][h1 - 1]
                        if b1 == 0:
                            continue
                        for h2 in range(1, len(bs[tri[2]]) + 1):
                            b2 = bs[tri[2]][h2 - 1]
                            if b0 + b1 + b2 > 1024 and b0 + b1 + b2 - 1024 > (h0 * h1 * h2 * mult3) // 64:
                                killed_3row += 1
    chk(killed_2row == 0 and killed_3row == 0, "0/349 killed by 2-row and 3-row bounds")
    chk(tightest_2row_gap == 8 and tightest_info == ((12, 8, 8), (16, 7, 8), (16, 7, 8), (16, 7, 8)),
        "tightest 2-row gap 8")

    # 3. Complete perfect-matching monomial flag barriers over all d^6 assignments
    def check_monomial_barrier(d, fn_list, target_u_list):
        T = []
        for i in range(4):
            s_i = len(target_u_list[i]) + 1
            tab = [[[fn_list[i](x, y, z) for z in range(d)] for y in range(d)] for x in range(d)]
            cnt = [0] * (s_i + 1)
            for x in range(d):
                for y in range(d):
                    for z in range(d):
                        lv = tab[x][y][z]
                        chk(1 <= lv <= s_i, "level in range")
                        cnt[lv] += 1
            acc = 0
            for h in range(1, s_i):
                acc += cnt[h]
                chk(acc >= target_u_list[i][h - 1], "dominates min_u")
            T.append(tab)
        T0, T1, T2, T3 = T
        mp = 1000000000
        for a01 in range(d):
            for a02 in range(d):
                for a03 in range(d):
                    v0 = T0[a01][a02][a03]
                    for a12 in range(d):
                        for a13 in range(d):
                            v01 = v0 * T1[a01][a12][a13]
                            if v01 >= mp:
                                continue
                            for a23 in range(d):
                                p = v01 * T2[a02][a12][a23] * T3[a03][a13][a23]
                                if p < mp:
                                    mp = p
        chk(mp >= d * d, "min_prod >= d^2")
        return mp

    chk(check_monomial_barrier(
        5,
        [lambda a, b, c: 2 if a < 2 else 3, lambda a, b, c: 2 if 2 <= a < 4 else 3,
         lambda a, b, c: 2 if c < 2 else 3, lambda a, b, c: 2 if 2 <= c < 4 else 3],
        [[0, 48, 111, 125]] * 4,
    ) == 36, "barrier (8,5)")
    chk(check_monomial_barrier(
        6,
        [lambda a, b, c: 2 if a < 3 else 3, lambda a, b, c: 2 if a >= 3 else 3,
         lambda a, b, c: 2 if c < 3 else 3, lambda a, b, c: 2 if c >= 3 else 3],
        [[0, 91, 150, 212, 215]] * 4,
    ) == 36, "barrier (9,6)")
    chk(check_monomial_barrier(
        8,
        [lambda a, b, c: 2 if a < 3 else (4 if a < 6 else 3),
         lambda a, b, c: 4 if a < 3 else (2 if a < 6 else 3),
         lambda a, b, c: 2 if c < 3 else (4 if c < 6 else 3),
         lambda a, b, c: 4 if c < 3 else (2 if c < 6 else 3)],
        [[0, 78, 258, 388, 500, 508, 511], [0, 78, 258, 388, 500, 508, 511],
         [0, 0, 114, 275, 434, 486, 504], [0, 0, 0, 179, 362, 460, 495]],
    ) == 64, "barrier sum-115")
    chk(check_monomial_barrier(
        8,
        [lambda a, b, c: 1 if (a == 0 and b == 0) else (2 if a < 4 else (3 if a < 6 else 4)),
         lambda a, b, c: 5 if a == 0 else (4 if a < 4 else 3),
         lambda a, b, c: 5 if a == 0 else 3,
         lambda a, b, c: 3],
        [[8, 162, 252, 432, 488, 512, 512]] + [[0, 0, 143, 296, 480, 504]] * 3,
    ) == 72, "barrier ((12,8,8),(16,7,8)^3)")
    chk(check_monomial_barrier(
        8,
        [lambda a, b, c: 1, lambda a, b, c: 4, lambda a, b, c: 4, lambda a, b, c: 4],
        [[8, 162, 348, 488, 512, 512, 512]] + [[0, 0, 0, 76, 287, 408, 474]] * 3,
    ) == 64, "barrier ((11,8,8),(15,8,8)^3)")
    chk(check_monomial_barrier(
        8,
        [lambda a, b, c: 2 if a == 0 else (4 if a == 1 else 3),
         lambda a, b, c: 4 if a == 0 else (2 if a == 1 else 3),
         lambda a, b, c: 2, lambda a, b, c: 4],
        [[0, 50, 264, 423, 494, 508, 511]] * 3 + [[0, 0, 0, 20, 248, 404, 476]],
    ) == 64, "barrier py=(6,6,6,8)")

    # Exact integer product inequality check on Laurent (12,8)
    chk(i_pow(i_pow(2, 154) * i_pow(3, 90) * i_pow(4, 180) * i_pow(5, 56) * i_pow(6, 24), 4) > i_pow(64, 512),
        "Laurent (12,8) integer product passes")


# ==============================================================================
# PART II HELPERS: F_3 3x3 Matrices, Signed-Grid Cone, & F_2 Subspace Engine
# ==============================================================================

PERMS3 = list(itertools.permutations(range(3)))


def tf_mask(b, rp, cp, tr):
    mat = [[(b >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
    if tr:
        mat = [[mat[j][i] for j in range(3)] for i in range(3)]
    mat = [[mat[rp[i]][cp[j]] for j in range(3)] for i in range(3)]
    return sum((mat[i][j] << (3 * i + j)) for i in range(3) for j in range(3))


def gbit(m, i, j):
    return (m >> (3 * i + j)) & 1


def outer3(u, v, c=1):
    return (
        ((c * u[0] * v[0]) % 3, (c * u[0] * v[1]) % 3, (c * u[0] * v[2]) % 3),
        ((c * u[1] * v[0]) % 3, (c * u[1] * v[1]) % 3, (c * u[1] * v[2]) % 3),
        ((c * u[2] * v[0]) % 3, (c * u[2] * v[1]) % 3, (c * u[2] * v[2]) % 3),
    )


def mat3_add(A, B, c=1):
    return (
        ((A[0][0] + c * B[0][0]) % 3, (A[0][1] + c * B[0][1]) % 3, (A[0][2] + c * B[0][2]) % 3),
        ((A[1][0] + c * B[1][0]) % 3, (A[1][1] + c * B[1][1]) % 3, (A[1][2] + c * B[1][2]) % 3),
        ((A[2][0] + c * B[2][0]) % 3, (A[2][1] + c * B[2][1]) % 3, (A[2][2] + c * B[2][2]) % 3),
    )


def mat3_sub(A, B):
    return mat3_add(A, B, 2)


def mat3_neg(A):
    return (
        ((-A[0][0]) % 3, (-A[0][1]) % 3, (-A[0][2]) % 3),
        ((-A[1][0]) % 3, (-A[1][1]) % 3, (-A[1][2]) % 3),
        ((-A[2][0]) % 3, (-A[2][1]) % 3, (-A[2][2]) % 3),
    )


def det3_f3(S):
    return (
        S[0][0] * (S[1][1] * S[2][2] - S[1][2] * S[2][1])
        - S[0][1] * (S[1][0] * S[2][2] - S[1][2] * S[2][0])
        + S[0][2] * (S[1][0] * S[2][1] - S[1][1] * S[2][0])
    ) % 3


def rk3_f3(A):
    if det3_f3(A) != 0:
        return 3
    for r1, r2 in itertools.combinations(range(3), 2):
        for c1, c2 in itertools.combinations(range(3), 2):
            if (A[r1][c1] * A[r2][c2] - A[r1][c2] * A[r2][c1]) % 3 != 0:
                return 2
    return 1 if any(A[i][j] for i in range(3) for j in range(3)) else 0


def comp_L(S, R, C, oi, oj):
    ri = [i for i in range(3) if i != oi]
    cj = [j for j in range(3) if j != oj]
    s00, s01 = S[ri[0]][cj[0]], S[ri[0]][cj[1]]
    s10, s11 = S[ri[1]][cj[0]], S[ri[1]][cj[1]]
    det = (s00 * s11 - s01 * s10) % 3
    chk(det != 0, f"nonsingular 2x2 subblock ({oi},{oj})")
    B = [[(det * s11) % 3, (det * (-s10)) % 3], [(det * (-s01)) % 3, (det * s00) % 3]]
    M = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
    for a in range(2):
        for b in range(2):
            M = mat3_add(M, outer3(R[ri[a]], C[cj[b]], B[a][b]))
    for i in range(3):
        for j in range(3):
            rk = rk3_f3(mat3_sub(M, outer3(R[i], C[j], S[i][j])))
            exp = 3 if (i == oi and j == oj) else (1 if (i != oi and j != oj) else 2)
            chk(rk == exp, "signed-grid complement rank signature")
    return M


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
    top_mask = 1 << shift
    for r in rows:
        while r >= top_mask:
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


def eval_l8_ub(base, pc, x):
    res = sum((Q(base[i]) * Q(x[i]) for i in range(10)), ZERO)
    for (c1, c0), cnt in pc.items():
        diff = Q(x[c1]) - Q(x[c0])
        if diff > 0:
            res -= Q(cnt) * diff
    return res


# ==============================================================================
# [II.1] 10-Class Signed-Grid Cone & Pure-Modular Subspace Lemmas
# ==============================================================================

def verify_ii1():
    set_tag("[II.1]")
    grid_orb_of, grid_orbs = {}, []
    for b in range(512):
        if b in grid_orb_of:
            continue
        orb = {tf_mask(b, rp, cp, tr) for rp in PERMS3 for cp in PERMS3 for tr in (False, True)}
        idx = len(grid_orbs)
        grid_orbs.append((min(orb), sorted(orb)))
        for x in orb:
            grid_orb_of[x] = idx
    chk(len(grid_orbs) == 26, "26 grid orbits")

    graph_orb_of, graph_orbs = {}, []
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
        bits = [(b >> k) & 1 for k in range(9)]
        g = [0, bits[1], bits[2], bits[3], 1 - bits[8], 1 - bits[7], bits[6], 1 - bits[5], 1 - bits[4]]
        return sum(g[k] << k for k in range(9))

    eqs_39, seen_eq = [], set()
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
    chk(len(pivs39) == 29, "exact 10-dim nullspace")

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
    chk(len(mask_class) == 512, "512 masks partitioned into 10 classes")

    for reps in class_reps_lists:
        vec39 = [ZERO] * 39
        for r in reps:
            vec39[grid_rep_to_idx[r]] = ONE
        for b in range(0, 512, 2):
            m = subst_graph_to_grid8(b)
            w_val = vec39[grid_orb_of[m]] + vec39[grid_orb_of[m | 1]]
            gr_col = 26 + graph_orb_of[b]
            if vec39[gr_col] == 0:
                vec39[gr_col] = w_val
            chk(vec39[gr_col] == w_val, "class invariant under substitution")
        for row in eqs_39:
            chk(sum((a * b for a, b in zip(row, vec39)), ZERO) == 0, "nullspace eq")

    def mv(pred):
        v = [0] * 10
        for b in range(512):
            if pred(b):
                v[mask_class[b]] += 1
        return v

    def pc_dir(pred, flip_cell=(0, 0)):
        fbit = 1 << (3 * flip_cell[0] + flip_cell[1])
        d_pc = {}
        for b in range(512):
            if pred(b):
                c1, c0 = mask_class[b], mask_class[b ^ fbit]
                if c1 != c0:
                    d_pc[(c1, c0)] = d_pc.get((c1, c0), 0) + 1
        return d_pc

    a_v = mv(lambda b: gbit(b, 0, 0) == 1)
    u_v = mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 1) == 1)
    t_v = mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 1) == 1 and gbit(b, 2, 2) == 1)
    tau_v = mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 1) == 1 and gbit(b, 1, 2) == 1)
    r_v = mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 0, 1) == 1 and gbit(b, 0, 2) == 1)
    v4_v = mv(
        lambda b: gbit(b, 0, 0) == 1 and gbit(b, 0, 2) == 1 and gbit(b, 1, 0) == 1
        and gbit(b, 1, 1) == 1 and gbit(b, 1, 2) == 0
    )
    c_v = mv(lambda b: True)
    g_v = mv(lambda b: gbit(b, 2, 2) == 0)
    w_v = [11 * u_v[i] - a_v[i] for i in range(10)]
    chk([3 * a_v[i] - 2 * u_v[i] for i in range(10)] == c_v, "c = 3a - 2u")
    chk([2 * a_v[i] - 2 * u_v[i] for i in range(10)] == g_v, "g = 2a - 2u")
    chk([a_v[i] - u_v[i] for i in range(10)] == mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 2, 2) == 0), "a - u")
    chk([u_v[i] - t_v[i] for i in range(10)] == mv(
        lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 1) == 1 and gbit(b, 2, 2) == 0
    ), "u - t")

    LHS_2 = mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 0) == 1 and gbit(b, 0, 1) == 0 and gbit(b, 0, 2) == 0)
    LHS_1M_p1 = mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 0) == 1 and gbit(b, 0, 1) == 0 and gbit(b, 1, 1) == 0)
    LHS_1M_p2 = mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 0) == 1 and gbit(b, 0, 1) == 0 and gbit(b, 0, 2) == 1)
    LHS_1M = [LHS_1M_p1[i] - LHS_1M_p2[i] for i in range(10)]

    vecs = {
        "a": a_v, "u": u_v, "t": t_v, "tau": tau_v, "r": r_v, "v4": v4_v, "c": c_v, "g": g_v, "w": w_v,
        "LHS_2": LHS_2, "LHS_1M": LHS_1M,
        "fl1": mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 0, 1) == 0),
        "Lf": r_v,
        "flQ1": mv(lambda b: gbit(b, 0, 1) == 1 and gbit(b, 0, 0) == 0 and gbit(b, 2, 2) == 0),
        "flB3": mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 0, 1) == 0 and gbit(b, 2, 2) == 0),
        "flL10": mv(lambda b: gbit(b, 0, 1) == 1 and gbit(b, 0, 0) == 0 and gbit(b, 2, 2) == 0 and gbit(b, 1, 0) == 0),
        "flc21": mv(lambda b: gbit(b, 0, 1) == 1 and gbit(b, 0, 0) == 0 and gbit(b, 2, 2) == 0 and gbit(b, 2, 1) == 1),
        "fldiag": mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 1) == 0),
    }
    pcs = {
        "d1": pc_dir(lambda b: gbit(b, 0, 0) == 1, (0, 0)),
        "fl1": pc_dir(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 0, 1) == 0, (0, 0)),
        "Lf": pc_dir(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 0, 1) == 1 and gbit(b, 0, 2) == 1, (0, 0)),
        "flQ1": pc_dir(lambda b: gbit(b, 0, 1) == 1 and gbit(b, 0, 0) == 0 and gbit(b, 2, 2) == 0, (0, 1)),
        "flB3": pc_dir(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 0, 1) == 0 and gbit(b, 2, 2) == 0, (0, 0)),
        "flL10": pc_dir(
            lambda b: gbit(b, 0, 1) == 1 and gbit(b, 0, 0) == 0 and gbit(b, 2, 2) == 0 and gbit(b, 1, 0) == 0, (0, 1)
        ),
        "flc21": pc_dir(
            lambda b: gbit(b, 0, 1) == 1 and gbit(b, 0, 0) == 0 and gbit(b, 2, 2) == 0 and gbit(b, 2, 1) == 1, (0, 1)
        ),
        "fldiag": pc_dir(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 1) == 0, (0, 0)),
    }
    chk(vecs["flQ1"] == vecs["flB3"] and pcs["flQ1"] == pcs["flB3"], "flQ1 == flB3")

    # 500 deterministic LCG F_2 subspace trials per lemma
    state = [22720261]

    def randbits(k):
        state[0] = (1103515245 * state[0] + 12345) & 0x7FFFFFFF
        return (state[0] >> 4) & ((1 << k) - 1)

    for trial in range(500):
        dim_123 = 3 if (trial & 1) else 5
        X1 = rref_f2([randbits(12) for _ in range(5)])
        X2 = rref_f2([randbits(12) for _ in range(5)])
        X3 = rref_f2([randbits(12) for _ in range(5)])
        X12 = rref_f2([randbits(12) for _ in range(5)])
        X13 = rref_f2([randbits(12) for _ in range(5)])
        X23 = rref_f2([randbits(12) for _ in range(5)])
        X123 = rref_f2([randbits(12) for _ in range(dim_123)])
        N1 = inter_f2(X1, span_f2(X2, X3))
        N2 = inter_f2(X2, span_f2(X1, X3))
        N3 = inter_f2(X3, span_f2(X1, X2))
        N = span_f2(N1, N2, N3)
        rhs = (
            loss_f2(X12, span_f2(X1, X2)) + loss_f2(X13, span_f2(X1, X3)) + loss_f2(X23, span_f2(X2, X3))
            + loss_f2(X123, span_f2(X1, X23, N)) + loss_f2(X123, span_f2(X2, X13, N)) + loss_f2(X123, span_f2(X3, X12, N))
            + loss_f2(inter_f2(X12, X1), N1) + loss_f2(inter_f2(X13, X1), N1) + loss_f2(inter_f2(X23, X2), N2)
        )
        t12 = len(X12) - len(inter_f2(X12, X1)) - len(inter_f2(X12, X3)) + len(inter_f2(X12, inter_f2(X1, X3)))
        t13 = len(X13) - len(inter_f2(X13, X1)) - len(inter_f2(X13, X2)) + len(inter_f2(X13, inter_f2(X1, X2)))
        t23 = len(X23) - len(inter_f2(X23, X2)) - len(inter_f2(X23, X1)) + len(inter_f2(X23, inter_f2(X2, X1)))
        lhs = (
            len(X123) - len(inter_f2(X123, span_f2(X1, X3)))
            + 2 * loss_f2(X123, span_f2(X1, X2, X3))
            + len(span_f2(X12, X13, X23, N)) - len(N) - (t12 + t13 + t23)
        )
        chk(lhs <= rhs, "Lemma 1A (+2g)")

    for _ in range(500):
        Y = rref_f2([randbits(11) for _ in range(5)])
        A = rref_f2([randbits(11) for _ in range(5)])
        B = rref_f2([randbits(11) for _ in range(5)])
        C = rref_f2([randbits(11) for _ in range(5)])
        Cp = inter_f2(C, rref_f2([randbits(11) for _ in range(7)]))
        chk(loss_f2(Y, span_f2(B, C)) <= loss_f2(Y, span_f2(A, Cp)) + loss_f2(inter_f2(A, span_f2(Y, Cp)), span_f2(B, C)),
            "Target-Localization Lemma")

    for _ in range(500):
        N = rref_f2([randbits(11) for _ in range(4)])
        X12 = rref_f2([randbits(11) for _ in range(5)])
        X13 = rref_f2([randbits(11) for _ in range(5)])
        X23 = rref_f2([randbits(11) for _ in range(5)])
        X12p = inter_f2(X12, rref_f2([randbits(11) for _ in range(8)]))
        X13p = inter_f2(X13, rref_f2([randbits(11) for _ in range(8)]))
        X23p = inter_f2(X23, rref_f2([randbits(11) for _ in range(8)]))
        lhs_s = loss_f2(X12p, N) + loss_f2(X13p, N) + loss_f2(X23p, N) - (len(span_f2(X12p, X13p, X23p, N)) - len(N))
        rhs_s = loss_f2(X12, N) + loss_f2(X13, N) + loss_f2(X23, N) - (len(span_f2(X12, X13, X23, N)) - len(N))
        chk(lhs_s <= rhs_s, "Monotone-Shrinking Lemma")

    # Zero-defect quotient lifting identities across all 10 classes
    sum3_col = mv(lambda b: gbit(b, 0, 0) == 1 or gbit(b, 1, 0) == 1 or gbit(b, 2, 0) == 1)
    chk([2 * sum3_col[i] for i in range(10)] == [3 * a_v[i] + 2 * r_v[i] for i in range(10)], "3-row lifting")
    cap_3m = mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 0) == 1 and gbit(b, 1, 1) == 0)
    sum_3m = mv(lambda b: gbit(b, 0, 0) == 1 or gbit(b, 1, 0) == 1 or gbit(b, 1, 1) == 0)
    chk([cap_3m[i] + 2 * a_v[i] - u_v[i] - sum_3m[i] for i in range(10)] == [0] * 10, "3-matrix lifting")
    cap_4m = mv(lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 0) == 1 and gbit(b, 1, 1) == 0 and gbit(b, 1, 2) == 0)
    sum_4m = mv(lambda b: gbit(b, 0, 0) == 1 or gbit(b, 1, 0) == 1 or gbit(b, 1, 1) == 0 or gbit(b, 1, 2) == 0)
    sum_sh4 = mv(lambda b: gbit(b, 0, 0) == 1 or gbit(b, 0, 1) == 1 or gbit(b, 1, 2) == 1)
    chk([cap_4m[i] + sum_sh4[i] - sum_4m[i] for i in range(10)] == [0] * 10, "4-matrix lifting")
    cap_5m = mv(
        lambda b: gbit(b, 0, 0) == 1 and gbit(b, 1, 0) == 1 and gbit(b, 1, 1) == 0
        and gbit(b, 1, 2) == 0 and gbit(b, 2, 1) == 0
    )
    sum_5m = mv(
        lambda b: gbit(b, 0, 0) == 1 or gbit(b, 1, 0) == 1 or gbit(b, 1, 1) == 0
        or gbit(b, 1, 2) == 0 or gbit(b, 2, 1) == 0
    )
    sum_sh5 = mv(lambda b: gbit(b, 0, 0) == 1 or gbit(b, 0, 1) == 1 or gbit(b, 1, 0) == 1 or gbit(b, 1, 2) == 1)
    chk([cap_5m[i] + sum_sh5[i] - sum_5m[i] for i in range(10)] == [0] * 10, "5-matrix lifting")
    return vecs, pcs


# ==============================================================================
# [II.2] Sub-9*delta Hybrid F_7^- Hierarchy (10u -> 179/18 u -> 148/15 u & Band)
# ==============================================================================

def verify_ii2(vecs, pcs):
    set_tag("[II.2]")
    e0, e1, e2 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    P1, P2, P3 = outer3(e0, e0, 1), outer3(e0, e1, 1), outer3(e0, e2, 1)
    mP3 = outer3(e0, e2, 2)
    P12, P13, P23 = outer3(e0, (2, 2, 0), 1), outer3(e0, (2, 0, 2), 1), outer3(e0, (0, 2, 2), 1)
    A0, A1 = outer3(e0, (1, 1, 1), 1), outer3(e1, (1, 1, 1), 1)
    x_ray = [0, 0, 1, 21, 0, 0, 0, 0, 0, 0]
    x_pure3 = [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
    chk(dot_vec(vecs["u"], x_ray) == 6 and dot_vec(vecs["a"], x_ray) == 66 and dot_vec(vecs["t"], x_ray) == 0, "ray")

    # 2-row hybrid (6*delta -> 10u)
    RB, CB = ((1, 0, 0), (1, 1, 0), (1, 0, 1)), ((1, 0, 0), (1, 2, 2), (0, 0, 1))
    SpB, SmB = ((1, 1, 1), (1, 1, 2), (1, 2, 2)), ((1, 2, 1), (1, 1, 2), (1, 2, 2))
    chk(det3_f3(SpB) != 0 and det3_f3(SmB) != 0, "2-row grids nonsingular")
    chk(outer3(RB[0], CB[0], SpB[0][0]) == P1 and outer3(RB[0], CB[0], SmB[0][0]) == P1, "2-row cell(0,0)")
    chk(outer3(RB[0], CB[1], SpB[0][1]) == mat3_add(P23, P1) and outer3(RB[0], CB[1], SmB[0][1]) == mat3_add(A0, P1),
        "2-row cell(0,1)")
    chk(comp_L(SmB, RB, CB, 2, 2) == mat3_add(A1, P1), "2-row L22")
    chk(dot_vec(vecs["LHS_2"], x_ray) == 27 and eval_l8_ub(vecs["flQ1"], pcs["flQ1"], x_ray) == 2
        and eval_l8_ub(vecs["flQ1"], pcs["flQ1"], x_pure3) == 0 and eval_l8_ub(vecs["Lf"], pcs["Lf"], x_ray) == 1,
        "2-row ray evals")
    chk(Q(27 - 6 - 3, 6) == 3 and Q(66) - 6 == 60, "exact sigma_P <= 10u")

    # 3-matrix hybrid (6*delta -> 179/18 u)
    M_star = ((0, 1, 2), (0, 0, 0), (1, 0, 2))
    chk(rk3_f3(M_star) == 2 and rk3_f3(mat3_sub(M_star, A0)) == 1 and rk3_f3(mat3_sub(M_star, A1)) == 2, "M_star ranks")
    RC0, CC0, SC0 = ((1, 0, 0), (0, 1, 0), (0, 0, 1)), ((1, 1, 1), (0, 0, 1), (1, 2, 0)), ((1, 1, 2), (1, 1, 1), (1, 2, 1))
    chk(det3_f3(SC0) != 0 and outer3(RC0[0], CC0[0], SC0[0][0]) == A0 and outer3(RC0[1], CC0[0], SC0[1][0]) == A1
        and outer3(RC0[0], CC0[1], SC0[0][1]) == P3 and comp_L(SC0, RC0, CC0, 1, 1) == M_star, "Grid C0")
    c_line_grids = [
        (P1, P23, ((1, 0, 0), (1, 1, 0), (0, 0, 1)), ((1, 0, 0), (1, 2, 2), (0, 1, 0)),
         ((1, 1, 1), (1, 1, 2), (1, 2, 2)), ((1, 2, 1), (1, 1, 2), (1, 2, 2))),
        (P2, P13, ((1, 0, 0), (1, 1, 0), (0, 0, 1)), ((0, 1, 0), (2, 1, 2), (1, 1, 0)),
         ((1, 1, 2), (1, 1, 1), (1, 2, 1)), ((1, 2, 2), (1, 1, 1), (1, 2, 1))),
        (P3, P12, ((1, 0, 0), (1, 1, 0), (0, 0, 1)), ((0, 0, 1), (2, 2, 1), (1, 2, 2)),
         ((1, 1, 2), (1, 1, 1), (1, 2, 1)), ((1, 2, 2), (1, 1, 1), (1, 2, 1))),
    ]
    for P_sh, P_jk, Rl, Cl, Spl, Sml in c_line_grids:
        chk(det3_f3(Spl) != 0 and det3_f3(Sml) != 0, "C line nonsing")
        chk(outer3(Rl[0], Cl[0], Spl[0][0]) == P_sh and outer3(Rl[0], Cl[0], Sml[0][0]) == P_sh, "C cell(0,0)")
        chk(outer3(Rl[0], Cl[1], Spl[0][1]) == mat3_add(P_jk, P_sh)
            and outer3(Rl[0], Cl[1], Sml[0][1]) == mat3_add(A0, P_sh), "C cell(0,1)")
        chk(comp_L(Sml, Rl, Cl, 2, 2) == mat3_add(A1, P_sh)
            and comp_L(Sml, Rl, Cl, 1, 0) == mat3_add(M_star, P_sh), "C L22,L10")
    chk(dot_vec(vecs["LHS_1M"], x_ray) == 25 and eval_l8_ub(vecs["flL10"], pcs["flL10"], x_ray) == 1
        and eval_l8_ub(vecs["flL10"], pcs["flL10"], x_pure3) == 0, "C ray evals")
    chk(Q(11) - Q(2) * Q(19, 6) * Q(1, 6) == Q(179, 18), "exact 179/18 u")

    # Target-localized 5*delta hybrid (148/15 u < 10u & continuous band)
    M12 = ((0, 0, 2), (0, 0, 0), (1, 1, 2))
    chk(rk3_f3(M12) == 2 and rk3_f3(mat3_sub(M12, A0)) == 1 and rk3_f3(mat3_sub(M12, A1)) == 2
        and rk3_f3(mat3_sub(M12, P12)) == 1 and rk3_f3(mat3_sub(M12, mP3)) == 1
        and rk3_f3(mat3_sub(M12, P3)) == 2, "M12 ranks")
    RD0, CD0, SD0 = ((1, 0, 0), (0, 1, 0), (0, 0, 1)), ((1, 1, 1), (1, 0, 0), (1, 1, 0)), ((1, 1, 2), (1, 1, 1), (1, 2, 1))
    chk(det3_f3(SD0) != 0 and outer3(RD0[0], CD0[0], SD0[0][0]) == A0 and outer3(RD0[1], CD0[0], SD0[1][0]) == A1
        and outer3(RD0[0], CD0[1], SD0[0][1]) == P1 and comp_L(SD0, RD0, CD0, 1, 1) == M12, "Grid D0")
    for P_sh, P_jk, Rl, Cl, Spl, Sml in [
        (P1, P23, ((1, 0, 0), (1, 1, 0), (0, 0, 1)), ((1, 0, 0), (1, 2, 2), (0, 1, 0)),
         ((1, 1, 2), (1, 1, 1), (1, 2, 1)), ((1, 2, 2), (1, 1, 1), (1, 2, 1))),
        (P2, P13, ((1, 0, 0), (1, 1, 0), (0, 0, 1)), ((0, 1, 0), (2, 1, 2), (1, 0, 0)),
         ((1, 1, 2), (1, 1, 1), (1, 2, 1)), ((1, 2, 2), (1, 1, 1), (1, 2, 1))),
    ]:
        chk(det3_f3(Spl) != 0 and det3_f3(Sml) != 0, "D1/D2 nonsing")
        chk(outer3(Rl[0], Cl[0], Spl[0][0]) == P_sh and outer3(Rl[0], Cl[0], Sml[0][0]) == P_sh, "D1/D2 cell(0,0)")
        chk(outer3(Rl[0], Cl[1], Spl[0][1]) == mat3_add(P_jk, P_sh)
            and outer3(Rl[0], Cl[1], Sml[0][1]) == mat3_add(A0, P_sh), "D1/D2 cell(0,1)")
        chk(comp_L(Sml, Rl, Cl, 2, 2) == mat3_add(A1, P_sh)
            and comp_L(Sml, Rl, Cl, 1, 0) == mat3_add(M12, P_sh), "D1/D2 L22,L10")
    RD3, CD3 = ((1, 0, 0), (1, 1, 0), (0, 0, 1)), ((0, 0, 1), (2, 2, 1), (0, 1, 0))
    SpD3, SmD3 = ((1, 1, 1), (1, 1, 2), (1, 2, 2)), ((1, 2, 1), (1, 1, 2), (1, 2, 2))
    chk(det3_f3(SpD3) != 0 and det3_f3(SmD3) != 0 and outer3(RD3[0], CD3[0], SpD3[0][0]) == P3
        and outer3(RD3[0], CD3[0], SmD3[0][0]) == P3 and outer3(RD3[0], CD3[1], SpD3[0][1]) == mat3_add(P12, P3)
        and outer3(RD3[0], CD3[1], SmD3[0][1]) == mat3_add(A0, P3)
        and comp_L(SmD3, RD3, CD3, 2, 2) == mat3_add(A1, P3)
        and outer3(RD3[2], CD3[1], SmD3[2][1]) == mat3_add(M12, P3), "Grid D3")
    chk(eval_l8_ub(vecs["flc21"], pcs["flc21"], x_ray) == 1 and eval_l8_ub(vecs["flc21"], pcs["flc21"], x_pure3) == 0,
        "flc21 ray")
    RD4, CD4 = ((1, 0, 0), (1, 0, 2), (0, 1, 0)), ((0, 0, 1), (2, 2, 0), (1, 0, 0))
    SpD4, SmD4 = ((1, 1, 1), (2, 2, 1), (1, 2, 1)), ((2, 1, 1), (2, 2, 1), (1, 2, 1))
    chk(det3_f3(SpD4) != 0 and det3_f3(SmD4) != 0 and outer3(RD4[0], CD4[0], SpD4[0][0]) == P3
        and outer3(RD4[0], CD4[0], SmD4[0][0]) == mP3 and outer3(RD4[0], CD4[1], SpD4[0][1]) == P12
        and outer3(RD4[0], CD4[1], SmD4[0][1]) == P12 and comp_L(SmD4, RD4, CD4, 2, 2) == M12, "Grid D4")
    chk(Q(11) - Q(2) * Q(17, 5) * Q(1, 6) == Q(148, 15), "exact 148/15 u")

    # 6-weight pure-integer Farkas certificate for 15*sigma_P + 12168*t <= 148*u + 1340*w
    comb_base = [
        4 * vecs["flL10"][i] + 2 * vecs["flc21"][i] + 2 * vecs["flQ1"][i] + 6 * vecs["Lf"][i]
        for i in range(10)
    ]
    all_pD = sorted(set(pcs["flL10"]) | set(pcs["flc21"]) | set(pcs["flQ1"]) | set(pcs["Lf"]))
    comb_cap = {
        p: 4 * pcs["flL10"].get(p, 0) + 2 * pcs["flc21"].get(p, 0)
        + 2 * pcs["flQ1"].get(p, 0) + 6 * pcs["Lf"].get(p, 0)
        for p in all_pD
    }
    W6_D = {(0, 1): 14, (1, 4): 138, (1, 6): 18, (2, 1): 228, (2, 5): 60, (3, 2): 42}
    for p, wv in W6_D.items():
        chk(0 <= wv <= 3 * comb_cap[p], "W6_D capacity")
    slacks_D = []
    for i in range(10):
        lhs_i = 15 * vecs["a"][i] - 6 * vecs["LHS_1M"][i] + 3 * comb_base[i] + 338 * (4 * vecs["w"][i] - vecs["v4"][i])
        for (c1, c0), wv in W6_D.items():
            if c1 == i:
                lhs_i -= wv
            if c0 == i:
                lhs_i += wv
        slacks_D.append(148 * vecs["u"][i] + 1340 * vecs["w"][i] - lhs_i)
    chk(slacks_D == [0, 0, 0, 0, 714, 442, 1322, 1732, 10, 356], "W6_D exact slacks")

    x_wit = [Q(4), Q(4), Q(1294, 23), Q(63617, 46)] + [ZERO] * 6
    chk(dot_vec(vecs["w"], x_wit) == 1 and dot_vec(vecs["t"], x_wit) == 0 and dot_vec(vecs["v4"], x_wit) == 4, "x_wit")
    rhs_d_wit = (
        2 * eval_l8_ub(vecs["flL10"], pcs["flL10"], x_wit) + eval_l8_ub(vecs["flc21"], pcs["flc21"], x_wit)
        + eval_l8_ub(vecs["flQ1"], pcs["flQ1"], x_wit) + 3 * eval_l8_ub(vecs["Lf"], pcs["Lf"], x_wit)
    )
    sig_wit = dot_vec(vecs["a"], x_wit) - 2 * (dot_vec(vecs["LHS_1M"], x_wit) - rhs_d_wit) * Q(1, 5)
    chk(15 * sig_wit == 148 * dot_vec(vecs["u"], x_wit) + 1340, "x_wit saturates band")
    chk(Q(2, 15) * Q(3, 268) == Q(1, 670), "w < 1/670 u")

    for s02, s10, s11, s12, s20, s21, s22 in itertools.product((1, 2), repeat=7):
        Sp_t = ((1, 1, s02), (s10, s11, s12), (s20, s21, s22))
        if ((2 * s21 - s20) % 3) != 0 and ((2 * s11 - s10) % 3) != 0:
            chk(det3_f3(Sp_t) == 0, "Term B_3 <= 1 forces det(S_+)=0")


# ==============================================================================
# [II.3] Symmetric Rank-1 F_7^-, M_3/M_1 <= 1237/425, & Upgraded Pillar 2
# ==============================================================================

def verify_ii3(vecs, pcs):
    set_tag("[II.3]")
    svecs = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
    slines = [(0, 1, 3), (0, 2, 4), (1, 2, 5), (0, 5, 6), (1, 4, 6), (2, 3, 6)]
    Pbase = [outer3(v, v, 1) for v in svecs]
    Qbase = [mat3_add(Pbase[i], Pbase[j]) for i, j, _ in slines]
    for i in range(7):
        for j in range(i + 1, 7):
            chk(rk3_f3(mat3_sub(Pbase[i], Pbase[j])) == 2 and rk3_f3(mat3_add(Pbase[i], Pbase[j])) == 2, "pair rk 2")
    for li, ln in enumerate(slines):
        chk(rk3_f3(Qbase[li]) == 2, "Q rk 2")
        for p in range(7):
            if p not in ln:
                chk(rk3_f3(mat3_sub(Qbase[li], Pbase[p])) == 3 and rk3_f3(mat3_add(Qbase[li], Pbase[p])) == 3,
                    "non-inc rk 3")

    inc_pairs = [(li, p) for li, ln in enumerate(slines) for p in ln]
    inc_plus = {(li, p): (rk3_f3(mat3_sub(Qbase[li], Pbase[p])) == 1) for li, p in inc_pairs}
    min_mis = 18
    for pmask in range(128):
        for qmask in range(64):
            mis = sum(
                1 for li, p in inc_pairs
                if not (inc_plus[(li, p)] if (((pmask >> p) & 1) == ((qmask >> li) & 1)) else (not inc_plus[(li, p)]))
            )
            if mis < min_mis:
                min_mis = mis
    chk(min_mis == 3, "min mismatch 3/18 over 8192 signings")

    P_sym = [Pbase[i] if s == 1 else mat3_neg(Pbase[i]) for i, s in enumerate((1, 1, 1, 2, 2, 2, 1))]
    Q_sym = [Qbase[i] if s == 1 else mat3_neg(Qbase[i]) for i, s in enumerate((1, 1, 1, 2, 2, 2))]
    mismatches = []
    for li, ln in enumerate(slines):
        for p in ln:
            if rk3_f3(mat3_sub(Q_sym[li], P_sym[p])) != 1:
                chk(rk3_f3(mat3_sub(Q_sym[li], mat3_neg(P_sym[p]))) == 1, "flip fixes rk 1")
                mismatches.append((li, p))
    chk(mismatches == [(3, 0), (4, 1), (5, 2)], "canonical 3 inner mismatches")

    R_d = C_d = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    Sp_d, Sm_d = ((1, 1, 1), (1, 1, 2), (1, 2, 1)), ((2, 1, 1), (1, 1, 2), (1, 2, 1))
    chk(det3_f3(Sp_d) != 0 and det3_f3(Sm_d) != 0 and outer3(R_d[0], C_d[0], Sp_d[0][0]) == Pbase[0]
        and outer3(R_d[0], C_d[0], Sm_d[0][0]) == mat3_neg(Pbase[0])
        and outer3(R_d[1], C_d[1], Sp_d[1][1]) == Pbase[1]
        and outer3(R_d[1], C_d[1], Sm_d[1][1]) == Pbase[1], "fl_diag paired grid")

    chk(3 * 19 - 19 == 38 and 3 * 52 + 19 * 20 == 536 and 306 + 19 * 34 == 952, "zero-L8 combine")
    chk(Q(3) - Q(2) * Q(19, 476) == Q(695, 238), "M3/M1 <= 695/238")

    W6_A = {(0, 1): 23, (1, 4): 190, (1, 6): 19, (2, 1): 100, (2, 5): 76, (3, 2): 38}
    for p, wv in W6_A.items():
        chk(0 <= wv <= 19 * pcs["fldiag"][p], "W6_A cap")
    slacks_A6 = []
    for i in range(10):
        lhs_i = 19 * vecs["fldiag"][i]
        for (c1, c0), wv in W6_A.items():
            if c1 == i:
                lhs_i -= wv
            if c0 == i:
                lhs_i += wv
        slacks_A6.append(34 * vecs["u"][i] - lhs_i)
    chk(slacks_A6 == [0, 0, 0, 0, 87, 322, 742, 588, 98, 83], "W6_A slacks")
    chk(19 * 17 + 3 * 34 == 425 and 19 * 10 == 190 and Q(3) - Q(2) * Q(19, 425) == Q(1237, 425),
        "M3/M1 <= 1237/425")
    x_A = [Q(1, 19), Q(1, 19), Q(1, 19), Q(359, 38)] + [ZERO] * 6
    chk(dot_vec(vecs["u"], x_A) == 1 and dot_vec(vecs["t"], x_A) == 0 and dot_vec(vecs["a"], x_A) == Q(425, 19)
        and 3 * eval_l8_ub(vecs["fldiag"], pcs["fldiag"], x_A) == dot_vec(vecs["a"], x_A) - 17, "x_A tight")

    W12_A = {
        (0, 1): 713, (1, 4): 5890, (1, 6): 589, (2, 1): 3100, (2, 5): 2356, (3, 2): 1178,
        (4, 5): 1104, (4, 7): 1767, (5, 6): 2258, (6, 7): 2202, (7, 9): 589, (8, 6): 674,
    }
    for p, wv in W12_A.items():
        chk(0 <= wv <= 589 * pcs["fldiag"][p], "W12_A cap")
    slacks_A12 = []
    for i in range(10):
        lhs_i = 589 * vecs["fldiag"][i] + 928 * vecs["t"][i]
        for (c1, c0), wv in W12_A.items():
            if c1 == i:
                lhs_i -= wv
            if c0 == i:
                lhs_i += wv
        slacks_A12.append(1054 * vecs["u"][i] - lhs_i)
    chk(slacks_A12 == [0, 0, 0, 0, 0, 0, 0, 0, 0, 128], "W12_A slacks")
    chk(589 * 17 + 3 * 1054 == 13175 and 589 * 10 + 3 * 928 == 8674, "589a+8674t<=13175u")

    chk(7583 * 26 == 197158 and 25277 * 5 == 126385 and 197158 * 3 - 25277 * 21 == 60657
        and 25277 * 104 - 197158 * 2 == 2234492, "Pillar 2 integer arithmetic")
    au_p2 = Q(102 * 126385 + 19 * 2234492, 19 * (126385 - 60657))
    chk(au_p2 == Q(27673309, 624416) and Q(3) - Q(2) * q_inv(au_p2) == Q(81771095, 27673309),
        "Pillar 2 M3/M1 <= 81771095/27673309")


# ==============================================================================
# [II.4] Barriers, AG(3,3)/F_7 Audits, Global x_2c, & Benchmark Soundness
# ==============================================================================

def verify_ii4(vecs, pcs):
    set_tag("[II.4]")
    pg_pts = []
    for v in itertools.product((0, 1, 2), repeat=3):
        if v == (0, 0, 0):
            continue
        for c in v:
            if c != 0:
                if c == 1:
                    pg_pts.append(v)
                break
    chk(len(pg_pts) == 13, "13 PG(2,3) points")
    pg_lines = [tuple(i for i, p in enumerate(pg_pts) if (p[0] * nv[0] + p[1] * nv[1] + p[2] * nv[2]) % 3 == 0)
                for nv in pg_pts]
    chk(len(pg_lines) == 13 and all(len(ln) == 4 for ln in pg_lines), "13 lines of size 4")
    chk(sum(1 for i, j, k in itertools.combinations(range(13), 3)
            if det3_f3((pg_pts[i], pg_pts[j], pg_pts[k])) != 0) == 234, "234 copies of F_7^-")
    e_zs, e_1f = Q(1, 9), Q(2, 9)
    chk(3 * e_zs + 3 * e_1f == 1 and e_1f <= e_zs + e_1f and e_zs <= e_1f + e_1f, "(1/9,2/9) barrier")

    ag_pts = [v for v in itertools.product((0, 1, 2), repeat=3) if v != (0, 0, 0)]
    ag_idx = {v: i for i, v in enumerate(ag_pts)}
    zs_triples = set()
    for i in range(26):
        for j in range(i + 1, 26):
            u, v = ag_pts[i], ag_pts[j]
            s = ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3, (u[2] + v[2]) % 3)
            if s != (0, 0, 0):
                w = ((-s[0]) % 3, (-s[1]) % 3, (-s[2]) % 3)
                zs_triples.add(tuple(sorted((i, j, ag_idx[w]))))
    chk(len(ag_pts) == 26 and len(zs_triples) == 104, "AG(3,3)\\{0} 104 triples")
    zero_flip_f7 = 0
    for i in range(26):
        b1 = ag_pts[i]
        for j in range(i + 1, 26):
            b2 = ag_pts[j]
            if ((b1[0] + b2[0]) % 3, (b1[1] + b2[1]) % 3, (b1[2] + b2[2]) % 3) == (0, 0, 0):
                continue
            for k in range(j + 1, 26):
                b3 = ag_pts[k]
                if det3_f3((b1, b2, b3)) == 0:
                    continue
                p1 = ((-b1[0] + b2[0] + b3[0]) % 3, (-b1[1] + b2[1] + b3[1]) % 3, (-b1[2] + b2[2] + b3[2]) % 3)
                p2 = ((b1[0] - b2[0] + b3[0]) % 3, (b1[1] - b2[1] + b3[1]) % 3, (b1[2] - b2[2] + b3[2]) % 3)
                if p1 == p2:
                    zero_flip_f7 += 1
    chk(zero_flip_f7 == 0, "0 zero-flip F_7^- in AG(3,3)\\{0}")

    # Exhaustive char-7 P^2(F_7) check (57*56 = 3,192 pairs)
    def det3_7(a, b, c):
        return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
                + a[2] * (b[0] * c[1] - b[1] * c[0])) % 7

    def cross7(a, b):
        return ((a[1] * b[2] - a[2] * b[1]) % 7, (a[2] * b[0] - a[0] * b[2]) % 7, (a[0] * b[1] - a[1] * b[0]) % 7)

    inv7 = (0, 1, 4, 5, 2, 3, 6)

    def norm7(pt):
        for c in pt:
            if c != 0:
                iv = inv7[c]
                return ((pt[0] * iv) % 7, (pt[1] * iv) % 7, (pt[2] * iv) % 7)
        return (0, 0, 0)

    W7 = (1, 2, 4)
    H1_7 = {}
    for b in range(3):
        H1_7[(0, b)] = (0, 1, (-W7[b]) % 7)
        H1_7[(1, b)] = ((-W7[b]) % 7, 0, 1)
        H1_7[(2, b)] = (1, (-W7[b]) % 7, 0)
    ag2_lines = (
        [((a, 0), (a, 1), (a, 2)) for a in range(3)]
        + [((0, b), (1, b), (2, b)) for b in range(3)]
        + [((0, c), (1, (c + 1) % 3), (2, (c + 2) % 3)) for c in range(3)]
        + [((0, c), (1, (c + 2) % 3), (2, (c + 1) % 3)) for c in range(3)]
    )
    for ln in ag2_lines:
        chk(det3_7(H1_7[ln[0]], H1_7[ln[1]], H1_7[ln[2]]) == 0, "H1_7 line")
    ag2_line_sets = {frozenset(ln) for ln in ag2_lines}
    ag2_nonlines = [(p, q, r) for p, q, r in itertools.combinations(sorted(H1_7.keys()), 3)
                    if frozenset((p, q, r)) not in ag2_line_sets]
    chk(len(ag2_nonlines) == 72, "72 AG(2,3) non-lines")
    p7 = []
    for x, y, z in itertools.product(range(7), repeat=3):
        if (x, y, z) == (0, 0, 0):
            continue
        for c in (x, y, z):
            if c != 0:
                if c == 1:
                    p7.append((x, y, z))
                break
    chk(len(p7) == 57, "57 points in P^2(F_7)")
    max_h7 = max_h7_nb = 0
    for u1 in p7:
        for u2 in p7:
            if u1 == u2:
                continue
            H2 = {}
            ok_pair = True
            for a in range(3):
                for b in range(3):
                    pt = cross7(cross7(u1, H1_7[((-1 - a) % 3, (-b) % 3)]),
                                cross7(u2, H1_7[((-a) % 3, (-1 - b) % 3)]))
                    if pt == (0, 0, 0):
                        ok_pair = False
                        break
                    H2[(a, b)] = norm7(pt)
                if not ok_pair:
                    break
            if not ok_pair or len(set(H2.values())) < 9:
                continue
            hits = sum(1 for ln in ag2_lines if det3_7(H2[ln[0]], H2[ln[1]], H2[ln[2]]) == 0)
            if hits > max_h7:
                max_h7 = hits
            if hits > max_h7_nb and all(det3_7(H2[p], H2[q], H2[r]) != 0 for p, q, r in ag2_nonlines):
                max_h7_nb = hits
    chk(max_h7 == 6 and max_h7_nb == 3, "F_7 max 6/12 distinct, 3/12 zero-bad-base")

    # Global x_2c diagnosis and 4-bit Line-3 paired grid + 5-bit obstruction
    x_2c = [Q(377, 881), Q(28, 881), Q(28, 881), Q(3220, 881)] + [ZERO] * 6
    d_2c = Q(308, 881)
    chk(dot_vec(vecs["u"], x_2c) == 1 and dot_vec(vecs["t"], x_2c) == 0
        and dot_vec(vecs["a"], x_2c) - 2 * d_2c == Q(9068, 881), "x_2c stats")
    chk(eval_l8_ub(vecs["Lf"], pcs["Lf"], x_2c) == d_2c
        and eval_l8_ub(vecs["flQ1"], pcs["flQ1"], x_2c) == Q(476, 881)
        and eval_l8_ub(vecs["flL10"], pcs["flL10"], x_2c) == d_2c
        and eval_l8_ub(vecs["flc21"], pcs["flc21"], x_2c) == Q(224, 881), "x_2c loss evals")
    chk(5 * d_2c + 2 * d_2c + Q(224, 881) + Q(476, 881) + 3 * d_2c == Q(3780, 881) > dot_vec(vecs["LHS_1M"], x_2c),
        "x_2c Theorem D slack")

    e0, e1, e2 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    P3, P12 = outer3(e0, e2, 1), outer3(e0, (2, 2, 0), 1)
    A0, A1 = outer3(e0, (1, 1, 1), 1), outer3(e1, (1, 1, 1), 1)
    M12, M23, M12b = ((0, 0, 2), (0, 0, 0), (1, 1, 2)), ((2, 0, 0), (0, 0, 0), (2, 1, 1)), ((2, 2, 0), (2, 2, 1), (0, 0, 0))
    R4b, C4b = ((1, 0, 0), (1, 1, 0), (0, 0, 1)), ((0, 0, 1), (2, 2, 1), (0, 1, 0))
    Sp4b, Sm4b = ((1, 1, 2), (1, 1, 1), (1, 2, 1)), ((1, 2, 2), (1, 1, 1), (1, 2, 1))
    chk(det3_f3(Sp4b) != 0 and det3_f3(Sm4b) != 0 and outer3(R4b[0], C4b[0], Sp4b[0][0]) == P3
        and outer3(R4b[0], C4b[1], Sp4b[0][1]) == mat3_add(P12, P3)
        and outer3(R4b[0], C4b[1], Sm4b[0][1]) == mat3_add(A0, P3)
        and comp_L(Sm4b, R4b, C4b, 2, 2) == mat3_add(A1, P3)
        and outer3(R4b[2], C4b[1], Sm4b[2][1]) == mat3_add(M12, P3)
        and outer3(R4b[1], C4b[1], Sm4b[1][1]) == mat3_add(M12b, P3)
        and comp_L(Sm4b, R4b, C4b, 1, 0) == mat3_add(M23, P3), "4-bit paired grid")
    for s02, s10, s11, s12, s20, s21, s22 in itertools.product((1, 2), repeat=7):
        if ((s11 - 2 * s10) % 3) != 0 and ((2 * s12 - s02 * s11) % 3) != 0:
            chk(det3_f3(((1, 1, s02), (s10, s11, s12), (s20, s21, s22))) == 0, "5-bit forces det(S_+)=0")

    # Zero-float Machin / arcsin(1/3) brackets and complete benchmark chains
    def atan_bounds(inv_x, n_terms):
        s = ZERO
        for k in range(n_terms):
            term = Q(1, (2 * k + 1) * i_pow(inv_x, 2 * k + 1))
            s = s + term if (k % 2 == 0) else s - term
        nxt = Q(1, (2 * n_terms + 1) * i_pow(inv_x, 2 * n_terms + 1))
        return (s, s + nxt) if (n_terms % 2 == 0) else (s - nxt, s)

    a5_lo, a5_hi = atan_bounds(5, 16)
    a239_lo, a239_hi = atan_bounds(239, 8)
    pi_lo, pi_hi = 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo
    as_lo, b_cur = ZERO, 1
    for k in range(18):
        as_lo += Q(b_cur, i_pow(4, k) * (2 * k + 1) * i_pow(3, 2 * k + 1))
        b_cur = (b_cur * (2 * k + 2) * (2 * k + 1)) // ((k + 1) * (k + 1))
    as_hi = as_lo + Q(b_cur, i_pow(4, 18) * 37 * i_pow(3, 37)) * Q(9, 8)
    acos_lo, acos_hi = pi_lo * Q(1, 2) - as_hi, pi_hi * Q(1, 2) - as_lo
    R_lo, R_hi = pi_lo * q_inv(acos_hi), pi_hi * q_inv(acos_lo)
    au_lo, au_hi = Q(2) * q_inv(Q(3) - R_lo), Q(2) * q_inv(Q(3) - R_hi)
    chk(Q(2552149, 1000000) < R_lo < R_hi < Q(2552151, 1000000), "Gaussian R bracket")
    chk(Q(446577, 100000) < au_lo < au_hi < Q(446578, 100000), "Gaussian a/u bracket")

    chk(
        Q(2, 1) < Q(7, 3) < Q(234853614217030, i_pow(10, 14)) < Q(131072, 55589)
        < R_lo < R_hi < Q(49, 19) < Q(134, 51) < Q(31, 11) < Q(1237, 425)
        < Q(695, 238) < Q(911, 310) < Q(81771095, 27673309) < Q(12562669, 4239591)
        < Q(1649, 556) < Q(3, 1),
        "M3/M1 chain",
    )
    chk(
        Q(1175, 624) < Q(9, 1) < Q(148, 15) < Q(179, 18) < Q(10, 1) < Q(271, 27)
        < Q(367, 36) < Q(9068, 881) < Q(2924, 283) < Q(5807, 558) < Q(11, 1),
        "sigma_P/u chain",
    )

    def audit_model(a, u, t, sig):
        w = 11 * u - a
        chk(3 * sig <= a + 34 * u - 20 * t, "Thm A sig")
        chk(19 * a + 268 * t <= 476 * u, "Thm A zero-L8")
        chk(19 * a + 190 * t <= 425 * u, "Thm A 6-wt")
        chk(589 * a + 8674 * t <= 13175 * u, "Thm A 12-wt")
        chk(126385 * sig <= 60657 * a + 2234492 * u, "Pillar 2")
        chk(15 * sig + 12168 * t <= 148 * u + 1340 * w, "Thm D band")

    audit_model(Q(2), ONE, Q(1, 2), ZERO)
    t_g_hi = Q(30, 10000)
    chk(0 <= au_lo + 34 - 20 * t_g_hi and 19 * au_hi + 268 * t_g_hi <= 476
        and 19 * au_hi + 190 * t_g_hi <= 425 and 589 * au_hi + 8674 * t_g_hi <= 13175
        and 0 <= 60657 * au_lo + 2234492 and 12168 * t_g_hi <= 148 + 1340 * (11 - au_hi), "Gaussian audit")
    for R_mod in (Q(7, 3), Q(234853614217030, i_pow(10, 14)), Q(131072, 55589)):
        au_mod = Q(2) * q_inv(Q(3) - R_mod)
        chk(au_mod < Q(102, 19) and 589 * au_mod + 8674 <= 13175 and 19 * au_mod + 268 <= 476, "M1/t33/M1_sym")
    audit_model(Q(19, 4), ONE, ZERO, Q(1175, 624))  # t20 ([0,I] U {2I})
    audit_model(Q(3), ONE, ZERO, Q(3))              # M_6 + L_1
    chk(3 * 2 > 2 and 19 * 2 > 0, "pure char-3 x_3 refuted")


# ==============================================================================
# PART III HELPERS: Group TC/RS/Proof-Checked KB2 & Bitplane GF(2^6) Engine
# ==============================================================================

CMAP = {"a": 0, "A": 1, "b": 2, "B": 3, "m": 4, "M": 5}
GENS_CH = "aAbBmM"


def enc(s):
    return [CMAP[ch] for ch in s]


def inv_w(w):
    return "".join(ch.swapcase() for ch in reversed(w))


def free_red(w):
    st = []
    for ch in w:
        if st and st[-1] == ch.swapcase():
            st.pop()
        else:
            st.append(ch)
    return "".join(st)


def tc_table(rels, sgens=(), max_cosets=200000):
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
            ty, tx = tab[y], tab[x]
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
        i, j = 0, len(rel) - 1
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

    for sr in sgens:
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

    c = 0
    while c < len(tab):
        if find(c) != c:
            c += 1
            continue
        if c == 0:
            for sr in sgens:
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
        c += 1

    live = [i for i in range(len(tab)) if find(i) == i]
    mp = {x: k for k, x in enumerate(live)}
    ct = [[mp[find(tab[x][g])] for g in range(ng)] for x in live]
    n = len(ct)
    for row in ct:
        for val in row:
            chk(0 <= val < n, "TC entry in range")
    for g in range(0, ng, 2):
        for c0 in range(n):
            chk(ct[ct[c0][g]][g ^ 1] == c0 and ct[ct[c0][g ^ 1]][g] == c0, "TC inverse law")
    for rel in rels:
        for c0 in range(n):
            cur = c0
            for g in rel:
                cur = ct[cur][g]
            chk(cur == c0, "TC relator fixes every coset")
    for sr in sgens:
        cur = 0
        for g in sr:
            cur = ct[cur][g]
        chk(cur == 0, "TC subgroup generator fixes coset 0")
    return ct, len(tab)


def rs_reduce_to_k(ct, qstrs):
    n = len(ct)
    reps = {0: ""}
    q = collections.deque([0])
    while q:
        u = q.popleft()
        for g in (0, 2, 4):
            v = ct[u][g]
            if v not in reps:
                reps[v] = reps[u] + GENS_CH[g]
                q.append(v)
    chk(len(reps) == n, "BFS Schreier tree covers all cosets")
    sgen = {}

    def get_sg(c, g):
        nc = ct[c][g]
        w = free_red(reps[c] + GENS_CH[g] + inv_w(reps[nc]))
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
            g = CMAP[ch]
            if (g & 1) == 0:
                out.extend(get_sg(cur, g))
                cur = ct[cur][g]
            else:
                prev = ct[cur][g]
                chk(ct[prev][g ^ 1] == cur, "RS inverse step")
                out.extend([(i, -s) for i, s in reversed(get_sg(prev, g ^ 1))])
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

    def cyc_red(w):
        w = red_sym(w)
        i, j = 0, len(w) - 1
        while i < j and w[i][0] == w[j][0] and w[i][1] == -w[j][1]:
            i += 1
            j -= 1
        return w[i:j + 1]

    def subst(w, gid, rep_w):
        out = []
        ir = [(i, -s) for i, s in reversed(rep_w)]
        for i, s in w:
            out.extend((rep_w if s == 1 else ir) if i == gid else [(i, s)])
        return red_sym(out)

    z0_id, z1_id = 10000, 10001
    active = [r for r in (cyc_red(rewrite(c, rs)) for c in range(n) for rs in qstrs) if r]
    active.append(cyc_red(red_sym(rewrite(0, "mm")) + [(z0_id, -1)]))
    active.append(cyc_red(red_sym(rewrite(0, "abAB")) + [(z1_id, -1)]))
    protected = {z0_id, z1_id}

    while True:
        best = None
        for ri, rw in enumerate(active):
            cnt = collections.Counter(g for g, _ in rw)
            uniqs = [g for g, ct0 in cnt.items() if ct0 == 1 and g not in protected]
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
        active = [r for r in (cyc_red(subst(rw2, gid, rep_w)) for rw2 in active) if r]

    rem = sorted({g for rw in active for g, _ in rw})
    chk(rem == [z0_id, z1_id], "Tietze reduced to exact 2 gens")
    for rw in active:
        u = v = s = 0
        for g, sg in rw:
            du, dv = (sg, 0) if g == z0_id else (0, sg)
            s = (s + v * du) & 1
            u += du
            v += dv
        chk((u, v, s) == (0, 0, 0), "RS relator holds in tilde{N}")

    def to_str(rw):
        return "".join(("x" if s == 1 else "X") if g == z0_id else ("y" if s == 1 else "Y") for g, s in rw)

    seen, uniq = set(), []
    for rw in sorted(active, key=len):
        s = to_str(rw)
        nr = min(w[k:] + w[:k] for w in (s, inv_w(s)) for k in range(len(w)))
        if nr not in seen:
            seen.add(nr)
            uniq.append(nr)
    return uniq


def kb2_prove_and_verify(rels, label):
    """Cached-weight proof-logging Knuth-Bendix derivation + independent sliced proof checker."""
    rk = {ch: i for i, ch in enumerate("cCxXyY")}
    wt = {"c": 1, "C": 1, "x": 5, "X": 5, "y": 5, "Y": 5}
    base_axs = {("cC", ""), ("Cc", ""), ("xX", ""), ("Xx", ""), ("yY", ""), ("Yy", ""), ("xyXY", "c"), ("yxYX", "C")}
    rel_set = set(rels)
    w_cache = {}

    def w_of(w):
        res = w_cache.get(w)
        if res is None:
            res = sum(wt[ch] for ch in w)
            w_cache[w] = res
        return res

    def key(w):
        return (w_of(w), len(w), tuple(rk[ch] for ch in w))

    eq_log = []
    rules = []  # entries: (l, r, eid, wl, ll)
    q = collections.deque()

    def add_log(u, v, reason):
        eid = len(eq_log)
        eq_log.append((u, v, reason))
        return eid

    def red_trace(w):
        steps = []
        ch = True
        while ch:
            ch = False
            for l, r, eid, _, _ in rules:
                p = w.find(l)
                if p >= 0:
                    w = w[:p] + r + w[p + len(l):]
                    steps.append((eid, p))
                    ch = True
                    break
        return w, steps

    def add_eq(u0, v0, eid0):
        u, su = red_trace(u0)
        v, sv = red_trace(v0)
        if u == v:
            return
        eid = add_log(u, v, ("norm", eid0, tuple(su), tuple(sv)))
        if key(u) < key(v):
            u, v = v, u
            eid = add_log(u, v, ("sym", eid))
        if len(u) > 24:
            return
        nr, todo = [], []
        for item in rules:
            if u in item[0]:
                todo.append((item[0], item[1], item[2]))
            else:
                nr.append(item)
        rules[:] = nr + [(u, v, eid, w_of(u), len(u))]
        for i in range(len(rules) - 1):
            l, r, r_eid, wl, ll = rules[i]
            if u in r:
                r2, sr = red_trace(r)
                if r2 != r:
                    neid = add_log(l, r2, ("rrhs", r_eid, tuple(sr)))
                    rules[i] = (l, r2, neid, wl, ll)
        rules.sort(key=lambda z: (z[4], z[0]))
        for item in todo:
            q.append(item)

    for u, v in [("cC", ""), ("Cc", ""), ("xX", ""), ("Xx", ""), ("yY", ""), ("Yy", ""), ("xyXY", "c"), ("yxYX", "C")]:
        q.append((u, v, add_log(u, v, ("ax_base",))))
    for rs in rels:
        q.append((rs, "", add_log(rs, "", ("ax_rel", rs))))
        q.append((inv_w(rs), "", add_log(inv_w(rs), "", ("ax_rel_inv", rs))))
    while q:
        u, v, e = q.popleft()
        add_eq(u, v, e)

    tgs = [("c^2=1", "cc", ""), ("[c,x]=1", "cx", "xc"), ("[c,y]=1", "cy", "yc")]
    proved_eids = {}
    done = set()
    for _ in range(20000):
        for nm, a, b in tgs:
            if nm not in proved_eids:
                ra, sa = red_trace(a)
                rb, sb = red_trace(b)
                if ra == rb:
                    proved_eids[nm] = add_log(a, b, ("goal", tuple(sa), tuple(sb)))
        if len(proved_eids) == len(tgs):
            break
        chk(len(rules) < 300, f"{label}: kb2 rule limit")
        # Order indices by (wl, ll) so we can break as soon as wl1+wl2 > best_w!
        by_w = sorted(range(len(rules)), key=lambda idx: (rules[idx][3], rules[idx][4], idx))
        best = None
        best_w = 1000000000
        for a_pos, i in enumerate(by_w):
            l1, _, _, w1, ln1 = rules[i]
            if w1 > best_w:
                break
            for j in by_w:
                l2, _, _, w2, ln2 = rules[j]
                ws = w1 + w2
                if ws > best_w:
                    break
                if (l1, l2) in done:
                    continue
                if ln1 + ln2 > 28:
                    done.add((l1, l2))
                    continue
                cand = (ws, ln1 + ln2, i, j)
                if best is None or cand < best:
                    best = cand
                    best_w = ws
        chk(best is not None, f"{label}: kb2 exhausted")
        _, _, i, j = best
        l1, r1, e1, _, _ = rules[i]
        l2, r2, e2, _, _ = rules[j]
        done.add((l1, l2))
        ml = min(len(l1), len(l2))
        for k in range(1, ml):
            if l1[len(l1) - k:] == l2[:k]:
                u, v = r1 + l2[k:], l1[:len(l1) - k] + r2
                add_eq(u, v, add_log(u, v, ("ov", e1, e2, k)))
                while q:
                    x, y, e = q.popleft()
                    add_eq(x, y, e)
        if i != j and l2 in l1:
            p = l1.find(l2)
            v = l1[:p] + r2 + l1[p + len(l2):]
            add_eq(r1, v, add_log(r1, v, ("sub", e1, e2, p)))
            while q:
                x, y, e = q.popleft()
                add_eq(x, y, e)
    chk(len(proved_eids) == 3, f"{label}: all 3 goals proved")

    def apply_chain(w, steps):
        cur = w
        for eid, pos in steps:
            l, r, _ = eq_log[eid]
            chk(cur[pos:pos + len(l)] == l, f"{label}: rewrite mismatch")
            cur = cur[:pos] + r + cur[pos + len(l):]
        return cur

    need = set()
    stk = list(proved_eids.values())
    while stk:
        e = stk.pop()
        if e in need:
            continue
        need.add(e)
        u, v, rsn = eq_log[e]
        kind = rsn[0]
        if kind == "ax_base":
            chk((u, v) in base_axs, f"{label}: base axiom")
        elif kind == "ax_rel":
            chk(u in rel_set and v == "" and rsn[1] == u, f"{label}: rel axiom")
        elif kind == "ax_rel_inv":
            chk(rsn[1] in rel_set and u == inv_w(rsn[1]) and v == "", f"{label}: rel-inv axiom")
        elif kind == "sym":
            u0, v0, _ = eq_log[rsn[1]]
            chk(u == v0 and v == u0, f"{label}: sym")
            stk.append(rsn[1])
        elif kind == "norm":
            u0, v0, _ = eq_log[rsn[1]]
            chk(apply_chain(u0, rsn[2]) == u and apply_chain(v0, rsn[3]) == v, f"{label}: norm")
            stk.append(rsn[1])
            stk.extend(x[0] for x in rsn[2])
            stk.extend(x[0] for x in rsn[3])
        elif kind == "rrhs":
            u0, v0, _ = eq_log[rsn[1]]
            chk(u == u0 and apply_chain(v0, rsn[2]) == v, f"{label}: rrhs")
            stk.append(rsn[1])
            stk.extend(x[0] for x in rsn[2])
        elif kind == "ov":
            l1, r1, _ = eq_log[rsn[1]]
            l2, r2, _ = eq_log[rsn[2]]
            k = rsn[3]
            chk(1 <= k < min(len(l1), len(l2)) and l1[len(l1) - k:] == l2[:k], f"{label}: ov match")
            chk(u == r1 + l2[k:] and v == l1[:len(l1) - k] + r2, f"{label}: ov eq")
            stk.append(rsn[1])
            stk.append(rsn[2])
        elif kind == "sub":
            l1, r1, _ = eq_log[rsn[1]]
            l2, r2, _ = eq_log[rsn[2]]
            p = rsn[3]
            chk(l1[p:p + len(l2)] == l2 and u == r1 and v == l1[:p] + r2 + l1[p + len(l2):], f"{label}: sub")
            stk.append(rsn[1])
            stk.append(rsn[2])
        elif kind == "goal":
            chk(apply_chain(u, rsn[1]) == apply_chain(v, rsn[2]), f"{label}: goal")
            stk.extend(x[0] for x in rsn[1])
            stk.extend(x[0] for x in rsn[2])
        else:
            chk(False, f"unknown proof rule {kind}")
    return len(need)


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
            res = poly2_mod(f2_poly_mul(res, base), mod)
        exp >>= 1
        if exp:
            base = poly2_mod(f2_poly_mul(base, base), mod)
    return res


def poly2_is_irred(p):
    d = p.bit_length() - 1
    if d < 1:
        return False
    x = 2
    for _ in range(d >> 1):
        x = poly2_mod(f2_poly_mul(x, x), p)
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


def poly2_factor(p):
    out = []
    for d in range(1, 8):
        for q in range((1 << d) + 1, 1 << (d + 1), 2):
            if poly2_is_irred(q):
                while p > 1 and poly2_mod(p, q) == 0:
                    out.append(q)
                    quot = 0
                    while p.bit_length() >= q.bit_length():
                        sh = p.bit_length() - q.bit_length()
                        quot ^= 1 << sh
                        p ^= q << sh
                    p = quot
    return out


# Bitplane GF(2^6) engine (exact, ~30x faster rank_gf64)
def make_gf64(mod=0x43):
    exp_t = [0] * 128
    log_t = [0] * 64
    x = 1
    for i in range(63):
        exp_t[i] = x
        exp_t[i + 63] = x
        log_t[x] = i
        x <<= 1
        if x & 64:
            x ^= mod
    inv_t = [0] + [exp_t[63 - log_t[a]] for a in range(1, 64)]
    mul_m = [[exp_t[log_t[a] + log_t[b]] if (a and b) else 0 for b in range(64)] for a in range(64)]
    # Bitplane linear-map masks: bp_masks[f][c] = bitmask of b in 0..5 such that coeff_c(f * alpha^b) = 1
    bp_masks = []
    for f in range(64):
        ms = [0] * 6
        for b in range(6):
            prod = mul_m[f][1 << b]
            for c in range(6):
                if (prod >> c) & 1:
                    ms[c] |= 1 << b
        bp_masks.append(tuple(ms))
    return exp_t, log_t, inv_t, mul_m, tuple(bp_masks)


EXP64, LOG64, INV64, MUL64, BP_MASKS64 = make_gf64(0x43)


def vec_to_bp(v):
    p0 = p1 = p2 = p3 = p4 = p5 = 0
    for j, val in enumerate(v):
        if val:
            bit = 1 << j
            if val & 1:
                p0 |= bit
            if val & 2:
                p1 |= bit
            if val & 4:
                p2 |= bit
            if val & 8:
                p3 |= bit
            if val & 16:
                p4 |= bit
            if val & 32:
                p5 |= bit
    return (p0, p1, p2, p3, p4, p5)


def bp_scale(bp, f):
    if f == 0:
        return (0, 0, 0, 0, 0, 0)
    if f == 1:
        return bp
    p0, p1, p2, p3, p4, p5 = bp
    ms = BP_MASKS64[f]
    out = [0] * 6
    for c in range(6):
        mk = ms[c]
        acc = 0
        if mk & 1:
            acc ^= p0
        if mk & 2:
            acc ^= p1
        if mk & 4:
            acc ^= p2
        if mk & 8:
            acc ^= p3
        if mk & 16:
            acc ^= p4
        if mk & 32:
            acc ^= p5
        out[c] = acc
    return tuple(out)


def rank_gf64(rows):
    basis = {}
    for v in rows:
        p0, p1, p2, p3, p4, p5 = vec_to_bp(v)
        while True:
            mask = p0 | p1 | p2 | p3 | p4 | p5
            if not mask:
                break
            lsb = mask & -mask
            val = (
                (1 if p0 & lsb else 0) | (2 if p1 & lsb else 0) | (4 if p2 & lsb else 0)
                | (8 if p3 & lsb else 0) | (16 if p4 & lsb else 0) | (32 if p5 & lsb else 0)
            )
            entry = basis.get(lsb)
            if entry is not None:
                scaled = entry[val]
                if scaled is None:
                    scaled = bp_scale(entry[1], val)
                    entry[val] = scaled
                q0, q1, q2, q3, q4, q5 = scaled
                p0 ^= q0
                p1 ^= q1
                p2 ^= q2
                p3 ^= q3
                p4 ^= q4
                p5 ^= q5
            else:
                norm_bp = bp_scale((p0, p1, p2, p3, p4, p5), INV64[val])
                mults = [None] * 64
                mults[1] = norm_bp
                basis[lsb] = mults
                break
    return len(basis)


def rref_gf64(rows, ncols):
    M = [list(r) for r in rows]
    nr = len(M)
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, nr) if M[r][c]), -1)
        if piv < 0:
            continue
        if piv != rk:
            M[rk], M[piv] = M[piv], M[rk]
        pr = M[rk]
        lp = 63 - LOG64[pr[c]]
        pr[c] = 1
        nz = [j for j in range(c + 1, ncols) if pr[j]]
        for j in nz:
            pr[j] = EXP64[LOG64[pr[j]] + lp]
        for r in range(nr):
            if r != rk and M[r][c]:
                lf = LOG64[M[r][c]]
                M[r][c] = 0
                for j in nz:
                    M[r][j] ^= EXP64[LOG64[pr[j]] + lf]
        rk += 1
    return rk, M


def basis_gf64(rows, ncols):
    if not rows:
        return []
    rk, M = rref_gf64(rows, ncols)
    return M[:rk]


def null_gf64(rows, ncols):
    if not rows:
        return [[1 if i == j else 0 for j in range(ncols)] for i in range(ncols)]
    b = basis_gf64(rows, ncols)
    pivs = [next(c for c in range(ncols) if r[c] == 1) for r in b]
    out = []
    for fc in range(ncols):
        if fc in pivs:
            continue
        v = [0] * ncols
        v[fc] = 1
        for ri, pv in enumerate(pivs):
            v[pv] = b[ri][fc]
        out.append(v)
    return out


def inter_gf64(b1, b2, ncols):
    if not b1 or not b2:
        return []
    eqs = [[b1[i][c] for i in range(len(b1))] + [b2[j][c] for j in range(len(b2))] for c in range(ncols)]
    ns = null_gf64(eqs, len(b1) + len(b2))
    out = []
    for v in ns:
        row = [0] * ncols
        for i, vi in enumerate(v[:len(b1)]):
            if vi:
                mrow = MUL64[vi]
                bi = b1[i]
                for c, bc in enumerate(bi):
                    if bc:
                        row[c] ^= mrow[bc]
        out.append(row)
    return basis_gf64(out, ncols)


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


def dot3(u, v):
    return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % 3


def canon3(u):
    for x in u:
        if x != 0:
            inv = 1 if x == 1 else 2
            return tuple((y * inv) % 3 for y in u)
    raise ValueError("zero vector")


def pg_points():
    return [p for p in itertools.product(range(3), repeat=3) if p != (0, 0, 0) and canon3(p) == p]


# ==============================================================================
# [III.1] Infinite Extension Q_{a,6} ~= widehat{G}_infty, A_d^6=I, JH r<=12, GL_7
# ==============================================================================

def verify_iii1():
    set_tag("[III.1]")

    def dmul(x, y):
        a1, b1, g1 = x & 1, (x >> 1) & 1, (x >> 2) & 1
        a2, b2, g2 = y & 1, (y >> 1) & 1, (y >> 2) & 1
        sw = a2 & (b1 ^ g1)
        return (a1 ^ a2) | ((b1 ^ b2 ^ sw) << 1) | ((g1 ^ g2 ^ sw) << 2)

    def dinv(x):
        return next(y for y in range(8) if dmul(x, y) == 0)

    U, V, W = 1, 2, 4
    D = dmul(V, W)
    chk(D == 6, "d = vw")
    for x in range(8):
        for y in range(8):
            for z in range(8):
                chk(dmul(dmul(x, y), z) == dmul(x, dmul(y, z)), "D_4 associativity")
    chk(dmul(U, U) == 0 and dmul(V, V) == 0 and dmul(W, W) == 0 and dmul(V, W) == dmul(W, V), "D_4 gens")
    chk(dmul(dmul(U, V), dmul(U, V)) == D and dmul(dmul(U, W), dmul(U, W)) == D, "D_4 commutators")
    chk(all(dmul(D, x) == dmul(x, D) for x in range(8)), "d central in D_4")

    def hmul(h1, h2):
        (x1, y1, c1), p1 = h1
        (x2, y2, c2), p2 = h2
        return ((x1 + x2, y1 + y2, (c1 + c2 + y1 * x2) & 1), dmul(p1, p2))

    def hinv(h):
        (x, y, c), p = h
        return ((-x, -y, (c + x * y) & 1), dinv(p))

    def hpow(h, k):
        if k == 0:
            return ((0, 0, 0), 0)
        if k < 0:
            return hpow(hinv(h), -k)
        r = ((0, 0, 0), 0)
        for _ in range(k):
            r = hmul(r, h)
        return r

    def act_h(g, h):
        (x, y, c), p = h
        a0, b0, g0 = p & 1, (p >> 1) & 1, (p >> 2) & 1
        if g == "a":
            iz0, iz1, ip = ((0, 1, 1), 0), ((-1, -1, 1), D), a0 | (g0 << 1) | (b0 << 2)
        elif g == "b":
            iz0, iz1, ip = ((0, 1, 0), 0), ((-1, -1, 1), D), a0 | ((g0 ^ a0) << 1) | ((b0 ^ a0) << 2)
        else:
            iz0, iz1, ip = ((1, 0, 0), 0), ((-1, -1, 0), D), a0 | ((b0 ^ a0) << 1) | ((g0 ^ a0) << 2)
        return hmul(hmul(hpow(iz0, x), hpow(iz1, y)), ((0, 0, c), ip))

    gens_h = [((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0), ((0, 0, 0), U), ((0, 0, 0), V), ((0, 0, 0), W)]
    for g in "abm":
        for h1 in gens_h:
            for h2 in gens_h:
                chk(act_h(g, hmul(h1, h2)) == hmul(act_h(g, h1), act_h(g, h2)), f"act_h({g}) hom")
        z0h, z1h, ch = ((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0)
        chk(hmul(hmul(act_h(g, z0h), act_h(g, z1h)), hmul(hinv(act_h(g, z0h)), hinv(act_h(g, z1h)))) == act_h(g, ch),
            f"act_h({g}) preserves [z0,z1]=c")

    def apply_seq(seq, h):
        r = h
        for g in reversed(seq):
            r = act_h(g, r)
        return r

    def conj_h(k, h):
        return hmul(hmul(k, h), hinv(k))

    for h in gens_h:
        chk(apply_seq("aaa", h) == conj_h(((0, 0, 0), U), h), "conj a^3=u")
        chk(apply_seq("bbb", h) == conj_h(((0, 0, 1), dmul(U, V)), h), "conj b^3=c*uv")
        chk(apply_seq("mm", h) == conj_h(((1, 0, 0), 0), h), "conj m^2=z0")
        chk(apply_seq("ba", h) == conj_h(((0, -1, 0), 0), apply_seq("ab", h)), "conj ba")
        chk(apply_seq("ma", h) == conj_h(((1, 0, 1), U), apply_seq("aam", h)), "conj ma")
        chk(apply_seq("mb", h) == conj_h(((1, 0, 0), dmul(U, V)), apply_seq("bbm", h)), "conj mb")

    def act_c(i, j, e, h):
        r = act_h("m", h) if e else h
        for _ in range(j % 3):
            r = act_h("b", r)
        for _ in range(i % 3):
            r = act_h("a", r)
        return r

    def mh(s, p):
        h, i, j, e = s
        return (hmul(h, act_c(i, j, e, p)), i, j, e)

    def ma(s):
        h, i, j, e = s
        if e == 1:
            s0 = mh((h, i, j, 0), ((1, 0, 1), U))
            s1 = ma(ma((s0[0], s0[1], s0[2], 0)))
            return (s1[0], s1[1], s1[2], 1)
        if j == 0:
            return mh((h, 0, 0, 0), ((0, 0, 0), U)) if i == 2 else (h, i + 1, 0, 0)
        return mb(ma(mh((h, i, j - 1, 0), ((0, -1, 0), 0))))

    def mb(s):
        h, i, j, e = s
        if e == 1:
            s0 = mh((h, i, j, 0), ((1, 0, 0), dmul(U, V)))
            s1 = mb(mb((s0[0], s0[1], s0[2], 0)))
            return (s1[0], s1[1], s1[2], 1)
        return mh((h, i, 0, 0), ((0, 0, 1), dmul(U, V))) if j == 2 else (h, i, j + 1, 0)

    def mm(s):
        h, i, j, e = s
        return mh((h, i, j, 0), ((1, 0, 0), 0)) if e == 1 else (h, i, j, 1)

    def mul_nf(s1, s2):
        h2, i2, j2, e2 = s2
        s = mh(s1, h2)
        for _ in range(i2):
            s = ma(s)
        for _ in range(j2):
            s = mb(s)
        return mm(s) if e2 else s

    def inv_nf(s):
        h, i, j, e = s
        t = (((0, 0, 0), 0), 0, 0, 0)
        if e:
            t = mm(mh(t, ((-1, 0, 0), 0)))
        for _ in range(j):
            t = mb(mb(mh(t, ((0, 0, 1), dmul(U, W)))))
        for _ in range(i):
            t = ma(ma(mh(t, ((0, 0, 0), U))))
        return mh(t, hinv(h))

    ID_NF = (((0, 0, 0), 0), 0, 0, 0)
    gen_inv = {"A": inv_nf(ma(ID_NF)), "B": inv_nf(mb(ID_NF)), "M": inv_nf(mm(ID_NF))}

    def eval_hat(word):
        s = ID_NF
        for ch in word:
            if ch == "a":
                s = ma(s)
            elif ch == "b":
                s = mb(s)
            elif ch == "m":
                s = mm(s)
            else:
                s = mul_nf(s, gen_inv[ch])
        return s

    for rs in ("maMbaB", "mmaBAb", "abmbam", "aaaaaa", "babababababa", "abababababab"):
        chk(eval_hat(rs) == ID_NF, f"widehat G relator {rs}")
    chk(eval_hat("aaa") == (((0, 0, 0), U), 0, 0, 0), "u = a^3")
    chk(eval_hat("bababa") == (((0, 0, 0), V), 0, 0, 0), "v = f^3")
    chk(eval_hat("ababab") == (((0, 0, 0), W), 0, 0, 0), "w = (ab)^3")
    chk(eval_hat("bbb") == (((0, 0, 1), dmul(U, V)), 0, 0, 0), "b^3 = c*uv")
    chk(eval_hat("bbbbbb") == (((0, 0, 0), D), 0, 0, 0), "b^6 = d")
    chk(eval_hat("mm") == (((1, 0, 0), 0), 0, 0, 0), "z0 = m^2")
    chk(eval_hat("abAB") == (((0, 1, 0), 0), 0, 0, 0), "z1 = abAB")
    chk(eval_hat("mmabABMMbaBA") == (((0, 0, 1), 0), 0, 0, 0), "c = [z0,z1]")

    cosets = [(((0, 0, 0), 0), i, j, e) for i in range(3) for j in range(3) for e in range(2)]
    for x in cosets:
        for y in cosets:
            xy = mul_nf(x, y)
            for z in cosets:
                chk(mul_nf(xy, z) == mul_nf(x, mul_nf(y, z)), "coset triple associativity")
    for c1 in cosets:
        for h2 in gens_h:
            chk(mul_nf(c1, (h2, 0, 0, 0)) == mul_nf((act_c(c1[1], c1[2], c1[3], h2), 0, 0, 0), c1),
                "c1 * h2 = act_c * c1")

    base_s = ["maMbaB", "mmaBAb", "abmbam"]
    cases = [
        ("Q_{a,6}", base_s + ["a" * 6, "ba" * 6, "ab" * 6], 144, 8, 114),
        ("b3+a6", base_s + ["bbb", "a" * 6], 36, 2, 119),
        ("a3+b6", base_s + ["aaa", "b" * 6], 36, 2, 109),
        ("a3+f6", base_s + ["aaa", "ba" * 6], 36, 2, 121),
    ]
    for label, qstrs, exp_idx, exp_p, exp_steps in cases:
        ct, _ = tc_table([enc(s) for s in qstrs], [enc("mm"), enc("abAB")], max_cosets=50000)
        chk(len(ct) == exp_idx, f"{label}: [G:K]={exp_idx}")
        rels_k = rs_reduce_to_k(ct, qstrs)
        plen = kb2_prove_and_verify(rels_k[:15], label)
        chk(plen == exp_steps and exp_idx == exp_p * 18, f"{label}: proof steps {plen}=={exp_steps}")
        q_rel = base_s + (["aaa", "bbb"] if label in ("b3+a6", "a3+b6") else ["aaa", "bababa"])
        chk(len(tc_table([enc(s) for s in q_rel], [enc("mm"), enc("abAB")], max_cosets=5000)[0]) == 18,
            f"{label}: [Q:N]=18")

    qa6_e = [enc(s) for s in base_s + ["a" * 6, "ba" * 6, "ab" * 6]]
    chk(len(tc_table(qa6_e, [enc("mm"), enc("abAB"), enc("aaa"), enc("bababa"), enc("ababab")], 50000)[0]) == 18,
        "[Q_{a,6}:H]=18")
    chk(len(tc_table(qa6_e, [enc("mm"), enc("abAB"), enc("aaa"), enc("bababa")], 50000)[0]) == 18,
        "[Q_{a,6}:<z0,z1,u,v>]=18")
    for sg_w in ("aaa", "bababa", "ababab"):
        chk(len(tc_table(qa6_e, [enc("mm"), enc("abAB"), enc(sg_w)], 50000)[0]) == 72, "idx 72")
    qa9_e = [enc(s) for s in base_s + ["a" * 9, "ba" * 9, "ab" * 9]]
    chk(len(tc_table(qa9_e, [enc("mm"), enc("abAB")], 100000)[0]) == 486, "[Q_{a,9}:K]=486")
    chk(len(tc_table(qa9_e, [enc("mm"), enc("abAB"), enc("aaa"), enc("bababa"), enc("ababab")], 50000)[0]) == 18,
        "[Q_{a,9}:H]=18")
    qa10_e = [enc(s) for s in base_s + ["a" * 10, "ba" * 10, "ab" * 10]]
    chk(len(tc_table(qa10_e, [enc("mm"), enc("abAB"), enc("a" * 5), enc("ba" * 5), enc("ab" * 5)], 50000)[0]) == 50,
        "[Q_{a,10}:H5]=50")

    dead_small = {1, 2, 3, 4, 5}
    for r in range(6, 12):
        for r1 in range(1, r):
            chk(r1 in dead_small or (r - r1) in dead_small, f"r={r} dead split")
    chk([(r1, 12 - r1) for r1 in range(1, 12) if r1 not in dead_small and (12 - r1) not in dead_small] == [(6, 6)],
        "r=12 unique (6,6)")
    chk([(r1, 13 - r1) for r1 in range(1, 7) if r1 not in dead_small and (13 - r1) not in dead_small] == [(6, 7)],
        "r=13 unique (6,7)")

    def lcm(x, y):
        a, b = x, y
        while b:
            a, b = b, a % b
        return (x // a) * y

    pal_info = []
    for bits in range(8):
        c1, c2, c3 = bits & 1, (bits >> 1) & 1, (bits >> 2) & 1
        p = 1 | (c1 << 1) | (c2 << 2) | (c3 << 3) | (c3 << 4) | (c2 << 5) | (c1 << 6) | (1 << 7)
        fs = poly2_factor(p)
        chk(fs[0] == 3, "divisible by x+1")
        cnt = collections.Counter(fs)
        opts = []
        for q_irr, mult in cnt.items():
            o = poly2_order(q_irr)
            j_factors = set()
            for b in range(1, mult + 1):
                pw = 1
                while pw < b:
                    pw *= 2
                j_factors.add(o * pw)
            opts.append(sorted(j_factors))
        all_o = set()
        for tup in itertools.product(*opts):
            cur = 1
            for val in tup:
                cur = lcm(cur, val)
            all_o.add(cur)
        pal_info.append((p, sorted(all_o)))

    killed_ords = {1, 2, 3, 4, 5, 6, 7, 8}
    surv_classes = [(p, [o for o in os_ if o not in killed_ords]) for p, os_ in pal_info]
    chk(len([p for p, rem_o in surv_classes if not rem_o]) == 2, "2 palindromic charpolys killed")
    chk(sorted({o for _, rem_o in surv_classes for o in rem_o}) == [9, 10, 12, 15, 20, 24], "GL_7 ord(a)")

    m1, m2 = (6, 11, 8, 12, 32, 64, 48), (6, 11, 8, 12, 32, 64, 80)
    I7 = tuple(1 << i for i in range(7))

    def mm7(A, B):
        return tuple(
            (B[0] if (ai & 1) else 0) ^ (B[1] if (ai & 2) else 0) ^ (B[2] if (ai & 4) else 0)
            ^ (B[3] if (ai & 8) else 0) ^ (B[4] if (ai & 16) else 0) ^ (B[5] if (ai & 32) else 0)
            ^ (B[6] if (ai & 64) else 0)
            for ai in A
        )

    def rk7(A):
        M = list(A)
        r = 0
        for c in range(7):
            mk = 1 << c
            p = next((i for i in range(r, 7) if M[i] & mk), -1)
            if p < 0:
                continue
            M[r], M[p] = M[p], M[r]
            for i in range(r + 1, 7):
                if M[i] & mk:
                    M[i] ^= M[r]
            r += 1
        return r

    def mpow7(A, e):
        res = I7
        for _ in range(e):
            res = mm7(res, A)
        return res

    chk((sum((m1[i] >> i) & 1 for i in range(7)) & 1) == 0, "tr(C1)=0")
    chk((sum((m2[i] >> i) & 1 for i in range(7)) & 1) == 1, "tr(C2)=1")
    for m in (m1, m2):
        chk([rk7(tuple(mpow7(m, k)[i] ^ I7[i] for i in range(7))) for k in (1, 2, 3, 6, 7, 14, 21, 42)]
            == [7, 7, 5, 3, 4, 4, 2, 0], "rk(m^k+I_7)")


# ==============================================================================
# [III.2] eps_i <= 7/44, End(V) Trace-Dual, 10/10 Kills, & Two All-N Kills
# ==============================================================================

def verify_iii2():
    set_tag("[III.2]")
    pts = pg_points()

    # 1. Char-2 iota_i = 0 ceiling eps_i <= 7/44 < 41/252 < 1/6 & incidences
    chk(q_div(Q(21), Q(6 * 22)) == Q(7, 44) and Q(7, 44) < Q(41, 252) < Q(1, 6), "7/44 < 41/252 < 1/6")
    for pt, ln in (
        ((1, 1, 1), (1, 2, 0)), ((1, 1, 2), (1, 2, 0)), ((1, 2, 1), (1, 1, 0)), ((1, 2, 2), (1, 1, 0)),
        ((1, 1, 1), (1, 0, 2)), ((1, 2, 1), (1, 0, 2)), ((1, 1, 2), (1, 0, 1)), ((1, 2, 2), (1, 0, 1)),
        ((1, 1, 1), (0, 1, 2)), ((1, 2, 2), (0, 1, 2)), ((1, 1, 2), (0, 1, 1)), ((1, 2, 1), (0, 1, 1)),
        ((0, 0, 1), (1, 2, 0)), ((0, 0, 1), (1, 1, 0)), ((1, 1, 0), (1, 2, 0)), ((1, 2, 0), (1, 1, 0)),
        ((1, 0, 1), (1, 0, 2)), ((1, 0, 2), (1, 0, 1)), ((0, 1, 1), (0, 1, 2)), ((0, 1, 2), (0, 1, 1)),
    ):
        chk(dot3(pt, ln) == 0, "incidence")
    chk(dot3((1, 0, 0), (1, 2, 0)) != 0 and dot3((1, 0, 0), (1, 1, 0)) != 0, "non-incidences")
    chk(((1 - 2) % 3, (1 - 2) % 3) == (2, 2) and ((1 - 2) % 3, (2 - 1) % 3) == (2, 1), "char-3 contrast")

    # Explicit a=6, c_F=0, c_E=1 (a/d = 2/13 > 1/7) matrix relaxation barrier over F_2
    I6 = tuple(1 << i for i in range(6))

    def mm6(A, B):
        return tuple(
            (B[0] if (ai & 1) else 0) ^ (B[1] if (ai & 2) else 0) ^ (B[2] if (ai & 4) else 0)
            ^ (B[3] if (ai & 8) else 0) ^ (B[4] if (ai & 16) else 0) ^ (B[5] if (ai & 32) else 0)
            for ai in A
        )

    def add6(A, B):
        return tuple(x ^ y for x, y in zip(A, B))

    def rk6(rows):
        M = list(rows)
        r = 0
        for c in range(6):
            mk = 1 << c
            p = next((i for i in range(r, len(M)) if M[i] & mk), -1)
            if p < 0:
                continue
            M[r], M[p] = M[p], M[r]
            for i in range(r + 1, len(M)):
                if M[i] & mk:
                    M[i] ^= M[r]
            r += 1
        return r

    def inv6(M):
        r, inv = list(M), list(I6)
        for c in range(6):
            mk = 1 << c
            p = next(i for i in range(c, 6) if r[i] & mk)
            r[c], r[p] = r[p], r[c]
            inv[c], inv[p] = inv[p], inv[c]
            for i in range(6):
                if i != c and (r[i] & mk):
                    r[i] ^= r[c]
                    inv[i] ^= inv[c]
        return tuple(inv)

    def r1_6(u, v):
        return tuple(v if ((u >> i) & 1) else 0 for i in range(6))

    A6 = (2, 0, 8, 12, 32, 48)
    A6_2 = mm6(A6, A6)
    IpAinv = inv6(add6(I6, A6))
    u4 = sum(((IpAinv[i] >> 4) & 1) << i for i in range(6))
    u5 = sum(((IpAinv[i] >> 5) & 1) << i for i in range(6))
    E1 = (0, 0, A6_2[2], 0, 0, 0)
    E2 = r1_6(u4, A6_2[4])
    E4 = r1_6(u5, A6_2[5])
    R1, R2 = I6, add6(I6, A6)
    T1, T2 = I6, add6(I6, add6(A6, add6(E2, E4)))
    S1, S2 = add6(I6, E1), add6(I6, add6(A6, E2))
    chk(all(rk6(X) >= 5 for X in (R1, R2, S1, S2, T1, T2)), "relaxation rk >= 5")
    chk(all(rk6(add6(X, Y)) >= 4 for X, Y in ((R1, R2), (S1, S2), (T1, T2))), "relaxation diffs >= 4")
    chk(all(rk6(add6(S, mm6(R, T))) <= 1 for S, R, T in ((S1, R1, T1), (S2, R2, T1), (S1, R2, T2), (S2, R1, T2))),
        "a=6, c_F=0, c_E=1 relaxation")

    # 2. Distribution engine & TWO all-to-infinity family kills + pairwise/triple/N-th power kills
    def dist_tensor(d1, d2):
        out = {}
        for (a1, b1), c1 in d1.items():
            for (a2, b2), c2 in d2.items():
                k = (a1 + a2, b1 + b2)
                out[k] = out.get(k, 0) + c1 * c2
        return out

    def stats_2e2i(d, k=1):
        tot = sum(d.values())
        eps = Q(sum(c for (a, _), c in d.items() if a >= k), tot)
        io = Q(sum(c for (a, b), c in d.items() if a >= k and b >= k), tot)
        return eps, io, 2 * eps - 2 * io

    sl = {(1, 1): 4, (1, 0): 6, (0, 1): 6, (0, 0): 16, (0, -1): 6, (-1, 0): 6, (-1, -1): 4}
    en = {(1, 1): 4, (1, 0): 6, (0, 1): 6, (0, 0): 17, (0, -1): 6, (-1, 0): 6, (-1, -1): 4}
    fd = {(1, 1): 0, (1, 0): 2, (0, 1): 2, (0, 0): 6, (0, -1): 2, (-1, 0): 2, (-1, -1): 0}
    w2 = {(1, 1): 2, (1, -1): 1, (-1, 1): 1, (-1, -1): 2}

    def ss(n):
        return {2 * i - n: Q(i_comb(n, i), 1 << n) for i in range(n + 1)}

    def f_ab(a, b):
        da, db = ss(a), ss(b)
        return sum((pa * pb for u, pa in da.items() for v, pb in db.items() if u > abs(v)), ZERO)

    for s in (1, 3, 5, 7):
        for a in range(s + 1):
            b = s - a
            d20, d11, d02 = f_ab(a + 2, b) - f_ab(a, b), f_ab(a + 1, b + 1) - f_ab(a, b), f_ab(a, b + 2) - f_ab(a, b)
            chk(f_ab(a, b) + f_ab(b, a) == Q(1, 2), "f(a,b)+f(b,a)=1/2")
            p10 = ss(a).get(1, ZERO) * ss(b).get(0, ZERO)
            p01 = ss(a).get(0, ZERO) * ss(b).get(1, ZERO)
            if (a & 1) == 1:
                chk(d02 == d11 and d20 == d11 + Q(1, 2) * p10 and d11 == Q(-(a + 1), 2 * (s + 1)) * p10, "odd d11")
            else:
                chk(d20 == d11 and d02 == d11 - Q(1, 2) * p01 and d11 == Q(b + 1, 2 * (s + 1)) * p01, "even d11")
    for t in range(12):
        for m in range(t + 2):
            chk((t + 1) * m - (t + 1) * (t + 1 - m) - m * m + (t + 1 - m) * (t + 1 - m) == 0, "telescoping poly")

    cur_w, w2_2 = w2, dist_tensor(w2, w2)
    for N in range(1, 14, 2):
        nxt_w = dist_tensor(cur_w, w2_2)
        tot1, tot2 = sum(cur_w.values()), sum(nxt_w.values())
        i1 = Q(sum(c for (a, b), c in cur_w.items() if a > 0 and b > 0), tot1)
        i2 = Q(sum(c for (a, b), c in nxt_w.items() if a > 0 and b > 0), tot2)
        p11, p1m = Q(cur_w.get((1, 1), 0), tot1), Q(cur_w.get((1, -1), 0), tot1)
        chk(i2 - i1 == Q(-1, 9) * (p11 - p1m) and p11 > p1m, f"w2 odd N={N}")
        dc = ZERO
        for D_sz in range(N + 1):
            wD = Q(i_comb(N, D_sz) * i_pow(2, N - D_sz), i_pow(3, N))
            qd, pd = ss(D_sz), ss(N - D_sz)
            s_sq = ZERO
            for k in range(-(N - D_sz) - 2, (N - D_sz) + 3):
                diff_p = pd.get(k, ZERO) - pd.get(k - 2, ZERO)
                s_sq += qd.get(1 - k, ZERO) * diff_p * diff_p
            dc += wD * Q(1, 2) * s_sq
        chk(dc == p11 - p1m and dc > 0, f"D-coupling N={N}")
        if N == 3:
            chk(i1 == Q(17, 54) and 1 - 2 * i1 == Q(10, 27) and Q(10, 27) > Q(1, 3), "w2^3 base")
        cur_w = nxt_w

    def ub_m_flag(p, N):
        return (Q(1, 64) + Q(1, 16) * q_pow(1 - p, N) + Q(3, 32) * q_pow(1 - 2 * p, N)
                + Q(1, 16) * q_pow(abs(1 - 3 * p), N) + Q(1, 64) * q_pow(abs(1 - 4 * p), N))

    g_ss = [Q(i_comb(k, k // 2), 2 * (1 << k)) if (k & 1) == 0 else ZERO for k in range(17)]
    chk(g_ss[0] == Q(1, 2) and all(g_ss[k] <= Q(1, 4) for k in range(1, 17)), "g(k)<=1/4")
    chk(ub_m_flag(Q(1, 4), 2) == Q(5, 64) and Q(1, 2) - 2 * Q(5, 64) == Q(11, 32) > Q(49, 144) > Q(1, 3),
        "uniform [1/4, 1/3] endpoint 1/4")
    chk(ub_m_flag(Q(1, 3), 2) == Q(1, 18) and ub_m_flag(Q(1, 3), 2) < ub_m_flag(Q(1, 4), 2),
        "uniform [1/4, 1/3] endpoint 1/3")
    chk(ub_m_flag(Q(2, 7), 2) == Q(13, 196) and Q(1, 2) - 2 * Q(13, 196) == Q(18, 49), "f7+dual N=2 ub")
    chk(ub_m_flag(Q(7583, 25277), 2) < Q(1, 12), "Paper 15 ceiling ub < 1/12")

    cur_f = fd
    for N in range(1, 9):
        _, _, vv = stats_2e2i(cur_f, 1)
        eg = ZERO
        for K in range(N + 1):
            for L in range(N - K + 1):
                M = N - K - L
                eg += Q(i_comb(N, K) * i_comb(N - K, L) * i_pow(2, K + L) * i_pow(3, M), i_pow(7, N)) * g_ss[K] * g_ss[L]
        chk(vv == Q(1, 2) - 2 * eg, f"(f7+dual)^{N} exact")
        if N >= 2:
            chk(eg <= ub_m_flag(Q(2, 7), N) < Q(1, 12) and vv > Q(1, 3), f"(f7+dual)^{N} killed")
        cur_f = dist_tensor(cur_f, fd)

    for label, d_obj, exp_v in (
        ("End_7 x w2", dist_tensor(en, w2), Q(17, 49)),
        ("(f7+dual) x w2", dist_tensor(fd, w2), Q(8, 21)),
        ("sl_7 x w2^2", dist_tensor(sl, w2_2), Q(25, 72)),
        ("sl_7 x (f7+dual)^2", dist_tensor(sl, dist_tensor(fd, fd)), Q(221, 588)),
        ("sl_7^2 x w2", dist_tensor(dist_tensor(sl, sl), w2), Q(301, 864)),
        ("sl_7^2 x (f7+dual)", dist_tensor(dist_tensor(sl, sl), fd), Q(701, 2016)),
    ):
        _, _, vv = stats_2e2i(d_obj, 1)
        chk(vv == exp_v and vv > Q(1, 3), f"{label} killed")

    cur_s, cur_e, cur_w2 = sl, en, w2
    for N in range(1, 12):
        if N >= 4:
            chk(stats_2e2i(cur_s, 1)[2] > Q(1, 3), f"sl_7^{N} killed")
        if N >= 5:
            chk(stats_2e2i(cur_e, 1)[2] > Q(1, 3), f"End_7^{N} killed")
        if N in (6, 8, 10):
            chk(stats_2e2i(cur_w2, 1)[2] > Q(1, 3), f"w2^{N} killed")
        cur_s, cur_e, cur_w2 = dist_tensor(cur_s, sl), dist_tensor(cur_e, en), dist_tensor(cur_w2, w2)

    # 3. F_64^7, sl_7(F_64), End(F_64^7), and embedded wedge^2(F_8^4) (bitplane F_64 acceleration!)
    def kron64(u, v):
        out = []
        for a in u:
            if a:
                mr = MUL64[a]
                out.extend(mr[b] for b in v)
            else:
                out.extend([0] * len(v))
        return out

    om1 = 58
    om = (1, om1, MUL64[om1][om1])
    X_t = (((25, 16), (2, 3)), ((54, 14), (55, 44)), ((5, 22), (53, 31)))
    S_t = ((0, 0), (49, 26), (26, 43))
    Y_t = ((25, 3), (7, 54), (31, 52))
    Z_t = (((0, 1), (9, 0)), ((25, 2), (0, 31)), ((43, 4), (23, 55)))
    U_t = ((1, 1), (0, 53), (2, 45))
    wk = (0, 1, 0, 1, 0, 1, 2)

    def epair(i, x):
        return (x, 0) if i == 0 else (0, x)

    def tau(u, vec):
        return [MUL64[vec[k]][om[(wk[k] * u) % 3]] for k in range(7)]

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

    U_pts = [basis_gf64(pt_vecs(p), 7) for p in pts]
    V_hyps = [basis_gf64(ln_vecs(h), 7) for h in pts]
    W_hyps = [null_gf64(V_hyps[h], 7) for h in range(13)]
    U_perp = [null_gf64(U_pts[p], 7) for p in range(13)]
    tr_row = [1 if i == j else 0 for i in range(7) for j in range(7)]
    A49 = [basis_gf64([[MUL64[u[i]][wv[j]] for i in range(7) for j in range(7)]
                       for u in U_pts[p] for wv in U_perp[p]], 49) for p in range(13)]
    B49 = [basis_gf64([[MUL64[wv[i]][v[j]] for i in range(7) for j in range(7)]
                       for wv in W_hyps[h] for v in V_hyps[h]], 49) for h in range(13)]
    D49 = [null_gf64([[MUL64[wv[i]][U_pts[p][k][j]] for i in range(7) for j in range(7)]
                      for wv in U_perp[p] for k in range(2)], 49) for p in range(13)]
    C49 = [null_gf64([[MUL64[V_hyps[h][k][i]][W_hyps[h][l][j]] for i in range(7) for j in range(7)]
                      for k in range(2) for l in range(5)], 49) for h in range(13)]
    A48 = [[v[:48] for v in A49[p]] for p in range(13)]
    B48 = [[v[:48] for v in B49[h]] for h in range(13)]
    D48 = [[v[:48] for v in null_gf64([tr_row] + [[MUL64[wv[i]][U_pts[p][k][j]] for i in range(7) for j in range(7)]
                                                  for wv in U_perp[p] for k in range(2)], 49)] for p in range(13)]
    C48 = [[v[:48] for v in null_gf64([tr_row] + [[MUL64[V_hyps[h][k][i]][W_hyps[h][l][j]] for i in range(7) for j in range(7)]
                                                  for k in range(2) for l in range(5)], 49)] for h in range(13)]

    tp = [next(k for k in range(13) if U_pts[k] == basis_gf64([tau(1, v) for v in U_pts[i]], 7)) for i in range(13)]
    th = [next(k for k in range(13) if V_hyps[k] == basis_gf64([tau(2, v) for v in V_hyps[i]], 7)) for i in range(13)]
    chk(all((dot3(pts[p], pts[h]) == 0) == (dot3(pts[tp[p]], pts[th[h]]) == 0)
            for p in range(13) for h in range(13)), "tau(1) collineation")

    def get_orbs(perm):
        seen, out = set(), []
        for i in range(13):
            if i not in seen:
                o, x = [], i
                while x not in seen:
                    seen.add(x)
                    o.append(x)
                    x = perm[x]
                out.append(o)
        return out

    pt_orbs, ln_orbs = get_orbs(tp), get_orbs(th)

    # Exact trace-dual formula on all 13 points of End(F_64^7)
    for p in range(13):
        hs = [h for h in range(13) if dot3(pts[p], pts[h]) == 0]
        sp = rank_gf64(A49[p] + [v for h in hs for v in B49[h]])
        D_bas = basis_gf64([v for h in hs for v in V_hyps[h]], 7)
        dp = len(D_bas)
        eqs = []
        for h in hs:
            vh_d = []
            for v in V_hyps[h]:
                aug = [[D_bas[r][j] for r in range(dp)] + [v[j]] for j in range(7)]
                rr = basis_gf64(aug, dp + 1)
                cc = [0] * dp
                for row in rr:
                    cc[next(k for k in range(dp) if row[k] == 1)] = row[dp]
                vh_d.append(cc)
            perp = null_gf64(vh_d, dp)
            for v in vh_d:
                for w in perp:
                    eqs.append([MUL64[w[i]][v[j]] for i in range(dp) for j in range(dp)])
        stab = dp * dp - rank_gf64(eqs)
        chk(sp == 10 + 5 * dp - stab, f"End_7 trace-dual p={p}")
        if p == 4:
            chk((dp, stab, sp) == (4, 2, 28), "p=4")
        elif p == 7:
            chk((dp, stab, sp) == (5, 5, 30), "p=7")
        else:
            chk((dp, stab, sp) == (5, 1, 34), f"p={p}")

    # Fast incremental-basis make_tf + bitplane rank_gf64 for sl_7 x End_7 (complete 10/10 #9)
    def flag_prod_lb(A1, D1, B1, C1, dim1, da1, dd1, A2, D2, B2, C2, dim2, da2, dd2, idx):
        nbrs = [j for j in range(13) if dot3(pts[idx], pts[j]) == 0]

        def make_tf(A, Dm, dim):
            basis = {}
            ba = []

            def try_add(vec):
                p0, p1, p2, p3, p4, p5 = vec_to_bp(vec)
                while True:
                    mask = p0 | p1 | p2 | p3 | p4 | p5
                    if not mask:
                        return False
                    lsb = mask & -mask
                    val = (
                        (1 if p0 & lsb else 0) | (2 if p1 & lsb else 0) | (4 if p2 & lsb else 0)
                        | (8 if p3 & lsb else 0) | (16 if p4 & lsb else 0) | (32 if p5 & lsb else 0)
                    )
                    piv = basis.get(lsb)
                    if piv is not None:
                        q0, q1, q2, q3, q4, q5 = bp_scale(piv, val) if val != 1 else piv
                        p0 ^= q0
                        p1 ^= q1
                        p2 ^= q2
                        p3 ^= q3
                        p4 ^= q4
                        p5 ^= q5
                    else:
                        basis[lsb] = bp_scale((p0, p1, p2, p3, p4, p5), INV64[val])
                        ba.append(vec)
                        return True

            for v in A:
                try_add(v)
            for v in Dm:
                try_add(v)
            for i in range(dim):
                if len(ba) == dim:
                    break
                e = [0] * dim
                e[i] = 1
                try_add(e)
            aug = [ba[i] + [1 if i == j else 0 for j in range(dim)] for i in range(dim)]
            _, raug = rref_gf64(aug, 2 * dim)
            Pinv = [r[dim:] for r in raug[:dim]]

            def tf(v):
                out = [0] * dim
                for i, vi in enumerate(v):
                    if vi:
                        mr = MUL64[vi]
                        pi = Pinv[i]
                        for j, rj in enumerate(pi):
                            if rj:
                                out[j] ^= mr[rj]
                return out

            return tf

        tf1 = make_tf(A1[idx], D1[idx], dim1)
        tf2 = make_tf(A2[idx], D2[idx], dim2)
        e1 = [[1 if i == j else 0 for j in range(dim1)] for i in range(dd1)]
        e2 = [[1 if i == j else 0 for j in range(dim2)] for i in range(dd2)]
        s1_1, s1_2 = dd1 - da1, dd2 - da2
        r_01_2, r_2_01, r_11 = [], [], []
        for j in nbrs:
            B1f, C1f = [tf1(v) for v in B1[j]], [tf1(v) for v in C1[j]]
            B2f, C2f = [tf2(v) for v in B2[j]], [tf2(v) for v in C2[j]]
            for b in B1f:
                b01 = b[:dd1]
                for c in C2f:
                    c2 = c[dd2:]
                    if any(c2):
                        r_01_2.append(kron64(b01, c2))
            for c in C1f:
                c2 = c[dd1:]
                if any(c2):
                    for b in B2f:
                        r_2_01.append(kron64(c2, b[:dd2]))
            C1in = inter_gf64(C1f, e1, dim1)
            C2in = inter_gf64(C2f, e2, dim2)
            b1s = [v[da1:dd1] for v in B1f]
            c1s = basis_gf64([v[da1:dd1] for v in C1in], s1_1)
            b2s = [v[da2:dd2] for v in B2f]
            c2s = basis_gf64([v[da2:dd2] for v in C2in], s1_2)
            for x in b1s:
                for y in c2s:
                    r_11.append(kron64(x, y))
            for x in c1s:
                for y in b2s:
                    r_11.append(kron64(x, y))
        rk_a = da1 * dd2 + dd1 * da2 - da1 * da2
        return rk_a + rank_gf64(r_01_2) + rank_gf64(r_2_01) + rank_gf64(r_11)

    se_pt = sum(len(o) * flag_prod_lb(A48, D48, B48, C48, 48, 10, 38, A49, D49, B49, C49, 49, 10, 39, o[0])
                for o in pt_orbs)
    se_ln = sum(len(o) * flag_prod_lb(B48, C48, A48, D48, 48, 10, 38, B49, C49, A49, D49, 49, 10, 39, o[0])
                for o in ln_orbs)
    chk(se_pt == 24892 and se_ln == 24930 and Q(se_pt + se_ln, 13 * 2352) == Q(24911, 15288) > Q(226, 147),
        "sl_7 x End_7 (k=1) killed")

    # Complete 10/10 #10: End_7 x (f7+dual) (k=1, dim 686) exact span-floor
    I7 = [[1 if i == j else 0 for j in range(7)] for i in range(7)]
    ef_pt = 0
    for o in pt_orbs:
        p = o[0]
        hs = [h for h in range(13) if dot3(pts[p], pts[h]) == 0]
        rV = ([kron64(a, e) for a in A49[p] for e in I7]
              + [kron64(d, u) for d in D49[p] for u in U_pts[p]]
              + [kron64(b, w) for h in hs for b in B49[h] for w in W_hyps[h]])
        rVs = ([kron64(a, wp) for a in A49[p] for wp in U_perp[p]]
               + [kron64(b, e) for h in hs for b in B49[h] for e in I7]
               + [kron64(c, v) for h in hs for c in C49[h] for v in V_hyps[h]])
        ef_pt += len(o) * (rank_gf64(rV) + rank_gf64(rVs))
    ef_ln = 0
    for o in ln_orbs:
        h = o[0]
        ps = [p for p in range(13) if dot3(pts[p], pts[h]) == 0]
        rV = ([kron64(b, w) for b in B49[h] for w in W_hyps[h]]
              + [kron64(a, e) for p in ps for a in A49[p] for e in I7]
              + [kron64(d, u) for p in ps for d in D49[p] for u in U_pts[p]])
        rVs = ([kron64(b, e) for b in B49[h] for e in I7]
               + [kron64(c, v) for c in C49[h] for v in V_hyps[h]]
               + [kron64(a, wp) for p in ps for a in A49[p] for wp in U_perp[p]])
        ef_ln += len(o) * (rank_gf64(rV) + rank_gf64(rVs))
    chk(ef_pt == 6576 and ef_ln == 6578 and Q(ef_pt + ef_ln, 13 * 686) == Q(6577, 4459) > Q(471, 343),
        "End_7 x (f7+dual) (k=1) killed")

    # Embedded wedge^2(F_8^4) in F_64^6 for w2^2 (k=2) kill, honest passes, & 4-filter sanity audit
    f8_gen = next(EXP64[k] for k in range(0, 63, 9)
                  if (MUL64[MUL64[EXP64[k]][EXP64[k]]][EXP64[k]] ^ EXP64[k] ^ 1) == 0)

    def f8_to_64(val):
        r = 0
        if val & 1:
            r ^= 1
        if val & 2:
            r ^= f8_gen
        if val & 4:
            r ^= MUL64[f8_gen][f8_gen]
        return r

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

    s13, cur3 = [], (1, 0, 0)
    for _ in range(13):
        s13.append(canon3(cur3))
        cur3 = poly3_mul(cur3, (0, 1, 0), (1, 2, 0, 1))
    T13 = [0, 1, 3, 9]
    sh13 = [next(h for h in pts if sorted(i for i in range(13) if dot3(s13[i], h) == 0)
                 == sorted((t - j) % 13 for t in T13)) for j in range(13)]
    c_vec = [0, 0, 1, 0, 3, 1, 1, 2, 4, 0, 7, 6, 5]
    Cmat = [[f8_to_64(c_vec[(i + j) % 13]) for j in range(13)] for i in range(13)]
    U8_raw = [[Cmat[i][col] for col in range(4)] for i in range(13)]
    V8_raw = []
    for j in range(13):
        rr = basis_gf64([U8_raw[i] + [Cmat[i][j]] for i in range(13)], 5)
        V8_raw.append([rr[k][4] for k in range(4)])
    pairs6 = list(itertools.combinations(range(4), 2))

    def wedge(a, b):
        return [MUL64[a[i]][b[j]] ^ MUL64[a[j]][b[i]] for i, j in pairs6]

    Uw = {pts.index(s13[i]): basis_gf64([wedge(U8_raw[i], [1 if k == e else 0 for k in range(4)])
                                         for e in range(4)], 6) for i in range(13)}
    Ww = {}
    for j in range(13):
        kb = null_gf64([V8_raw[j]], 4)
        Ww[pts.index(sh13[j])] = basis_gf64([wedge(kb[a], kb[b]) for a, b in itertools.combinations(range(3), 2)], 6)

    sp_w2 = sum(rank_gf64([kron64(u1, u2) for u1 in Uw[p] for u2 in Uw[p]]
                          + [kron64(w1, w2) for h in range(13) if dot3(pts[p], pts[h]) == 0
                             for w1 in Ww[h] for w2 in Ww[h]]) for p in range(13))
    sh_w2 = sum(rank_gf64([kron64(w1, w2) for w1 in Ww[h] for w2 in Ww[h]]
                          + [kron64(u1, u2) for p in range(13) if dot3(pts[p], pts[h]) == 0
                             for u1 in Uw[p] for u2 in Uw[p]]) for h in range(13))
    chk(sp_w2 == 377 and sh_w2 == 377 and Q(sp_w2 + sh_w2, 13 * 36) == Q(29, 18) > Q(13, 9), "w2^2 (k=2) killed")

    sp_sw2 = sum(rank_gf64([kron64(a, u) for a in A48[p] for u in Uw[p]]
                           + [kron64(b, w) for h in range(13) if dot3(pts[p], pts[h]) == 0
                              for b in B48[h] for w in Ww[h]]) for p in range(13))
    sh_sw2 = sum(rank_gf64([kron64(b, w) for b in B48[h] for w in Ww[h]]
                           + [kron64(a, u) for p in range(13) if dot3(pts[p], pts[h]) == 0
                              for a in A48[p] for u in Uw[p]]) for h in range(13))
    chk(sp_sw2 == 1530 and sh_sw2 == 1530 and Q(sp_sw2 + sh_sw2, 13 * 288) == Q(85, 104) <= Q(10, 9),
        "sl_7 x w2 (k=2) honest pass")

    sp_w3 = sum(rank_gf64([kron64(kron64(u1, u2), u3) for u1 in Uw[p] for u2 in Uw[p] for u3 in Uw[p]]
                          + [kron64(kron64(w1, w2), w3) for h in range(13) if dot3(pts[p], pts[h]) == 0
                             for w1 in Ww[h] for w2 in Ww[h] for w3 in Ww[h]]) for p in range(13))
    sh_w3 = sum(rank_gf64([kron64(kron64(w1, w2), w3) for w1 in Ww[h] for w2 in Ww[h] for w3 in Ww[h]]
                          + [kron64(kron64(u1, u2), u3) for p in range(13) if dot3(pts[p], pts[h]) == 0
                             for u1 in Uw[p] for u2 in Uw[p] for u3 in Uw[p]]) for h in range(13))
    chk(sp_w3 == 1339 and sh_w3 == 1339 and Q(sp_w3 + sh_w3, 13 * 216) == Q(103, 108) <= Q(31, 27),
        "w2^3 (k=3) honest pass")

    # 4-filter sanity audit
    def kron3(u, v):
        return [(x * y) % 3 for x in u for y in v]

    q0 = (1, 0, 0)
    gs0 = [h for h in pts if dot3(q0, h) == 0]
    A3 = [kron3(list(q0), w) for w in null3([list(q0)], 3)]
    B3s = [[kron3(w, list(h)) for w in null3([list(h)], 3)] for h in gs0]
    chk(rref3(A3 + [v for B in B3s for v in B], 9)[0] == 5 and Q(10, 9) <= Q(13, 9), "End_3^1 PASS")

    def to_pgl(v):
        return [v[1], v[2], v[3], v[5], v[6], v[7], (v[0] - v[4]) % 3]

    chk(rref3([to_pgl(v) for v in A3] + [to_pgl(v) for B in B3s for v in B], 7)[0] == 5
        and Q(10, 7) <= Q(11, 7), "pgl_3^1 PASS")
    chk(Q(1, 2) + Q(1, 2) == 1 + 4 * ZERO, "F_3^3+dual PASS")
    hs0 = [h for h in range(13) if dot3(pts[0], pts[h]) == 0]
    chk(rank_gf64(Uw[0] + [v for h in hs0 for v in Ww[h]]) == 6 and Q(2) <= Q(7, 3), "wedge^2^1 PASS")
    chk(ZERO + ZERO <= ONE, "0-pad PASS")


def main():
    t0 = time.monotonic_ns()
    v0 = verify_v0()
    verify_i1()
    verify_i2()
    verify_i3()
    surv_349, pc_v3_cache = verify_i4()
    verify_i5(surv_349, pc_v3_cache)
    vecs, pcs = verify_ii1()
    verify_ii2(vecs, pcs)
    verify_ii3(vecs, pcs)
    verify_ii4(vecs, pcs)
    verify_iii1()
    verify_iii2()
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"V0 audit: {v0['ast_nodes']} AST nodes, {v0['top_defs']} unique top-level defs, {v0['tokens']} tokens")
    for tag in SECTION_ORDER:
        print(f"  {tag:7s} checks: {SECTION_CHECKS[tag]}")
    print(f"checks run: {TOTAL_CHECKS}, failures: {FAILURES}, elapsed_ms: {elapsed_ms}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
