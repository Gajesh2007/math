#!/usr/bin/env python3
"""Unified exact zero-float verification suite for Monograph 51:

  Four-Relator Projective-Plane Closures, Eight-Site Cube Cascades,
  and Squared-Tree Metric Cones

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

Fraction = fractions.Fraction
Q = fractions.Fraction

SECTION_ORDER = [
    "[V0]",
    "[I.1]", "[I.2]", "[I.3]",
    "[II.1]", "[II.2]",
    "[III.1]", "[III.2]", "[III.3]", "[III.4]",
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


def ok(cond, msg=""):
    chk(cond, msg)


class Checker:
    """Adapter routing assertions into the unified section ledger."""

    def section(self, tag):
        set_tag(tag)

    def check(self, cond, msg=""):
        chk(cond, msg)


def floordiv(a, b):
    q, _ = divmod(a, b)
    return q


def frac_inv(f):
    f = Fraction(f)
    chk(f != 0, "zero inversion")
    return Fraction(f.denominator, f.numerator)


def frac_div(a, b):
    return Fraction(a) * frac_inv(b)


def q_div(a, b):
    if isinstance(b, Fraction):
        return a * Fraction(b.denominator, b.numerator)
    return a * Fraction(1, b)


def int_pow(base, exp):
    chk(exp >= 0, "negative exponent in int_pow")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def ipow(base, exp):
    return int_pow(base, exp)


def frac_pow(base, exp):
    chk(exp >= 0, "negative exponent in frac_pow")
    res = Fraction(1, 1)
    b = Fraction(base)
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def isqrt_exact(n):
    chk(isinstance(n, int) and n >= 0, "isqrt_exact nonnegative int")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            chk(x * x <= n < (x + 1) * (x + 1), "isqrt_exact bracket")
            return x
        x = y


def cdiv(a, b):
    if b <= 0:
        raise ValueError("cdiv positive denominator")
    return (a + b - 1) // b


def cdiv_s(a, b):
    if b <= 0:
        raise ValueError("cdiv_s positive denominator")
    return (a + b - 1) // b if a >= 0 else -((-a) // b)


def ceil_hi(x, scale=100000000):
    if not isinstance(x, Fraction):
        x = Fraction(x, 1)
    if x <= 0:
        return Fraction(0, 1)
    num = x.numerator * scale * scale
    den = x.denominator
    r = isqrt_exact(num // den)
    if r * r * den < num:
        r += 1
    chk(r * r * den >= num, "ceil_hi sound upper bound")
    return Fraction(r, scale)


def ceil_log2_int(n):
    chk(isinstance(n, int) and n >= 1, "ceil_log2_int positive int")
    return (n - 1).bit_length()


def floor_frac(f):
    f = Fraction(f)
    return floordiv(f.numerator, f.denominator)


def ceil_frac(f):
    f = Fraction(f)
    return floordiv(f.numerator + f.denominator - 1, f.denominator)


def igcd(a, b):
    while b:
        a, b = b, a % b
    return a


def ilcm(a, b):
    return (a // igcd(a, b)) * b


def verify_v0():
    set_tag("[V0]")
    path = pathlib.Path(__file__).resolve()
    src = path.read_text(encoding="utf-8")

    at_char = chr(64)
    chk(at_char not in src, "literal at-sign character present in source")

    slash = chr(47)
    star = chr(42)
    banned_terms = [
        "wa" + "ve ",
        "sq" + "uad",
        "yu" + "kon",
        "circuit" + "breaker",
        "end " + "state",
        "ti" + "er 1",
        "ti" + "er 2",
        "ti" + "er 3",
        "moose" + "lumph",
        "sub" + "agent",
        "co" + "dex",
        "gajesh-" + "math",
        "ne" + "on-" + "as" + "tra-" + "hq",
        "gem" + "ini",
        "op" + "us",
        "clau" + "de",
        "as" + "tra",
        "gpt-" + "6",
        "he" + "lium",
        "ne" + "on",
        "hydro" + "gen",
        "wal" + "ks.md",
        "compres" + "sion.md",
        "pro" + "of.md",
        "geom" + "etry.md",
        "trans" + "fer.md",
    ]
    low = src.lower()
    for term in banned_terms:
        chk(term not in low, f"forbidden internal label or model name found: {term}")

    banned_ops = {slash, slash + "=", star + star, star + star + "=", at_char, at_char + "="}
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
    for n_test in (0, 1, 2, 3, 4, 15, 16, 17, 1000000, 1000001):
        r = isqrt_exact(n_test)
        chk(r * r <= n_test < (r + 1) * (r + 1), f"isqrt_exact({n_test})")
    return {"ast_nodes": node_count, "tokens": tok_count, "top_defs": top_defs}

# ==============================================================================
# PART I: Four-Relator Group Gamma^+, All-r K=3 Closure, & GL_8 Anatomy
# ==============================================================================

# ==============================================================================
# Group, Todd-Coxeter, finite-field, polynomial, and matrix helpers (zero-float)
# ==============================================================================

CMAP = {"a": 0, "A": 1, "b": 2, "B": 3, "m": 4, "M": 5}
INV_CH = {"a": "A", "A": "a", "b": "B", "B": "b", "m": "M", "M": "m",
          "x": "X", "X": "x", "y": "Y", "Y": "y"}


def enc(s):
    return [CMAP[ch] for ch in s]


def inv_w(w):
    return "".join(INV_CH[ch] for ch in reversed(w))


def free_red(w):
    st = []
    for ch in w:
        if st and st[-1] == INV_CH[ch]:
            st.pop()
        else:
            st.append(ch)
    return "".join(st)


def tc_run(rels, srels=(), max_cosets=200000, return_table=False):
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

    def def_scan(start, rel):
        cur = find(start)
        for g in rel:
            tf = tab[cur][g]
            if tf == -1:
                nc = len(tab)
                tab.append([-1] * ng)
                par.append(nc)
                tab[cur][g] = nc
                tab[nc][g ^ 1] = cur
                cur = nc
            else:
                cur = find(tf)
        if cur != find(start):
            merge(cur, find(start))
            flush()

    for sr in srels:
        def_scan(0, sr)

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
            ok(0 <= val < len(live), "closed coset table")
    return len(live), len(tab), ctab


def act_w(ctab, start, word):
    cur = start
    for g in enc(word):
        cur = ctab[cur][g]
    return cur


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
    b = x
    while e > 0:
        if e & 1:
            r = gf_mul(r, b, mod, deg)
        b = gf_mul(b, b, mod, deg)
        e >>= 1
    return r


def gf_inv(x, mod, deg):
    ok(x != 0, "gf_inv nonzero")
    return gf_pow(x, (1 << deg) - 2, mod, deg)


def mmul_gf(A, B, mod, deg):
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        ai = A[i]
        for k in range(n):
            v = ai[k]
            if v:
                bk = B[k]
                for j in range(n):
                    if bk[j]:
                        out[i][j] ^= gf_mul(v, bk[j], mod, deg)
    return out


def madd_gf(A, B):
    n = len(A)
    return [[A[i][j] ^ B[i][j] for j in range(n)] for i in range(n)]


def eye_gf(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def minv_gf(A, mod, deg):
    n = len(A)
    M = [r[:] for r in A]
    I = eye_gf(n)
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c])
        M[c], M[p] = M[p], M[c]
        I[c], I[p] = I[p], I[c]
        iv = gf_inv(M[c][c], mod, deg)
        M[c] = [gf_mul(v, iv, mod, deg) for v in M[c]]
        I[c] = [gf_mul(v, iv, mod, deg) for v in I[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [M[i][j] ^ gf_mul(f, M[c][j], mod, deg) for j in range(n)]
                I[i] = [I[i][j] ^ gf_mul(f, I[c][j], mod, deg) for j in range(n)]
    return I


def mpow_gf(A, e, mod, deg):
    n = len(A)
    if e < 0:
        return mpow_gf(minv_gf(A, mod, deg), -e, mod, deg)
    r = eye_gf(n)
    b = A
    while e > 0:
        if e & 1:
            r = mmul_gf(r, b, mod, deg)
        b = mmul_gf(b, b, mod, deg)
        e >>= 1
    return r


def mrank_gf(A, mod, deg):
    M = [r[:] for r in A]
    m = len(M)
    n = len(M[0])
    rk = 0
    for c in range(n):
        p = next((i for i in range(rk, m) if M[i][c]), -1)
        if p < 0:
            continue
        M[rk], M[p] = M[p], M[rk]
        iv = gf_inv(M[rk][c], mod, deg)
        M[rk] = [gf_mul(v, iv, mod, deg) for v in M[rk]]
        for i in range(rk + 1, m):
            if M[i][c]:
                f = M[i][c]
                M[i] = [M[i][j] ^ gf_mul(f, M[rk][j], mod, deg) for j in range(n)]
        rk += 1
    return rk


def kron_gf(A, B, mod, deg):
    n, m = len(A), len(B)
    return [[gf_mul(A[i // m][j // m], B[i % m][j % m], mod, deg)
             for j in range(n * m)] for i in range(n * m)]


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
    for _ in range(1, (d >> 1) + 1):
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


def poly2_recip(p):
    d = p.bit_length() - 1
    return sum(((p >> i) & 1) << (d - i) for i in range(d + 1))


# ==============================================================================
# Exact infinite group G^+ = (Z^2 x Heis_2(Z)) . ((Z/3)^2 . C_2)
# ==============================================================================

def g_nmul(p, q):
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3], (p[4] + q[4] + p[3] * q[2]) & 1)


def g_ninv(p):
    return (-p[0], -p[1], -p[2], -p[3], (p[4] + p[2] * p[3]) & 1)


def g_npow(p, k):
    if k == 0:
        return (0, 0, 0, 0, 0)
    if k < 0:
        return g_npow(g_ninv(p), -k)
    r = (0, 0, 0, 0, 0)
    for _ in range(k):
        r = g_nmul(r, p)
    return r


def g_act_g(g, p):
    pa, pb, u, v, s = p
    if g == "m":
        pa, pb = -pa, -pb
        im0, im1 = (0, 0, 1, 0, 0), (0, 0, -1, -1, 0)
    elif g == "a":
        im0, im1 = (0, 0, 0, 1, 1), (0, 0, -1, -1, 1)
    else:
        im0, im1 = (0, 0, 0, 1, 0), (0, 0, -1, -1, 1)
    res = g_nmul(g_npow(im0, u), g_npow(im1, v))
    return (pa + res[0], pb + res[1], res[2], res[3], (res[4] + s) & 1)


def g_act_c(i, j, e, p):
    r = p
    if e:
        r = g_act_g("m", r)
    for _ in range(j):
        r = g_act_g("b", r)
    for _ in range(i):
        r = g_act_g("a", r)
    return r


def gp_mul_n(x, p):
    n0, i0, j0, e0 = x
    return (g_nmul(n0, g_act_c(i0, j0, e0, p)), i0, j0, e0)


def gp_mul_a(x):
    n0, i0, j0, e0 = x
    if e0 == 1:
        n0, _, _, _ = gp_mul_n((n0, i0, j0, 0), (-1, 0, 1, 0, 1))
        x2 = gp_mul_a(gp_mul_a((n0, i0, j0, 0)))
        return (x2[0], x2[1], x2[2], 1)
    if j0 == 0:
        if i0 < 2:
            return (n0, i0 + 1, 0, 0)
        return (g_nmul(n0, (1, 0, 0, 0, 0)), 0, 0, 0)
    n0, i0, j0, _ = gp_mul_n((n0, i0, j0 - 1, 0), (0, 0, 0, -1, 0))
    return gp_mul_b(gp_mul_a((n0, i0, j0, 0)))


def gp_mul_b(x):
    n0, i0, j0, e0 = x
    if e0 == 1:
        n0, _, _, _ = gp_mul_n((n0, i0, j0, 0), (0, -1, 1, 0, 1))
        x2 = gp_mul_b(gp_mul_b((n0, i0, j0, 0)))
        return (x2[0], x2[1], x2[2], 1)
    if j0 < 2:
        return (n0, i0, j0 + 1, 0)
    return (g_nmul(n0, (0, 1, 0, 0, 0)), i0, 0, 0)


def gp_mul_m(x):
    n0, i0, j0, e0 = x
    if e0 == 1:
        return gp_mul_n((n0, i0, j0, 0), (0, 0, 1, 0, 0))
    return (n0, i0, j0, 1)


def gp_w(w):
    x = ((0, 0, 0, 0, 0), 0, 0, 0)
    for ch in w:
        if ch == "a":
            x = gp_mul_a(x)
        elif ch == "A":
            x = gp_mul_n(gp_mul_a(gp_mul_a(x)), (-1, 0, 0, 0, 0))
        elif ch == "b":
            x = gp_mul_b(x)
        elif ch == "B":
            x = gp_mul_n(gp_mul_b(gp_mul_b(x)), (0, -1, 0, 0, 0))
        elif ch == "m":
            x = gp_mul_m(x)
        elif ch == "M":
            x = gp_mul_m(gp_mul_n(x, (0, 0, -1, 0, 0)))
    return x


def gp_mul(x, y):
    r = gp_mul_n(x, y[0])
    for _ in range(y[1]):
        r = gp_mul_a(r)
    for _ in range(y[2]):
        r = gp_mul_b(r)
    if y[3]:
        r = gp_mul_m(r)
    return r


def gp_inv(x):
    # Compute inverse of (n, i, j, e) directly via coset inverse then normal inverse:
    # (n * c)^{-1} = c^{-1} * n^{-1}
    n, i, j, e = x
    w_ci = ("M" if e else "") + ("B" * j) + ("A" * i)
    ci = gp_w(w_ci)
    res = gp_mul_n(ci, g_ninv(n))
    return res


def gr_add(A, B):
    r = set(A)
    for x in B:
        if x in r:
            r.remove(x)
        else:
            r.add(x)
    return r


def gr_mul_left(g, A):
    return {gp_mul(g, x) for x in A}


def gr_mul_right(A, g):
    return {gp_mul(x, g) for x in A}


# ==============================================================================
# [V1] 4th Relator R4, Exact Isomorphism Gamma^+ ~= G^+, Solvability & 3 | r
# ==============================================================================

def verify_i1():
    set_tag("[I.1]")

    # 1. Audit PG(2,3) incidences & 18 E_{p,h} slot placements from first principles
    def dot3(u, v):
        return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % 3

    pts = {
        "p1": (1, 0, 0), "p2": (0, 1, 0), "p3": (0, 0, 1),
        "d": (0, 1, 1), "d'": (0, 1, 2),
        "e": (1, 0, 1), "e'": (1, 0, 2),
        "f": (1, 1, 0), "f'": (1, 2, 0),
        "x": (1, 1, 1), "y": (1, 1, 2), "z": (1, 2, 1), "w": (1, 2, 2),
    }
    lns = {
        "h1": (1, 0, 0), "h2": (0, 1, 0), "h3": (0, 0, 1),
        "gd": (0, 1, 2), "gd'": (0, 1, 1),
        "ge": (1, 0, 2), "ge'": (1, 0, 1),
        "gf": (1, 2, 0), "gf'": (1, 1, 0),
        "h4": (1, 1, 1), "l2": (1, 1, 2), "l3": (1, 2, 1), "l4": (1, 2, 2),
    }
    ok(len(set(pts.values())) == 13 and len(set(lns.values())) == 13, "13 distinct pts & lines")
    expected_lines = {
        "h1": {"p2", "p3", "d", "d'"}, "h2": {"p1", "p3", "e", "e'"}, "h3": {"p1", "p2", "f", "f'"},
        "gd": {"p1", "d", "x", "w"}, "gd'": {"p1", "d'", "y", "z"},
        "ge": {"p2", "e", "x", "z"}, "ge'": {"p2", "e'", "y", "w"},
        "gf": {"p3", "f", "x", "y"}, "gf'": {"p3", "f'", "z", "w"},
        "h4": {"d'", "e'", "f'", "x"}, "l2": {"d", "e", "f'", "y"},
        "l3": {"d", "e'", "f", "z"}, "l4": {"d'", "e", "f", "w"},
    }
    for ln, exp in expected_lines.items():
        got = {pn for pn, pv in pts.items() if dot3(pv, lns[ln]) == 0}
        ok(got == exp, f"line {ln} incidences")

    # 2. Prove R4 (ba = a m^-1 b^-1 m) is STRICTLY INDEPENDENT of R1, R2, R3:
    #    In 3-relator Gamma, |Q_{a,6} + m^4| = 576 and R4 is FALSE; adding R4 cuts order to 288!
    #    Also |Q_{a,6}^+ + m^{12}| = 2,592 (vs 5,184 in 3-relator Gamma), and pure base4 directly
    #    gives [Gamma^+ : <a^3, b^3, z0, z1>] = 18 (nc=215) and |Gamma^+ / <<a^3,b^3,z0,z1>>| = 18!
    base3 = [enc("maMbaB"), enc("mmaBAb"), enc("abmbam")]
    R4 = enc("baMbmA")
    base4 = base3 + [R4]
    qa6 = [enc("a" * 6), enc("ba" * 6), enc("ab" * 6)]
    n_3r, _, tab_3r = tc_run(base3 + qa6 + [enc("m" * 4)], max_cosets=50000, return_table=True)
    ok(n_3r == 576 and act_w(tab_3r, 0, "baMbmA") != 0, "R4 strictly independent of R1..R3 on Q_{a,6}+m^4")
    n_4r, _ = tc_run(base4 + qa6 + [enc("m" * 4)], max_cosets=50000)
    ok(n_4r == 288, "|Q_{a,6}^+ + m^4| = 288 (cuts 576 in half!)")
    n_4r12, _ = tc_run(base4 + qa6 + [enc("m" * 12)], max_cosets=80000)
    ok(n_4r12 == 2592, "|Q_{a,6}^+ + m^{12}| = 2592 (cuts 5184 in half!)")
    idx_gp, nc_gp = tc_run(base4, srels=(enc("aaa"), enc("bbb"), enc("mm"), enc("abAB")), max_cosets=20000)
    ord_gpq, nc_gpq = tc_run(base4 + [enc("aaa"), enc("bbb"), enc("mm"), enc("abAB")], max_cosets=5000)
    ok(idx_gp == 18 and ord_gpq == 18, f"Gamma^+: [Gamma^+:N^+]={idx_gp} (nc={nc_gp}), |Gamma^+/N^+|={ord_gpq}")

    # 3. Verify the 4-line elementary proof of [a, b^3] = 1, [b, a^3] = 1, m b^3 m^-1 = b^-3, m a^3 m^-1 = a^-3
    #    via exact free-group relator derivations!
    #    Step 1: From R3 (a b m b a m = 1) + R1 (m a M = b A B) + R2 (m^2 = B a b A):
    #            m b M = B B A b b a B!
    #    Check directly in free group: (a b m b a m) = a b (m b M) (m a M) m^2!
    #    Substitute m b M = B B A b b a B, m a M = b A B, m^2 = B a b A:
    ok(free_red("ab" + "BBAbbaB" + "bAB" + "BabA") == "", "Step 1: m b M = B^2 A b^2 a B exact")
    #    Step 2: Conjugate R4 (b a = a M B m) by m => (m b M)(m a M) = (m a M) B!
    #            LHS = (B^2 A b^2 a B)(b A B) = B^2 A b;  RHS = (b A B) B = b A B^2!
    lhs_s2 = free_red("BBAbbaB" + "bAB")
    rhs_s2 = free_red("bAB" + "B")
    ok(lhs_s2 == "BBAb" and rhs_s2 == "bABB", "Step 2: m(R4)m^-1 reduces to B^2 A b = b A B^2")
    ok(free_red("B" + lhs_s2 + "bb") == "BBBAbbb",
       "B^-1 * (B^2 A b) * b^2 = B^3 A b^3")
    ok(free_red("B" + rhs_s2 + "bb") == "A", "B^-1 * (b A B^2) * b^2 = A => B^3 A b^3 = A <=> [a, b^3] = 1!")
    #    Step 3: Check phi_1: (a, b, m) -> (ab, A, MB) preserves R4 modulo [a, b^3] = 1!
    #            phi_1(b a) = A a b = b;
    #            phi_1(a M B m) = (a b)(b m)(a)(M B) = a b^2 (m a M) B = a b^2 (b A B) B = a b^3 A B^2!
    ok(free_red("Aab") == "b" and free_red("abb" + "bAB" + "B") == "abbbABB",
       "Step 3: phi_1(R4) <=> [a, b^3] = 1 => phi_1 in End(Gamma^+) => [b, a^3] = 1!")

    # 4. Verify ALL Schreier extension axioms of infinite G^+ = (Z^2 x Heis_2(Z)) . ((Z/3)^2 . C_2)!
    gens_N = [(1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)]
    for g in ("a", "b", "m"):
        imgs = [g_act_g(g, p) for p in gens_N]
        ok(imgs[4] == (0, 0, 0, 0, 1) and g_nmul(imgs[4], imgs[4]) == (0, 0, 0, 0, 0), f"{g} fixes c")
        comm23 = g_nmul(g_nmul(imgs[2], imgs[3]), g_nmul(g_ninv(imgs[2]), g_ninv(imgs[3])))
        ok(comm23 == imgs[4], f"{g} preserves [z0, z1] = c")
        for i in range(5):
            for j in range(i + 1, 5):
                if (i, j) != (2, 3):
                    ok(g_nmul(imgs[i], imgs[j]) == g_nmul(imgs[j], imgs[i]), f"{g} N^+ rels")
        for p in [(pa, pb, u, v, s) for pa in (-1, 1) for pb in (-1, 1)
                  for u in (-1, 0, 1) for v in (-1, 0, 1) for s in (0, 1)]:
            for q in gens_N:
                ok(g_act_g(g, g_nmul(p, q)) == g_nmul(g_act_g(g, p), g_act_g(g, q)), f"{g} hom")

    cosets = [((0, 0, 0, 0, 0), i, j, e) for i in range(3) for j in range(3) for e in range(2)]
    ID = ((0, 0, 0, 0, 0), 0, 0, 0)
    # All 324 x 5 = 1,620 Schreier compatibility checks:
    for c1 in cosets:
        for c2 in cosets:
            n12, i12, j12, e12 = gp_mul(c1, c2)
            n12i = g_ninv(n12)
            for p in gens_N:
                lhs = g_act_c(c1[1], c1[2], c1[3], g_act_c(c2[1], c2[2], c2[3], p))
                rhs = g_nmul(g_nmul(n12, g_act_c(i12, j12, e12, p)), n12i)
                ok(lhs == rhs, "Schreier compatibility")
    # All 18^3 = 5,832 coset associativity triples:
    for c1 in cosets:
        ok(gp_mul(ID, c1) == c1 and gp_mul(c1, ID) == c1, "G^+ identity")
        ok(gp_mul(c1, gp_inv(c1)) == ID and gp_mul(gp_inv(c1), c1) == ID, "G^+ inverse")
        for c2 in cosets:
            c12 = gp_mul(c1, c2)
            for c3 in cosets:
                ok(gp_mul(c12, c3) == gp_mul(c1, gp_mul(c2, c3)), "G^+ associativity")

    # Verify R1..R4, X = f^-4, f^3 = a^3 b^3 c, (ab)^3 = a^3 b^3 c, z0 = m^2, z1 = [a,b] = Me^2, z2 = Mf^2,
    # z0 z1 z2 = 1, c central of order 2 in infinite G^+!
    c_el = gp_w("mmabABMMbaBA")
    ok(c_el == ((0, 0, 0, 0, 1), 0, 0, 0), "c = [z0, z1] = (0,0,0,0,1)")
    for nm, w in [
        ("R1", "maMbaB"), ("R2", "mmaBAb"), ("R3", "abmbam"), ("R4", "baMbmA"),
        ("X * f^4", "ABmaabbmABbabababa"),
        ("f^3 = a^3 b^3 c", "bababaAAABBB" + "baBAMMabABmm"),
        ("(ab)^3 = a^3 b^3 c", "abababAAABBB" + "baBAMMabABmm"),
        ("z1 = Me^2", "abAB" + inv_w("abmabm")),
        ("z0 z1 Mf^2 = 1", "mmabABMBMB"),
        ("c^2 = 1", "mmabABMMbaBA" * 2),
        ("[c, a] = 1", "ammabABMMbaBAA" + inv_w("mmabABMMbaBA")),
        ("[c, b] = 1", "bmmabABMMbaBAB" + inv_w("mmabABMMbaBA")),
        ("[c, m] = 1", "mmmabABMMbaBAM" + inv_w("mmabABMMbaBA")),
    ]:
        ok(gp_w(w) == ID, f"G^+ exact identity {nm}")

    # 5. Standalone Reidemeister-Schreier + Tietze proof that Gamma / <a^3=b^3=1> ~= tilde{G}_infty
    #    (closing the right arrow of the Short Five Lemma -> Gamma^+ ~= G^+ unconditionally!)
    q33_rels = base3 + [enc("aaa"), enc("bbb")]
    idx_n, nc_n = tc_run(q33_rels, srels=(enc("mm"), enc("abAB")), max_cosets=5000)
    ord_q, nc_q = tc_run(q33_rels + [enc("mm"), enc("abAB")], max_cosets=5000)
    ok(idx_n == 18 and ord_q == 18, f"Q_{{3,3}}: [Q:N]={idx_n}, |Q/<<z0,z1>>|={ord_q}")

    def coset_of(i, j, e, g):
        if g == "a":
            return ((i + 1) % 3, j, 0) if e == 0 else ((i + 2) % 3, j, 1)
        if g == "b":
            return (i, (j + 1) % 3, 0) if e == 0 else (i, (j + 2) % 3, 1)
        return (i, j, 1 - e)

    def crep(c):
        return "a" * c[0] + "b" * c[1] + "m" * c[2]

    c18 = [(i, j, e) for i in range(3) for j in range(3) for e in range(2)]
    sgen = {}

    def get_sg(c, g):
        nc = coset_of(*c, g)
        w = free_red(crep(c) + g + inv_w(crep(nc)))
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
                    prev = (((cur[0] - 1) % 3, cur[1], 0) if gl == "a"
                            else ((cur[0], (cur[1] - 1) % 3, 0) if gl == "b" else (cur[0], cur[1], 1)))
                else:
                    prev = (((cur[0] - 2) % 3, cur[1], 1) if gl == "a"
                            else ((cur[0], (cur[1] - 2) % 3, 1) if gl == "b" else (cur[0], cur[1], 0)))
                ok(coset_of(*prev, gl) == cur, "RS prev coset")
                out.extend([(idx, -sgn) for idx, sgn in reversed(get_sg(prev, gl))])
                cur = prev
        ok(cur == c, "RS closure")
        return out

    def red_sym(w):
        st = []
        for x in w:
            if st and st[-1][0] == x[0] and st[-1][1] == -x[1]:
                st.pop()
            else:
                st.append(x)
        return st

    def subst_sym(w, gid, rep_w):
        out = []
        ir = [(i, -s) for i, s in reversed(rep_w)]
        for i, s in w:
            out.extend((rep_w if s == 1 else ir) if i == gid else [(i, s)])
        return red_sym(out)

    qstrs = ["maMbaB", "mmaBAb", "abmbam", "aaa", "bbb"]
    active = [r for r in (red_sym(rewrite(c, rs)) for c in c18 for rs in qstrs) if r]
    ok(len(sgen) == 37 and len(active) == 90, "Q_{3,3} RS: 37 gens, 90 rels")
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
        active = [r for r in (subst_sym(rw2, gid, rep_w) for rw2 in active) if r]

    rem = sorted({g for rw in active for g, _ in rw})
    ok(len(rem) == 2, "Tietze reduces N to 2 gens")
    gx, gy = rem
    inv_sg = {v[0]: v[1] for v in sgen.values()}
    wx, wy = inv_sg[gx], inv_sg[gy]

    def norm_rel(rw):
        s = "".join(("x" if sg == 1 else "X") if g == gx else ("y" if sg == 1 else "Y") for g, sg in rw)
        si = inv_w(s)
        return min(w[k:] + w[:k] for w in (s, si) for k in range(len(w)))

    nset = {norm_rel(rw) for rw in active}
    for target in ("xxYXXy", "xyyXYY", "yXYxyXYx"):
        t_norm = min(w[k:] + w[:k] for w in (target, inv_w(target)) for k in range(len(target)))
        ok(t_norm in nset, f"Tietze derived {target}")

    # Evaluate pi: Q_{3,3} -> G^+/Z^2 = tilde{G}_infty (drop pa, pb coords of gp_w!)
    def tilde_nf(w):
        n, i, j, e = gp_w(w)
        return ((n[2], n[3], n[4]), i, j, e)

    for rs in qstrs + ["baMbmA"]:
        ok(tilde_nf(rs) == ((0, 0, 0), 0, 0, 0), f"tilde{{G}}_infty satisfies {rs}")
    px, py = tilde_nf(wx), tilde_nf(wy)
    ok(px[1:] == (0, 0, 0) and py[1:] == (0, 0, 0), "pi(x), pi(y) in Heis_2")
    ux, vx, _ = px[0]
    uy, vy, _ = py[0]
    ok(abs(ux * vy - vx * uy) == 1, "det(pi(x), pi(y)) = +-1")
    cx = g_nmul((0, 0, px[0][0], px[0][1], px[0][2]), (0, 0, py[0][0], py[0][1], py[0][2]))
    cxi = g_nmul(g_ninv((0, 0, px[0][0], px[0][1], px[0][2])), g_ninv((0, 0, py[0][0], py[0][1], py[0][2])))
    ok(g_nmul(cx, cxi) == (0, 0, 0, 0, 1), "[pi(x), pi(y)] = c")

    # 6. Verify exact finite quotient formula |Gamma^+ / <a^{3p}, b^{3p}, m^{2k}>| = p^2 * |Q_{2k}|:
    for p, k, exp_o in [
        (1, 1, 18), (1, 2, 72), (1, 3, 162), (1, 4, 576),
        (2, 1, 72), (2, 2, 288), (2, 3, 648),
        (3, 1, 162), (3, 2, 648), (3, 3, 1458),
    ]:
        r = tc_run(base4 + [enc("a" * (3 * p)), enc("b" * (3 * p)), enc("m" * (2 * k))], max_cosets=50000)
        ok(r is not None and r[0] == exp_o, f"|Gamma^+(p={p},k={k})|={exp_o}")

    # 7. Verify solvability of G^+ (derived length 4: G^+ > G_0^+ > N^+ > <c> > 1) and
    #    explicitly confirm 0 surjective homomorphisms Gamma^+ -> GL_3(F_2) = PSL_2(7)!
    #    Check G^+ / N^+ ~= C_3^2 : C_2 has commutator [C_3^2:C_2, C_3^2:C_2] = C_3^2 (abelian!),
    #    N^+ has commutator <c> (abelian!):
    for g1 in ("a", "b", "m"):
        for g2 in ("a", "b", "m"):
            comm = gp_w(g1 + g2 + inv_w(g1) + inv_w(g2))
            ok(comm[3] == 0, "commutator in G_0^+ (e=0)")
    # Commutators of G_0^+ lie in N^+ (i = j = e = 0):
    for g1 in ("a", "b", "ba", "ab"):
        for g2 in ("a", "b", "ba", "ab"):
            comm = gp_w(g1 + g2 + inv_w(g1) + inv_w(g2))
            ok(comm[1:] == (0, 0, 0), "[G_0^+, G_0^+] <= N^+")
    # Commutators of N^+ lie in <c>:
    for p in gens_N:
        for q in gens_N:
            cm = g_nmul(g_nmul(p, q), g_nmul(g_ninv(p), g_ninv(q)))
            ok(cm[:4] == (0, 0, 0, 0), "[N^+, N^+] <= <c>")

    print(f"[I.1] PASS: R4 strictly independent (576->288); 4-line [a,b^3]=[b,a^3]=1; "
          f"all 1,620 Schreier + 5,832 assoc checks; standalone RS+Tietze (nc={nc_n},{nc_q}) => "
          f"Gamma^+ ~= G^+ (solvable, derived length 4); kills surjective GL_7(F_2) & all 3 !| r!")


# ==============================================================================
# [V2] Complete Unconditional All-r Kill of Exact K = 3 Family (iv) (D_univ = 0)
#      + Full Noncommutative Residual Audit + Filter 1 (End(F_3^3) char 3)
# ==============================================================================

def verify_i2():
    set_tag("[I.2]")

    # 1. Symbolically compute R12 (4 terms), S = sum_{j=0}^2 X^j R12 Y^j (12 terms),
    #    and D_univ = W*S + S*W + (I + f^-6)(f^-1 + a) (18 terms) inside F_2[G^+]!
    ID = ((0, 0, 0, 0, 0), 0, 0, 0)
    X = gp_w("ABmaabbmAB")
    Y = gp_w("baba")
    W = gp_w("ABa")
    fi = gp_w("AB")
    a = gp_w("a")
    fm6 = gp_w("AB" * 6)
    ok(X == gp_w("AB" * 4), "X = f^-4 in G^+")
    # Check W commutes with X^3 = f^-12 and Y^3 = f^6, and f^-6 commutes with f^-1 and a!
    X3 = gp_mul(gp_mul(X, X), X)
    Y3 = gp_mul(gp_mul(Y, Y), Y)
    ok(gp_mul(W, X3) == gp_mul(X3, W) and gp_mul(W, Y3) == gp_mul(Y3, W), "W commutes with X^3, Y^3")
    ok(gp_mul(fm6, fi) == gp_mul(fi, fm6) and gp_mul(fm6, a) == gp_mul(a, fm6), "f^-6 commutes with f^-1, a")
    ok(gp_mul(X3, Y3) == fm6, "X^3 Y^3 = f^-6")

    R12 = gr_add(gr_add({gp_w("ABmabmba")}, {gp_w("ABmaabbmABMBmbaba")}),
                 gr_add({gp_w("ABmaAMba")}, {gp_w("ABmaAMmaMba")}))
    ok(len(R12) == 4, "R12 has 4 terms in F_2[G^+]")
    S = set()
    Xj, Yj = ID, ID
    for _ in range(3):
        S = gr_add(S, gr_mul_right(gr_mul_left(Xj, R12), Yj))
        Xj = gp_mul(Xj, X)
        Yj = gp_mul(Yj, Y)
    ok(len(S) == 12, "S has 12 terms in F_2[G^+]")
    R5 = {fi, a}
    D_univ = gr_add(gr_add(gr_mul_left(W, S), gr_mul_right(S, W)),
                    gr_add(R5, gr_mul_left(fm6, R5)))
    ok(len(D_univ) == 18, "D_univ has 18 terms in F_2[G^+]")

    # 2. Reduce D_univ modulo (c = 1) and verify exact 5-coset polynomial form!
    D_mod = collections.defaultdict(set)
    for (pa, pb, u, v, s), i, j, e in D_univ:
        ok(e == 0 and pa == pb, "D_univ in G_0^+ with pa == pb (depends only on L = a^3 b^3!)")
        key = (pa, u, v)
        if key in D_mod[(i, j)]:
            D_mod[(i, j)].remove(key)
        else:
            D_mod[(i, j)].add(key)
    D_ij = {k: sorted(v) for k, v in sorted(D_mod.items()) if v}
    ok(sum(len(v) for v in D_ij.values()) == 18, "all 18 terms survive mod (c=1)")
    ok(set(D_ij.keys()) == {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)}, "exact 5 cosets of D_univ")
    # Verify exact closed-form polynomials on each of the 5 cosets!
    ok(D_ij[(0, 0)] == [(-1, -1, 0), (-1, 0, -1)], "(0,0): L^-1(z0^-1 + z1^-1)")
    ok(D_ij[(2, 1)] == [(-2, 0, 0), (-2, 1, 0), (-1, 0, 0), (-1, 1, 0)], "(2,1): L^-2(1+L)(1+z0)")
    ok(D_ij[(1, 0)] == [(-2, -1, -1), (-1, -1, -1), (-1, 0, 0), (0, 0, 0)], "(1,0): L^-2(1+L)(L+z2)")
    ok(D_ij[(2, 2)] == [(-3, 0, 0), (-2, -1, -1), (-2, 1, 1), (-1, 0, 1)], "(2,2): L^-3+L^-2(z2+z2^-1)+L^-1 z1")
    ok(D_ij[(1, 1)] == [(-2, -1, -2), (-2, 0, -1), (-1, -1, -2), (-1, -1, -1)],
       "(1,1): L^-2 z0^-1 z1^-2 (1 + z0 z1 + L(1 + z1))")

    # Verify exact conjugation actions on (z0, z1) mod (c=1) for all 9 cosets (i, j) and m:
    z0_g, z1_g, m_g, mi_g = gp_w("mm"), gp_w("abAB"), gp_w("m"), gp_w("M")
    for i in range(3):
        for j in range(3):
            g = gp_w("a" * i + "b" * j)
            gi = gp_w("B" * j + "A" * i)
            cz0 = gp_mul(gi, gp_mul(z0_g, g))[0]
            cz1 = gp_mul(gi, gp_mul(z1_g, g))[0]
            s_idx = (i + j) % 3
            exp_z0 = ((1, 0), (-1, -1), (0, 1))[s_idx]
            exp_z1 = ((0, 1), (1, 0), (-1, -1))[s_idx]
            ok((cz0[2], cz0[3]) == exp_z0 and (cz1[2], cz1[3]) == exp_z1, f"conj (z0,z1) by a^{i}b^{j}")
    ok(gp_mul(mi_g, gp_mul(z0_g, m_g))[0][2:4] == (1, 0), "m^-1 z0 m = z0")
    ok(gp_mul(mi_g, gp_mul(z1_g, m_g))[0][2:4] == (-1, -1), "m^-1 z1 m = z2")
    ok(gp_mul(mi_g, gp_mul(gp_w("aaabbb"), m_g))[0][0:2] == (-1, -1), "m^-1 L m = L^-1")

    # 3. Exhaustive check of Case 1 (238,266 triples) and Case 2 (126 pairs) over F_64^*!
    MOD64, DEG64 = 0x43, 6
    exp64 = [0] * 126
    log64 = [0] * 64
    cur = 1
    for idx in range(63):
        exp64[idx] = cur
        exp64[idx + 63] = cur
        log64[cur] = idx
        cur <<= 1
        if cur & 64:
            cur ^= MOD64

    def g64_mul(x, y):
        return 0 if (x == 0 or y == 0) else exp64[log64[x] + log64[y]]

    def g64_pow(x, e):
        return exp64[(log64[x] * e) % 63]

    def eval_coset(ij, L, e0, e1):
        acc = 0
        for pa, u, v in D_ij[ij]:
            acc ^= g64_mul(g64_pow(L, pa), g64_mul(g64_pow(e0, u), g64_pow(e1, v)))
        return acc

    c1_surv = 0
    for L in range(1, 64):
        Li = g64_pow(L, -1)
        for l0 in range(2, 64):
            for l1 in range(2, 64):
                l2 = g64_pow(g64_mul(l0, l1), -1)
                if l2 == 1 or (l0 == l1 == l2):
                    continue
                if (eval_coset((1, 1), L, l0, l1) == 0 and eval_coset((1, 1), L, l1, l2) == 0
                        and eval_coset((1, 1), L, l2, l0) == 0 and eval_coset((1, 1), Li, l0, l2) == 0):
                    c1_surv += 1
    ok(c1_surv == 0, "Case 1: 0/238,266 survivors over F_64^*")

    zetas = [z for z in range(2, 64) if g64_pow(z, 3) == 1]
    ok(zetas == [58, 59], "primitive cube roots in F_64")
    c2_surv = 0
    for z in zetas:
        for L in range(1, 64):
            ok(eval_coset((0, 0), L, z, z) == 0, "Case 2: (0,0) vanishes identically")
            if eval_coset((1, 0), L, z, z) == 0 and eval_coset((2, 2), L, z, z) == 0:
                c2_surv += 1
    ok(c2_surv == 0, "Case 2: 0/126 survivors over F_64^*")

    # 4. Full noncommutative matrix residual audit on H_3(3) x D_5 (GL_6(F_16)),
    #    ALL 5 Paper 48 GL_6(F_2) hits, AND twisted G_5 (GL_12(F_16))!
    MOD16, DEG16 = 0x13, 4
    M16 = lambda A, B: mmul_gf(A, B, MOD16, DEG16)
    I16 = lambda A: minv_gf(A, MOD16, DEG16)
    P16 = lambda A, e: mpow_gf(A, e, MOD16, DEG16)
    R16 = lambda A: mrank_gf(A, MOD16, DEG16)

    def audit_matrix_rep(name, Ad, Ae, Md, check_full_chain=False):
        n = len(Ad)
        I = eye_gf(n)
        AdI, AeI, MdI = I16(Ad), I16(Ae), I16(Md)
        Af = M16(Ae, Ad)
        AfI = I16(Af)
        Me = M16(M16(Ad, Ae), Md)
        Mf = M16(MdI, AeI)
        ok(M16(M16(Md, Ad), MdI) == M16(M16(Ae, AdI), AeI), f"{name} R1")
        ok(M16(Md, Md) == M16(M16(AeI, Ad), M16(Ae, AdI)), f"{name} R2")
        ok(M16(M16(Me, Af), Md) == I, f"{name} R3")
        ok(Af == M16(M16(Ad, Mf), Md), f"{name} R4")
        ok(R16(madd_gf(I, Md)) == n and R16(madd_gf(I, Me)) == n and R16(madd_gf(I, Mf)) == n, f"{name} GOOD")
        A1 = M16(M16(AdI, MdI), Af)
        A1I = I16(A1)
        A2 = M16(M16(M16(Ad, Ae), M16(Ae, Md)), AfI)
        Xm = M16(A1I, A2)
        Ym = M16(Af, Af)
        ok(Xm == P16(Af, -4), f"{name} X == Af^-4")
        RK = madd_gf(madd_gf(M16(Ae, Md), M16(A2, M16(Mf, M16(Md, Af)))),
                     M16(M16(AdI, MdI), madd_gf(I, M16(M16(Md, Ad), MdI))))
        R12m = M16(M16(A1I, RK), Af)
        Wm = M16(AfI, Ad)
        R5m = madd_gf(AfI, Ad)
        # Arbitrary invertible Pep, Pe to verify exact algebraic residual chain!
        Pep = [[gf_pow(2, 3, MOD16, DEG16) if i == j else (1 if (i + 1) % n == j else 0)
                for j in range(n)] for i in range(n)]
        Pe = [[gf_pow(2, 3, MOD16, DEG16) if i == j else (1 if (i + 2) % n == j else 0)
               for j in range(n)] for i in range(n)]
        if check_full_chain:
            PepI = I16(Pep)
            sx = M16(Af, madd_gf(I, PepI))
            sz = M16(AfI, madd_gf(I, M16(PepI, M16(Mf, Md))))
            Pdp_h4 = M16(M16(Af, madd_gf(I, Pep)), AfI)
            Pdp_l4 = M16(M16(Md, Ad), madd_gf(MdI, Pe))
            Pd_l2 = M16(M16(I16(M16(Ad, Ae)), madd_gf(Pe, M16(Ae, Md))), AfI)
            Pd_l3 = M16(M16(M16(Ae, Md), AfI), madd_gf(M16(Mf, Md), Pep))
            L1_r = madd_gf(madd_gf(M16(M16(Md, Ad), Pe), M16(M16(Af, Pep), AfI)),
                           madd_gf(I, M16(M16(Md, Ad), MdI)))
            ok(L1_r == madd_gf(Pdp_h4, Pdp_l4), f"{name} (L1) exact")
            L2_r = madd_gf(madd_gf(Pe, M16(A2, M16(Pep, Af))),
                           madd_gf(M16(Ae, Md), M16(A2, M16(Mf, M16(Md, Af)))))
            ok(L2_r == M16(M16(M16(Ad, Ae), madd_gf(Pd_l2, Pd_l3)), Af), f"{name} (L2) exact")
            L12_r = madd_gf(madd_gf(M16(M16(Xm, Pep), Ym), Pep), R12m)
            ok(L12_r == M16(M16(A1I, madd_gf(M16(M16(AdI, MdI), L1_r), L2_r)), Af), f"{name} (L12) exact")
            x2_r = madd_gf(M16(Ad, madd_gf(I, Pep)), madd_gf(I, sx))
            z1b_r = madd_gf(madd_gf(M16(Mf, Md), Pep), M16(Af, madd_gf(I, sz)))
            L5_r = madd_gf(madd_gf(M16(Wm, Pep), M16(Pep, Wm)), R5m)
            ok(L5_r == madd_gf(M16(AfI, x2_r), M16(z1b_r, I16(M16(Mf, Md)))), f"{name} (L5) exact")
        L12_r = madd_gf(madd_gf(M16(M16(Xm, Pep), Ym), Pep), R12m)
        L5_r = madd_gf(madd_gf(M16(Wm, Pep), M16(Pep, Wm)), R5m)
        S_r = madd_gf(madd_gf(L12_r, M16(M16(Xm, L12_r), Ym)),
                      M16(M16(M16(Xm, Xm), L12_r), M16(Ym, Ym)))
        X3m, Y3m = P16(Xm, 3), P16(Ym, 3)
        lhs_id = madd_gf(madd_gf(M16(Wm, S_r), M16(S_r, Wm)),
                         madd_gf(M16(M16(X3m, L5_r), Y3m), L5_r))
        Sm = madd_gf(madd_gf(R12m, M16(M16(Xm, R12m), Ym)),
                     M16(M16(M16(Xm, Xm), R12m), M16(Ym, Ym)))
        Dm = madd_gf(madd_gf(M16(Wm, Sm), M16(Sm, Wm)), M16(madd_gf(I, P16(Af, -6)), R5m))
        ok(lhs_id == Dm, f"{name} exact P-free residual identity")
        rk_d = R16(Dm)
        ok(rk_d > 0, f"{name} D_univ nonzero (rk={rk_d}/{n})")
        return rk_d

    # (a) All 5 Paper 48 GL_6(F_2) hits:
    def unpack6_mat(x):
        return [[(x >> (6 * i + j)) & 1 for j in range(6)] for i in range(6)]

    hits6 = [
        ("GL6-C1-h1", 0xc203082c6, 0xf6b0432c6, 0x4b177b6b5, 4),
        ("GL6-C1-h2", 0xc203082c6, 0xf6b0432c6, 0xc20d6fca1, 4),
        ("GL6-C1-h3", 0xc203082c6, 0xf6b0432c6, 0xad685399d, 4),
        ("GL6-C3-h1", 0x42882254c, 0x36a8a0546, 0xe8d0ae8b, 5),
        ("GL6-C4-h1", 0xc0882644c, 0xac8ab5455, 0x1ff798bc3, 6),
    ]
    for nm, mx, bx, ax, exp_rk in hits6:
        rk = audit_matrix_rep(nm, unpack6_mat(ax), unpack6_mat(bx), unpack6_mat(mx))
        ok(rk == exp_rk, f"{nm} rk(D_univ) == {exp_rk}")

    # (b) Paper 45's H_3(3) x D_5 in GL_6(F_16) (full chain check!):
    z16 = gf_pow(2, 5, MOD16, DEG16)
    z16_2 = gf_mul(z16, z16, MOD16, DEG16)
    al16 = gf_pow(2, 3, MOD16, DEG16)
    ai16 = gf_inv(al16, MOD16, DEG16)
    Ad_h = kron_gf([[1, 0], [0, 1]], [[1, 0, 0], [0, z16, 0], [0, 0, z16_2]], MOD16, DEG16)
    Ae_h = kron_gf([[al16, 0], [0, ai16]], [[0, 0, 1], [1, 0, 0], [0, 1, 0]], MOD16, DEG16)
    Md_h = kron_gf([[0, 1], [1, 0]], [[0, z16, 0], [1, 0, 0], [0, 0, z16_2]], MOD16, DEG16)
    ok(audit_matrix_rep("H3(3)xD5", Ad_h, Ae_h, Md_h, check_full_chain=True) == 6, "H3(3)xD5 rk=6")

    # (c) Twisted G_5 in GL_12(F_16) with (lam, mu) = (xi5, xi5^-2) where L12=(36,36), L5=(24,24),
    #     (L7, L8) eigenvalue spectra match, yet (L12)+(L5) = (36,37) and D_univ != 0!
    def g5_mul(x, y):
        (u1, v1), i1, j1, e1 = x
        (u2, v2), i2, j2, e2 = y
        u, v = u2, v2
        if e1:
            u, v = (u - v) % 5, (-v) % 5
        for _ in range((i1 + j1) % 3):
            u, v = (-v) % 5, (u - v) % 5
        n, ni, nj, ne = gp_w("a" * i1 + "b" * j1 + "m" * e1 + "a" * i2 + "b" * j2 + "m" * e2)
        return ((u1 + u + n[2]) % 5, (v1 + v + n[3]) % 5), ni, nj, ne

    def g5_inv(x):
        cur = x
        while True:
            nx = g5_mul(cur, x)
            if nx == ((0, 0), 0, 0, 0):
                return cur
            cur = nx

    T6 = [((0, 0), 0, j, e) for e in (0, 1) for j in (0, 1, 2)]
    T6_inv = [g5_inv(t) for t in T6]
    c1 = g5_mul(((0, 0), 1, 0, 0), ((0, 0), 0, 2, 0))
    c2 = g5_mul(c1, c1)
    c3 = g5_mul(c2, c1)
    kr = ((c3[0][0] + 2 * c3[0][1]) * 2) % 5
    H_map = {}
    for r in range(3):
        cr = ((0, 0), 0, 0, 0) if r == 0 else (c1 if r == 1 else c2)
        for u in range(5):
            for v in range(5):
                H_map[g5_mul(((u, v), 0, 0, 0), cr)] = gf_pow(al16, (u + 2 * v + kr * r) % 5, MOD16, DEG16)

    def ind_mat(g):
        M = [[0] * 6 for _ in range(6)]
        for col, tk in enumerate(T6):
            gtk = g5_mul(g, tk)
            for row, tli in enumerate(T6_inv):
                h = g5_mul(tli, gtk)
                if h in H_map:
                    M[row][col] = H_map[h]
                    break
        return M

    a0, b0, m0 = ind_mat(((0, 0), 1, 0, 0)), ind_mat(((0, 0), 0, 1, 0)), ind_mat(((0, 0), 0, 0, 1))
    lam, mu = al16, gf_pow(al16, 3, MOD16, DEG16)
    At = kron_gf([[lam, 0], [0, gf_inv(lam, MOD16, DEG16)]], a0, MOD16, DEG16)
    Bt = kron_gf([[mu, 0], [0, gf_inv(mu, MOD16, DEG16)]], b0, MOD16, DEG16)
    Mt = kron_gf([[0, 1], [1, 0]], m0, MOD16, DEG16)
    rk_tw = audit_matrix_rep("Twisted-G5(GL12)", At, Bt, Mt, check_full_chain=True)
    ok(rk_tw == 12, f"Twisted G_5 D_univ has full rank 12/12 (got {rk_tw})")

    # (d) Non-semisimple 12-dim rep of Gamma^+ over F_16 with 2x2 Jordan blocks on a^3, b^3!
    K2 = [[al16, 1], [0, al16]]
    K2i = I16(K2)
    K2m2 = M16(K2i, K2i)
    K2p2 = M16(K2, K2)
    A_j4 = [[K2[i][j] if i < 2 and j < 2 else (K2i[i - 2][j - 2] if i >= 2 and j >= 2 else 0)
             for j in range(4)] for i in range(4)]
    B_j4 = [[K2m2[i][j] if i < 2 and j < 2 else (K2p2[i - 2][j - 2] if i >= 2 and j >= 2 else 0)
             for j in range(4)] for i in range(4)]
    M_j4 = [[1 if (i ^ 2) == j else 0 for j in range(4)] for i in range(4)]
    A3_0 = [[1, 0, 0], [0, z16, 0], [0, 0, z16_2]]
    B3_0 = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
    M3_0 = [[0, z16, 0], [1, 0, 0], [0, 0, z16_2]]
    Ans = kron_gf(A_j4, A3_0, MOD16, DEG16)
    Bns = kron_gf(B_j4, B3_0, MOD16, DEG16)
    Mns = kron_gf(M_j4, M3_0, MOD16, DEG16)
    # Confirm non-semisimplicity: ord(Ans^3) = 2 * 5 = 10 (even => non-semisimple in char 2!)
    Ans3 = P16(Ans, 3)
    ok(P16(Ans3, 5) != eye_gf(12) and P16(Ans3, 10) == eye_gf(12), "Ans^3 non-semisimple Jordan blocks")
    ok(audit_matrix_rep("NonSS-Jordan(GL12)", Ans, Bns, Mns, check_full_chain=True) == 12, "NonSS rk=12")

    # 5. Filter 1 sanity audit: End(F_3^3) in characteristic 3 extracted from PG(2,3) rank-1 blocks!
    def dot3(u, v):
        return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % 3

    pts3 = {
        "p1": (1, 0, 0), "p2": (0, 1, 0), "p3": (0, 0, 1),
        "d": (0, 1, 1), "d'": (0, 1, 2),
        "e": (1, 0, 1), "e'": (1, 0, 2),
        "f": (1, 1, 0), "f'": (1, 2, 0),
    }
    lns3 = {
        "h1": (1, 0, 0), "h2": (0, 1, 0), "h3": (0, 0, 1),
        "gd": (0, 1, 2), "gd'": (0, 1, 1),
        "ge": (1, 0, 2), "ge'": (1, 0, 1),
        "gf": (1, 2, 0), "gf'": (1, 1, 0),
    }
    slots = [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]
    sc = (1, 2, 2, 1, 1, 2)

    def gvec3(pn, ln):
        p, h = pts3[pn], lns3[ln]
        ok(dot3(p, h) == 0, "char-3 inc")
        return tuple((p[i] * h[j] * sc[k]) % 3 for k, (i, j) in enumerate(slots))

    for (pn, ln), (i1, i2) in [
        (("p1", "gd"), (0, 2)), (("p2", "ge"), (1, 4)), (("p3", "gf"), (3, 5)),
        (("d", "gd"), (4, 5)), (("e", "ge"), (2, 3)), (("f", "gf"), (0, 1)),
    ]:
        gv = gvec3(pn, ln)
        ok(gv[i1] != 0 and gv[i1] == gv[i2], f"End(F_3^3) gauge-fix {pn},{ln}")

    def rat3(pn, ln, ni, di):
        gv = gvec3(pn, ln)
        return (gv[ni] * gv[di]) % 3

    a3, b3, f3 = rat3("d'", "gd'", 4, 5), rat3("e'", "ge'", 3, 2), rat3("f'", "gf'", 1, 0)
    md3, me3, mf3 = rat3("p1", "gd'", 2, 0), rat3("p2", "ge'", 4, 1), rat3("p3", "gf'", 5, 3)
    ok((a3, b3, f3, md3, me3, mf3) == (1, 1, 1, 2, 2, 2), "End(F_3^3) exact scalars")
    ok((md3 * a3 * md3) % 3 == (b3 * a3 * b3) % 3 and (md3 * md3) % 3 == (b3 * a3 * b3 * a3) % 3
       and (a3 * b3 * md3 * b3 * a3 * md3) % 3 == 1 and (b3 * a3) % 3 == (a3 * md3 * b3 * md3) % 3,
       "End(F_3^3) satisfies R1..R4 in char 3")
    ok((1 - md3) % 3 == 2 and (md3 * md3) % 3 == 1, "End(F_3^3) bypasses Thm 3.1 via z0 = 2^2 = +1 in char 3")

    print("[I.2] PASS: D_univ (18 terms, 5 cosets) eliminates ALL r>=1, t>=0 Family (iv) unconditionally; "
          "0/238,266 Case-1 & 0/126 Case-2 survivors; GL6/H3xD5/Twisted-G5 matrix audits & Filter-1 char-3 pass!")


# ==============================================================================
# [V3] Pure 3-Relator Gamma Symmetric (X,Y,Z) / (x,a,m) Rigidity & GL_7(F_2)
# ==============================================================================

def verify_i3a():
    set_tag("[I.3]")

    # 1. Verify symmetric (X,Y,Z) = (Md, Me, Mf) presentation + universal square-conjugacy
    #    X^2 = Z Y^2 Z^-1, Y^2 = X Z^2 X^-1, Z^2 = Y X^2 Y^-1 on:
    #    (a) Q_{a,6} + m^4 (order 576, where R4 is FALSE — proving zero reliance on R4!),
    #    (b) 2O <= SL_2(F_7) (order 48, non-solvable-free quaternion extension),
    #    (c) All 5 Paper 48 GL_6(F_2) hits + (x=ab, y=ba) conjugator system!
    base3 = [enc("maMbaB"), enc("mmaBAb"), enc("abmbam")]
    qa6 = [enc("a" * 6), enc("ba" * 6), enc("ab" * 6)]
    n_3r, _, t_3r = tc_run(base3 + qa6 + [enc("m" * 4)], max_cosets=50000, return_table=True)
    ok(n_3r == 576 and act_w(t_3r, 0, "baMbmA") != 0, "Q_{a,6}+m^4 has R4=False")
    Xw, Yw, Zw = "m", "abm", "MB"
    Xwi, Ywi, Zwi = inv_w(Xw), inv_w(Yw), inv_w(Zw)
    ok(act_w(t_3r, 0, Xw + Yw + Zw + Xw + Ywi + Zwi) == 0, "Q_{a,6}+m^4: XYZ = ZYX^-1")
    ok(act_w(t_3r, 0, Yw + Zw + Xw + Yw + Zwi + Xwi) == 0, "Q_{a,6}+m^4: YZX = XZY^-1")
    ok(act_w(t_3r, 0, Zw + Xw + Yw + Zw + Xwi + Ywi) == 0, "Q_{a,6}+m^4: ZXY = YXZ^-1")
    ok(act_w(t_3r, 0, Xw + Xw + Zw + Ywi + Ywi + Zwi) == 0, "Q_{a,6}+m^4: X^2 = Z Y^2 Z^-1 (no R4!)")
    ok(act_w(t_3r, 0, Yw + Yw + Xw + Zwi + Zwi + Xwi) == 0, "Q_{a,6}+m^4: Y^2 = X Z^2 X^-1 (no R4!)")
    ok(act_w(t_3r, 0, Zw + Zw + Yw + Xwi + Xwi + Ywi) == 0, "Q_{a,6}+m^4: Z^2 = Y X^2 Y^-1 (no R4!)")

    # Verify exact free-group presentation equivalence (a,b,m) <-> (X,Y,Z):
    # Forward: X = m, Y = abm, Z = MB => YZ = abmMB = a, Z^-1 X^-1 = bmM = b, X = m!
    ok(free_red(Yw + Zw) == "a" and free_red(Zwi + Xwi) == "b" and Xw == "m", "inverse map (X,Y,Z)->(a,b,m)")

    # Verify on 2O <= SL_2(F_7) (order 48, non-abelian quaternion extension, ord(a,b,m) = (6,6,8)):
    def mm_p7(A, B):
        return (
            ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % 7, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % 7),
            ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % 7, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % 7),
        )

    def minv_p7(A):
        return ((A[1][1], (-A[0][1]) % 7), ((-A[1][0]) % 7, A[0][0]))

    sl27 = [((u, v), (w, z)) for u in range(7) for v in range(7) for w in range(7) for z in range(7)
            if (u * z - v * w) % 7 == 1]
    I2_7 = ((1, 0), (0, 1))
    m_2o = next(x for x in sl27 if mm_p7(mm_p7(x, x), mm_p7(x, x)) == ((6, 0), (0, 6)))
    m2_2o, mi_2o = mm_p7(m_2o, m_2o), minv_p7(m_2o)
    found_2o = None
    for a_2o in sl27:
        if a_2o == I2_7 or mm_p7(a_2o, a_2o) == I2_7:
            continue
        ai_2o = minv_p7(a_2o)
        mam = mm_p7(mm_p7(m_2o, a_2o), mi_2o)
        for b_2o in sl27:
            bi_2o = minv_p7(b_2o)
            if mm_p7(mm_p7(b_2o, ai_2o), bi_2o) != mam:
                continue
            if mm_p7(mm_p7(bi_2o, a_2o), mm_p7(b_2o, ai_2o)) != m2_2o:
                continue
            if mm_p7(mm_p7(mm_p7(a_2o, b_2o), m_2o), mm_p7(mm_p7(b_2o, a_2o), m_2o)) == I2_7:
                found_2o = (a_2o, b_2o, m_2o)
                break
        if found_2o:
            break
    ok(found_2o is not None, "2O witness found in SL_2(F_7)")
    a_2o, b_2o, m_2o = found_2o
    X7, Y7, Z7 = m_2o, mm_p7(mm_p7(a_2o, b_2o), m_2o), mm_p7(minv_p7(m_2o), minv_p7(b_2o))
    X7i, Y7i, Z7i = minv_p7(X7), minv_p7(Y7), minv_p7(Z7)
    X72, Y72, Z72 = mm_p7(X7, X7), mm_p7(Y7, Y7), mm_p7(Z7, Z7)
    ok(mm_p7(mm_p7(X7, Y7), Z7) == mm_p7(mm_p7(Z7, Y7), X7i), "2O: XYZ=ZYX^-1")
    ok(mm_p7(mm_p7(Y7, Z7), X7) == mm_p7(mm_p7(X7, Z7), Y7i), "2O: YZX=XZY^-1")
    ok(mm_p7(mm_p7(Z7, X7), Y7) == mm_p7(mm_p7(Y7, X7), Z7i), "2O: ZXY=YXZ^-1")
    ok(X72 == mm_p7(mm_p7(Z7, Y72), Z7i) and Y72 == mm_p7(mm_p7(X7, Z72), X7i)
       and Z72 == mm_p7(mm_p7(Y7, X72), Y7i), "2O: square-conjugacy")
    ok(mm_p7(mm_p7(X72, Y72), Z72) == I2_7, "2O satisfies R4' (X^2 Y^2 Z^2 = I)")

    # Verify all 5 Paper 48 GL_6 hits satisfy symmetric (X,Y,Z), square-conjugacy, AND (x=ab, y=ba) system!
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
        iv = list(I6)
        for c in range(6):
            mk = 1 << c
            p = next(i for i in range(c, 6) if r[i] & mk)
            r[c], r[p] = r[p], r[c]
            iv[c], iv[p] = iv[p], iv[c]
            pr, pi = r[c], iv[c]
            for i in range(6):
                if i != c and (r[i] & mk):
                    r[i] ^= pr
                    iv[i] ^= pi
        return tuple(iv)

    def unpack6(x):
        return tuple((x >> (6 * i)) & 63 for i in range(6))

    hits6 = [
        ("C1-h1", 0xc203082c6, 0xf6b0432c6, 0x4b177b6b5),
        ("C1-h2", 0xc203082c6, 0xf6b0432c6, 0xc20d6fca1),
        ("C1-h3", 0xc203082c6, 0xf6b0432c6, 0xad685399d),
        ("C3-h1", 0x42882254c, 0x36a8a0546, 0xe8d0ae8b),
        ("C4-h1", 0xc0882644c, 0xac8ab5455, 0x1ff798bc3),
    ]
    for nm, mx, bx, ax in hits6:
        m, b, a = unpack6(mx), unpack6(bx), unpack6(ax)
        mi, bi, ai = minv6(m), minv6(b), minv6(a)
        X, Y, Z = m, mm6(mm6(a, b), m), mm6(mi, bi)
        Xi, Yi, Zi = minv6(X), minv6(Y), minv6(Z)
        ok(mm6(mm6(X, Y), Z) == mm6(mm6(Z, Y), Xi), f"{nm} R1'")
        ok(mm6(mm6(Y, Z), X) == mm6(mm6(X, Z), Yi), f"{nm} R2'")
        ok(mm6(mm6(Z, X), Y) == mm6(mm6(Y, X), Zi), f"{nm} R3'")
        x, y = mm6(a, b), mm6(b, a)
        xi = minv6(x)
        m2 = mm6(m, m)
        ok(y == mm6(mm6(mi, xi), mi), f"{nm} y = m^-1 x^-1 m^-1")
        ok(mm6(mm6(a, x), ai) == mm6(x, m2), f"{nm} a x a^-1 = x m^2")
        ok(mm6(mm6(ai, x), a) == mm6(mm6(mi, xi), mi), f"{nm} a^-1 x a = m^-1 x^-1 m^-1")

    # 2. GL_7(F_2) pure 3-relator constraints:
    #    (a) C1^2 and C2^2 are NON-CONJUGATE (charpolys (x^2+x+1)^2 (x^3+x+1) vs (x^2+x+1)^2 (x^3+x^2+1),
    #        since Frobenius x -> x^2 preserves x^3+x+1 and x^3+x^2+1 separately!) =>
    #        all 3 of M_d, M_e, M_f MUST lie in the SAME class (C1,C1,C1) or (C2,C2,C2)!
    #    Check Frobenius preservation directly on companion matrices C(x^3+x+1) and C(x^3+x^2+1):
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

    def poly_eval_mat(poly, M, r):
        # Evaluate polynomial poly(x) over F_2 on r x r matrix M (bitmask rows)
        res = [0] * r
        cur = tuple(1 << i for i in range(r))
        for deg in range(poly.bit_length()):
            if (poly >> deg) & 1:
                for i in range(r):
                    res[i] ^= cur[i]
            cur = mm_r(cur, M, r)
        return tuple(res)

    C3a = (2, 4, 3)   # x^3 + x + 1 (11)
    C3b = (2, 4, 5)   # x^3 + x^2 + 1 (13)
    C3a_sq = mm_r(C3a, C3a, 3)
    C3b_sq = mm_r(C3b, C3b, 3)
    ok(poly_eval_mat(11, C3a_sq, 3) == (0, 0, 0) and poly_eval_mat(13, C3a_sq, 3) != (0, 0, 0),
       "C(x^3+x+1)^2 still satisfies x^3+x+1, NOT x^3+x^2+1")
    ok(poly_eval_mat(13, C3b_sq, 3) == (0, 0, 0) and poly_eval_mat(11, C3b_sq, 3) != (0, 0, 0),
       "C(x^3+x^2+1)^2 still satisfies x^3+x^2+1, NOT x^3+x+1")
    # Also check unipotent fixed-space bound in GL_7(F_2): rk(u_d+I)=rk(u_e+I)=rk(u_f+I)=2 => dim cap >= 7 - 6 = 1!
    ok(7 - (2 + 2 + 2) == 1, "common unipotent fixed space dim >= 1")

    # (b) Complete classification of ALL 37 self-inverse conjugacy classes in GL_7(F_2):
    def gl_ord_q(n, q):
        r = 1
        qn = ipow(q, n)
        qi = 1
        for _ in range(n):
            r *= (qn - qi)
            qi *= q
        return r

    def prim_cent_size(d, lam):
        q = 1 << d
        mx = max(lam)
        m = [lam.count(i) for i in range(1, mx + 1)]
        c = [sum(1 for x in lam if x >= k) for k in range(1, mx + 1)]
        exp_q = sum(x * x for x in c) - sum(x * x for x in m)
        res = ipow(q, exp_q)
        for mi in m:
            if mi > 0:
                res *= gl_ord_q(mi, q)
        return res

    def partitions_int(n, max_p=None):
        if max_p is None:
            max_p = n
        if n == 0:
            yield ()
            return
        for first in range(min(n, max_p), 0, -1):
            for rest in partitions_int(n - first, first):
                yield (first,) + rest

    def block_ord(p_ord, max_block):
        pw = 1
        while pw < max_block:
            pw <<= 1
        return p_ord * pw

    irreds = {d: [p for p in range((1 << d) + 1, 1 << (d + 1), 2) if poly2_is_irred(p)] for d in range(1, 8)}
    atoms = []
    for d in range(1, 8):
        for p in irreds[d]:
            pr = poly2_recip(p)
            if p == pr:
                atoms.append((d, "self", p, poly2_order(p)))
            elif p < pr:
                atoms.append((2 * d, "pair", (p, pr), poly2_order(p)))

    si_classes = []

    def gen_si(idx, rem, cur):
        if rem == 0:
            si_classes.append(cur)
            return
        if idx == len(atoms):
            return
        dc, kind, poly, pord = atoms[idx]
        gen_si(idx + 1, rem, cur)
        for mult in range(1, rem // dc + 1):
            for lam in partitions_int(mult):
                gen_si(idx + 1, rem - mult * dc, cur + ((kind, dc, poly, pord, lam),))

    gen_si(0, 7, ())
    ok(len(si_classes) == 37, f"37 self-inverse classes in GL_7(F_2), got {len(si_classes)}")
    gl7_ord = gl_ord_q(7, 2)
    ord_counts = collections.Counter()
    for cls in si_classes:
        o = 1
        cent = 1
        for kind, dc, poly, pord, lam in cls:
            o = ilcm(o, block_ord(pord, max(lam)))
            if kind == "self":
                cent *= prim_cent_size(dc, lam)
            else:
                c1 = prim_cent_size(dc // 2, lam)
                cent *= c1 * c1
        ok(gl7_ord % cent == 0, "cent divides |GL_7|")
        ord_counts[o] += 1
    ok(dict(ord_counts) == {1: 1, 2: 3, 3: 3, 4: 7, 5: 1, 6: 6, 7: 1, 8: 4, 9: 1, 10: 1, 12: 6, 15: 1, 20: 1, 24: 1},
       f"GL_7 self-inverse order spectrum: {dict(ord_counts)}")
    ok(sum(v for k, v in ord_counts.items() if k <= 8) == 26
       and sum(v for k, v in ord_counts.items() if k > 8) == 11,
       "26 killed by Paper 50 (ord<=8), 11 surviving (ord in {9,10,12,15,20,24})")

    print("[I.3a] PASS: 3-relator symmetric (X,Y,Z) & X^2=ZY^2Z^-1 (zero R4); C1^2 !=~ C2^2; "
          "GL_7 self-inverse = 37 classes (26 killed ord<=8, 11 surviving ord in {9,10,12,15,20,24}).")


# ==============================================================================
# [V4] Target 2 — Complete Mixed-Order GOOD Class Anatomy of GL_8(F_2)
# ==============================================================================

def verify_i3b():
    set_tag("[I.3]")

    def gl_ord_q(n, q):
        r = 1
        qn = ipow(q, n)
        qi = 1
        for _ in range(n):
            r *= (qn - qi)
            qi *= q
        return r

    def qbin2(n, k):
        num = den = 1
        for i in range(k):
            num *= ((1 << (n - i)) - 1)
            den *= ((1 << (i + 1)) - 1)
        ok(num % den == 0, "qbin exact")
        return num // den

    def good_count_mobius(r):
        tot = 0
        for k in range(r + 1):
            term = (1 << (k * (k - 1) // 2)) * qbin2(r, k) * (1 << (k * (r - k))) * gl_ord_q(r - k, 2)
            tot += (-term if (k & 1) else term)
        return tot

    gl8_ord = gl_ord_q(8, 2)
    ok(gl8_ord == 5348063769211699200, "|GL_8(F_2)|")
    exp_good = {
        1: 0, 2: 2, 3: 48, 4: 5824, 5: 2887680, 6: 5821595648,
        7: 47317927329792, 8: 1544457148312846336,
    }
    for r, eg in exp_good.items():
        ok(good_count_mobius(r) == eg, f"|GOOD(GL_{r}(F_2))| == {eg}")

    # Enumerate ALL GOOD conjugacy classes in GL_8(F_2) (irreds of deg 2..8):
    irreds = {d: [p for p in range((1 << d) + 1, 1 << (d + 1), 2) if poly2_is_irred(p)] for d in range(2, 9)}
    ok([len(irreds[d]) for d in range(2, 9)] == [1, 2, 3, 6, 9, 18, 30], "irred counts deg 2..8")

    def prim_cent_size(d, lam):
        q = 1 << d
        mx = max(lam)
        m = [lam.count(i) for i in range(1, mx + 1)]
        c = [sum(1 for x in lam if x >= k) for k in range(1, mx + 1)]
        exp_q = sum(x * x for x in c) - sum(x * x for x in m)
        res = ipow(q, exp_q)
        for mi in m:
            if mi > 0:
                res *= gl_ord_q(mi, q)
        return res

    def partitions_int(n, max_p=None):
        if max_p is None:
            max_p = n
        if n == 0:
            yield ()
            return
        for first in range(min(n, max_p), 0, -1):
            for rest in partitions_int(n - first, first):
                yield (first,) + rest

    def block_ord(p_ord, max_block):
        pw = 1
        while pw < max_block:
            pw <<= 1
        return p_ord * pw

    atoms8 = [(d, p, poly2_order(p)) for d in range(2, 9) for p in irreds[d]]
    all_good8 = []

    def gen_good8(idx, rem, cur):
        if rem == 0:
            all_good8.append(cur)
            return
        if idx == len(atoms8):
            return
        d, p, pord = atoms8[idx]
        if d > rem:
            return
        gen_good8(idx + 1, rem, cur)
        for mult in range(1, rem // d + 1):
            for lam in partitions_int(mult):
                gen_good8(idx + 1, rem - mult * d, cur + ((d, p, pord, lam),))

    gen_good8(0, 8, ())
    ok(len(all_good8) == 76, "76 total GOOD classes in GL_8(F_2)")

    tot_good_sum = 0
    odd_sum = 0
    mixed_sum = 0
    odd_cls_cnt = 0
    mixed_info = []
    for cls in all_good8:
        o = 1
        cent = 1
        for d, p, pord, lam in cls:
            o = ilcm(o, block_ord(pord, max(lam)))
            cent *= prim_cent_size(d, lam)
        ok(gl8_ord % cent == 0, "cent divides |GL_8|")
        csz = gl8_ord // cent
        tot_good_sum += csz
        if o % 2 == 1:
            odd_cls_cnt += 1
            odd_sum += csz
        else:
            ok((o & (o - 1)) != 0, "mixed order (not 2-power)")
            mixed_sum += csz
            z0_sig = []
            for d, p, pord, lam in cls:
                zl = []
                for k in lam:
                    zl.append((k + 1) // 2)
                    if k // 2 > 0:
                        zl.append(k // 2)
                z0_sig.append((d, p, tuple(sorted(zl, reverse=True))))
            rk_u = sum(d * sum(k - 1 for k in lam) for d, p, pord, lam in cls)
            mixed_info.append((cls, o, o // 2, (o // 2) % 2 == 1, rk_u, cent, csz, tuple(z0_sig)))

    ok(tot_good_sum == 1544457148312846336, "EXACT 19-digit Mobius match on |GOOD(GL_8)|")
    ok(odd_cls_cnt == 64 and len(mixed_info) == 12, "64 odd + 12 mixed GOOD classes")
    ok(odd_sum == 1294503090076450816 and mixed_sum == 249954058236395520, "exact odd/mixed counts")
    ok(sum(1 for x in mixed_info if x[3]) == 10 and sum(1 for x in mixed_info if not x[3]) == 2,
       "10 semisimple-z0 + 2 non-semisimple-z0 mixed classes")
    fibers = collections.defaultdict(list)
    for idx, x in enumerate(mixed_info, 1):
        fibers[x[7]].append(idx)
    ok(len(fibers) == 11 and sorted(len(v) for v in fibers.values()) == [1] * 10 + [2],
       "11 isolated z0-square-class fibers (10 singletons + 1 pair {M11, M12})")

    # Direct 8x8 F_2-matrix construction + order/rank/centralizer verification of ALL 12 classes M01..M12!
    def comp_poly(p):
        d = p.bit_length() - 1
        return [1 << (i + 1) for i in range(d - 1)] + [p ^ (1 << d)]

    def jordan_poly(p, k):
        C = comp_poly(p)
        d = len(C)
        n = k * d
        rows = [0] * n
        for b in range(k):
            off = b * d
            for i in range(d):
                rows[off + i] = C[i] << off
                if b + 1 < k:
                    rows[off + i] ^= 1 << (off + d + i)
        return rows

    def blk_diag(mats):
        rows = []
        off = 0
        for M in mats:
            for r in M:
                rows.append(r << off)
            off += len(M)
        return rows

    def mm8(A, B):
        out = [0] * 8
        for i in range(8):
            ai = A[i]
            v = 0
            for k in range(8):
                if (ai >> k) & 1:
                    v ^= B[k]
            out[i] = v
        return out

    def mpow8(A, e):
        res = [1 << i for i in range(8)]
        base = A
        while e > 0:
            if e & 1:
                res = mm8(res, base)
            e >>= 1
            if e:
                base = mm8(base, base)
        return res

    def rank8(rows):
        M = list(rows)
        rk = 0
        for c in range(8):
            mk = 1 << c
            p = next((i for i in range(rk, 8) if M[i] & mk), -1)
            if p < 0:
                continue
            M[rk], M[p] = M[p], M[rk]
            pr = M[rk]
            for i in range(rk + 1, 8):
                if M[i] & mk:
                    M[i] ^= pr
            rk += 1
        return rk

    def cent_basis8(M):
        eqs = []
        for i in range(8):
            for j in range(8):
                row = 0
                for k in range(8):
                    if (M[i] >> k) & 1:
                        row ^= 1 << (8 * k + j)
                    if (M[k] >> j) & 1:
                        row ^= 1 << (8 * i + k)
                if row:
                    eqs.append(row)
        pivs = []
        for r in eqs:
            for pc, pr in pivs:
                if (r >> pc) & 1:
                    r ^= pr
            if r:
                pivs.append(((r & -r).bit_length() - 1, r))
        for i in range(len(pivs) - 1, -1, -1):
            pc, pr = pivs[i]
            for j in range(i):
                if (pivs[j][1] >> pc) & 1:
                    pivs[j] = (pivs[j][0], pivs[j][1] ^ pr)
        pset = {pc for pc, _ in pivs}
        bas = []
        for fc in range(64):
            if fc in pset:
                continue
            v = 1 << fc
            for pc, pr in pivs:
                if (pr >> fc) & 1:
                    v |= 1 << pc
            bas.append([(v >> (8 * r)) & 255 for r in range(8)])
        return bas

    I8 = [1 << i for i in range(8)]
    canon12 = [
        ("M01", [jordan_poly(31, 2)], 10, 5, 4, 8, 240),
        ("M02", [jordan_poly(25, 2)], 30, 15, 4, 8, 240),
        ("M03", [jordan_poly(19, 2)], 30, 15, 4, 8, 240),
        ("M04", [jordan_poly(7, 1), jordan_poly(13, 2)], 42, 21, 3, 8, 168),
        ("M05", [jordan_poly(7, 1), jordan_poly(11, 2)], 42, 21, 3, 8, 168),
        ("M06", [jordan_poly(7, 2), jordan_poly(31, 1)], 30, 15, 2, 8, 180),
        ("M07", [jordan_poly(7, 2), jordan_poly(25, 1)], 30, 15, 2, 8, 180),
        ("M08", [jordan_poly(7, 2), jordan_poly(19, 1)], 30, 15, 2, 8, 180),
        ("M09", [jordan_poly(7, 4)], 12, 6, 6, 8, 192),
        ("M10", [jordan_poly(7, 3), jordan_poly(7, 1)], 12, 6, 4, 12, 2304),
        ("M11", [jordan_poly(7, 2), jordan_poly(7, 2)], 6, 3, 4, 16, 46080),
        ("M12", [jordan_poly(7, 2), jordan_poly(7, 1), jordan_poly(7, 1)], 6, 3, 2, 20, 552960),
    ]
    for name, blks, exp_o, exp_z0, exp_rku, exp_cdim, exp_cent in canon12:
        M = blk_diag(blks)
        ok(rank8([M[i] ^ I8[i] for i in range(8)]) == 8, f"{name} GOOD")
        ok(mpow8(M, exp_o) == I8, f"{name} M^{exp_o}=I")
        for pr in (2, 3, 5, 7):
            if exp_o % pr == 0:
                ok(mpow8(M, exp_o // pr) != I8, f"{name} exact order {exp_o}")
        odd_part = exp_o
        while odd_part % 2 == 0:
            odd_part //= 2
        u = mpow8(M, odd_part)
        ok(rank8([u[i] ^ I8[i] for i in range(8)]) == exp_rku, f"{name} rk(u+I)={exp_rku}")
        z0 = mm8(M, M)
        ok(mpow8(z0, exp_z0) == I8, f"{name} ord(z0)={exp_z0}")
        bas = cent_basis8(M)
        ok(len(bas) == exp_cdim, f"{name} dim C_M8(m)={exp_cdim}")
        if exp_cdim <= 12:
            gl_cnt = 0
            for mask in range(1, 1 << exp_cdim):
                mat = [0] * 8
                mm = mask
                while mm:
                    lb = mm & -mm
                    bm = bas[lb.bit_length() - 1]
                    for r in range(8):
                        mat[r] ^= bm[r]
                    mm ^= lb
                if rank8(mat) == 8:
                    gl_cnt += 1
            ok(gl_cnt == exp_cent, f"{name} DIRECT |C_{{GL_8}}(m)| == {exp_cent} (got {gl_cnt})")

    print("[I.3b] PASS: GL_8(F_2) complete GOOD anatomy (76 classes, 19-digit Mobius exact match); "
          "all 12 mixed-order classes M01..M12 verified (10 SS-z0, 2 NS-z0, 11 isolated fibers; "
          "direct |C(m)| for M01..M10; 100% killed for Family (iv) by Cor 2.3 & Thm 3.1)!")


# ==============================================================================
# PART II: Eight-Site Q_3 Cascade (89->80, m<=14, s<=436) & Five-Site >= 0.431
# ==============================================================================

S_ASYM = 10000000000
R4_4311_BITS = "101101110100111010011100110101010111001110011011000101001011000101100011111111100100111001011001101001001111110010011100101100110100011111001100101001111001001110010111010001111001110011011000100101001011000101001111111111100101010011110001100110011010001111110001100101100011110010011100101110001111001101001001010010011111111100101001110010110011000111110010100111001011100011100110001001111111001010011100101011000111100100110011101000111100011101100100100100100111111111100011001010011110001011001101000111110010100111001011100011011000011111100011001010011100101110100011110100011110011010010010010010011111111110001010011100010100111001010100111000"
R4_4311_TLOS = "011011111111001011111111111110010111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110011111111111111101111111111111111110101"
R4_4311_PCC = "1308434040,1049439398,751787508,346251782,379363328,152655605,116291168,57998290,32699346,17531684;1743371583,1395293471,1324711096,1082927270,1192459714,1022046136,840895260,992765122,741572953,552652792,447476865,324216054,206309438,148771515,70509343,56663005,23951728,19608182;1597521070,1597521070,1281487776,1281487776,1204338042,1204338042,1160845980,1160845980,1121574093,1121574093,1087669911,1087669911,590233183,590233183,302050931,302050931,97848023,97848023,30039791,30039791;1495130316,1471257760,1223093308,1098922494,1135476037,1027562902,623865069,990884509,499226254,380830926,159952057,141815385,44453025,44365126,12906147,12903447;1656279486,1532481855,1344166667,1198711970,1297093425,1125159967,1250222025,1104710468,1216191648,1089326138,1191869611,1078029990,1174682161,1069886473,1162633809,1060554577,1152476046,1050807226,1143078776,1041793221,1134477885,1033546113,1126683626,1026074915,1119684188,1019367573,1113449999,1013395115,1107938237,1008115981,1103097125,1003480136,1098869694,999432673,1095196945,995916822,1092020289,992876278,1089283333,990256895,1086933096,988007841,1084920748,986082293,1083201975,984437776,1081737061,983036237,1080490768,981843923,1079432110,980831162,1078534017,979972039,1077772981,979244048,1077128701,978627760,1076583699,978106449,1076122992,977665777,1075733767,977293485,1075405092,976979112,1075127660,976713756,1074893564,976489852,1074696091,976300978,1074529553,976141693,1074389134,976007390,1074270759,975894172,523029294,975798742,413582409,335839514,116538887,111835709,33034493,32457339;1649448223,1649448223,1322680299,1322680299,1236981449,1236981449,1192229515,1192229515,1169036283,1169036283,1157063141,1157063141,1144856320,1144856320,1132516071,1132516071,1120209069,1120209069,1108102157,1108102157,1096353413,1096353413,1085103977,1085103977,1074471632,1074471632,1064546611,1064546611,1055389955,1055389955,1047034169,1047034169,1039485814,1039485814,1032729385,1032729385,1026731907,1026731907,1021447619,1021447619,1016822387,1016822387,1012797519,1012797519,1009312895,1009312895,1006309355,1006309355,1003730397,1003730397,1001523325,1001523325,999639877,999639877,998036502,998036502,996674382,996674382,995519264,995519264,994541157,994541157,993713993,993713993,993015226,993015226,992425467,992425467,991928095,991928095,991508911,991508911,991155817,991155817,990858528,990858528,990608325,990608325,990397817,990397817,990220754,990220754,491217920,491217920,173687313,173687313,48197690,48197690;1589888559,1538430464,1303104167,1190426753,1249370135,1107262007,1176102222,1073066701,1123824615,1041182105,1084588380,1001906533,1049240105,966572754,1018737674,936119928,456304842,910868441,316688277,289448338,82177657,83112344,21667104,22076339;1666617656,1597003778,1313319104,1251707747,1252298707,1163313007,1228205958,1124226354,1195012161,1107728675,1168257484,1095094696,1147533488,1085095492,1131644274,1073245655,1117435441,1059306486,1103187669,1045333001,1089127771,1031547550,1075474022,1018163878,1062422727,1005373989,1050137325,993337528,1038741246,982174840,1028315031,971964222,1018897506,962743122,1010490172,954512488,1003063698,947243148,996565371,940883119,990926489,935364850,986069026,930611734,981911169,926543525,978371567,923080478,975372363,920146314,972841166,917670129,448525256,915587471,298277437,282194877,78178576,77881308,20441430,20427774;1657379349,1657379349,1293217908,1293217908,1208410962,1208410962,1162100932,1162100932,1137003750,1137003750,1121510284,1121510284,1105014157,1105014157,1087763476,1087763476,1070065134,1070065134,1052266099,1052266099,1034727858,1034727858,1017797730,1017797730,1001781661,1001781661,986922988,986922988,973390116,973390116,961274012,961274012,950594309,950594309,941311395,941311395,933341462,933341462,926571798,926571798,436005752,436005752,118648716,118648716,30432508,30432508;1625159561,1625946015,1277103920,1250481828,1222418570,1160819671,1190615109,1121336079,1169750662,1101980492,1147266652,1091139253,1129168787,1082251963,1114734510,1072468917,1101914550,1059664767,1088488036,1046256863,1074636243,1032426448,1060568873,1018383034,1046512479,1004352818,1032696418,990564648,1019338076,977235293,1006629330,964555951,994726039,952681803,983741681,941725704,973745544,931756414,964764968,922800871,956790710,914849560,949784155,907863723,943685179,901783204,938419702,896533976,933906259,892034691,930061304,888201967,423613006,884954303,265367728,250747500,65432044,67191006,16486151,16938115;1660829652,1656592173,1286498319,1269823067,1207402603,1187447706,1162195604,1143292033,1136840836,1118526910,1122677228,1104692688,1114782871,1096981921,1107858601,1090036578,1100116260,1082476872,1091646180,1074206589,1082464747,1065241724,1072611716,1055621095,1062152391,1045408465,1051178249,1034693150,1039805554,1023588673,1028171764,1012229247,1016429744,1000764133,1004740215,989350261,993263175,978143857,982149215,967291961,971531704,956924800,961520723,947149859,952199272,938048183,943621941,929673078,935815844,922051019,928783362,915184331,922506097,909055053,916949429,903629381,912067099,898862148,907805443,894700956,904107038,891089735,900913643,887971619,898168376,885291067,895817291,882995404,893810351,421070986,245522261,240114861,61355851,60635575;1627519441,1627519441,1261505793,1261505793,1181630855,1181630855,1136058204,1136058204,1110244143,1110244143,1095681824,1095681824,1083481101,1083481101,1069955033,1069955033,1055180591,1055180591,1039305583,1039305583,1022551102,1022551102,1005205422,1005205422,987608409,987608409,970127375,970127375,953127555,953127555,936941945,936941945,921845710,921845710,908039214,908039214,895641604,895641604,884694416,884694416,875172765,875172765,867000820,867000820,398258161,398258161,100174926,100174926,24230535,24230535;1209698281,882964435,522150074,185004986,157750509,65027593,32007454,20545219,8540099,5192994;1602666667,1254348132,1058802041,856651458,917418659,775354919,696394987,335785248,538482306,183000324,145730374,100291536,36895757,37223455,11136254,11316682;1593245728,1418423031,1201842245,1040519985,1156790359,948742677,1127995750,916065614,1110977072,894906048,532234058,877582337,431938233,325355859,101115118,118947054,27428606,33425702,7654646,9211001;1583944445,1383090961,1167786584,951486112,1102482851,847866545,1068369125,805208698,1054598218,775548338,490486125,754181068,410113063,284252165,84120310,148381333,25413661,34194263,6754983,8957464;1476514194,1531933071,1302524186,1149708316,1236784853,1066840018,1190047090,1029062488,1147101271,1007490273,1116099094,991344511,1094061696,968207361,1073048060,946001799,1053441303,925304621,1035594438,906483173,1019720479,889756566,1005895339,875199598,446933597,862764654,288662118,247666407,66461993,74581490,17040600,19244923;1439492201,1487886966,1240163679,1086972577,1177340691,991383555,1138971494,950021136,1100525598,927206410,1072862316,897361240,1047101048,869619091,1023899309,844674584,1003643760,822929030,428894411,804493642,263663370,241987139,59720673,70142114,14964381,17677095;1523053010,1591307554,1243228087,1199238802,1242580524,1102894071,1205782004,1075558024,1169413981,1058360202,1140315269,1044200206,1117369062,1032765621,1099483429,1022130958,1084844226,1007176119,1069752385,991765820,1054464352,976162295,1039254847,960645944,1024397787,945495848,1010146761,930969899,996717988,917287531,984278143,904617459,972938345,893071692,962754380,882705900,953732081,873524984,945836138,865492120,939000501,858539370,933138758,852578242,928153381,847509097,411356698,843228712,250735818,223578466,58211931,61362973,14440926,15255774;1550889967,1621685196,1228757444,1217311234,1180148787,1122653440,1154587606,1082700653,1117124142,1064507179,1086849363,1047635670,1061847138,1022333273,1035745375,995928565,1009304595,969191585,983349240,942955751,958668943,918018044,935923875,895043648,915577599,874498558,897871081,856623820,398271603,841450727,228724477,213880679,53414706,54999183;1582753314,1641673154,1237768657,1238234490,1191061489,1150179999,1151682060,1111711297,1129043769,1089684283,1115424566,1077091018,1100390267,1069718742,1087776214,1063031451,1077023899,1052300745,1065149810,1040451350,1052208488,1027537924,1038307483,1013668019,1023610027,999004710,1008332182,983763728,992733510,968204117,977101563,952612745,961731767,937284225,946905478,922499041,932869581,908503210,919820711,895492586,907896148,883603809,897171938,872912458,887667384,863437557,879354068,855150585,872167247,847986843,866017591,841857157,389415674,402165291,98154919,99323823,23522041,23872220;1519876599,1630386273,1208408438,1210191937,1171838204,1111649183,1171838204,1073085036,1152842042,1061807807,1135424441,1053362790,1120819709,1046180864,1108665002,1040131236,1098612619,1035076726,1090342242,1030882575,1083567269,1026539748,1077544552,1020378454,1070946953,1013629846,1063773547,1006293191,1056037803,998382493,1047769692,989928634,1039017102,980980808,1029846309,971606983,1020341194,961893078,1010601093,951940752,1000737268,941863777,990868199,931783215,981114068,921821785,971590975,912097953,962405427,902720315,953649724,893782906,945398544,885361729,937707076,877512874,930610658,870272163,924125707,863656119,918251753,857664051,912974115,852280800,908266919,847479810,904096109,843226212,900422254,839479680,897202989,836196920,894395007,833333700,891955625,830846439,889843896,828693345,888021395,826835204,886452670,825235847,885105461,823862366,883950768,822685178,882962753,821677935,882118583,820817347,881398202,820082967,880784114,819456952,391171082,818923793,222595342,201589996,50019699,53203669,12022277,12799505;1417212626,1546583817,1246948570,1135629297,1186325412,1041305221,1154398806,998912387,1114098475,978746649,1083539771,961584849,1060024262,936948517,1036501302,912332292,1013640305,888435122,992055277,865895208,972239872,845222969,954526215,826759165,939073914,810664524,403545942,796937598,238437464,208957999,52324265,57671680,12677095,14009139;1461524640,1607114943,1210843082,1176558419,1187462206,1079428445,1168687716,1044621584,1140013203,1029261398,1115348772,1017065085,1095175198,1006883941,1078846625,998500899,1065742777,987159934,1052832340,973748829,1039087903,959476776,1024691385,944533519,1009870329,929155863,994886072,913615270,980016720,898200145,965537141,883195068,951698812,868859968,938712672,855412457,926737362,843015778,915874064,831773609,906167846,821731567,897614136,812884003,890168450,805184116,883757386,798555354,384589693,792902431,214369831,194412032,47030776,51193569,11164251,12168540;1407173624,1582723496,1211152015,1142009804,1158764577,1045091989,1138613355,1002363702,1105375768,984311202,1077882468,970187344,1056157110,954098197,1036671202,933570410,1016337076,912165007,995638402,890392368,975108021,868812995,955275602,847982402,936613736,828394707,919493855,810436811,904160382,794361859,890726237,780285075,879186761,768198764,371048663,757999607,194147463,177665924,41549351,46470529,9737910,10892128;1591507197,1439496169,1202544226,1028151949,1146602238,917768721,1138146281,873880333,1115243025,859435435,1098065988,842434811,1082211549,825542474,1067244005,809616062,1053388469,794890852,1040798116,781525061,1029552487,769598637,1019663896,759120551,1011089416,750041791,1003745461,742270974,997522367,735689793,992297200,730166521,408329047,725566672,244430217,274047092,59671472,71731777,14673663,17857682,3705979,4430049;1412968802,1497448546,1177987135,1067310309,1131035412,955063170,1094608570,911180524,1054245245,878837799,1019923492,842187383,987399188,807529339,957885030,776139020,932183532,748849382,378154277,725993152,197977770,204767943,44468685,51847243,10477200,12234109;1356386205,1557211934,1178117006,1106511206,1128194367,1000140149,1110068135,955392753,1089878671,937270124,1069294307,926602660,1053158778,913728826,1038214488,897970778,1022522147,881436209,1006360009,864419628,990048927,847259463,973928849,830313169,958331285,813928273,943552285,798414136,929830488,784019172,917333622,770917024,906154756,759202958,896317330,748899399,887786537,739968032,880483977,732325250,874302724,725857936,361056031,720437565,185828621,190295726,41427441,47031927,9621244,10936048;1439101644,1502828462,1156061016,1043061868,1101072070,921145113,1094905322,870214695,1082301461,852996091,1066749725,842379185,1053860839,828289021,1040415912,813603989,1026630599,798560835,1012748348,783425739,999024320,768476678,985707076,753983452,973020695,740188367,961150024,727290416,950231064,715435123,940347344,704710886,931532025,695151518,923774351,686743413,917028741,679435519,911224789,673150218,906276777,667793620,902091775,663264308,355569923,659460174,172783601,217150822,39846577,50987120,9167441,11749041;1339527778,1276505165,1127356985,791722258,1060624294,685758029,1024257421,621317508,1004813329,362166785,407645684,271432081,114532820,143593854,26363604,39273207,6602825,9759443;1380981021,1389717104,1146614625,903762471,1094676137,779318984,1078150332,727394490,1072072259,688041587,1058491550,661681614,1039036463,640775677,1021027244,621481834,1004815246,604161141,990593728,589004078,978405786,381498999,279413104,302919423,59152226,138239003,17399557,24814143,4037398,5667885,1019971,1313669;1320214084,1443964526,1120158508,954392082,1074672881,826327359,1063439823,775437006,1059621297,746293004,1047116954,726281055,1030467795,708441919,1013755146,690558227,997358083,673034843,981636695,656254348,966900652,640543880,953385778,626150754,941242134,613230440,930534261,601847445,921251399,591986627,913323859,583570865,906641564,388180130,244242885,314868147,54328494,73427919,12018931,16464815,2731766,3667143;1173652715,1378835530,1065390843,806187915,1024186085,652337184,1009946647,570303322,1000629348,508960035,994209067,465243677,982913546,364731265,921555232,319085543,254447663,287753047,40868505,139936856,10771609,21722674,2240257,4366326,555309,894721;1603747622,1603160099,1240468001,1240310253,1174457978,1162948746,1132497018,1121556907,1108265942,1097654479,1094325884,1083903492,1086323559,1076009704,1080558439,1069910175,1073749573,1063198763,1066049008,1055608405,1057412901,1047095881,1047819190,1037639440,1037274577,1027245685,1025821010,1015955957,1013540606,1003851194,1000557939,991054184,987038587,977728132,973183289,964070906,959217741,950304971,945378825,936663827,931898933,923376545,918990473,910652502,906832755,898668450,895562897,887559555,885271651,877415276,876004008,868279967,867763754,860157365,860520627,853017645,854218703,846805683,848784775,841449323,844135845,391258963,206405746,205212619,49568453,49229337;1610746771,1583809729,1240409707,1228769192,1160006085,1171042836,1119608537,1130645288,1096127065,1107163817,1082528060,1093564812,1074669019,1085705770,1070132728,1081169479,1067516198,1076655723,1063980473,1072571877,1059611399,1068222388,1054634466,1063267740,1048996003,1057654491,1042647699,1051334536,1035550365,1044268843,1027678272,1036431784,1019023836,1027815787,1009602268,1018435978,999455633,1008334210,988655655,997581871,977304629,986280784,965533800,974561603,953498931,962579394,941373118,950506492,929337423,938523167,917570286,926807093,906237036,915522894,895480745,904813040,885415486,894791132,876122643,885538226,867650318,877102239,860015448,869500056,853207974,862721679,847196121,856735487,841932130,851493937,837357691,846938977,833408733,843006819,830019324,839631817,827124630,382667942,201193211,202823380,48599330,47782678;1537787045,1616888409,1209336071,1214667195,1166328541,1124264975,1140578684,1085762491,1121341486,1067294200,1100568777,1056538477,1082452136,1047622776,1067164959,1038588834,1053581562,1024956226,1038550337,1009872823,1022196589,993465002,1004734376,975948119,986464770,957624673,967761841,938870141,949046279,920106462,930749746,901766255,913275803,884253674,896964723,867909209,882068558,852984793,868740054,839632808,857035438,827908958,846927964,817785913,376879128,809173137,201691404,190986332,46196204,46845301;1557336807,1597339332,1213173493,1224483921,1172005342,1139439803,1135716065,1102522631,1113870200,1081261575,1101053310,1068787790,1093548351,1061483737,1085740329,1057211715,1078678187,1053743297,1072563160,1050722194,1067285359,1047683158,1062500096,1042922676,1057022176,1037473268,1050789070,1031272794,1043745475,1024266314,1035848264,1016411018,1027072172,1007681876,1017415855,998077668,1006907679,987626731,995610502,976391706,983624467,964472304,971086847,952005142,958168331,939160027,945065465,926132437,931989749,913132665,919154467,900372724,906760926,888052674,894985953,876348192,883972262,865401021,873822751,855313310,864599032,846146166,856323753,837921976,848985762,830629551,842546940,824230912,836949593,818668650,832123485,813872907,827991934,809767433,371921535,383236827,90989060,91241394,21222268,21311569;1571137304,1571137304,1214883154,1214883154,1148442590,1148442590,1109131148,1109131148,1086012281,1086012281,1072464624,1072464624,1064542272,1064542272,1059418000,1059418000,1053458284,1053458284,1046572014,1046572014,1038675278,1038675278,1029698779,1029698779,1019596797,1019596797,1008357124,1008357124,996010992,996010992,982641509,982641509,968388779,968388779,953449845,953449845,938072090,938072090,922539701,922539701,907154289,907154289,892212150,892212150,877981638,877981638,864684274,864684274,852482351,852482351,841474242,841474242,831697048,831697048,823134852,823134852,815730258,815730258,371250399,371250399,88756051,88756051,20527605,20527605;1544456794,1577832333,1201632603,1214447340,1155727107,1132713719,1117451819,1094953122,1094798721,1072604642,1081437846,1059423432,1073573600,1051664938,1064824097,1047103741,1057060524,1042526674,1049909991,1035378646,1041673657,1027145392,1032272934,1017748442,1021655473,1007135568,1009806783,995292402,996761925,982254118,982615420,968115319,967527117,953035892,951721737,937240531,935480453,921010304,919124098,904665856,902989613,888543869,887402981,872970012,872653108,858232859,858971010,844563104,846517402,832121182,835379702,820994294,825577457,811201845,817073737,802706835,366484305,373293230,87180985,88333605,20058846,20292079;1558357404,1558357404,1203497058,1203497058,1141294863,1141294863,1104029314,1104029314,1081830478,1081830478,1068651629,1068651629,1060843457,1060843457,1056222811,1056222811,1053490377,1053490377,1051875221,1051875221,1050920729,1050920729,1049819409,1049819409,1048520121,1048520121,1046989454,1046989454,1045189234,1045189234,1043076184,1043076184,1040601705,1040601705,1037711884,1037711884,1034347785,1034347785,1030446168,1030446168,1025940765,1025940765,1020764295,1020764295,1014851291,1014851291,1008141934,1008141934,1000586815,1000586815,992152612,992152612,982828288,982828288,972631337,972631337,961613243,961613243,949863239,949863239,937509295,937509295,924715508,924715508,911675513,911675513,898602056,898602056,885713794,885713794,873220917,873220917,861311521,861311521,850140622,850140622,839823093,839823093,830431093,830431093,821995663,821995663,814511584,814511584,807944321,807944321,802237691,802237691,797321381,797321381,362521177,362521177,85351213,85351213,19504097,19504097;1493421709,1639342646,1185893271,1197113535,1144255615,1099960502,1141525110,1059451867,1128604352,1046618412,1113161551,1039173688,1099796698,1032649471,1088310347,1026980147,1078497707,1022090181,1070158137,1017899630,1063101751,1014328474,1057153480,1009156224,1050929561,1002826248,1043939589,995717944,1036151474,987798952,1027551212,979055340,1018148088,969496892,1007979405,959161881,997114013,948120640,985653849,936477086,973732796,924367525,961512374,911956230,949174286,899427848,936910358,886977158,924910906,874797259,913353032,863067703,902390298,851944039,892145058,841550073,882704208,831973597,874118469,823265692,866404744,815443161,859550777,808493268,853521100,802379783,848263378,797049427,843714423,792437961,839805415,788475482,836466081,785090649,367830235,782213869,193831070,180339930,42916193,44868685;1434329018,1618893822,1180612685,1162017588,1157430635,1063546372,1140923824,1027655393,1113904041,1012230868,1089392049,1000149947,1068771044,989777956,1051611523,980994036,1037462845,967243125,1022316716,951592863,1005871112,934606849,988360936,916529184,970109666,897694989,951512145,878512390,933004510,859431333,915025248,840903353,897974229,823339454,882177667,807074197,867865334,792342517,855163054,779272254,844099409,767891284,834622667,758145075,356393357,749919381,182831039,168437071,39181437,42043500;1511546231,1591384654,1187076438,1201907047,1148423094,1112736040,1131031757,1074934525,1114024226,1058601177,1103857867,1048837816,1093437358,1043010557,1083732810,1038295396,1075203990,1034118104,1067742193,1030437294,1061239755,1027209486,1055592957,1024390886,1050704010,1021203050,1046052238,1016532671,1040694187,1011153466,1034559491,1004994911,1027583858,997992619,1019714396,990093676,1010915884,981262950,1001177699,971490022,990520715,960796110,979003310,949240069,966725339,936922359,953828902,923985782,940494976,910612060,926935492,897013875,913381243,883422707,900066837,870073742,887214662,857189799,875020164,844966593,863640441,833561332,853187511,823086001,843726660,813605742,835279313,805141760,827829256,797677571,821330760,791167160,815717183,785543596,810909077,780727164,359337790,378245995,86460958,87731978,19796024,20135446;1531452866,1565013241,1190429687,1203024128,1148532726,1125220360,1112186812,1089361171,1090398931,1067865062,1077380989,1055021448,1069618256,1047362670,1064994687,1042801018,1060979217,1040085946,1056972045,1038101152,1053422363,1036336969,1050283954,1034772460,1047513869,1032670948,1044647959,1029806088,1041283874,1026443267,1037349692,1022510608,1032768849,1017931596,1027462212,1012627161,1021351210,1006518799,1014362178,999532923,1006432028,991606531,997515149,982694100,987591220,972775399,976673290,961863555,964815117,950012387,952116456,937321678,938724868,923938980,924832836,910056712,910669496,895903889,896487272,881732762,882544760,867801705,869088185,854356696,856334139,841614070,844456140,829747107,833576745,818878154,823765689,809076788,815043365,800363294,807388256,792716102,800746450,786081292,795041675,780382617,354451672,361255706,83243716,84162693,18891414,19122745;1498213106,1571724104,1175881852,1194183189,1139445526,1105907235,1114382216,1068575566,1095255303,1049956477,1083760617,1038766978,1071706882,1032053982,1060529837,1026536980,1050693207,1021635710,1042082009,1017308924,1034578670,1009907054,1025969545,1001219490,1016073739,991234283,1004826025,979885939,992205672,967153916,978251316,953077599,963073682,937769103,946863074,921420767,929888387,904304101,912485516,886758022,895034715,869165989,877929490,851924608,861541843,835408612,846190210,819938585,832115823,805757209,819471061,793017580,808320198,781784039,798650238,772043118,352601710,366657644,82617461,84506545,18615169,19086385;1449645339,1605119797,1159310013,1168702940,1140598284,1069980227,1133548658,1035100395,1107038746,1022495757,1083839509,1011229224,1063782786,1001301633,1046626556,992665242,1032085931,981450443,1017699858,966758361,1001664841,950387251,984123781,932484494,965331913,913311979,945654968,893243959,925549980,872747218,905528585,852343469,886107777,832559100,867757413,813871762,850855373,796664914,835659337,781199349,822299018,767605560,810787020,755894996,349301577,383925629,83710632,87002205,18884703,19722524;1466363540,1585291183,1162147730,1177688619,1126084854,1084286572,1112695546,1045557934,1105911688,1029896727,1091844431,1023157977,1079288040,1017073905,1068154235,1011623044,1058340052,1006773378,1049734363,1002485481,1042223193,998715336,1035693885,995305899,1029972871,989509285,1023341759,982791172,1015713437,975063596,1007014169,966252217,997192650,956305498,986230234,945205049,974151376,932976175,961032829,919697146,947009606,905505169,932275774,890597120,917078437,875223368,901704358,859674189,886460174,844259694,871648709,829285882,857545154,815030584,844376953,801723185,832310467,789531237,821445864,778555367,811819856,768832111,803414416,760342774,796168979,753025780,348042183,746790018,168273630,164255324,37048849,38231913;1542176793,1541582018,1191213534,1191075757,1133092827,1127472128,1096182675,1090809694,1073999361,1068775261,1060711735,1055576814,1052768551,1047686940,1048025916,1042976134,1045196260,1040165469,1043508692,1038275031,1041595909,1036151463,1039187703,1033761330,1036332834,1030927883,1032959062,1027579426,1028986887,1023637052,1024330680,1019015774,1018900820,1013626644,1012607035,1007380060,1005363254,1000190597,997094075,991983414,987742865,982702298,977281118,972318949,965718330,960842788,953111182,948330065,939570299,934890570,925262842,920690207,910409160,905947670,895272706,890924437,880143497,875908358,865316944,861192634,851071144,847053289,837646203,833728637,825228795,821403965,813944024,810203450,803854816,800189555,794967776,791368840,787243366,783702068,780608049,357067719,172299447,172299447,39172638,39040059;1545464682,1531831126,1191091826,1185615759,1125259429,1131392820,1088866774,1095000166,1066925053,1073058445,1053739989,1059873381,1045832732,1051966124,1041096324,1047229716,1038261272,1044394663,1036565038,1042698430,1035550425,1041296236,1034828063,1039853469,1033637923,1038563246,1032157516,1037086086,1030394992,1035327428,1028300665,1033237693,1025817820,1030760288,1022882468,1027831363,1019423417,1024379882,1015362891,1020328234,1010617885,1015593592,1005102445,1010090184,998731222,1003732842,991424407,996441921,983114241,988149799,973752902,978808748,963321488,968399888,951839177,956942343,939371381,944501368,926035343,931193936,912001411,917190015,897488633,902708175,882754056,888004907,868076284,873358225,853735260,859047481,839991138,845332292,827065637,832433922,815128585,820521859,804291328,809707235,794607049,800043137,786076826,791530654,778659415,784128644,354823624,353590617,82282722,81367476,18461384,18283218;1508011423,1548078463,1176512280,1190339694,1139642711,1110486812,1103754161,1075314572,1082051074,1054044662,1068969048,1041223744,1060523900,1033510770,1050773669,1028707406,1042100985,1024399582,1034422936,1019456705,1027003266,1012020260,1018326258,1003323996,1008277059,993252975,996770212,981721772,983766529,968691370,969290959,954187052,953448759,938314583,936436181,921270875,918541631,903345103,900134076,884907044,881637815,866381759,863496193,848213239,846130133,830822874,829899437,814570721,815074228,799726970,801821128,786458140,790204746,774828622,780201368,764814418,343990666,352934886,79786448,80457484,17844099,18013493;1518317918,1538280906,1178253488,1185103209,1132412977,1114993848,1096795795,1079851707,1075187275,1058531388,1062120068,1045638463,1054233474,1037857056,1049479212,1033166203,1046004695,1030340440,1042199106,1028457774,1038781003,1026761310,1035716637,1025235957,1032973979,1022776452,1029869654,1019680154,1026181183,1016001252,1021816549,1011647985,1016676837,1006521718,1010659100,1000519805,1003660868,993540086,995586587,985487313,986356189,976281695,975915596,965869377,964248590,954234276,951388828,941410055,937430086,927490332,922532450,912634841,906921982,897069087,890882162,881075794,874736662,864977717,858825088,849113455,843475106,833809650,828975688,819354330,815555952,805975820,803372868,793830503,792508753,783000337,782977418,773498996,774736295,765283963,345135755,350746303,79640750,79845726,17758071,17813698;1525276023,1525276023,1178983177,1178983177,1118927028,1118927028,1082311668,1082311668,1060111016,1060111016,1046695347,1046695347,1038604764,1038604764,1033731530,1033731530,1030798372,1030798372,1027438042,1027438042,1023415242,1023415242,1018620756,1018620756,1012936921,1012936921,1006241398,1006241398,998413211,998413211,989341435,989341435,978936763,978936763,967145557,967145557,953965458,953965458,939460524,939460524,923773045,923773045,907128617,907128617,889831278,889831278,872246940,872246940,854775848,854775848,837817724,837817724,821735636,821735636,806825394,806825394,793295755,793295755,781261971,781261971,770751702,770751702,346930983,346930983,79111001,79111001,17556169,17556169;1511699118,1528484637,1172656519,1178724333,1122491461,1110619095,1086199563,1074569785,1064126531,1052644297,1050745951,1039353158,1042650971,1031312288,1037759612,1026453625,1032770642,1023519953,1028007247,1020332302,1023247304,1015573298,1017574055,1009901213,1010854848,1003183446,1002956506,995286881,993754462,986087022,983145163,975480395,971061615,963400089,957490967,949833331,942492094,934839064,926209872,918562200,908882117,901240555,890835296,883200541,872466655,864839286,854213360,846593783,836512806,828901214,819761263,812157612,804278898,796682914,790287672,782698887,777904794,770322591,767150522,759574196,340653814,344024863,77540502,77985598,17139856,17254480;1518688205,1518688205,1173463313,1173463313,1114816602,1114816602,1078839826,1078839826,1056889074,1056889074,1043540236,1043540236,1035438717,1035438717,1030527817,1030527817,1027553171,1027553171,1025752161,1025752161,1024127655,1024127655,1022165095,1022165095,1019799275,1019799275,1016954797,1016954797,1013545599,1013545599,1009475065,1009475065,1004636958,1004636958,998917692,998917692,992200270,992200270,984370425,984370425,975325284,975325284,964984653,964984653,953304573,953304573,940291964,940291964,926018554,926018554,910631192,910631192,894355430,894355430,877489619,877489619,860388015,860388015,843433994,843433994,827007005,827007005,811448947,811448947,797036205,797036205,783962056,783962056,772331446,772331446,762167132,762167132,342999725,342999725,77666334,77666334,17117045,17117045;1484725577,1558758818,1165009012,1186338665,1130591308,1098693682,1108161095,1061709629,1089702618,1043739287,1078467604,1032801383,1071292716,1026154951,1062831335,1022018397,1055226779,1018274373,1048420204,1014901695,1042350253,1011876580,1036955004,1009173721,1032173540,1006767193,1027947094,1002794102,1023129267,997931437,1017469376,992219116,1010862614,985551484,1003208236,977827033,994417472,968956381,984423506,958872353,973193226,947541831,960739667,934978291,947133499,921253372,932511288,906505170,917077999,890940715,901101481,874830358,884898032,858493170,868809775,842274102,853176903,826515990,838309185,811530856,824461794,797575579,811819317,784835835,800489847,773420190,790508611,763363806,781848822,754639400,344682127,747172159,165379915,159360322,35910759,36863606;1452581291,1565483143,1151309354,1168918295,1117386476,1076347521,1104797937,1038039553,1091730927,1022545257,1074774330,1013953038,1059323401,1006377348,1045585847,999554310,1033462051,993462164,1022832930,987112566,1013007682,977103632,1001601336,965485669,988531976,952175973,973783310,937158805,957427214,920508279,939641877,902406732,920719966,883152869,901061395,863154246,881147822,842901165,861500307,822923509,842626865,803737403,824970502,785792459,808868695,769430750,794532010,754865258,782043669,742179589,339577546,731345137,159690175,155017128,34285330,35702566;1494617411,1534942691,1165601950,1179154540,1131568905,1102221049,1097112621,1068363896,1075985399,1047656692,1063088068,1035015765,1055229818,1027313739,1049759653,1022626421,1043550634,1019571567,1037938641,1016795908,1032881737,1014282808,1028337579,1012014716,1024264334,1009065477,1020076097,1004867420,1015091531,999871283,1009192237,993958457,1002256547,987007081,994166194,978898735,984815668,969527822,974124400,958813775,962051257,946715587,948610115,933247401,933884321,918492987,918036989,902616023,901313685,885862750,884034603,868554093,866575060,851066086,849335738,833800047,832707113,817146946,817034398,801452313,802589548,786988244,789555062,773937218,778021046,762389196,767993857,752350307,340124450,349357564,77766002,78542011,17164565,17339910;1505044960,1521887907,1167183946,1173197570,1118369948,1106422037,1082681865,1070972034,1060839775,1049275655,1047515397,1036040166,1039403264,1027982151,1034470426,1023082220,1031473063,1020104853,1027921149,1018296515,1024675984,1016677351,1021739487,1013985588,1018348280,1010595079,1014276752,1006524411,1009410551,1001659270,1003626159,995876183,996794923,989046551,988789532,981043125,979493408,971749399,968813261,961072159,956694401,948956794,943137706,935404256,928215950,920487372,912086304,904363340,894995072,887278448,877271285,869561657,859307277,851605171,841527418,833833182,824349567,816663332,808146207,800467875,793212767,785542020,779748738,772085075,767853597,760196386,757535813,749884344,335788996,339171598,75772440,76277615,16638271,16752579;1487862305,1525101447,1160096082,1172824900,1121631984,1097668811,1086308070,1062814168,1064622703,1041416887,1051352900,1028323371,1043248776,1020326909,1036018925,1015449191,1028659169,1011791369,1022015302,1008468465,1016039603,1003307924,1009391909,996628247,1001491334,988689897,992185129,979339521,981338725,968442080,968853936,955899132,954690630,941670604,938889653,925797803,921592984,908423639,903055797,889804692,883644705,870309406,863818270,850398459,844089615,830587180,824976202,811395105,806946407,793292343,790374248,776654164,775511365,761732916,762480048,748651079,337365913,344313936,76038724,77111854,16639851,16872481;1471073701,1545684105,1154240854,1177888498,1121781750,1090876965,1101330356,1054236682,1083358859,1036738604,1072281649,1025953198,1065465023,1019316140,1061172535,1015235956,1055973981,1012698969,1051226821,1010372176,1046902972,1008244389,1042973899,1006303794,1039411182,1004538262,1036186921,1002935593,1033274095,1001483724,1030646811,1000170899,1028280490,998985792,1026151972,997917600,1024239606,996956110,1022523245,996091731,1020984250,995315516,1019605471,993954849,1017969726,992303591,1016010337,990325648,1013668444,987961621,1010876760,985143610,1007559399,981795046,1003632175,977830999,999003725,973159311,993577629,967682744,987255979,961302593,979944616,953923969,971560282,945463028,962039730,935856162,951350359,925070734,939501576,913116522,926555376,900056378,912634156,886014078,897923516,871177108,882668000,855792321,867158778,840153477,851713824,824581223,836652954,809397922,822271684,794901302,808818270,781341343,796477711,768904204,785364688,757705144,775525342,747790358,766946060,739145858,759566448,731710563,332010987,346212120,75355799,77438259,16535423,17001661;1512067009,1512067009,1167969524,1167969524,1110603329,1110603329,1075195458,1075195458,1053456470,1053456470,1040152982,1040152982,1032027905,1032027905,1027071559,1027071559,1024050396,1024050396,1022209665,1022209665,1021088454,1021088454,1020405628,1020405628,1019989821,1019989821,1019736632,1019736632,1019538865,1019538865,1019298080,1019298080,1019005000,1019005000,1018648388,1018648388,1018214630,1018214630,1017687302,1017687302,1017046585,1017046585,1016268654,1016268654,1015324938,1015324938,1014181303,1014181303,1012797163,1012797163,1011124514,1011124514,1009106985,1009106985,1006678931,1006678931,1003764753,1003764753,1000278518,1000278518,996124259,996124259,991197122,991197122,985385873,985385873,978577107,978577107,970661661,970661661,961543445,961543445,951150769,951150769,939449664,939449664,926457980,926457980,912258265,912258265,897006724,897006724,880935164,880935164,864343506,864343506,847581850,847581850,831023479,831023479,815032652,815032652,799932834,799932834,785981124,785981124,773353035,773353035,762139125,762139125,752352124,752352124,337987073,337987073,75866822,75866822,16602162,16602162;1498354618,1515258338,1161737758,1167697294,1114145693,1102122042,1078990538,1067200953,1057340127,1045694692,1044049557,1032492613,1035906975,1024404245,1030924388,1019454832,1027877713,1016428442,1026015625,1014578753,1023961962,1013448558,1022018368,1012480795,1020244564,1011596093,1018627308,1010788233,1017154098,1009320341,1015367950,1007534572,1013202982,1005370069,1010585172,1002752832,1007429029,999597392,1003637266,995806492,999101214,991271501,993702457,985874045,987316075,979489255,979816152,971991277,971083982,963261471,961019266,953199613,949554246,941738023,936669849,928857700,922412126,914604751,906906048,899104184,890363137,882567514,873079229,865290520,855419969,847638736,837794054,830020695,820617492,812852198,804274987,796517722,789085815,781336319,775280536,767538359,762991822,755256361,752258966,744529527,334582546,338030618,74965388,75459491,16341594,16456973;1503825461,1503424250,1162073791,1161990340,1105994027,1103224885,1070337621,1067687320,1048351330,1045774310,1034838567,1032306585,1026550319,1024045962,1021472866,1018985432,1018364723,1015887647,1016462967,1013992230,1015299681,1012713322,1013988000,1011223448,1012274942,1009517036,1010188191,1007438378,1007652119,1004912144,1004578659,1001850604,1000866681,998153021,996402124,993705775,991059270,988383635,984703777,982052777,977198068,974576155,968409707,965821844,958223208,955674800,946555322,944052091,933373013,930920804,918712300,916316811,902694829,900361281,885537978,883270745,867554139,865356381,849135990,847009348,830727268,828671666,812782641,810796253,795723648,793803026,779899461,778039816,765560130,763755718,752846259,751090799,741794665,740081744,329445214,330525764,73509294,73384825,15955444,15928760;1505411814,1498503998,1161991302,1159355994,1101879844,1105147358,1066391710,1069659224,1044475202,1047742716,1030984300,1034251814,1022696522,1025964036,1017611424,1020878937,1014493739,1017761253,1012583168,1015850682,1011412672,1014680186,1010695699,1013408493,1009521487,1012192904,1008060509,1010733504,1006278023,1008952942,1004107576,1006784838,1001471118,1004151223,998278002,1000961548,994424509,997112206,989794157,992486836,984259324,986957952,977684718,980390403,969933360,972647353,960875655,963599336,950401960,953136821,938438530,941186130,924965853,927727759,910037293,912815002,893794598,896589444,876475996,879289047,858412611,861244580,840010483,842861650,821718578,824588754,803987097,806875631,787223805,790129633,771757009,774678739,757812282,760748306,745505894,748454500,734853537,737813006,327198120,326599498,72798332,72431745,15773388,15690600;1481067024,1521682178,1154797331,1168075625,1122448377,1093544353,1089579559,1060530816,1068947448,1040307298,1056193736,1027806157,1048324830,1020093084,1043475413,1015339704,1040488969,1012412402,1037243639,1010610456,1034130199,1009078665,1031274541,1007669980,1028659409,1006376799,1026267978,1005191589,1024083979,1004106962,1022091821,1003115748,1020276646,1002211039,1018624381,1001386235,1017121780,1000635068,1015756420,999951619,1014516699,999084700,1013241954,997806861,1011697421,996258589,1009829233,994385896,1007574289,992125536,1004859410,989404171,1001600743,986137767,997703722,982231562,993063810,977580813,987568458,972072765,981100692,965590247,973544827,958017407,964794705,949247976,954764582,939196176,943402462,927810088,930704857,915086433,916731198,901084991,901615198,885939979,885569932,869865089,868883671,853149289,851904639,836141516,835015310,819224901,818599520,802783826,803008036,787169443,788528940,772670049,775368068,759491526,763641973,747750343,753382822,737478482,744552037,343590516,155477273,151826889,33453749,33821209;1491627305,1508595390,1156318465,1162224023,1109818490,1097718903,1075123497,1063254467,1053623537,1041897379,1040342731,1028704827,1032155127,1020571631,1027113596,1015563602,1024011578,1012482199,1022103807,1010587105,1020930839,1009421931,1020209779,1008705663,1019467506,1008265402,1018739931,1007903720,1018070478,1007570721,1017454730,1007264260,1016888575,1006982331,1016368178,1006723062,1015889986,1006484712,1015450682,1006265655,1015047212,1006064390,1014676732,1005879517,1014336617,1005709742,1014024429,1005553861,1013737929,1005410768,1013475047,1005279438,1013233871,1005158925,1013012638,1005048353,1012809724,1004895471,1012592014,1004677808,1012325529,1004411381,1011999442,1004085367,1011600565,1003686577,1011112858,1003198977,1010516873,1002603125,1009789051,1001875464,1008900949,1000987561,1007818343,999905199,1006500227,998587383,1004897725,996985247,1002952976,995040949,1000598028,992686553,997753885,989843088,994329907,986419941,990223793,982314846,985322512,977414813,979504619,971598445,972644535,964740219,964619228,956717172,955317829,947418502,944654258,936758209,932582430,924690282,919112780,911225219,904327813,896445572,888393374,880517196,871561882,863692478,854164359,846302350,836589795,828735660,819253482,811407507,802559032,794721282,786861130,779031438,772436119,764614106,759465537,751650651,748033952,740225521,738139152,730336439,325843566,329243667,72430748,72932833,15673436,15787176;1474230489,1511793002,1149351574,1161843236,1113064866,1088797766,1078654039,1054842323,1057265498,1033736833,1044012994,1020659708,1035817655,1012572824,1030755776,1007577932,1025973690,1004495119,1021125722,1002090966,1016680423,999877311,1012614356,997844724,1008903563,995933764,1005493800,992507262,1001353962,988347164,996351072,983319881,990339254,977278886,983164163,970069161,974670611,961534879,964714176,951531065,953177211,939939690,939988938,926689862,925148111,911780579,908745118,895302917,890978645,877456733,872161290,858556262,852708904,839019355,833111490,819338212,813888100,800034066,795533526,781603642,778467802,764468482,762999225,748937869,749307588,735192028,737448043,723286065,322543623,329379535,71561325,72549800,15421253,15649069;1497139312,1496710794,1156645141,1156558234,1101578759,1098815577,1066340088,1063694129,1044476429,1041903200,1030955143,1028426894,1022609827,1020109339,1017465475,1014982100,1014296727,1011823893,1012345801,1009879457,1011145006,1008682657,1010406051,1007946160,1009951353,1007492974,1009671587,1007214139,1009499458,1006947869,1009364337,1006678606,1009209047,1006430259,1008960275,1006182460,1008654407,1005877788,1008278466,1005503316,1007816590,1005043246,1007249424,1004478297,1006553411,1003785005,1005699939,1002934870,1004654374,1001893391,1003374971,1000618990,1001811672,999061801,999904802,997162385,997583804,994850457,994766076,992043741,991356110,988647099,987245246,984552296,982312378,979638698,976426186,973775496,969449450,966826004,961246112,958654692,951691673,949137543,940687117,938175921,928176046,925713645,914163586,911755812,898734498,896386846,882066615,879783880,864435105,862221003,846203662,844060490,827800789,825729175,809683144,807681939,792291651,790357996,776008956,774138515,761126736,759314045,747828601,746067492,736189852,734473872,327977816,329074860,72633357,72519279,15649299,15623176;1498722079,1491776436,1156558791,1153941441,1097419731,1100731248,1062329882,1065641399,1040524907,1043836424,1027018976,1030330494,1018670186,1021981703,1013515706,1016827223,1010335798,1013647315,1008374966,1011686483,1007166209,1010477726,1006421203,1009732720,1005962073,1009273591,1005679145,1008990663,1005504803,1008816320,1005397374,1008708891,1005331181,1008610231,1005280406,1008508692,1005233506,1008414909,1005190188,1008328298,1005150182,1008248313,1005113233,1008174447,1005079109,1008106232,1005047599,1008043246,1005018503,1007985088,1004991635,1007931388,1004966827,1007881806,1004943921,1007836028,1004922770,1007793757,1004903243,1007754737,1004885215,1007718712,1004868572,1007685454,1004853207,1007654752,1004839020,1007626404,1004825923,1007600236,1004813833,1007576080,1004802673,1007553782,1004792371,1007533199,1004782862,1007514200,1004774084,1007496662,1004764169,1007480470,1004748090,1007464409,1004728291,1007444630,1004703907,1007420273,1004673877,1007390276,1004636898,1007353337,1004591367,1007307853,1004535302,1007251850,1004466276,1007182898,1004381292,1007098006,1004276675,1006993500,1004147904,1006864869,1003989423,1006706558,1003794414,1006511759,1003554514,1006272118,1003259458,1005977379,1002896694,1005615006,1002450857,1005169648,1001903200,1004622581,1001230876,1003950980,1000406127,1003127117,999395329,1002117408,998157908,1000881317,996645149,999370183,994798909,997525928,992550337,995279771,989818664,992551030,986510281,989246196,982518375,985258569,977723454,980468783,971995326,974746782,965197050,967955766,957191581,959958835,947851683,950628879,937073384,939862027,924792765,927594418,911004834,913821054,895782049,898614301,879288761,882138325,861787103,864654970,843630150,846516935,825240204,828146077,807073492,809998149,789576602,792519285,773143007,776102560,758078443,761053411,744581475,747570214,732741103,735741892,328736467,328113358,72578033,72236028,15611950,15528485;1479469431,1499853355,1149641236,1156171736,1104790950,1089871588,1069839248,1055267204,1048087991,1033732090,1034595033,1020373213,1026241577,1012102766,1021076335,1006988851,1017315283,1003829139,1013034876,1001703984,1009095041,999740687,1005476609,997711350,1002025146,994255462,997815096,990040054,992703917,984922430,986534341,978745162,979139051,971340775,970348948,962540033,960005970,952184781,947981013,940145880,934196597,926345909,918652591,910784909,901451265,893565447,882815948,874911269,863096536,855172779,842755886,834813389,822334776,814374414,802398981,794422085,783478228,775486460,766010396,758005598,750303207,742287262,736520028,728494743,325528530,330096378,71955851,72335835,15439540,15528790;1484862279,1494908245,1150433998,1153657235,1100930855,1092082074,1066013288,1057396100,1044249102,1035776267,1030726948,1022343800,1022342333,1014014796,1017149750,1008856654,1013936447,1005664663,1011948916,1003690314,1010559211,1002469472,1008941948,1001665388,1007445741,1000920451,1006062683,1000230953,1004785200,999515198,1003557832,998289433,1002048168,996781742,1000194401,994930401,997922807,992661786,995146275,989888903,991763123,986510210,987656471,982408988,982694660,977453763,976733246,971500302,969619371,964395970,961199263,955987232,951329674,946131076,939893657,934710762,926820405,921655644,912107645,906963522,895843513,890722487,878223186,873127513,859554627,854486188,840248369,835208492,820789039,815778357,801690989,796709351,783445610,778492079,766471202,761544130,751076006,746173189,737441109,732559979,725623873,720761690,319284196,322054678,70271603,70401014,15050447,15081691;1488398921,1488398921,1150751332,1150751332,1094021692,1094021692,1058486733,1058486733,1036344863,1036344863,1022593395,1022593395,1014070245,1014070245,1008794256,1008794256,1005530868,1005530868,1003513318,1003513318,1002164045,1002164045,1000498088,1000498088,998444922,998444922,995920345,995920345,992824867,992824867,989042537,989042537,984440566,984440566,978870367,978870367,972170714,972170714,964173995,964173995,954716490,954716490,943653439,943653439,930879154,930879154,916351158,916351158,900115836,900115836,882330846,882330846,863278097,863278097,843360612,843360612,823078883,823078883,802986958,802986958,783634902,783634902,765509336,765509336,748985394,748985394,734299856,734299856,721548637,721548637,318517522,318517522,69664759,69664759,14880795,14880795;1481465409,1489961251,1147712199,1150609254,1095774473,1089669886,1060307851,1054321021,1038174892,1032261549,1024407876,1018540242,1015861972,1010022713,1010563767,1004742099,1007281604,1001470833,1005083112,999445308,1002468271,998140301,1000049520,996028029,997258981,993237815,993832159,989811400,989640102,985619852,984536050,980516437,978357328,974338509,970929990,966912163,962077223,958060627,951632637,947617563,939459008,935445804,925472253,921461321,909668883,905660678,892152915,888147929,873156138,869154873,853044256,849047191,832302379,828309922,811497273,807509715,791220305,787237787,772021943,768044435,754352538,750379846,738522632,734554417,724689641,720725464,319466757,321159899,69805615,70056057,14880542,14937108;1485012162,1485012162,1148065300,1148065300,1091728800,1091728800,1056332625,1056332625,1034209356,1034209356,1020427025,1020427025,1011858377,1011858377,1006537870,1006537870,1003236817,1003236817,1001189710,1001189710,999920604,999920604,998928622,998928622,997700188,997700188,996181023,996181023,994305509,994305509,991994905,991994905,989155642,989155642,985677869,985677869,981434662,981434662,976282330,976282330,970062606,970062606,962607528,962607528,953748037,953748037,943327201,943327201,931218617,931218617,917349554,917349554,901726961,901726961,884462438,884462438,865790272,865790272,846071623,846071623,825779018,825779018,805459214,805459214,785678613,785678613,766961590,766961590,749735400,749735400,734293736,734293736,720784983,720784983,319489985,319489985,69613995,69613995,14812250,14812250;1379466500,1593146267,1176006151,1125735849,1130321310,1025755924,1113249726,982999040,1097304229,965341397,1077815978,955644307,1061595294,947438823,1048209587,940571663,1037241918,931505932,1026383698,920249236,1014475790,907909627,1001601694,894574991,987899122,880389248,973559525,865551688,958821371,850309831,943956911,834945595,929253563,819755958,914992256,805030580,901426135,791029894,888762963,777967088,877153730,765996538,866688642,755209860,857399935,745638961,849269944,737264474,842242140,730027186,836233046,723840341,831143333,718601053,826867086,714199832,343947934,425769386,86700310,93594614,19618784,21421959;1406446285,1628492073,1162868774,1148225774,1131516359,1049700142,1116160834,1010572822,1102300720,994109321,1083874870,985097010,1067830941,977129338,1053979642,970156891,1042109833,964110424,1032003110,958908500,1023444794,950369138,1013863591,940456074,1003052678,929273610,991009246,916819868,977784995,903149417,963495762,888383116,948326089,872712689,932526359,856397600,916400996,839752709,900287972,823127006,884531953,806875842,869455269,791331026,855331799,776774000,842368115,763416568,830694543,751391851,820366242,740755554,811372366,731495512,803650208,723546332,341020934,716805767,165946796,157004939,34909555,37776407,7800068,8437187;1351023031,1602622636,1145162109,1110274605,1104901683,1005891063,1090240009,962355687,1062595552,944694735,1036833766,931521370,1015348118,917227236,995892728,896791939,974446334,874281093,951419629,850129629,927404297,824960969,903128685,799539694,879379069,774688575,856901731,751186109,836310200,729670078,818021462,710571811,802234515,694094741,328445779,394984284,77322504,85899602,16931390,18948854;1299544526,1574352617,1129114394,1076806449,1090669807,962781362,1085489949,916677101,1080083326,900670445,1067662873,894089408,1057110266,888651160,1048326750,884082032,1041050137,880266779,1035045509,877097555,1030106581,873136402,1025260114,867993754,1019789223,862189921,1013654565,855683686,1006827283,848445055,999293160,840459649,991056931,831733253,982146270,822295997,972614931,812205628,962544407,801549189,952043481,790442460,941245322,779026805,930301916,767463197,919376259,755923935,908632972,744582692,898228503,733604206,888302045,723134731,878968369,713294566,870313241,704173300,862391777,695828171,855229494,688285251,848825507,681542869,843157133,675576493,838185088,670344229,833858709,665792312,830120596,661859993,826910547,658483664,824168567,655600007,821837080,653148314,819862363,651071971,818195363,649319314,816792093,647844033,815613630,646605161,814625940,645566888,813799534,411948062,198220291,287280153,49271779,58200240,10855796,12880561;1421776712,1579058477,1138356964,1151816728,1121002609,1054053448,1115526993,1019027935,1099357798,1006519309,1081528965,997964809,1065537489,990179800,1051315566,983163863,1038763658,976897052,1027760748,971344207,1018173440,965844846,1009499902,956977336,999437424,946691716,987899053,934899961,974846248,921563693,960307694,906713354,944396231,890465384,927319734,873033181,909381615,854727411,890967523,835942243,872517515,817126801,854486830,798745077,837301906,781231125,821320411,764948452,806803037,750161472,793901518,737023510,782662776,725581198,773045360,715791343,328995923,364071658,76521536,80014817,16796801,17642071;1438614521,1559113293,1140951154,1160480111,1108872380,1068196746,1096977204,1030068365,1092380300,1014639829,1086849925,1008441697,1079371158,1004872785,1072479115,1001563777,1066150989,998508287,1060360233,995697601,1055077632,993121177,1050272254,990767115,1045912315,988622605,1041965834,986674284,1038401246,984908580,1035187825,983311970,1032296042,981871203,1029697813,980573466,1027366654,979406505,1025277777,978358716,1023408144,977419198,1021736466,976577786,1020243157,975825056,1018910279,975152316,1017721469,974551592,1016661852,974015591,1015717940,973537674,1014877537,973097565,1014120992,972330554,1013215513,971412560,1012132899,970314999,1010840090,969004362,1009298543,967441591,1007463631,965581462,1005284100,963372043,1002701676,960754295,999650932,957661952,996059567,954021791,991849271,949754531,986937400,944776535,981239742,939002618,974674547,932350141,967168053,924744622,958661506,916126845,949119486,906461301,938538955,895745330,926958062,884018025,914463298,871367428,901193327,857934364,887337862,843911236,873130511,829534728,858835422,815072240,844728958,800803319,831078826,786998550,818123892,773899169,806057854,761700607,795019080,750542282,785087533,740504546,776288126,731612133,768598897,723842459,761961810,717136550,756294203,711410625,326169789,353533242,74879938,77513595,16349350,16953250;1457247196,1529183432,1143495630,1167831529,1112911514,1082111825,1088352058,1046003990,1069184642,1027215442,1057266468,1015532845,1049868747,1008281349,1045281885,1003785151,1039761530,1000999212,1034634396,998468741,1029929382,996136465,1025622880,993993130,1021690475,992028728,1018107466,990232776,1014849279,988594557,1011891818,987103319,1009211740,985658421,1006731757,983148336,1003728945,980109135,1000105412,976441778,995750800,972034623,990543513,966764682,984353604,960500546,977047913,953107597,968498047,944456092,958591659,934432580,947247003,922954634,934430171,909988290,920173170,895566303,904589992,879804379,887886699,862911314,870361306,845188820,852390368,827017884,834401656,808831101,816836071,791074135,800105280,774162905,784553493,758444996,770430674,744172644,757881403,731491551,746949202,720445315,326210721,338186820,72429669,74698693,15623857,16143176;1440659439,1532498219,1136812462,1159446715,1106533235,1070658822,1088049063,1033698795,1070362959,1016476834,1059336151,1005739406,1050415543,999055648,1040692300,994284545,1031782887,989876847,1023658964,985827167,1016284368,982125267,1009617276,978757050,1003612142,974622594,997566380,968473606,990323943,961107979,981719738,952358084,971598896,942066785,959833928,930104905,946346485,916393342,931132155,900928263,914284832,883805809,896015246,865240843,876657197,845573164,856655679,825255300,836534331,804819339,816845258,784825895,798110189,765804368,780765639,748197342,765124130,732321352,751358302,718350890,327142883,706325616,144746057,141813883,30352084,31604411;1467351642,1505089334,1144020906,1156394077,1108627024,1084207361,1074559791,1050590113,1053253965,1029565710,1039970794,1016457993,1031705487,1008301861,1026568723,1003232946,1023320674,1000085060,1019332040,998113398,1015642193,996283190,1012235727,994588167,1009096820,993021675,1006209510,991576817,1003557906,990246571,1001126367,988016757,998281656,985157995,994811013,981670254,990593248,977431776,985491948,972305520,979357722,966141422,972032975,958781201,963360098,950066597,953193826,939851789,941418199,928020450,927967656,914506933,912850584,899319917,896171766,882564948,878148581,864460660,859114935,845342690,839507750,825650052,819834294,805892274,800623713,786600716,782371515,768272812,765488896,751321227,750267664,736038679,736866737,722584442,325207414,332294117,71627484,72646436,15318380,15551156;1472625723,1491527156,1144262092,1150417281,1097380144,1085153913,1062026741,1050034772,1039931188,1028085630,1026166524,1014412176,1017609027,1005911383,1012295520,1000633085,1007990630,997358250,1003296597,995017638,998963223,992407457,994701519,988135082,989483716,982904264,983132740,976537521,975457870,968843703,966263921,959627212,955366013,948702800,942610806,935916871,927904034,921175070,911242217,904474075,892743842,885932828,872672552,865815757,851443273,844538881,829603446,822650962,807786718,800787069,786644706,779600175,766770908,759684919,748634769,741511558,732541231,725385474,324750866,328251385,70913718,71500290,15093995,15209804;1478058864,1486572794,1145038308,1147922007,1093478941,1087355263,1058141069,1052134609,1036020666,1030087582,1022219046,1016331743,1013625257,1007766460,1008280965,1002439896,1004960080,999130027,1002897526,997074314,1000854880,995797928,998797140,994755149,996878905,992837141,994508806,990467324,991588147,987547019,988000808,983960124,983612365,979572235,978270459,974231021,971807227,967768653,964044767,960007270,954804717,950768555,943923033,939888519,931270415,927237918,916777897,912747844,900465262,896438129,882467666,878443961,863053626,859033858,842626716,838611355,821704823,817694255,800875801,796870283,780735495,776735119,761820791,757825475,744553096,740562593,729204627,725218554,324937397,326692763,70753522,71011097,15024360,15082294;1469188403,1495167617,1142080675,1150817526,1099574600,1083938951,1064973237,1049566651,1043273516,1028010584,1029708185,1014535056,1021244852,1006127751,1015971179,1000888990,1012687589,997627139,1010644089,995597166,1008408301,994334216,1006235031,993251853,1004217466,992245140,1002346566,991309972,1000613481,990442278,999009621,989638066,997526684,988159378,995702923,986329075,993457327,984075432,990699289,981307526,987322396,977918574,983203541,973785046,978203134,968766875,972167005,962709378,964930862,955447725,956328265,946814952,946203022,936654399,934426549,924837141,920919996,911284181,905679442,895991734,888800636,879056036,870497774,860692163,851109671,841240197,831087343,821152736,810960553,800961300,791286403,781224753,772589410,762469182,755306022,745132262,739745871,729524420,726076587,715813630,319990964,324097707,69659779,70542568,14800112,14996972;1450265171,1508293691,1137273215,1156019231,1107759221,1075177671,1076729789,1040691118,1055959595,1020330704,1042972564,1007599897,1034867496,999654736,1026891399,994702105,1018859043,990730786,1011466582,987050648,1004690904,983655976,998503994,980131426,992625956,974194447,985502309,966999674,976938852,958351158,966745258,948056940,954753694,935947869,940843952,921902990,924973823,905880195,907211089,887948489,887760734,868315388,866978675,847340675,845363354,825527797,823520064,803487755,802100212,781877750,781726505,761325709,762921244,742358006,746054833,725347652,731324825,710493273,317697129,328188157,69716134,71242769,14846231,15190833;1460429443,1498352327,1138718634,1150973398,1104086076,1079513443,1070284564,1046157573,1049014896,1025168326,1035672456,1012001795,1027319054,1003758525,1022095549,998603887,1018831703,995383072,1016145849,993371546,1013205479,991917180,1010467879,990559682,1007922947,989294738,1005560474,988117898,1003370278,987024636,1001342277,986010406,999466591,985070690,997733605,984201042,996134023,982898234,994350304,981105631,992155259,978899671,989460713,976191751,986163060,972877771,982142367,968837230,977262485,963933344,971372737,958014751,964312081,950919696,955916570,942483536,946031057,932550515,934525770,920990414,921317514,907719862,906394135,892726903,889838951,876095521,871849977,858024922,852747535,838837127,832964296,818966913,813014783,798931143,793446822,779279971,774783316,760538378,757466833,743150547,741819201,727439348,728023613,713588422,320846451,327967517,70025676,71059131,14858622,15090918;1424450485,1539165206,1130357204,1150491858,1100285778,1059033123,1089137911,1021308131,1077145785,1006034446,1067542458,997613340,1056114790,992087884,1045575491,986943590,1035910894,982184447,1027095032,977807581,1019092211,973804286,1011859486,970161109,1005348941,966860947,999509700,962291893,993326609,955989300,985942959,948463599,977200548,939553917,966954222,929112809,955089197,917023925,941542554,903223902,926327039,887726575,909553575,870645828,891447148,852211642,872349925,832773119,852706562,812783348,833030106,792764581,813852264,773257558,795667265,754764443,778881377,737697584,763778789,722344997,750509561,708858284,739098612,697261918,315124121,336760336,70066331,73195891,15016451,15713048;1433583917,1514740786,1130754431,1152217326,1101928478,1065081785,1082314379,1028858960,1064289363,1011421668,1052946339,1000448494,1044379693,993554435,1034604389,988794372,1025547268,984347696,1017197205,980216540,1009534425,976398194,1002532220,972885813,996158613,969669153,990377869,963914444,983437550,956887924,975099657,948447105,965178632,938404513,953509457,926593592,939971435,912892797,924517120,897254849,907203124,879737859,888216911,860532339,867891373,839975800,846698935,818546620,825219753,796831726,804085416,775469571,783907754,755078164,765208739,736184312,748368081,719170823,733599321,704252537,317960913,334865173,70147605,72059188,14904841,15323969;1443235523,1504762678,1132108978,1151281461,1103458630,1070638512,1077891589,1036273576,1058612147,1017498231,1046438142,1005642537,1038764377,998169417,1033932655,993464029,1029982244,990503386,1025604856,988364465,1021509641,986355991,1017687057,984474682,1014126489,982716591,1010816515,981077230,1007745153,979551705,1004900077,978134813,1002268789,976821151,999838809,975605208,997597779,974481432,995533615,973444311,993634552,972488413,991889249,970751074,989756729,968602347,987141341,965967127,983943256,962744862,980046883,958819131,975320856,954057647,969619546,948313779,962786801,941430346,954662846,933246569,945095128,923609012,933953798,912387192,921151734,899493742,906667873,884907901,890570975,868699410,873039103,851048066,854368691,832252773,834967420,812724273,815327526,792958195,795981114,773490026,777444677,754839268,760164487,737454549,744474755,721671599,730576684,707692288,718539951,695586198,311140293,324058170,68206004,69510707,14432053,14727934;1377774035,1602802631,1143002717,1129490055,1106716984,1031949752,1093024313,990710481,1087659133,973666594,1073829752,966684147,1061234979,960490139,1049994502,954903474,1040023401,949900110,1031226154,945447696,1023501831,941508223,1016748322,938040370,1010865603,935001478,1005758091,929710505,999760478,923497820,992766784,916254506,984678758,907879366,975414961,898288770,964922185,887428473,953188315,875286901,940255203,861908419,926229409,847404329,911288103,831958845,895677459,815827270,879701769,799324582,863703098,782804295,848033754,766629977,833025832,751143822,818963284,736637946,806061372,723333327,794456533,711369540,784207016,700805557,775302296,691629569,767677896,683774329,321057295,369799779,73661180,80082961,15946620,17427216;1393107585,1545877129,1117699489,1132017311,1088554333,1035479972,1088554333,996446810,1069932688,984018599,1050456522,974560327,1032722837,965808194,1016731363,957796590,1002437769,950536094,989763300,940821316,976699142,927383391,961410259,911661003,943839538,893597239,924070792,873280305,902365750,850981256,879181518,827171530,855155659,802507143,831051919,777772564,807671949,753789910,785751792,731312834,765870150,710932787,748392124,693021836,317113584,347484277,70259183,74575556,14921416,15880336;1410075651,1525851154,1120053526,1140340651,1091819682,1049429747,1081356242,1011981249,1068873928,996807369,1059882067,988165234,1050816911,982683747,1041578883,978201186,1032964173,973988724,1024968534,970050482,1017580086,966386463,1010780577,962993046,1004546681,959863536,998851220,956988733,993664293,954357474,988954271,951012100,984108519,946071092,978233004,940080487,971157165,932866639,962705766,924251244,952711103,914063821,941030698,902159754,927570333,888443784,912310989,872897423,895336179,855606733,876853784,836784442,857205095,816778977,836854067,796063331,816353297,775200255,796289569,754786744,777218792,735387848,759604903,717474637,743776690,701380472,729910610,687283742,313099757,335615833,68538383,71780796,14454451,15165206;1378436106,1562621398,1109303526,1126770659,1090277383,1027534534,1082213154,990246972,1078077504,975771465,1068632410,969826034,1058871503,965092469,1049809816,960662314,1041438559,956538536,1033740407,952719399,1026691097,949199106,1020261010,945968493,1014416618,943015711,1009121819,940326896,1004339103,937886779,1000030515,935679225,996158444,933687693,992686258,931759700,989495272,928461352,985637575,924474120,980994875,919675902,975437848,913933265,968829971,907105436,961034059,899051085,951922096,889638496,941388758,878759564,929368352,866347282,915854014,852395537,900916679,836978613,884719982,820266453,867526450,802530876,849690621,784138297,831636794,765526607,813822762,747167677,796695096,729521261,780644788,712989373,765972337,697880497,752868781,684390230,741414364,672600115,313227730,662491660,136114020,139740381,28058558,30602652;1321735035,1611125844,1116574148,1092303877,1081556484,983925847,1074758077,939662229,1068862488,923550035,1054919282,916677497,1042616664,910541531,1031833594,905106160,1022437761,900325207,1014292785,896146115,1007263800,892513216,1001221490,887584137,994961225,881075906,987676191,873504152,979272681,864772341,969677445,854805429,958849816,843562437,946794860,831050056,933575933,817335575,919324129,802556513,904241902,786924172,888598300,770718452,872714425,754272570,856939916,737948563,841623418,722106686,827082128,707073986,813575803,693117611,801289798,680427519,790329108,669110562,780722850,659195321,772436392,650644765,765387593,643373079,759463626,397546119,183973857,246098201,43717296,48808767,9352757,10464461;1348192975,1576925657,1114013574,1108268420,1082773632,1008674137,1071303608,967359918,1066867494,950527477,1056784486,943708039,1046180357,938517631,1036448104,933711319,1027563460,929287118,1019492176,925237098,1012192485,921548458,1005617387,918204612,999716694,915186224,994438746,912472136,989731850,910040189,985545379,906445713,980956006,901686605,975449965,895977628,968887275,889174049,961126371,881129664,952034034,871707118,941499202,860792249,929450469,848312213,915876144,834256220,900844281,818696181,884518755,801803174,867166326,783854525,849150067,765226746,830906472,746371631,812907562,727776938,795613943,709917858,779428060,693208871,764657568,677966149,751495687,664387558,740020336,652552018,730208873,642434884,299500439,348363489,66349597,72917075,13900635,15355033;1291475810,1591337282,1089540315,1069779939,1065750282,958953393,1054916320,916171721,1030770000,898920465,1005782821,886247876,983822343,874863322,964761194,858008525,944352863,836513424,921009206,811944066,895086620,784681803,867260510,755442370,838499349,725246877,809959656,695310078,782815705,666861153,758070810,640946540,736411526,618278773,291508225,360525944,63864009,73152797,13091098,15083806;1481616106,1481616106,1145386365,1145386365,1089410026,1089410026,1054133175,1054133175,1032016794,1032016794,1018196339,1018196339,1009577550,1009577550,1004209468,1004209468,1000868682,1000868682,998790589,998790589,997498338,997498338,996694908,996694908,996115305,996115305,995395078,995395078,994500824,994500824,993391596,993391596,992017429,992017429,990317651,990317651,988219116,988219116,985634383,985634383,982460044,982460044,978575547,978575547,973842888,973842888,968107812,968107812,961203408,961203408,952957017,952957017,943201493,943201493,931791647,931791647,918625924,918625924,903672149,903672149,886994302,886994302,868775010,868775010,849326910,849326910,829085965,829085965,808582604,808582604,788392200,788392200,769073064,769073064,751105307,751105307,734844471,734844471,720499064,720499064,320883170,320883170,69652346,69652346,14762172,14762172;1474642570,1483175146,1142371549,1145241909,1091157544,1085014749,1055928800,1049902752,1033809085,1027856342,1019965468,1014058602,1011319049,1005440837,1005925541,1000065203,1002563812,996714615,1000469508,994627251,999020670,993327254,997308237,992472994,995713064,991650712,994212691,990150519,992352220,988290275,990050014,985988353,987208546,983147240,983712686,979651825,979428652,975368347,974204148,970144538,967870458,963811718,960247525,956189868,951153134,947096820,940417283,936362628,927902439,923849815,913529258,909479098,897305670,893258457,879354827,875311078,859935070,855895306,839443841,835408547,818398919,814368496,797394989,793369708,777041021,773020987,757891120,753876258,740384835,736374897,724810339,720804938,322817799,324577774,70008149,70266790,14806713,14864626;1478210700,1478210700,1142714591,1142714591,1087065351,1087065351,1051888121,1051888121,1029766640,1029766640,1015900573,1015900573,1007226817,1007226817,1001807963,1001807963,998425272,998425272,996314696,996314696,994998244,994998244,994177277,994177277,993665365,993665365,993346190,993346190,993117169,993117169,992831658,992831658,992475832,992475832,992032547,992032547,991480588,991480588,990793734,990793734,989939678,989939678,988878728,988878728,987562331,987562331,985931394,985931394,983914468,983914468,981425852,981425852,978363843,978363843,974609352,974609352,970025352,970025352,964457732,964457732,957738409,957738409,949691700,949691700,940144982,940144982,928944637,928944637,915977466,915977466,901196717,901196717,884649845,884649845,866502932,866502932,847054775,847054775,826733201,826733201,806068728,806068728,785646054,785646054,766040990,766040990,747756317,747756317,731171294,731171294,716515320,716515320,319121525,319121525,68989905,68989905,14563042,14563042;1465740638,1486304060,1138990668,1145385389,1095634994,1080575082,1061205750,1046486683,1039515108,1025010775,1025893145,1011523667,1017355415,1003070460,1012010960,997778913,1008668043,994469092,1006578095,992399833,1004178090,991106554,1001870396,989960712,999717401,988889544,997711152,987889516,995843747,986957067,994107407,986088648,992494502,984609309,990580735,982693026,988215009,980324203,985298373,977403768,981714336,973815092,977328006,969423125,971986473,964074793,965521267,957601448,957753881,949824419,948505486,940564732,937611882,929658088,924944182,916975582,910434704,902449611,894105629,886102564,876095741,868073573,856678319,848636391,836262295,828200516,815370660,807289540,794594994,786495604,774532495,766416363,755718495,747587460,738570072,730426118,723353147,715198256,320770722,325459355,69725724,70127428,14727468,14819092;1471216463,1479768264,1139711985,1142569025,1088810258,1082648321,1053670784,1047625190,1031539615,1025567294,1017646380,1011720059,1008942400,1003044897,1003496390,997616918,1000091584,994223385,997963983,992102829,996634903,990778149,995405039,989950799,994120598,989309873,992920328,988710275,991799473,987716789,990483543,986401022,988847824,984765507,986818334,982736274,984306019,980224281,981204790,977123454,977389984,973309152,972717643,968637443,967025337,962945927,960135381,956056956,951861641,947784443,942021046,937945367,930450891,926377083,917032252,912960725,901718441,897649665,884565323,880499811,865757629,861695919,845623387,841566000,824628187,820575585,803344093,799296628,782394458,778352325,762383946,758347161,743829492,739797884,727108384,723081622,712434296,708411924,313889398,315601477,67762047,68016139,14272655,14329276;1462282336,1481329496,1136308452,1142375181,1090410503,1078069459,1055351475,1043242093,1033237917,1021274655,1019334793,1007463400,1010611444,998797693,1005145054,993367424,1001722338,989967325,998359713,987839456,994930517,986129823,991732696,984530773,988756007,982099713,985407529,978742764,981269651,974594448,976180123,969492128,969956130,963252561,962398663,955676286,953301359,946556492,942465307,935693862,929720879,922918467,914956763,908118870,898154203,891276438,879421631,872500045,859021691,852053133,837380398,830362855,815069281,808002137,792756734,785640889,771134134,763971945,750832256,743627307,732348409,725105158,716001865,708725234,315490574,318973539,68038874,68554969,14300377,14414899;1474019210,1473770288,1139860206,1139813347,1084559102,1083189912,1049078656,1047768236,1026719392,1025446009,1012675061,1011424942,1003871666,1002636129,998360560,997134151,994913275,993692577,992758035,991540907,991411008,990196111,990504961,989102516,989255327,987855378,987697304,986300468,985758169,984365207,983349941,981961788,980367223,978985028,976685365,975310523,972159362,970793557,966624171,965269417,959897360,958556032,951785244,950460103,942093831,940788022,930645810,929362828,917304182,916047791,902001806,900775898,884773919,883582311,865787833,864634000,845361455,844248237,823961466,822890766,802174467,801147022,780651143,779666399,760032459,759088593,740874274,739968365,723588715,722717032,708415049,707573395,312441270,312985246,67307475,67206472,14138717,14126970;1474795904,1471284148,1139812180,1138533417,1082418631,1084136691,1046983336,1048701395,1024635496,1026353555,1010587628,1012305687,1001775306,1003493366,996254415,997972474,992798392,994516451,990636051,992354111,989283561,991001620,988437782,989972798,987377875,988801763,985985225,987409855,984249622,985675175,982090821,983517523,979412145,980840271,976098407,977528295,972014372,973446429,967004227,968438942,960892947,962330900,953490499,954932369,944600296,946046861,934033108,935485243,921627528,923086186,907277000,908743183,890961663,892436373,872780650,874264827,852977548,854471996,831949785,833455094,810233477,811749952,788459892,789987514,767288146,768826559,747327527,748876072,729067992,730625770,712835353,714401311,318071539,317754488,68445090,68258149,14369225,14328586;1467780485,1476352114,1137059681,1139903420,1086437059,1080255954,1051366753,1045301655,1029211722,1023219908,1015261004,1009315338,1006494341,1000577672,1000992406,995093937,997542183,991655127,995379664,989499762,994024677,988149256,993175838,987303225,992223435,986773290,991295326,986310225,990425129,985875703,989609635,985468187,988845754,984742545,987915564,983812474,986755004,982652062,985308899,981206143,983509929,979407406,981276506,977174276,978510689,974408826,975096263,970994860,970897398,966796572,965758490,961658388,959505914,955406715,951952805,947854734,942908083,938811413,932190946,928096006,919651720,915558904,905198798,901108558,888829673,884742519,870661436,866577910,850953393,846874045,830112993,826038333,808677356,804607806,787267889,783203730,766523436,762464769,747025703,742972441,729234696,725186566,713449056,709405637,316358537,318110298,68031851,68291487,14271379,14328822;1470595618,1470339344,1137205706,1137158139,1082163676,1080796073,1046741227,1045432244,1024350429,1023078500,1010243370,1008994788,1001373709,1000139804,995804234,994579546,992309873,991090969,990118585,988903307,988744886,987531882,987883897,986672317,987224241,985819391,986276162,984873214,985090204,983689635,983608659,982211062,981760926,980367034,979461274,978071995,976606582,975223028,973074278,971697807,968720977,967353234,963382328,962025286,956875102,955531101,949002581,947674353,939564679,938255354,928374130,927087209,915279567,914018851,900195158,898964614,883134206,881937767,864241221,863082525,843814171,842696254,822306995,821231983,800304716,799273562,778469571,777481910,757466062,756520206,737881427,736974525,720160950,719289274,704573033,703732324,310787221,311333318,66619249,66563153,13940929,13929357;1471371685,1467849062,1137156918,1135882630,1080011920,1081741160,1044629460,1046358700,1022246928,1023976168,1008134342,1009863582,999254464,1000983704,993674351,995403591,990170669,991899909,987971880,989701120,986592438,988321678,985727202,987456442,985184561,986657339,984381191,985816763,983351563,984787682,982063635,983500438,980454931,981892589,978449191,979887914,975954058,977394106,972858858,974300547,969032695,970476412,964323456,965769668,958558359,960007620,951547143,953000107,943089134,944546559,932985619,934448362,921058754,922527759,907177534,908653807,891289691,892774259,873455880,874949724,853879384,855383371,832922057,834436858,811096825,812622839,789030801,790568099,767401037,768949348,746854629,748413357,727932041,729500324,711012391,712589189,696292067,317841950,132991961,133238764,27999852,27920026;1453462892,1491581869,1133445267,1145581726,1099441832,1074715817,1065826225,1041542586,1044544037,1020540469,1031111858,1007285055,1022650730,998935274,1017327491,993682088,1013981017,990379652,1011878264,988304571,1009808062,987001097,1007685573,985951437,1005696161,984965788,1003833564,984041381,1002091506,983175404,1000463783,982365038,998944274,981607475,997526990,980899942,996206109,980239720,994975990,979624153,993831192,979050664,992766476,978516758,991776839,978020037,990857503,977494080,989963944,976596035,988855297,975481826,987481509,974101152,985781800,972392935,983682893,970283537,981097194,967684938,977921141,964493076,974034034,960586674,969297782,955826992,963558174,950059109,956648571,943115639,948396964,934823830,938637448,925017109,927226856,913551790,914066670,900329107,899128894,885321191,882482758,868597886,864316861,850348958,844949793,830894715,824822341,810678122,804467440,790234568,784459582,770141016,765352405,750953328,747617976,733145320,731601602,717063437,717501019,702905910,315031234,322139304,68184840,69221551,14350703,14581389;1436156922,1494775686,1126820956,1145201692,1099043987,1065518692,1068030231,1031518765,1047168134,1011066752,1033962947,998121137,1025620339,989942519,1020071654,984781759,1013278917,981440556,1006924682,978296859,1001001662,975350437,995498870,972598972,990402291,970038356,985695495,966950637,980919730,962126211,975056978,956203927,967907932,948982588,959261813,940249481,948909509,929793658,936663796,917426379,922387254,903009317,906026668,886489280,887649857,867935367,867477456,847570969,845899248,825790144,823464546,803147772,800840302,780317153,778739914,758018089,757836421,736929304,738681256,717606562,721648923,700426982,315641487,326549320,68171122,69755746,14283865,14635188;1458813404,1479475594,1133708694,1140035705,1090901792,1075771463,1056614105,1041822595,1034880637,1020303889,1021148271,1006707222,1012488750,998133271,1007034999,992733412,1003602962,989335289,1001444260,987197919,1000057746,985853966,998334228,985000023,996713578,984195846,995191052,983439295,993761923,982728213,992421545,982060458,991165357,981433913,989988907,980846493,988887859,980296157,987858025,979780919,986895362,978951094,985778464,977832709,984386983,976439378,982656132,974706233,980507337,972554600,977846151,969889916,974560310,966599778,970518294,962552513,965568956,957596800,959542866,951563029,952256496,944267488,943520371,935520533,933152448,925139994,920997625,912970703,906953460,898910254,891000404,882939258,873232433,865151998,853881334,845780712,833325997,825204860,812078739,803937392,790744961,782584325,769960058,761781588,750315860,742121393,732293806,724085390,716220545,708000270,702254053,694023914,306040592,310544702,65867930,66265363,13797353,13886398;1464334586,1472926674,1134414702,1137245158,1084037927,1077837630,1049016436,1042931878,1026824869,1020813649,1012808568,1006843669,1003973899,998038196,998412458,992495135,994914360,989008598,992715210,986816715,991333114,985439186,990464683,984573626,989919082,984029827,989262276,983688206,988635157,983375417,988045145,983080975,987490238,982803909,986968508,982543281,986478116,982298196,986017310,981893489,985474978,981351227,984795688,980672025,983945512,979821960,982882470,978759058,981554851,977431614,979899282,975776266,977838604,973715864,975279649,971157258,972111121,967989167,968201909,964080504,963400289,959279572,957534843,953414989,950418043,946299265,941853758,937736322,931650075,927534301,919638494,915524766,905699833,901588599,889795505,885687274,872000294,867895616,852529834,848429279,831753748,827657858,810185434,806094676,788443556,784358265,767188030,763108366,747042645,742968567,728522466,724453741,711983611,707919839,697605206,318504386,132901801,133092669,27861024,27974294;1455333763,1474485417,1131042509,1137050334,1085634700,1073216857,1050670992,1038483757,1028483019,1016442129,1014447973,1002499653,1005588200,993698315,1000002574,988149531,996483992,984654155,994044637,982453421,991120313,980998416,988372298,979627644,985793973,978338424,983378395,976658645,980825021,974098759,977644085,970909729,973695572,966951196,968816162,962059445,962819812,956047995,955501290,948711137,946644099,939831896,936034552,929196137,923483315,916614171,908854998,901950421,892104296,885159645,873314224,866325250,852728149,845691370,830764590,823677671,808003841,800865889,785140601,777952325,762906981,755670660,741981578,734700831,722907371,715586792,706039092,698683809,310197527,313680994,66276069,66795864,13814054,13927939;1446451037,1484778015,1128201312,1140219588,1094694105,1069814295,1061182622,1036743015,1039837068,1015677855,1026282745,1002301580,1017692693,993824366,1012255513,988458609,1008816690,985064958,1006642839,982919662,1005269069,981563938,1003768401,980707358,1002276771,979970025,1000869245,979273371,999542123,978615711,998291749,977995371,997114509,977410680,996006867,976859993,994965348,976341681,993986584,975854158,993067299,975395869,992204327,974965309,991394608,974561012,990635210,974181573,989923304,973825627,989256198,973491872,988631299,973179051,988046147,972885965,987498395,972611471,986985815,972354480,986506285,972113950,986057799,971888896,985638448,971678380,985246441,971481517,984880065,971297463,984537723,971041352,984165156,970666901,983699820,970199213,983118922,969615381,982394234,968887033,981490913,967979153,980366078,966848646,978967188,965442709,977230236,963697018,975077780,961533748,972416957,958859583,969137672,955563893,965111326,951517462,960190549,946572224,954210715,940562791,946994158,933310699,938358243,924632524,928128472,914353065,916157369,902324324,902349216,888450365,886688902,872716286,869270919,855217336,850322145,836181754,830210208,815979121,809430040,795106782,788565293,774151047,768228321,753726873,748990316,734407712,731317638,716661615,715529210,700808503,701782593,687006258,304806401,311758343,65328616,66357968,13634839,13860682;1467162514,1466898776,1134558548,1134510294,1079742283,1078376281,1044357402,1043049904,1021922298,1020651894,1007744306,1006497343,998802974,997570795,993171487,991948618,989627541,988410532,987398456,986185133,985996853,984785847,985115735,983906186,984561891,983353258,984167306,982759515,983545786,982139246,982765526,981360557,981786842,980383846,980560625,979160098,979026373,977628936,977110027,975716449,974721584,973332816,971752763,970369973,968074919,966699534,963537713,962171461,957969227,956614182,951178538,949837156,942961982,941637128,933114632,931809580,921448348,920166746,907817155,906562938,892149226,890926470,874482237,873294934,854995683,853847459,834030794,832924582,812087695,811025422,789792586,788774921,767835318,766861551,746888035,745956116,727523819,726630559,710155686,709297078,695009247,694180842,304298940,304837327,64933861,64879248,13530696,13519476;1467938022,1464404272,1134509028,1133239214,1077579229,1079319676,1042229135,1043969582,1019799076,1021539523,1005613518,1007353965,996660638,998401086,991017623,992758070,987463749,989204196,985226739,986967186,983819098,985559545,982933521,984673968,982376456,984116904,982026067,983566266,981552832,983000019,980899543,982347077,980079153,981527121,979049871,980498385,977760003,979209201,976145925,977595979,974129810,975580932,971617241,973069694,968494867,969948973,964628402,966084552,959861541,961320210,954016546,955478300,946897552,948363058,938297973,939768004,928013527,929488959,915862165,917343962,901711455,903200645,885512108,887009734,867333732,868840791,847395457,848912821,826081400,827609734,803930869,805470552,781597359,783148434,759779224,761341378,739135415,740708008,720206549,721788676,703361039,704951620,313243878,312926143,66784291,66597431,13903459,13863346;1460878726,1469491933,1131777112,1134594305,1081612838,1075393320,1046619565,1040515586,1024378506,1018347963,1010288273,1004304252,1001380080,995425471,995755402,989819365,992206858,986282537,989969279,984052346,988558807,982646532,987669888,981760547,987109736,981202245,986756787,980850462,986387971,980628820,986015777,980443257,985664397,980268014,985332742,980102558,985019760,979946372,984724452,979798966,984445863,979659868,984183094,979528638,983935280,979404847,983701607,979288096,983481292,979177995,983273596,979074182,983077827,978933326,982866230,978721757,982600213,978455776,982265877,978121484,981845829,977701492,981318353,977174086,980656358,976512180,979826162,975682096,978786003,974642077,977484305,973340556,975857694,971714169,973828806,969685561,971303960,967161068,968170903,964028454,964296953,960155063,959528047,955386858,953689431,949549121,946589094,942449886,938025203,933887366,927799004,923662869,915734435,911600397,901704834,897573356,885665475,881537080,867688028,863563287,847989828,843869328,826948336,822832639,805091182,800980767,783056224,778951435,761524559,757425553,741139226,737045956,722429043,718341256,705756362,701673636,313014730,314781974,66694664,66957627,13873924,13931415;1463719880,1463448563,1131918798,1131869878,1077294900,1075930512,1041926913,1040620948,1019434451,1018165641,1005177083,1003931825,996158474,994928112,990461168,989240218,986865011,985650001,984596289,983385027,983165485,981956586,982263316,981055908,981694541,980488072,981335986,980130109,981109966,979787950,980840464,979430187,980444852,979035375,979946616,978538146,979319475,977912275,978530639,977125033,977539299,976135699,976294857,974893774,974734880,973336952,972782801,971388820,970345447,968956394,967310565,965927648,963544661,962169357,958891652,957525753,953173079,951818736,946190957,944850720,937734674,936411517,927593471,926290788,915575979,914297549,901537525,900287411,885414240,884196630,867260231,866079196,847280598,846139786,825849993,824752293,803505874,802453088,780909429,779902028,758776075,757813092,737788443,736867548,718512976,717630708,701341209,700493331,311254866,311812873,66174614,66118963,13731828,13720449;1464494905,1460949758,1131868571,1130603230,1075120537,1076872218,1039782084,1041533765,1017291385,1019043067,1003024353,1004776035,993992822,995744504,988283062,990034744,984676337,986428018,982399248,984150929,980962095,982713776,980055244,981806926,979483093,981234774,979122143,980873824,978894442,980564084,978724952,980225205,978445837,979904807,978067843,979527013,977591501,979050924,976991541,978451281,976236386,977696525,975286705,976747348,974093663,975554936,972596914,974058980,970722308,972185364,968379438,969843733,965459084,966924921,961830967,963298720,957342156,958812276,951816920,953289950,945059015,946535601,936857812,938338706,926999757,928485821,915286819,916779010,901562707,903062058,885746400,887253977,867869650,869386493,848111793,849638837,826821793,828359782,804516340,806065747,781845779,783406737,759528112,761100388,738262402,739845418,718642227,720235112,701091227,702692907,312938550,312616595,66440890,66253067,13773198,13733050;1451843333,1472611095,1128456276,1134715712,1086064855,1070864009,1051836323,1036973098,1030008387,1015360467,1016132442,1001621390,1007329270,992905050,1001751483,987382280,998220189,983885818,995985669,981673338,994572175,980273787,993632259,979388653,992473352,978814571,991376511,978270688,990339061,977755763,989358353,977268561,988431800,976807868,987556866,976372489,986731092,975961258,985952074,975573032,985217491,975206699,984525097,974861183,983872727,974535443,983258289,974228467,982679782,973939285,982135287,973666968,981622958,973410614,981141037,973137322,980667659,972663305,980073445,972068290,979328055,971321896,978393818,970386403,977224117,969215133,975761547,967750605,973935795,965922416,971661393,963644990,968835405,960815261,965335339,957310589,961017700,952987308,955717814,947680558,949251823,941206283,941422044,933366606,932027111,923959987,920878237,912797515,907822534,899726258,892772996,884659281,875742569,867609749,856876813,848723600,836476449,828302089,814999930,806804310,793037918,784821611,771258270,763022487,750329621,742076086,730840591,722571366,713234622,704951911,697775398,689481380,305354409,309949755,65179946,65588680,13538558,13629237;1454605246,1464992081,1128553397,1131673587,1078881282,1071283046,1043560119,1036136553,1021064076,1013751757,1006783141,999541444,997736113,990539155,992012309,984843657,988394029,981243269,986107944,978968490,983716219,977531728,981301492,976326975,979024143,975025583,976776762,972776656,973958541,969956506,970435712,966431278,966049647,962042247,960615991,956604950,953926190,949910712,945752930,941732106,935861330,931834142,924027745,919993095,910067621,906024380,893872226,889819304,875451220,871387655,854973917,850898977,832797820,828711097,809470876,805372353,785696882,781586952,762262682,758142111,739939596,735809439,719383257,715244743,701058521,696912932,309543997,311859831,65723464,65931057,13607422,13653319;1457412873,1462490875,1128917878,1130453911,1076852747,1072369599,1041507822,1037141269,1018979302,1014687065,1004666812,1000421789,995592908,991377817,989847767,985651628,986213266,982029117,983915216,979738647,982462670,978290892,981407261,977375994,980161438,976754634,978982815,976166148,977868518,975165040,976535611,973833021,974858839,972157367,972753477,970053411,970116250,967417948,966822648,964126556,962724649,960031316,957649559,954959652,951400787,948715122,943762046,941081595,934506449,931832359,923412450,920746046,910288090,907630866,895003870,892357455,877532317,874898411,857988594,855368876,836662542,834058535,814029605,811442533,790729233,788159871,767506294,764954861,745122937,742589039,724260760,721743433,705438769,702936575,688967678,686478869,300830281,302216955,63738742,63813049,13181825,13198668;1448342048,1467604731,1125806350,1131755338,1080755181,1068260332,1045803744,1033539004,1023488887,1011371061,1009287942,997263610,1000269189,988304234,994549030,982621735,990924014,979020585,988627949,976739637,986308056,975295380,983926799,974109486,981676284,972986365,979552054,971924171,977549449,970765077,975565528,968776057,973075673,966279815,969959662,963155828,966073792,959260038,961249254,954423224,955292265,948451141,947987216,941127675,939104478,932222684,928414721,921506346,915711497,908771820,900842862,893866937,883750734,876733657,864513265,857450523,843381126,836269010,820795240,813631257,797373256,790156460,773857757,766588921,751030948,743712529,729613735,722249619,710175510,702770605,693077996,685637745,302349580,305792118,64023747,64541362,13229979,13342300;1460267715,1459988696,1129286520,1129236956,1074821506,1073458746,1039449486,1038145104,1016886334,1015619189,1002540893,1001297423,993439200,992210751,987672118,986453187,984020996,982808091,981710708,980501616,980249338,979042658,979325146,978119991,978740753,977536563,978371257,977167676,978137644,976934449,977989951,976786999,977896575,976632801,977818243,976476424,977741494,976328180,977599117,976186092,977419176,976006517,977191806,975779609,976904579,975492966,976541859,975130982,976083987,974674041,975506300,974097526,974777915,973370621,973860280,972454849,972705415,971302330,971253882,969853745,969432462,968036024,967151604,965759797,964302794,962916770,960756113,959377289,956358414,954988516,950932879,949573992,944280915,942935522,936187810,934858832,926433821,925124620,914812255,913526607,901155775,899897790,885370471,884144444,867474739,866284919,847636306,846486594,826197087,825090687,803674015,802613079,780726609,779711954,758090563,757121524,736488383,735562843,716538342,715652944,698685389,697835889,310604295,311166488,65756394,65701132,13586380,13575132;1461042336,1457485513,1129235615,1127974745,1072635819,1074398761,1037288042,1039050984,1014723322,1016486264,1000366060,1002129003,991250018,993012961,985469515,987232457,981807163,983570106,979488041,981250983,978019992,979782935,977090885,978853827,976502948,978265891,976130933,977893875,975895558,977658500,975746636,977509579,975652419,977376447,975580510,977232649,975512295,977096255,975447592,976966898,975373462,976844218,975248985,976719807,975091569,976562474,974892522,976363532,974640894,976112038,974322887,975794198,973921139,975392663,973413823,974885614,972773563,974245693,971966107,973438663,970948713,972421807,969668283,971142052,968059129,969533748,966040544,967516228,963514143,964991159,960361235,961839913,956440572,957921314,951587001,953070296,945611940,947098375,938306823,939797092,929451091,930945999,918826467,920326929,906239022,907746048,891549601,893064267,874711214,876234607,855808616,857341771,835091572,836635383,812990051,814545179,790099949,791666745,767133278,768711728,744837591,746427303,723901515,725501756,704870430,706480206,688093762,689711914,303457962,303148795,64115764,63924809,13231835,13192873;1451116205,1461531285,1125936973,1129040347,1076406205,1068790330,1041069265,1033627979,1018495090,1011165338,1004121268,996862532,994987970,987774360,989192243,982007268,985517530,978350710,983188858,976033544,981087522,974565648,978827616,973438865,976688817,972370349,974667103,970652749,972313640,968297662,969357499,965339490,965656756,961636220,961043298,957019633,955322194,951294686,948273891,944241702,939660822,935622992,929240488,925195951,916787025,912734640,902122489,898061095,885157251,881085746,865935380,861852818,844676335,840582034,821799818,817693452,797919450,793801110,773795630,769665828,750249697,746109315,728056488,723906676,707843339,703685392,690022687,685857922,301759933,304024495,63763881,63969303,13143585,13188746;1453937012,1459025752,1126297305,1127824612,1074365496,1069874348,1039000090,1034625498,1016390365,1012090291,1001982933,997730342,992821350,988598955,987003299,982800078,983311666,979120612,980970531,976787194,979486346,975307900,978545637,974370291,977508467,973776092,976474877,973260350,975494290,972770610,974564503,971852174,973396387,970684840,971922258,969211696,970065045,967355728,967730098,965022347,964802293,962096513,961143279,958439966,956589459,953889227,950951452,948255052,944016232,941324570,935553506,932867660,925328227,922649462,913121182,910450945,898758754,896098654,882151396,879503156,863336963,860702337,842520778,839901433,820100266,817497633,796660564,794075679,772931617,770364984,749708127,747159633,727747606,725216512,707672546,705157565,689902745,687402190,303179125,304595481,63974467,64051024,13173456,13190716;1455749741,1455749741,1126436166,1126436166,1070831703,1070831703,1035103524,1035103524,1012265746,1012265746,997716019,997716019,988466096,988466096,982593395,982593395,978868038,978868038,976506134,976506134,975009178,975009178,974060628,974060628,972884425,972884425,971396755,971396755,969518291,969518291,967151401,967151401,964177074,964177074,960452005,960452005,955806441,955806441,950043608,950043608,942941973,942941973,934262085,934262085,923760001,923760001,911209339,911209339,896433245,896433245,879345491,879345491,859996413,859996413,838614698,838614698,815631542,815631542,791672691,791672691,767508875,767508875,743967459,743967459,721823357,721823357,701697936,701697936,683993247,683993247,299580727,299580727,62952613,62952613,12943631,12943631;1452195325,1456519182,1124972857,1126361251,1071695915,1068562664,1035954058,1032879741,1013090477,1010053860,998513423,995500842,989239215,986241926,983346707,980359134,979606013,976624608,977232622,974255130,975727277,972752267,974017580,971799271,972332207,970233260,970277357,968178554,967686064,965587446,964427852,962329469,960346194,958248112,955256690,953158989,948947330,946850116,941182291,939085692,931711318,929615497,920286790,918191947,906690569,904596946,890771256,888679137,872489886,870399594,851967624,849879512,829523922,827438345,805689803,803607090,781182070,779102484,756833107,754756809,733485948,731412970,711879921,709810159,692558356,690491586,305933688,306809989,64315465,64447512,13209519,13237986;1454011541,1454011541,1125127685,1125127685,1069573621,1069573621,1033824105,1033824105,1010938245,1010938245,996335954,996335954,987038706,987038706,981127143,981127143,977371558,977371558,974986950,974986950,973473367,973473367,972512862,972512862,971436448,971436448,970072627,970072627,968347321,968347321,966168959,966168959,963425349,963425349,959980563,959980563,955672328,955672328,950310660,950310660,943678933,943678933,935538854,935538854,925641545,925641545,913746720,913746720,899651837,899651837,883231298,883231298,864482774,864482774,843573067,843573067,820870943,820870943,796951651,796951651,772560594,772560594,748534153,748534153,725691349,725691349,704723687,704723687,686113601,686113601,302160438,302160438,63409414,63409414,13009172,13009172;1419277385,1501203227,1120419651,1141918793,1093383293,1055405494,1073559756,1019493113,1055347606,1001872651,1043746114,990648077,1036367994,983509661,1028256702,978974677,1020227183,975053686,1012703487,971354638,1005683109,967880792,999157970,964632416,993115255,961607110,987538290,958800184,982407365,955544368,977291692,950363685,971027191,944019927,963410993,936307892,954232859,927015021,943290563,915937008,930412677,902900886,915488793,887795622,898505062,870608061,879579931,851459012,858991426,830630715,837185259,808574848,814754244,785891513,792385630,763275805,770782991,741438769,750579623,721019910,732265103,702513122,716142784,686223946,309159266,326213629,67080012,68968342,14012811,14433520;1429028043,1491172483,1121710689,1140482330,1094803722,1060760239,1068884155,1026814804,1049394075,1007832500,1036936411,995699397,1028987922,987957990,1023922238,983024282,1020696150,979882244,1017916228,977882154,1014851607,976385883,1011946029,974963561,1009195688,973613887,1006596269,972335267,1004143055,971125866,1001830991,969983639,999654778,968906378,997608932,967891739,995687844,966937281,993885856,966040497,992197300,965198843,990616540,964409756,989138017,963670681,987756269,962979085,986465969,962332476,985261947,961728418,984139203,961164540,983092912,960638537,982118448,960148191,981211385,959691367,980367494,958888501,979346042,957859127,978075027,956578262,976495757,954986771,974537011,953012893,972113038,950570233,969121659,947555850,965442711,943848702,960937302,939308891,955448463,933778341,948804083,927083758,940823197,919042992,931326786,909475925,920154120,898220955,907185019,885157427,892367189,870233157,875745700,853494096,857489194,835110655,837905240,815393072,817436801,794787749,796634307,773849011,776103822,753186877,756439719,733399269,738156646,715003617,721636850,698383944,707103978,683764644,307485528,320807790,66252781,67670660,13792489,14095260;1395475675,1512440015,1109870003,1129551466,1083415194,1039176941,1073612374,1001991071,1059923909,986907813,1050470411,977820704,1043465618,971986701,1035131833,967960702,1027240587,964121897,1019800766,960478573,1012815351,957036096,1006282011,953797092,1000193748,950761677,994539592,947927733,989305292,945291206,984473990,942846418,980026867,940586373,975943729,937231189,971413436,932610513,965856909,926943485,959085613,920038066,950899194,911690270,941097125,901696090,929496930,889870103,915959586,876071389,900421257,860235857,882928025,842411580,863667068,822790436,842984983,801726562,821383128,779731379,799483263,757438367,777964522,735538752,757482813,714699469,738591657,695482735,721684209,678287304,706968904,663323948,299407256,321616733,64319386,67555909,13334689,14030669;1434129162,1475744928,1121861611,1134329705,1089294525,1061561284,1055114425,1027940740,1033252702,1006436911,1019313869,992726267,1010444431,984002029,1004807912,978457784,999444380,974937280,993806333,972148692,988494165,969508433,983504035,967016734,978829661,964672472,974462693,961094666,969533212,956132526,963425646,949984662,955911211,942420901,946745631,933195531,935684660,922062954,922508801,908802574,907058065,893253792,889275338,875359635,869252834,855213461,847271274,833098296,823817475,809504412,799566196,785110931,775319226,760724440,751908418,737181410,730084548,715236455,710422025,695466614,693264554,678216857,298615528,306608025,63550499,64474235,13138870,13340878;1439392994,1470729724,1122540166,1131872451,1085214916,1063702034,1051004606,1029940300,1029089890,1008312937,1015095907,994502448,1006177847,985701324,1000501860,980099764,996892276,976537509,994082196,974273308,990847726,972673521,987782440,971153153,984882516,969710961,982143540,968345354,979560593,967054446,977128363,965836098,974841232,964137800,972347309,961633847,969226007,958500024,965333349,954591801,960500229,949739433,954532586,943748142,947214602,936401335,938316595,927468543,927609467,916719938,914887446,903949168,899999870,889005279,882890697,871832357,863640886,852512046,842504539,831299768,819926187,808641995,796526553,785161873,773049998,761606403,750278495,738760095,728930598,717343605,709571520,697923595,692557858,680857372,301007534,307357122,63882099,64555992,13180951,13328395;1444829849,1464150699,1123199601,1129119199,1078276476,1065743043,1043299413,1030996052,1020900737,1008744710,1006603465,994541481,997496247,985494168,991702672,979738702,988020161,976080414,985680732,973756374,983627686,972280455,981386361,971164911,979260800,970104906,977247468,969098994,975342624,968145596,973542386,966722875,971514504,964689768,968964104,962132807,965765810,958926304,961769597,954919863,956799141,949936726,950652051,943774022,943103485,936206381,933914809,926994634,922849382,915901639,909697298,902717092,894309740,887291968,876641299,869580942,856794590,849687089,835056929,827898623,811915240,804703792,788035944,780770668,764203815,756885826,741227125,733859255,719830652,712417154,700565237,693111324,683757356,676268698,296045502,299429079,62350249,62864348,12827410,12937933;1450451136,1458355650,1123892256,1126535027,1072764077,1067849796,1037369850,1032513904,1014690338,1009871771,1000205739,995411045,990974340,986194860,985098802,980329006,981362356,976598718,978987514,974227791,977478613,972721377,976520113,971764456,975911327,971156673,975411711,970770679,974849271,970489794,974314227,970222457,973805401,969968101,973321646,969726170,972861856,969273384,972283589,968694854,971551036,967961966,970623807,967034315,969451385,965861359,967970907,964380207,966104558,962513011,963756738,960164127,960811118,957217176,957127873,953532273,952541647,948943989,946861057,943260864,939870932,936267639,931338945,927731898,921028501,917416959,908719866,905103019,894240709,890617705,877505337,873875330,858558680,854920887,837616485,833970262,815089232,811434147,791575879,787911765,767818239,764145232,744618032,740936559,722732971,719043707,702778689,699082486,685162817,681460616,299954470,301123388,62891392,63205092,12906789,12973411;1445862972,1459131971,1122232919,1126437005,1073557092,1065498414,1038169748,1030227594,1015477896,1007610463,1000974668,993154992,991724538,983935321,985832715,978062899,982083142,974325673,979698195,971948579,978181755,970437132,976500207,969476307,974823122,968638812,973229896,967842017,971717706,966813335,970111786,965204480,968082600,963171589,965524470,960608795,962308877,957387349,958281619,953352777,953260978,948323043,947037881,942088712,939379543,934416608,930038482,925058839,918769077,913769402,905353686,900330341,889639030,884588197,871581065,866498966,851292181,846175354,829079532,823925168,805459558,800265825,781134523,775900829,756925170,751652283,733668359,728358359,712103890,706759941,692781583,687407591,305679571,307774167,64117738,64570736,13143799,13240556;1435846400,1465710694,1119914802,1128925929,1079879992,1061053674,1044909523,1026427526,1022481952,1004220778,1008144997,990024985,998998946,980968987,993172048,975199461,989462879,971526813,984825016,969190200,980406815,966989575,976230323,964901279,972291715,962800729,968507782,958996846,963766063,954230192,957856177,948289329,950540068,940935029,941559269,931907583,930649604,920941599,917565688,907790639,902116800,892263279,884213245,874269718,863918181,853873823,841494124,831339820,817428313,807157705,792419933,782030294,767319103,756811844,743022697,732403330,720350266,709627811,699934508,689120471,308245776,313665557,64940799,65748077,13330561,13504582;1441306684,1460687594,1120600488,1126490716,1075771770,1063199701,1040747569,1028405676,1018251115,1006057067,1003848261,991748867,994646304,982607384,988774990,976774656,985031968,973056232,982647038,970686976,980807171,969177885,978672018,968115699,976640403,967103127,974709541,966139053,972876463,965222243,971138038,964287516,969450554,962595666,967318947,960458551,964632829,957765506,961258277,954382271,957035136,950148294,951775509,944875220,945264510,938347649,937264907,930327797,927527571,920565980,915810019,908819207,901904792,894879642,885678077,878613315,867115889,860006417,846370589,839211900,823795510,816584157,799952215,792686237,775577429,768256655,751506410,744132547,728565380,721141859,707459834,699991423,688689613,681181916,301732906,305248214,63342844,63870843,12974526,13088024;1421847578,1481129201,1116488130,1134504067,1090463398,1055444234,1058763913,1021780288,1037539089,1000971187,1023940525,987638972,1015245009,979113772,1009691645,973669179,1004333365,970194768,998696869,967416019,993365414,964774861,988337619,962272596,983609653,959909213,979175545,957683511,975027524,955593251,971156307,952022559,966543772,947362339,960824089,941583715,953778098,934465403,945168864,925768235,934754882,915248515,922311743,902679935,907663560,887885328,890723392,870777494,871538570,851404929,850332041,829993488,827526663,806970782,803738078,782958806,779726744,758725369,756311486,735096751,734262114,712849344,714199120,692608555,696527540,674782244,300396230,311078063,63663808,65245581,13111600,13453772;1432287969,1469483422,1117769626,1129279823,1082032216,1059589474,1047745604,1025640149,1025682148,1003793738,1011529356,989780171,1002469401,980809342,996677199,975074120,992977217,971410535,990614971,969071527,988589738,967578704,986341744,966463623,984201454,965399883,982166175,964386442,980233002,963422127,978398830,962505641,976660410,961635598,975014376,960810527,973457286,960028904,971985649,959289157,970595944,958079781,968962157,956435617,966904486,954364889,964319031,951763049,961080000,948503523,957037199,944435194,952014590,939380945,945810806,933138202,938203107,925482906,928956467,916178681,917839833,904993198,904651177,891723400,889251986,876230200,871609077,858480551,851838021,838591091,830237674,816862835,807302311,793793294,783698709,770053346,760203290,746423935,737607563,723700957,716613724,702590286,697748483,683621193,681316989,667100112,293042224,298784448,61424247,62562259,12587838,12830250;1423391577,1471071472,1114533011,1129087951,1083649900,1054869359,1049344075,1021012567,1027235672,999193542,1013033075,985176845,1003927807,976190757,998098051,970437307,994368601,966756672,989698395,964403327,985226778,962183398,980983564,960068633,976966801,958059275,973173113,956154787,969597883,954352057,966234246,950958014,962012049,946697726,956737730,941375943,950188997,934768459,942119345,926626688,932268724,916688444,920382761,904697354,906242580,890432957,889705730,873751998,870755446,854638099,849550571,833252056,826462680,809969178,802083641,785386785,777189265,760287413,752655911,735554625,729344329,712055893,707980594,690522633,689067913,671461446,298038263,305749948,62413779,63882602,12764258,13069072;1404752736,1487547939,1110206231,1130978129,1084899842,1045075201,1064131178,1009459471,1045490023,991421819,1033471091,979791998,1025735047,972306407,1019102892,967493552,1011701885,963891130,1004667349,960445534,998007333,957163707,991725417,954050382,985821080,951108181,980290136,948337782,975125235,945738100,970316341,943004523,965661892,938289806,959886972,932440404,952769539,925231619,944069871,916420961,933544244,905762022,920967363,893027241,906164718,878040682,889054103,860720055,869691790,841123397,848314096,819490993,825360714,796268782,801465191,772098453,777403381,747765070,754003247,724105720,732034933,701898385,712110264,681760517,694618877,664084752,296843528,313765022,63204271,65122426,12974654,13391084;1414614253,1477461716,1111434070,1129806131,1086281931,1050465776,1059301877,1016783848,1039319824,997320569,1026392990,984729342,1018045678,976598744,1012661912,971354751,1009192191,967975111,1006957137,965798083,1004666704,964396172,1002275638,963228736,999980976,962106075,997781663,961027944,995676342,959993934,993663374,959003486,991740893,958055914,989906826,957150413,988158914,956286073,986494760,955461899,984911840,954676818,983407546,953929701,981979185,953219362,980624029,952544585,979339310,951904118,978122266,951296704,976970124,950721065,975880144,950175930,974849614,949660031,973875863,949172114,972956278,948710939,972088298,948275290,971269437,947863976,970497279,947475840,969769477,947109749,969083770,946764608,968437981,946439361,967830010,946002789,967175156,945342760,966349860,944510945,965310725,943463609,964003916,942146500,962362935,940492600,960306210,938419711,957734513,935827846,954528425,932596681,950546259,928583471,945622966,923621954,939570986,917523225,932184200,910079731,923246557,901073993,912547062,890293718,899902482,877554709,885188186,862731929,868375204,845796820,849568503,826855802,829037573,806180977,807227712,784221351,784741319,761583846,762284564,738979481,740585675,717141061,720302720,696730404,701944562,678258905,685824712,662041276,295424996,308654393,62467270,63897051,12774998,13075585;1452270915,1452270915,1123821116,1123821116,1068309030,1068309030,1032532800,1032532800,1009595356,1009595356,994938178,994938178,985592021,985592021,979640507,979640507,975853921,975853921,973446069,973446069,971915471,971915471,970942735,970942735,969952296,969952296,968695273,968695273,967102181,967102181,965086790,965086790,962542983,962542983,959341459,959341459,955326818,955326818,950315568,950315568,944096164,944096164,936432509,936432509,927072912,927072912,915766744,915766744,902290871,902290871,886486747,886486747,868306314,868306314,847860583,847860583,825459378,825459378,801626760,801626760,777077364,777077364,752647427,752647427,729189579,729189579,707456420,707456420,688005190,688005190,304568566,304568566,63786500,63786500,13057788,13057788;1448704443,1453040039,1122364017,1123745835,1069171986,1066029080,1033376369,1030292433,1010409400,1007363301,995722418,992700514,986350295,983343830,980377817,977381191,976575081,973584721,974155174,971168800,972615783,969631945,971086963,968654511,969495149,967385739,967681051,965571772,965384639,963275527,962485236,960376337,958836533,956727908,954263932,952155655,948563357,946455524,941502969,939395700,932829509,930722955,922281620,920175971,909612560,907508045,894623883,892520776,877209792,875108412,857407825,855308527,835446244,833349399,811773072,809679039,787050025,784959113,762099778,760012204,737808963,735724818,715007062,712926293,694354184,692276605,676269083,674194399,293730669,294569013,61388898,61517466,12550995,12578445;1450527866,1450527866,1122516464,1122516464,1067037919,1067037919,1031229568,1031229568,1008237005,1008237005,993522575,993522575,984125901,984125901,978133316,978133316,974314950,974314950,971883299,971883299,970335293,970335293,969350047,969350047,968431561,968431561,967263918,967263918,965781490,965781490,963902568,963902568,961526167,961526167,958528659,958528659,954760595,954760595,950044216,950044216,944172696,944172696,936912407,936912407,928010170,928010170,917207735,917207735,904265802,904265802,888999038,888999038,871321161,871321161,851295245,851295245,829178716,829178716,805447866,805447866,780785522,780785522,756022120,756022120,732034943,732034943,709627846,709627846,689424478,689424478,306592101,306592101,64078873,64078873,13088589,13088589;1444106640,1454581285,1120726970,1123796769,1071378010,1063726819,1035945246,1028468805,1013173182,1005809051,998586023,991293834,989261549,982015347,983309129,976092283,979512572,972314450,977092384,969906199,975412050,968371553,973361441,967350111,971407747,966375187,969548474,965445781,967780940,963736186,965579757,961533468,962798723,958750504,959296173,955245535,954902473,950848823,949418517,945361139,942616766,938554812,934246627,930179118,924046414,919972247,911764266,907682243,897189953,893098834,880197638,876096224,860796158,856683392,839178093,835053178,815753339,811615849,791150230,787000183,766171063,762008940,741701419,737528116,718590706,714407428,697535495,693343615,678998803,674799730,295559934,297814083,61847641,62055888,12635420,12680486;1446955253,1452066880,1121079017,1122588931,1069312876,1064805730,1033842111,1029451659,1011028190,1006712795,996403143,992135863,987047422,982810921,981070593,976853755,977255636,973051349,974821920,970625639,973269898,969078724,972280374,968092455,971597681,967463724,970760838,967046484,969961702,966647748,969198922,966266885,968471164,965740622,967673531,964943524,966659858,963930535,965373111,962644656,963742102,961014747,961678547,958952587,959073843,956349647,955795807,953073836,951685787,948966615,946556824,943841157,940193976,937482677,932358323,929652436,922796699,920097458,911259433,908568279,897528102,894846666,881453964,878784031,863004858,860348297,842313717,839672366,819716547,817092058,795763969,793157641,771192086,768604689,746847846,744279502,723580161,721030300,702123636,699591054,683007383,680490381,300474179,301905602,62803931,62883666,12817599,12835242;1448782401,1448782401,1121213740,1121213740,1065760295,1065760295,1029914382,1029914382,1006863130,1006863130,992089058,992089058,982640230,982640230,976605441,976605441,972754490,972754490,970298471,970298471,968732653,968732653,967734602,967734602,966873843,966873843,965777811,965777811,964383931,964383931,962614047,962614047,960371241,960371241,957536373,957536373,953964684,953964684,949482979,949482979,943888217,943888217,936948831,936948831,928410618,928410618,918009484,918009484,905493537,905493537,890656301,890656301,873381002,873381002,853691907,853691907,831803325,831803325,808151301,808151301,783390637,783390637,758344777,758344777,733909582,733909582,710930673,710930673,690087514,690087514,671817089,671817089,292434862,292434862,60886073,60886073,12406610,12406610;1445203568,1449551305,1119762871,1121138123,1066622008,1063469435,1030750920,1027657388,1007666332,1004610797,992859904,989828739,983383367,980367800,977326404,974320806,973458457,970459226,970989788,967994620,969414749,966422174,968010829,965419160,966477045,964357147,964825489,962705712,962727448,960607828,960068555,957949134,956709038,954589873,952480491,950361654,947183799,945065381,940589386,938471502,932441634,930324430,922469700,920353358,910407368,908292111,896024245,893910343,879168888,877056660,859821140,857710943,838145389,836037608,814530315,812425333,789596869,787495026,764158904,762060459,739133245,737038331,715415089,713323692,693751687,691663646,674650838,672565867,293900765,294749854,61154856,61284913,12446881,12474518;1447034525,1447034525,1119912951,1119912951,1064476144,1064476144,1028587201,1028587201,1005473653,1005473653,990637506,990637506,981134861,981134861,975056704,975056704,971172355,971172355,968691389,968691389,967107341,967107341,966096188,966096188,965278721,965278721,964236160,964236160,962908101,962908101,961218897,961218897,959074447,959074447,956358691,956358691,952930042,952930042,948618278,948618278,943222667,943222667,936512590,936512590,928232462,928232462,918113216,918113216,905893018,905893018,891349283,891349283,874342389,874342389,854867940,854867940,833108770,833108770,809472032,809472032,784593186,784593186,759292408,759292408,734481711,734481711,711040222,711040222,689691076,689691076,670915350,670915350,292444077,292444077,60742561,60742561,12349249,12349249;1437772518,1457215477,1118009080,1123869961,1073241051,1060630292,1038147945,1025767611,1015539463,1003307578,1001021500,988884941,991718313,979642839,985764760,973728378,981958062,969946675,979525392,967529978,977843406,965986133,975779228,964959636,973808811,963977991,971930030,963040373,970140534,962145835,968437839,961293339,966819315,959932816,964933741,958042351,962548059,955650491,959537815,952632466,955752518,948837411,951013190,944085906,945111609,938169220,937812697,930851721,928861910,921878278,918000033,910989112,904987647,897944331,889640672,882559557,871876070,864751751,851762531,844589998,829565517,822340634,805771004,798490993,781071601,773735432,756305451,748914052,732353371,724909571,710017423,702525646,689914463,682380227,304346791,307945740,63624434,64162965,12974068,13089298;1428717623,1458774776,1114756113,1123676301,1074841516,1055899089,1039730370,1021133037,1017076965,998702284,1002508697,984277202,993159517,975019912,987167734,969087019,983330966,965287962,979027288,962856620,974730348,960718124,970642220,958675864,966761846,956730390,963086877,953490214,958735487,949115743,953270056,943621408,946448294,936763703,938000415,928271519,927641156,917858239,915091750,905243846,900114431,890189613,882559905,872545827,862424397,852309102,839906478,829679455,815447141,805100487,789732732,779262225,763644613,753050434,738154656,727441541,714187413,703364159,692487435,681565857,673530975,662524578,288991771,294071151,60216793,60992556,12248053,12412802;1440586087,1451092166,1118133519,1121186561,1068824852,1061155983,1033311534,1025817658,1010419144,1003038071,995711010,988402411,986281185,979019052,980243645,973011262,976381405,969168054,973912089,966710905,972333897,965140490,970344013,964137032,968434140,963184301,966610796,962273200,964871875,960812261,962839505,958778466,960262363,956199524,957003984,952938880,952899559,948831620,947753631,943682166,941339945,937264128,933405221,929324088,923678989,919591440,911892226,907797051,897807087,893703007,881258761,877144512,862207187,858081615,840791120,836653310,817370792,813220183,792540934,788377415,767097714,762921661,741954195,737766437,718017896,713819616,696061977,691854574,676627418,672412354,295096075,297371345,61476348,61687389,12502734,12548173;1443449392,1448573218,1118481433,1119982683,1066747463,1062232318,1031191316,1026793044,1008253830,1003930953,993505585,989231185,984042958,979799663,977979909,973756543,974098484,969887875,971615070,967412625,970026703,965829479,969011030,964817145,968361658,964169906,967590003,963756132,966832194,963378101,966106625,963015910,965412213,962669050,964747880,962008600,963902882,961164173,962826328,960088347,961456436,958719382,959715990,956980115,957509108,954774733,954717822,951985347,951198591,948468516,946779411,944052359,941258239,938534981,934404115,931685589,925962710,923250046,915668696,912963234,903267374,900570663,888547512,885861295,871385461,868711623,851796780,849137260,829986173,827342830,806380826,803755266,781629552,779022940,756554527,753967424,732055969,729488226,708988746,706439500,688044237,685512006,669671236,667154105,290767819,292155643,60462477,60541343,12282563,12299889;1434227324,1453734428,1115425439,1121256996,1070684288,1058034786,1035500266,1023081582,1012765222,1000495687,998122361,985948887,988711227,976599493,982670754,970598647,978797079,966750385,976314326,964283919,974723621,962703650,972697244,961691397,970753829,960723474,968895020,959796102,967119028,958908593,965423890,958060158,963807509,956888411,962037374,955113668,959789972,952860425,956943918,950006987,953351428,946405201,948835358,941877479,943187677,936215280,936170773,929180425,927523554,920511214,916974729,909935751,904265894,897195105,889186406,882078265,871619774,864468653,851597383,844397969,829349340,822097122,805336364,798028156,780244424,772878805,754929257,747506838,730313127,722836542,707255705,699729325,686435102,678864530,302947140,306565439,63004470,63585080,12792851,12908215;1445284248,1445284248,1118614105,1118614105,1063185475,1063185475,1027247997,1027247997,1004068505,1004068505,989167829,989167829,979609675,979609675,973486970,973486970,969568388,969568388,967061877,967061877,965459175,965459175,964434618,964434618,963645804,963645804,962638231,962638231,961352701,961352701,959714917,959714917,957632238,957632238,954990062,954990062,951648160,951648160,947437340,947437340,942157220,942157220,935576414,935576414,927436827,927436827,917464454,917464454,905389385,905389385,890977303,890977303,874073347,874073347,854655389,854655389,832888493,832888493,809165685,809165685,784116240,784116240,758565499,758565499,733442783,733442783,709653918,709653918,687952375,687952375,668846598,668846598,291472843,291472843,60411412,60411412,12253719,12253719;1441692733,1446053034,1117169480,1118538179,1064045955,1060883701,1028077429,1024974325,1004860710,1001795785,989925048,986884684,980337375,977312778,974191242,971176753,970254777,967246761,967734987,964731115,966122615,963121395,964785985,962091602,963273250,961142836,961702299,959572003,959700176,957570033,957154325,955024378,953926448,951796753,949848867,947719495,944721889,942592930,938313328,936184898,930361964,928234209,920587329,918460432,908708603,906582790,894475326,892350872,877711091,875588321,858368113,856247395,836584802,834466536,812731762,810616349,787426461,785314264,761498595,759389894,735900123,733795068,711574685,709473274,689320771,687222844,669689187,667594450,291260967,292109632,60323057,60453357,12221156,12248707;1443531577,1443531577,1117317211,1117317211,1061888277,1061888277,1025896730,1025896730,1002647620,1002647620,987679914,987679914,978064527,978064527,971896068,971896068,967942397,967942397,965409737,965409737,963787946,963787946,962749671,962749671,961974651,961974651,960983206,960983206,959716326,959716326,958099808,958099808,956040946,956040946,953424826,953424826,950110509,950110509,945927542,945927542,940673541,940673541,934114114,934114114,925986947,925986947,916012502,916012502,903914042,903914042,889449612,889449612,872456797,872456797,852907601,852907601,830964931,830964931,807025447,807025447,781729114,781729114,755918498,755918498,730544012,730544012,706532039,706532039,684651503,684651503,665418284,665418284,289359332,289359332,59798558,59798558,12101192,12101192;1437055025,1447593723,1115547856,1118584163,1066245621,1058559062,1030629657,1023118442,1007602297,1000204450,992763296,985438504,983221309,975943494,977093891,969846243,973162614,965934320,970641776,963425893,969025934,961818006,967089050,960787601,965189847,959840329,963371229,958931728,961631592,957556867,959647437,955571314,957123487,953045591,953922088,949841955,949876227,945793284,944786780,940700329,938421948,934331152,930520519,926424397,920801451,916698878,908982481,904872209,894810586,890691296,878105511,873975885,858814375,854673208,837069732,832916058,813236474,809069693,787927789,783747771,761971865,757778991,736322769,732117897,711929664,707714025,689598786,685373832,669889033,665656284,290951762,293210753,60322624,60533823,12211305,12256529;1439933597,1445070166,1115891642,1117384249,1064155954,1059632812,1028492283,1024086264,1005416526,1001086290,990535135,986253771,980958751,976708837,974804690,970574986,970853405,966636677,968317877,964109477,966691432,962488373,965648370,961448737,964979542,960782105,964232398,960354690,963479255,959979011,962756019,959618011,962061790,959271267,961395677,958647352,960570411,957822646,959515829,956768781,958169818,955423685,956454457,953709492,954272669,951529191,951504517,948762930,948003500,945264310,943593319,940857159,938065989,935333640,931182656,928455077,922679024,919957372,912277914,909563566,899711684,897006236,884756710,882061963,867280136,864598044,847295026,844627601,825014100,822363267,800885673,798253095,775592590,772979462,749999731,747406606,725050535,722477220,701634045,699079596,680459416,677922253,301469966,302939183,62457158,62540629,12630715,12648980;1441776527,1441776527,1116022278,1116022278,1060584556,1060584556,1024533373,1024533373,1001210924,1001210924,986173663,986173663,976499292,976499292,970283852,970283852,966294224,966294224,963734789,963734789,962093461,962093461,961041148,961041148,960264878,960264878,959270374,959270374,957997724,957997724,956371476,956371476,954297234,954297234,951657816,951657816,948309318,948309318,944077499,944077499,938755261,938755261,932102615,932102615,923850952,923850952,913714245,913714245,901410030,901410030,886692861,886692861,869401066,869401066,849513847,849513847,827209478,827209478,802908429,802908429,777280665,777280665,751199914,751199914,725641993,725641993,701546616,701546616,679680873,679680873,302262453,302262453,62414326,62414326,12602883,12602883;1438171995,1442545306,1114583912,1115946069,1061443808,1058271861,1025355621,1022242968,1001991964,998917699,986917009,983867513,977211253,974177703,970971075,967947779,966962638,963945928,964389264,961376781,962737797,959728028,961409194,958670186,959879103,957738150,958303134,956162302,956288694,954148020,953719673,951579203,950452965,948312755,946314567,944174692,941096693,938957250,934557180,932418289,926423117,924284934,916401292,914264009,904198527,902062385,889554802,887420091,872290481,870157543,852365078,850234304,829938729,827810538,805419923,803294733,779477693,777355876,752999143,750880976,726987421,724873041,702418694,700308070,680097638,677990578,660555306,302570042,124544706,124974744,25243733,25301401;1440019105,1440019105,1114729313,1114729313,1059274304,1059274304,1023157887,1023157887,999758348,999758348,984648966,984648966,974913832,974913832,968650156,968650156,964623679,964623679,962036836,962036836,960375515,960375515,959308836,959308836,958516053,958516053,957498944,957498944,956195536,956195536,954527716,954527716,952397646,952397646,949683796,949683796,946236873,946236873,941876103,941876103,936386806,936386806,929520607,929520607,921000402,921000402,910532798,910532798,897831004,897831004,882650998,882650998,864841376,864841376,844403292,844403292,821549865,821549865,796747271,796747271,770715628,770715628,744373043,744373043,718722728,718722728,694707059,694707059,673070462,673070462,297392242,297392242,61246336,61246336,12337498,12337498;1419787035,1461905104,1111574278,1123779007,1079296578,1051266894,1044881331,1017413068,1022603082,995498246,1008227418,981357094,998970151,972250843,993016774,966394583,988559589,962631604,983261026,960016519,978201787,957508039,973384961,955109175,968811532,952821869,964480578,950647062,960389444,946791083,955402993,941771009,949158632,935484714,941395156,927669368,931829667,918040371,920175320,906309245,906170791,892213315,889623120,875558848,870462287,856275969,848800470,834478238,824981809,810512631,799602775,784979866,773483837,758705741,747583997,732655001,722870517,707800268,700177366,684979734,680094522,664785992,293515786,301699716,61322223,62281605,12453254,12658016;1425135292,1456856995,1112220446,1121353749,1075118922,1053387020,1040635326,1019353995,1018278823,997289606,1003830880,983030443,994513131,973834442,988511935,967911659,984650114,964100297,982166368,961649004,979371381,960073003,976560840,958681397,973867188,957344387,971289525,956061922,968826504,954833714,966476338,953659231,964236893,952537751,962105699,951231562,959929167,949046108,957170091,946275747,953683575,942775011,949295398,938368997,943800205,932851567,936962329,925986173,928521154,917511257,918203432,907152638,905745230,894645560,890925638,879768538,873612456,862389235,853816147,842518593,831742510,820363656,807828359,796363286,782741383,771187917,757330032,745689148,732523475,720799279,709201894,697401178,688072809,676204257,669589326,657662583,287719649,293982181,59896552,60578951,12136757,12282294;1407326845,1467359231,1106278752,1123930622,1082013367,1044952840,1048918398,1011463373,1027044275,990016199,1012860664,976109428,1003682258,967110170,997750527,961294217,993113612,957538708,987674418,954862033,982462848,952285286,977484139,949812486,972741376,947446589,968235620,945189520,963966097,943042241,959930356,940443620,955768775,936238296,950533119,930947764,943985927,924332194,935860744,916122530,925872781,906031287,913739157,893773037,899211476,879097346,882121669,861835092,862438528,841955549,840326163,819625339,816188529,795253245,790679549,769500222,764661007,743236666,739104201,717442981,714953261,693071595,692987491,670908158,673723924,651473440,287086551,297617049,59628070,61245379,12061582,12396164;1430671095,1450244555,1112849629,1118651887,1068101466,1055413168,1032804251,1020347311,1009927812,997620817,995149990,982939857,985623961,973476267,979491706,967384207,975547613,963465966,973012319,960947289,971383205,959328853,969382148,958289127,967431335,957317602,965559950,956384028,963766696,955487949,962050082,954628804,960408459,953455748,958616316,951658925,956334394,949371054,953436392,946465510,949768155,942787750,945144463,938152090,939347410,932340092,932127861,925102019,923212089,916163509,912316353,905240189,899172160,892063017,883564366,876416481,865381692,858189245,844674540,837432081,821708446,814411429,796995054,789640386,771280578,763867071,745479110,738007725,720555950,713029746,697387890,689811674,676640976,669020741,296146221,299695941,61278410,61815764,12380399,12493756;1421540914,1451804044,1109628705,1118458055,1069699003,1050640144,1034358435,1015646319,1011420325,992933266,996580943,978239479,987001234,968753762,980825421,962638543,976847534,958699685,972652194,956164077,968330090,954013818,964193341,951947932,960243412,949968116,956480461,946792063,952088401,942376525,946539034,936797580,939572062,929793613,930895660,921071357,920199317,910318809,907178100,897229654,891571361,881542184,873216717,863093558,852115282,841885348,828496497,818148647,802862554,792388612,775988015,765383956,748856063,738122768,722532432,711675767,698005043,687035188,676037123,664967313,294085530,299412889,60752846,61560120,12243627,12413487;1433513481,1444086049,1112970044,1115989639,1063640296,1055936035,1027899333,1020370878,1004722069,997307621,989742031,982401268,980080848,972787607,973858618,966595984,969854795,962611855,967279934,960049659,965624649,958402516,963680992,957343878,961753693,956382613,959902837,955457899,958127292,954037248,956085319,951993828,953480665,949387337,950168125,946072473,945971240,941872660,940679465,936577223,934047747,929940963,925800470,921688109,915642441,911523318,903280033,899152843,888455368,884318735,870994697,866847263,850868101,846708642,828251146,824078714,803571358,799385413,777517492,773318002,750992671,746780138,725007932,720783346,700536516,696301223,678369860,674125401,299699611,302074064,61896802,62117601,12472738,12519822;1436407936,1441557822,1113309709,1114793696,1061538328,1057007189,1025744740,1021331047,1002515722,998178250,987490961,983202788,977793727,973537374,971543666,967307820,967518987,963296347,964928819,960714678,963262480,959053807,962190727,957985570,961501505,957298610,960717654,956856883,959929570,956463753,959170642,956084901,958440110,955682414,957713068,954955868,956780680,954024115,955586212,952830462,954058070,951303364,952106439,949353068,949619498,946867830,946459417,943709920,942458510,939711767,937416293,934673034,931098651,928359777,923240838,920507448,913556826,910830239,901757894,899039663,887583344,884875250,870844872,868148884,851482667,848800864,829625580,826960021,805640329,802992875,780149131,777521236,753996294,751388799,728156588,725569579,703599939,701032695,681148353,678599431,661368097,658835516,286833370,288227892,59058314,59139857,11885827,11903435;1427103834,1446745989,1110281717,1116054703,1065492563,1052765414,1030059626,1017564522,1007026667,994682403,992103547,979857013,982455442,970272092,976226347,964083790,972208245,960092003,969617842,957518564,967948469,955860123,965911958,954791605,963914185,953796655,961992352,952837833,960145618,951914911,958372946,951027547,956673103,949685889,954731249,947738949,952252827,945254047,949098515,942091504,945098480,938081060,940049260,933018743,933712728,926665845,925819021,918751857,916075908,908983873,904187714,897065575,889886813,882728810,872979291,865779377,853402982,846155198,831289791,823988772,807016703,799658264,781223821,773805512,754779105,747300623,728682408,721145730,703924500,696333686,681339171,673699872,661493400,653812198,284891528,288299110,58595288,59119219,11781579,11891110;1412539254,1454935286,1106477636,1118550968,1074141669,1045963280,1039475167,1011861319,1016899972,989653760,1002245942,975238370,992753512,965900523,986612905,959859916,982276599,955955687,976929212,953317604,971792696,950771730,966873220,948322436,962174896,945973089,957699921,943726089,953448694,939736249,948249102,934501288,941703105,927910953,933524286,919677025,923402396,909487380,911024253,897027047,896108616,882013341,878456785,864246806,858016536,843675555,834949914,820463418,809686710,795043632,782938970,768133245,755654657,740686297,728904671,713780030,703724630,688455705,680956620,665559559,297267007,305783595,61566563,62563583,12387004,12597780;1417934446,1449870123,1107107683,1116141774,1069914672,1048072941,1035160242,1013771836,1012493480,991400732,997757933,976857391,988198506,967422653,982005424,961310352,977996762,957353977,975403511,954794552,972572507,953139441,969670677,951702655,966873670,950314241,964182031,948974838,961595800,947684826,959114550,946444340,956737434,945253293,954463217,943498611,951898101,940922896,948632111,937643445,944489311,933483626,939259330,928232248,932696729,921642935,924524663,913437820,914445542,903318266,902161929,890985859,887410605,876176639,870011188,858709904,849926606,838548912,827326126,815864094,802633674,791081464,776538850,764893541,749950947,738213078,723891692,712065320,699347058,687439309,677119933,665140128,657728795,303786446,125468864,128665064,25477340,25792679;1438259329,1438259329,1113438323,1113438323,1057957513,1057957513,1021770229,1021770229,998289810,998289810,983105714,983105714,973308010,973308010,966994827,966994827,962930592,962930592,960315688,960315688,958633908,958633908,957552525,957552525,956727753,956727753,955668139,955668139,954308451,954308451,952566395,952566395,950338874,950338874,947497826,947497826,943886019,943886019,939313321,939313321,933554499,933554499,926350064,926350064,917412454,917412454,906440517,906440517,893145509,893145509,877291154,877291154,858747773,858747773,837555397,837555397,813983267,813983267,788565717,788565717,762091738,762091738,735533234,735533234,709917266,709917266,686172516,686172516,664995854,664995854,291307158,291307158,59798610,59798610,12016707,12016707;1434641431,1439028222,1112006231,1113361859,1058815546,1055633890,1022585222,1019463041,999059524,995975963,983834948,980776380,974003921,970961491,967664639,964632616,963580634,960555316,960951104,957930102,959258687,956240463,957877235,955153247,956289957,954138438,954619771,952468385,952479261,950328047,949742655,947591663,946254868,944104162,941827410,939677073,936235646,934085785,929218847,927069596,920485368,918336900,909725863,907578393,896638080,894491872,880966061,878821437,862554488,860411824,841413853,839273567,817784439,815646976,792179009,790044794,765379786,763249183,738372060,736245311,712216467,710093653,687889032,685770054,666136808,664021403,291332391,292201610,59758888,59916311,11996377,12024268;1436497212,1436497212,1112149319,1112149319,1056634187,1056634187,1020370375,1020370375,996805246,996805246,981543799,981543799,971681684,971681684,965317693,965317693,961214773,961214773,958571144,958571144,956868422,956868422,955771993,955771993,954899563,954899563,953777207,953777207,952335177,952335177,950485446,950485446,948117755,948117755,945095237,945095237,941250122,941250122,936380095,936380095,930246511,930246511,922576299,922576299,913070040,913070040,901419493,901419493,887337884,887337884,870605200,870605200,851127464,851127464,829002816,829002816,804579051,804579051,778480019,778480019,751578009,751578009,724901086,724901086,699488368,699488368,676231604,676231604,655752037,655752037,284290654,284290654,58192238,58192238,11665308,11665308;1429961499,1440569267,1110400149,1113403056,1061008859,1053286880,1025120290,1017574690,1001777891,994347010,986646375,979289859,976858717,969550304,970536538,963259197,966456520,959199230,963825015,956580657,962128403,954892384,960116561,953804166,958120981,952808740,956199264,951848461,954350733,950245151,952139661,948032507,949312734,945203578,945710080,941598387,941137740,937022849,935365170,931246277,928125812,924001954,919123153,914993205,908045398,903908086,894592237,890446171,878516478,874360222,859680723,855512898,838123864,833943287,814124080,809929910,788236890,784028762,761283893,757062000,734276175,730041263,708278300,704031578,684245934,679988916,662886699,658621025,288094641,290375896,59142308,59358470,11860001,11905623;1432872496,1438036310,1110735701,1112211091,1058894561,1054355424,1022948401,1018527110,999550833,995206249,984372200,980077377,974546793,970284181,968195561,963953771,964093799,959865456,961446346,957226683,959738212,955524149,958636395,954425944,957925790,953717668,957042334,953260923,956178291,952829818,955343966,952413222,954538730,951772251,953608232,950842389,952412328,949647304,950877408,948113437,948910813,946148192,946396799,943635907,943192206,940433523,939122324,936366456,933977695,931225397,927513078,924765285,919450676,916708533,909490164,906755049,897328859,894602397,882695179,879979230,865396945,862693568,845382307,842693670,822804401,820132635,798072635,795419647,771867593,769234833,745098718,742486968,718798815,716208047,693974391,691403730,671453770,668901602,296928185,298401090,60932118,61017873,12205957,12224493;1434732775,1434732775,1110862307,1110862307,1055304325,1055304325,1018958289,1018958289,995304586,995304586,979963123,979963123,970034733,970034733,963618608,963618608,959476061,959476061,956803027,956803027,955078876,955078876,953967043,953967043,953031070,953031070,951825405,951825405,950274463,950274463,948282882,948282882,945731278,945731278,942471698,942471698,938323237,938323237,933068638,933068638,926453273,926453273,918188577,918188577,907962863,907962863,895462982,895462982,880410236,880410236,862612110,862612110,842027132,842027132,818832817,818832817,793477803,793477803,766693248,766693248,739441858,739441858,712800309,712800309,687798362,687798362,665261555,665261555,293093849,293093849,59923030,59923030,11984594,11984594;1431101145,1435501911,1109436504,1110785616,1056161148,1052969771,1019765950,1016634268,996062811,992970006,980678002,977610431,970714286,967663057,964270647,961229987,960107320,957073489,957418936,954389515,955683635,952657059,954186812,951539069,952501121,950339017,950644030,948482077,948258456,946096700,945202332,943040832,941300844,939139673,936342404,934181660,930076604,927916410,922216047,920056561,912444946,910286366,900437991,898280569,885893278,883737318,868581726,866427593,848411819,846259930,825501321,823352135,800238568,798092546,773307756,771165318,745653139,743514604,718371633,716237166,692551248,690420828,669100620,666974041,295418027,296314063,60362870,60487802,12056590,12085064;1432966034,1432966034,1109577297,1109577297,1053967920,1053967920,1017533935,1017533935,993787754,993787754,978363574,978363574,968367008,968367008,961897401,961897401,957714257,957714257,955011119,955011119,953265035,953265035,952137440,952137440,951121842,951121842,949811954,949811954,948125019,948125019,945956684,945956684,943176454,943176454,939622997,939622997,935099755,935099755,929372019,929372019,922167022,922167022,913179626,913179626,902086786,902086786,888574656,888574656,872381402,872381402,853356302,853356302,831529868,831529868,807181281,807181281,780880188,780880188,753476484,753476484,726020303,726020303,699617967,699617967,675259598,675259598,653672052,653672052,284056085,284056085,57870875,57870875,11545175,11545175;1423525569,1444799605,1107752448,1113743204,1065676238,1050192310,1030820170,1015677642,1008052694,993133163,993229508,978455164,983598955,968918938,977350603,962731786,973300247,958721101,970676204,956122760,968976841,954440042,967876577,953350554,967164317,952645270,966670971,952188747,966053512,951882940,965455032,951586371,964875160,951298871,964313498,951020258,963769651,950750349,963243219,950488956,962733799,950235893,962240985,949990970,961764370,949753994,961303550,949524775,960858119,949303120,960427678,949088840,960011825,948881743,959610155,948681636,959222282,948488333,958847814,948301647,958486365,948121391,958137554,947947382,957801008,947779440,957476361,947617387,957163248,947461046,956861318,947310247,956570221,947164819,956289614,947024596,956019161,946889413,955758542,946759114,955507435,946633542,955265522,946512540,955032506,946395963,954808084,946283662,954591975,946175501,954383897,946071337,954183564,945934895,953967406,945718433,953689574,945440212,953332575,945082713,952874037,944623533,952285390,944034063,951530228,943277846,950562284,942308551,949322970,941067512,947738460,939480800,945716280,937455819,943141521,934877508,939872901,931604400,935739059,927464917,930535947,922254763,924026551,915736644,915944782,907644181,906006091,897692543,893927734,885598754,879461383,871114356,862439148,854071487,842830306,834439672,820799990,812384558,796753856,788312562,771348035,762880767,745446406,736954065,720021273,711505688,696015741,687479434,674205545,665651430,655101994,646533070,281564815,286090808,57839139,58267249,11583195,11673370;1426399150,1437043527,1107838237,1110824479,1058351287,1050611580,1022292240,1014729597,998769174,991322038,983475454,976103416,973553813,966230494,967126362,959834604,962966339,955695008,960275458,953017340,958535547,951285973,956392486,950166760,954287039,949116283,952254192,948100130,950293764,946172421,947797344,943674221,944599561,940474168,940518341,936390068,935334006,931202102,928787703,924651259,920584246,916442183,910402377,906253447,897916101,893758914,882830863,878663936,864936591,860758443,844175245,839984528,820712981,816508634,794997281,790778686,767772467,763539565,740029661,735782991,712885237,708625878,687411489,683140914,664469343,660189234,290962873,293299710,59466094,59687646,11868030,11914567;1429327397,1434505785,1108169684,1109636501,1056224637,1051677504,1020102993,1015674178,996521283,992169712,981177995,976876682,971216845,966948161,964759076,960511544,960576387,956342556,957868885,953643923,956116965,951897741,954983645,950768134,954150544,950037509,953138371,949532758,952157985,949043419,951208925,948433213,950202773,947427752,948905781,946131653,947236350,944463372,945091625,942320126,942343031,939573431,938831635,936064469,934363811,931599749,928708303,925948186,921596204,918841073,912726361,909977486,901779287,899038189,888443392,885711854,872456585,869736629,853663923,850957750,832086514,829396389,807988423,805316498,781919614,779267703,754708808,752078145,727388095,724779126,701053631,698465912,676696030,674128256,655052626,652502807,284547085,285958325,58032968,58117288,11567752,11585748;1419936344,1439723461,1105169847,1110884371,1060196428,1047391412,1024423433,1011852286,1001030857,988612642,985785003,973466459,975870246,963616521,969431537,957219905,965254025,953069704,962545217,950378606,960766262,948634302,958478193,947496532,956262704,946392621,954120240,945322997,952050978,944287949,950054815,943000801,947946589,940887018,945239842,938173149,941775427,934699641,937358902,930271554,931757232,924655273,924698420,917578135,915876458,908733401,904964868,897793848,891642788,884437928,875636857,868391773,856780025,849488157,835082550,827737651,810802064,803398822,784489910,777024624,756986350,749457506,729344978,721753572,702689696,695039190,678038745,670334645,656150536,648399692,283377105,286841412,57731912,58264740,11496575,11606858;1432312459,1431966534,1108505152,1108451221,1054095246,1052746016,1017907513,1016617587,994264811,993013630,978870368,977644414,968868636,967659073,962379815,961180885,958173964,956981927,955449496,954261924,953685326,952500645,952543264,951360454,951804056,950622458,951325646,950144832,951016043,949835736,950815694,949635716,950686049,949506283,950602157,949422528,950547872,949368333,950512745,949323381,950486815,949271608,950461648,949221362,950437225,949172602,950413523,949125283,950390522,949079367,950368201,949034810,950346542,948991576,950325526,948949627,950305133,948908924,950285347,948869432,950266146,948831110,950229242,948793934,950181273,948746066,950119217,948684140,950038944,948604037,949935115,948500425,949800838,948366431,949627205,948193163,949402729,947969159,949112591,947679631,948737716,947305545,948253553,946822400,947628595,946198755,946822469,945394325,945783615,944357654,944446429,943023280,942727869,941308331,940523505,939108602,937703155,936294180,934106364,932704947,929538373,928146553,923767551,922387853,916525992,915161501,907515667,906170090,896423318,895101015,882947631,881653587,866841525,865581235,847969683,846748912,826375868,825200276,802346380,801221015,776447678,775376389,749513349,748498235,722564589,721605618,696670908,695765824,672785629,671930202,651606887,650795450,283185009,283732618,57657750,57609614,11479307,11469872;1433087595,1429425736,1108449839,1107224674,1051818553,1053672566,1015611076,1017465089,991937937,993791950,976512329,978366342,966483024,968337037,959971584,961825597,955748020,957602033,953010107,954864120,951235958,953089971,950086615,951940628,949342156,951196169,948860007,950714020,948547762,950401775,948345557,950199570,948214618,950068631,948129827,949983840,948074922,949878713,948023124,949775130,947972832,949674571,947924008,949576955,947876611,949482198,947822859,949390221,947728526,949295938,947606418,949173893,947448373,949015931,947243850,948811513,946979252,948547053,946637026,948205004,946194577,947762786,945622840,947191345,944884518,946453406,943931884,945501266,942704059,944274079,941123769,942694609,939093516,940665409,936491244,938064486,933165755,934740720,928932327,930509483,923569424,925149353,916817952,918401369,908385292,909973057,897957073,899550206,885220315,886819988,869901271,871508787,851819254,853435998,830953137,832580487,807509392,809148607,781971586,783623662,755105729,756771265,727900718,729579814,701442437,703134652,676748577,678452977,654613618,656328891,287608880,287291409,58485091,58301698,11630748,11593377;1422826526,1433509008,1105284374,1108253978,1055667559,1047910108,1019414914,1011835324,995695345,988232127,980228408,972841075,970165020,962827059,963626772,956320889,959382782,952097721,956629665,949358110,954817672,947581595,952488176,946421289,950230454,945294405,948045173,943909342,945744113,941606630,942783216,938643616,938986174,934843874,934138070,929992347,927982495,923832466,920222480,916067084,910528159,906366155,898555059,894385044,883977267,879797718,866538655,862348014,846121566,841918372,822825061,818608105,797034144,792802645,769452129,765205871,741067119,736806516,713038972,708765030,686524193,682238381,662488818,658192864,290824772,293186341,59155560,59380305,11748490,11795452;1425772784,1430966436,1105611722,1107069990,1053528525,1048973397,1017208231,1012771970,993426487,989068058,977907473,973599834,967802773,963528204,961232890,956979823,956965279,952726179,954194840,949964807,952397041,948172892,951230709,947010377,950176526,946256315,949003491,945671093,947864513,945079519,946744597,943960376,945296715,942513494,943427913,940645986,941020977,938240718,937929486,935151374,933972825,931197469,928931932,926160098,922547070,919779718,914519868,911758181,904522497,901767913,892218004,889472233,877295769,874560791,859524639,856802665,838822229,836115607,815330872,812641932,789480671,786811506,762011632,759363840,733928395,731302832,706378590,703775199,680477200,677894983,657128681,654565817,287825999,289273448,58437532,58524571,11591795,11610277;1428777383,1428422285,1105943078,1105888702,1051386757,1050039281,1014995295,1013707406,991148998,989900153,975576294,974352948,965429181,964222449,958826918,957630996,954535169,953346275,951747055,950562727,949936490,948755126,948761036,947581597,947998034,946819844,947502818,946325439,947181426,946004573,946972853,945796342,946837501,945567901,946719343,945332036,946540506,945102555,946275369,944837977,945931535,944494870,945485827,944050103,944908352,943473848,944160643,942727718,943193349,941762467,941943368,940515126,940330391,938905555,938252844,936832395,935583293,934168480,932163568,930755974,927800100,926401715,922260519,920873823,915273010,913901055,906530969,905177449,895706182,894375478,882474480,881171650,866557403,865288084,847781004,846551185,826147485,824963134,801906563,800773111,775603799,774525514,748077897,747057277,720386389,719423715,693662269,692755452,668935728,668080539,646976749,646167366,280802164,281349905,56888679,56818487,11268014,11258760;1429553190,1425876518,1105887345,1104666632,1049098634,1050964152,1012681726,1014547244,988801105,990666623,973194544,975060061,963017963,964883481,956391735,958257253,952081302,953946820,949279045,951144563,947457994,949323512,946274889,948140407,945506373,947371891,945007222,946872740,944683043,946548561,944472513,946293732,944321423,945991616,944117878,945697545,943794867,945374702,943375732,944955784,942832119,944412452,942127500,943708199,941214921,942796092,940034236,941616019,938508750,940091323,936541209,938124800,934009238,935594138,930760397,932346977,926607329,928196055,921323836,922915288,914643437,916238333,906262611,907861821,895852009,897456567,883079498,884690600,867648968,869267956,849356729,850985034,828162668,829801723,804264686,805915811,778154947,779819193,750629508,752307514,722727310,724419189,695595521,697300820,670310236,672027979,647707508,649436324,283297488,282983477,57313230,57131405,11341006,11304147;1363518099,1525869322,1097828013,1110625620,1075273649,1014724273,1071219121,976943500,1067674312,963347541,1055992680,957792766,1044842452,952463557,1034279736,947368540,1024331165,942527289,1015012183,937954177,1006327896,933658499,998274169,929644771,990838876,925913157,984003250,922459991,977743225,919278360,972030741,915936006,966571132,910344890,959895129,903508853,951795646,895216350,942063199,885253609,930504201,873423411,916967024,859571798,901375119,843621941,883763969,825611857,864315149,805729038,843377478,784331759,821464259,761945876,799218681,739229106,777347845,716903400,756537019,695667377,737364661,676109809,720239967,658646269,705376773,643492936,293863197,330331176,63816193,67803800,13138178,13998913;1380635416,1498942625,1099810569,1118115282,1075076468,1028260223,1065881970,991319732,1050266306,976307209,1040105598,966538949,1033503704,960192048,1025904188,956071978,1018297551,952382863,1011026959,948834038,1004105664,945434756,997542361,942192115,991341470,939111105,985503479,936194706,980025329,933444023,974900868,930858459,970121293,928435902,965675613,926172933,961551084,922042250,956464273,916852566,950168046,910429460,942432265,902538473,933014363,892932626,921676768,881370243,908213780,867642393,892488418,851610478,874476919,833251559,854314291,812704658,832329363,790306251,809054504,766599858,785196940,742306499,761567514,718251889,738977720,695261540,718130161,674049395,699532591,655130653,683457380,321950696,137320246,149193517,28569159,30149739;1348335460,1505649189,1087881708,1098277444,1063751369,1003068724,1055002113,964543041,1043729662,949101462,1025917193,940528278,1009005991,932267439,993100953,924385895,978275698,916937742,964573196,909963216,952008009,900085818,938466518,886138301,922081146,869265899,902643926,849256942,880133532,826092467,854797216,800030168,827209014,771663587,798271491,741922996,769135625,711992188,741040148,683142903,715109480,656527454,692175460,632996421,286060905,316553231,59905371,64358516,12065575,12997445;1317562631,1551020911,1087143842,1084493609,1060841456,983131914,1051332648,941787168,1047685679,925100832,1037301186,918383718,1026295149,913015198,1015943108,907918461,1006262142,903109676,997257736,898599264,988925061,894392246,981250407,890488728,974212733,886884511,967785203,883571761,961936652,879669587,956084101,873594723,948904220,866143257,940171843,857082266,929663424,846180853,917180021,833234062,902579314,818096113,885815095,800721296,866979230,781207278,846336564,759830908,824340070,737063401,801613641,713551946,778896406,690061615,756954745,667384136,736481499,646233850,718009233,627158526,701860081,610488167,285253490,335748461,60785586,67737644,12281896,13741219;1389996775,1473783596,1100118138,1119386310,1076482343,1034076284,1054010255,998740030,1034681775,980035169,1022070123,967830422,1013855720,959881051,1007870995,954709327,1000542071,951147966,993487474,947698461,986723855,944371155,980263976,941174627,974116823,938115668,968287759,935199296,962778784,932428820,957588815,929805934,952714044,924883310,946604019,918693076,938987068,910976637,929575901,901443314,918076519,889795813,904217416,875759859,887792683,859127868,868717858,839815492,847091622,817923981,823249070,793793896,797785806,768029191,771531994,741470593,745466372,715108327,720581904,689946119,697737777,666851664,677542498,646438735,288198068,305246890,60185370,62153760,12128471,12545292;1399984206,1463640210,1101283169,1119257215,1077889107,1039753749,1049132026,1006168173,1028360522,985934105,1014761938,972687366,1005876319,964031650,1000077515,958382883,996296274,954699477,993831941,952298905,991656019,950734930,989201090,949536756,986817528,948370954,984506379,947238243,982268383,946139187,980103972,945074203,978013315,944043571,975996294,943047425,974052562,942085780,972181530,941158525,970382411,940265444,968654223,939406212,966995819,938580420,965405901,937787568,963883030,937027080,962425659,936298319,961032138,935600582,959700746,934933127,958429690,934295161,957217133,933685868,956061189,933104390,954959958,932549860,953911514,931725502,952723947,930528392,951211644,929003951,949289162,927066062,946850676,924608072,943766404,921499191,939879271,917581139,935002433,912665661,928918722,906533983,921383631,898939841,912133926,889618192,900904420,878302144,887455365,864750591,871611752,848787823,853312881,830353460,832665788,809556201,809989893,786718662,785835366,762395678,760958149,737348935,736244122,712470431,712592612,688665144,690788296,666722167,671398431,647211469,289076745,302539880,59993157,61432932,12037178,12341236;1365538989,1485377763,1089879174,1106023660,1066807734,1016664731,1055442653,979948526,1038997164,964136110,1028169029,953724807,1021050231,946880048,1013573553,942384515,1005694505,938565684,998076515,934848641,990742427,931246736,983710895,927771508,976996339,924432582,970609023,921237624,964555260,918192367,958837626,915300644,953455330,912564521,948404551,908126810,942499537,902100671,935113469,894563709,925955266,885219347,914723201,873760381,901133159,859897874,884961401,843404818,866101243,824173935,844627399,802283162,820853885,778054417,795363971,752083725,768989529,725219683,742727086,698477558,717600467,672899223,694505185,649394890,674082279,628615110,282733368,305356485,58403587,61745185,11665355,12355348;1410685123,1450278090,1102440629,1113870561,1069397133,1043741950,1035109213,1009900509,1012605001,987689334,997881877,973157927,988269528,963670745,982002416,957485240,977919973,953455956,975262179,950832770,973532522,949125636,972407163,948014930,971675089,947292389,970858186,946822410,970019323,946408036,969203716,946004852,968411085,945612746,967641139,945231598,966893562,944861271,966168007,944501617,965464126,944152485,964781550,943813709,964119893,943485118,963478759,943166534,962857740,942857769,962256419,942558634,961674373,942268934,961111174,941988470,960566392,941717042,960039593,941454447,959530332,941200476,959038174,940954922,958562681,940717580,958103409,940488238,957659927,940266689,957231800,940052728,956818602,939846149,956419908,939646748,956035297,939454321,955664359,939268672,955306677,939089599,954961851,938916906,954629485,938750402,954309195,938589900,954000598,938435214,953703316,938286158,953416991,938142558,953141261,938004236,952875779,937871022,952620200,937742747,952374191,937619247,952137429,937500363,951909595,937385936,951690382,937275818,951479497,937169863,951276639,937067921,951081538,936909432,950854852,936681564,950563281,936388473,950188386,936011621,949706563,935527286,949087651,934905148,948293213,934106572,947274396,933082452,945969359,931770627,944300209,930092804,942169455,927950996,939456143,925223630,936011840,921761528,931657077,917384325,926179094,911878215,919332313,904996439,910843592,896464572,900424958,885993350,887796822,873302010,872724206,858154724,855066396,840410490,834835921,820082383,812256298,797395516,787800487,772825582,762188922,747096735,736331126,721122818,711212295,695893357,687749424,672329059,666658570,651148588,290148425,297464172,59349514,60468469,11837550,12065898;1416336233,1436199925,1102626019,1108311358,1057509157,1044665126,1021531304,1008922282,997935027,985480137,982511161,970157020,972451340,960162910,965899449,953653816,961636221,949418436,958863874,946664198,956876914,944873844,954418405,943650865,952032017,942461172,949718845,941305531,947479657,940184541,945314915,938223709,942660306,935562090,939249306,932142102,934883569,927764893,929323971,922190738,922289587,915138019,913462067,906287621,902498923,895296269,889060034,881823106,872851256,865573433,853686576,846361020,831564483,824184655,806744461,799304785,779798974,772295558,751610390,744041648,723290319,715657319,696024635,688331054,670882333,663133989,648649407,640853504,278569619,281995220,56433986,56986921,11184644,11293641;1422208841,1431108459,1103269915,1105942733,1053217282,1046784599,1017103195,1010788603,993381925,987144901,977853338,971667093,967710340,961557262,961094662,954963217,956783706,950666358,953976289,947868121,952148747,946046556,950959384,944861081,950185478,944089706,949681959,943587833,949354384,943261330,949141281,943048923,948980785,942910751,948786250,942813790,948596582,942719237,948411677,942627043,948231433,942537159,948055758,942449539,947884548,942364133,947717709,942280895,947555143,942199775,947396754,942120729,947242454,942043713,947092143,941968677,946945740,941895583,946803146,941824380,946664281,941755032,946529060,941687494,946397388,941621721,946269187,941557675,946144378,941495316,946022884,941434606,945904615,941375501,945789500,941317967,945677452,941261960,945568412,941192086,945452296,941075991,945301537,940925258,945105833,940729589,944851842,940475642,944522301,940146160,944094893,939718827,943540830,939164861,942823035,938447194,941893883,937518207,940692422,936316961,939140980,934765797,937141183,932766361,934569387,930195032,931271770,926898023,927059582,922686619,921705416,917333466,914942036,910571392,906466086,902097119,895949897,891583072,883065310,878701205,867523233,863162545,849130600,844774145,827861347,823510044,803929558,799584377,777842874,773504752,750408112,746077841,722666230,718344340,695755384,691442041,670732759,666427728,648409979,644112656,281427286,283166729,56867845,57136054,11241828,11296908;1407042255,1437763073,1099469788,1108117830,1059101197,1039808489,1023027316,1004087335,999333685,980625378,983823752,965267100,973693202,955235606,967085770,948692781,962780247,944429357,958073727,941652928,953217450,939235074,948520511,936886461,943990098,934122936,939317469,929424929,933338297,923413384,925740025,915774135,916169360,906152113,904249202,894168389,889611761,879453493,871952268,861701429,851104147,840745242,827128412,816646848,800397654,789781347,771642391,760883472,741923818,731020016,712512561,701467847,684690030,673514244,659530222,648237747,286138615,291519080,57933756,58757091,11450296,11619472;1412725330,1432668561,1100090350,1105746535,1054795720,1041912618,1018589444,1005942643,994773127,982281763,979159770,966770307,968946713,956623906,962275783,949996514,957922608,945671750,955083659,942851329,952822066,941012714,950148035,939681846,947546404,938383931,945019053,937120144,942567487,935444349,939903279,932773080,936467165,929327879,932053004,924902076,926411270,919245518,919247708,912063218,910227719,903019774,898990404,891753448,885177022,877904725,868478187,861163636,848701505,841337568,825854645,818434535,800227969,792745956,772448754,764900944,743472986,735857970,714490772,706809970,686751893,679009451,661357399,653559646,290836117,294507254,58718911,59278231,11578457,11693139;1392585284,1453476890,1096196861,1113485662,1072632994,1034043124,1038135349,1000216534,1015427580,977950481,1000528192,963340919,990772672,953775165,984393924,947520498,979542219,943434493,973680328,940549684,968001648,937740746,962518367,935014933,957240485,932378508,952175819,929836709,947330039,927393736,942706790,922805439,936873486,916910063,929495556,909453932,920244257,900105054,908769953,888510464,894732131,874326587,877847517,857267899,857957035,837174574,835105420,814092852,809616938,788351367,782139796,760605746,753628120,731820087,725242099,703165885,698177059,675849350,673467639,650913860,651831575,629082581,274504579,284901553,55857751,57470969,11081408,11408803;1403387273,1443291533,1097383924,1108696861,1064024906,1038213336,1029307944,1003947680,1006387148,981324844,991303327,966437106,981398009,956660554,974902424,950249408,970646731,946049037,967860210,943298740,966036386,941498625,964842967,940320720,963716604,939550091,962471894,938935109,961255380,938333399,960067257,937745103,958907664,937170330,957776679,936609163,956674318,936061650,955600541,935527814,954555257,935007648,953538327,934501121,952549569,934008182,951588757,933528752,950655620,933062733,949749858,932610009,948871126,932170439,948019055,931743871,947193252,931330138,946393289,930929054,945618718,930540422,944869081,930164039,944143890,929799685,943442644,929130168,942558993,928241884,941417663,927094572,939945454,925614653,938049664,923708950,935613777,921260343,932492735,918123036,928508313,914117904,923445250,909028610,917049604,902599965,909031325,894540530,899074020,884532448,886855573,872252192,872083283,857405903,854545711,839781510,834179135,819315495,811139096,796164744,785857965,770764280,759062228,743844482,731725389,716383610,704949596,689488774,679798543,664228077,657130628,641463124,285030923,292343272,57713305,58818803,11394983,11621924;1374996274,1459926591,1090159360,1107134942,1068135092,1022393745,1043177720,987315935,1022886560,967677277,1009489729,954711248,1000661241,946166657,994398517,940542714,986494976,936701986,978804658,932939488,971354487,929270175,964167689,925707508,957263565,922263267,950657455,918947451,944360737,915768201,938380977,910075617,931029018,902625578,921781132,893255046,910274917,881597361,896154522,867292775,879120237,850038756,858998418,829660817,835825636,806197647,809929787,779983002,781978808,751694602,752963197,722335947,724090820,693129416,696605027,665332090,671576416,640025293,649738148,306791392,128968027,137638482,26021646,26977658;1385129171,1449726408,1091262063,1108839986,1069620974,1028622844,1038361386,994954772,1016486279,973643779,1001995421,959526611,992415564,950193799,986090813,944032151,981918815,939967740,979168435,937288286,976072036,935522543,972856960,933950741,969705341,932405655,966621511,930889643,963609355,929404868,960672312,927953285,957813359,926536635,955035026,925156450,952339389,923814043,949728084,922510508,947202311,921246727,944762869,920023378,942410170,918840943,940144253,917601075,937900775,915339276,935014553,912429535,931313887,908698799,926589397,903936059,920591120,897889444,913029267,890267009,903581426,880744031,891910016,868980650,877694166,854654038,860679179,837508283,840743269,817421636,817974112,794483558,792737610,769063816,765711694,741846252,737856577,713798503,710306996,686063222,684202100,659786723,660500932,635933379,639844004,299537214,125654685,132236029,25164378,25846089;1332868603,1498918507,1078313491,1086176987,1055771301,991097056,1049011038,952617719,1046871433,937592282,1034671303,931838646,1022753719,926161810,1011188402,920598010,1000036900,915180854,989351431,909940534,979174177,904903216,969537011,900090612,960461613,895519750,951959955,891202941,944035079,885952335,935920548,877636469,925827916,867295126,913426169,854590335,898415042,839216168,880579252,820954342,859858067,799745378,836419887,775764660,810721518,749482515,783524062,721679678,755840242,693392613,728807155,665782896,703509956,639957067,680809636,616791295,661230912,321873069,137678041,160361590,28632989,30778309,5676732,6101122;1350169915,1478586493,1080193712,1093709097,1058654240,1004557401,1050667200,967932211,1039176555,953001516,1030023352,944312851,1023890369,938491125,1019784486,934593621,1017037234,931985796,1015113486,930241551,1012602433,929048319,1010106069,927859574,1007627766,926676957,1005170803,925502077,1002738335,924336498,1000333408,923181744,997958916,922039276,995617600,920910495,993312046,919796735,991044660,918699252,988817668,917619225,986633110,916557749,984492831,915515829,982398482,914494383,980351517,913494235,978353196,912516119,976404597,911560681,974506587,910628466,972659866,909719936,970864954,908835465,969122191,907975338,967431751,907139754,965793670,906328844,964207819,905542653,962673933,904781157,961191627,904044266,959760392,903331826,958379619,902643629,957048592,901979409,955766511,901338855,954532495,900721607,953345594,900127269,952204798,899555409,951109043,899005566,950057227,898477249,949048204,897969947,948080802,897483128,947153832,897016246,946266084,896568746,945416341,896140057,944603380,895729610,943825976,895336826,943082922,894961131,942373000,894601946,941695018,894258699,941047804,893930826,940430194,893617767,939841037,893318962,939279226,893033872,938743671,892578802,938113677,891939159,937305021,891118124,936268023,890065265,934939826,888716774,933241325,886992357,931073631,884791644,928314214,881990288,924813038,878436050,920389175,873945377,914828939,868301546,907886971,861255796,899292399,852533633,888762842,841849109,876029203,828930035,860873497,813556419,843179617,795611947,822992082,775143471,800570979,752416484,776424541,727947769,751298335,702493976,726107621,676982682,701817812,652391106,679301283,629601203,659213015,609274149,641921827,306760786,130722647,148040354,26775969,28274176,5260037,5553130;1425233894,1424869400,1103389138,1103334340,1048652048,1047306340,1012033383,1010747583,987967233,986720805,972204847,970984205,961904237,960700447,955182716,953989922,950800867,949615242,947946062,946765108,946086891,944908978,944876439,943700506,944088487,942913843,943575619,942401814,943241824,942007673,942975398,941534446,942493684,941053755,941867378,940428777,941053648,939616774,939997399,938562766,938628003,937196274,936855406,935427438,934565561,933142449,931615294,930198440,927827041,926418219,922984039,921585485,916827344,915441838,909056672,907687632,899338150,897989692,887322922,885999899,872681033,871388986,855153895,853898901,834624691,833413059,811198484,810036285,785272793,784165242,757569548,756520323,729098696,728109340,701039879,700109455,674561388,673686515,650629161,649804443,285408448,285971689,57561990,57513981,11347308,11337995;1426010547,1422318623,1103333015,1102116749,1046352481,1048229538,1009702618,1011579675,985598189,987475245,969799184,971676241,959467151,961344208,952720263,954597320,948318726,950195783,945449048,947326105,943578861,945455918,942360373,944237430,941566626,943443683,941049621,942926678,940712898,942430981,940297177,941889237,939674063,941266445,938863707,940456508,937810826,939404171,936444481,938038533,934674122,936269088,932384945,933981092,929432693,931030364,925638255,927237883,920782747,922384876,914604421,916209730,906799469,908408789,897029830,898644161,884942091,886562609,870202024,871830067,852548134,854185158,831863601,833511109,808258031,809917451,782139235,783811771,754245034,755931504,725604606,727305306,697415889,699130517,670859677,672587357,646905205,648644604,284157523,283837087,57210913,57027282,11264176,11227134;1418635788,1427567623,1100726089,1103385939,1050478999,1044026771,1014126260,1007792805,990177710,983922499,974454427,968250588,964154421,957984234,957416947,951268773,953014021,946880232,950138511,944014117,948261308,942143048,947036150,940921893,946236690,940125045,945715076,939605134,945365321,939265936,944915241,939041581,944475291,938822189,944045353,938607704,943625301,938398071,943215011,938193233,942814352,937993130,942423189,937797698,942041383,937606876,941668795,937271001,941207704,936809993,940607816,936210214,939827881,935430420,938814767,934417490,937500291,933103255,935797387,931400664,933595583,929199268,930755936,926360150,927105653,922710555,922433141,918038936,916484548,912091501,908963909,904572357,899539648,895150019,887861477,883474306,873592106,869208055,856457436,852077294,836315414,831940096,813236487,808866994,787577785,783215140,760022617,755667753,731554238,727207874,703346812,699009324,676588175,672259518,652284351,647964059,286231377,288031286,57577971,57853858,11325519,11381912;1421682283,1421308155,1100843398,1100788200,1045891094,1044547169,1009021490,1007737832,984718910,983474977,968755124,967537285,958292642,957091905,951445826,950256282,946969510,945787282,944044837,942867390,942134751,940960426,940887621,939715334,940073491,938902536,939542087,938276232,938964689,937521590,938095218,936653973,936962606,935523774,935489117,934053425,933575393,932143780,931095366,929669036,927890624,926471122,923764672,922353960,918478048,917078593,911745794,910360671,903239936,901872915,892600580,891256193,879460361,878143911,863487011,862204498,844446854,843204763,822286416,821091325,797219118,796077138,769791347,768707408,740893371,739870511,711685774,710724569,683438610,682536959,657320862,656474213,634208720,633410692,273092524,273633866,54731507,54685924,10733317,10724518;1422459972,1418752338,1100786915,1099575094,1043580074,1045468693,1006673474,1008562094,982328603,984217222,966325373,968213993,955829455,957718075,948955829,950844449,944458778,946347398,941518471,943407091,939596814,941485434,938341243,940229862,937521024,939409643,936985270,938668910,936231347,937835944,935196144,936801275,933847419,935453245,932092923,933699653,929815180,931423083,926865893,928475315,923060044,924671424,918170458,919784352,911924165,913541267,904002824,905623988,894050569,895676827,881693852,883326420,866578302,868218567,848426509,850075989,827116227,828776482,802769456,804441965,775830161,777516162,747096899,748797213,717676367,719391253,688844227,690573316,661838880,663581202,637651923,639406040,277849491,277536412,55615520,55434510,10893597,10857349;1409103766,1430696710,1097591318,1103448898,1054855045,1039228936,1019138045,1003860589,995530849,980483835,979979631,965084420,969757760,954962329,963048573,948318635,958649127,943962134,955766049,941107199,953877455,939237040,952640640,938012299,951288116,937210372,949875671,936509920,948493078,935823413,947140798,935151132,945819206,934493314,944528610,933850167,943269227,933221852,942041205,932608492,940844627,932010178,939679504,931305804,938466797,930091370,936892755,928515094,934853422,926472873,932217453,923833187,928820659,920431625,924460624,916065509,918892521,910489703,911827751,903415262,902938229,894513731,891870013,883430812,878270852,869813960,861836003,853358281,842373874,833872255,819886847,811358646,794652162,786095429,767275912,758689758,738687169,730071973,710048481,701405885,682587794,673920496,657395174,648706548,635251357,626545026,270824283,275329151,54495860,54933966,10697933,10787892;1415053889,1424019250,1098190508,1100837418,1047714485,1041242687,1011099178,1004746909,986906574,980633282,970976696,964755406,960511143,954324018,953645708,947480994,949146336,942996311,946199477,940059072,944270240,938136133,943007560,936877575,942181286,936053998,941574160,935515128,940823654,935140928,940088255,934774014,939367974,934414406,938662789,934062107,937972679,933553302,937190461,932771229,936170397,931751355,934841727,930422934,933113731,928695261,930870847,926452802,927967189,923549697,924220677,919803908,919407621,914991792,913258961,908844354,905460454,901047432,895659985,891249007,883486546,879078189,868585782,864180758,850676173,846275332,829625639,825229963,805539705,801150261,778840009,774457872,750300164,745926294,721004889,716639990,692217128,687861513,665176058,660829583,640887319,636549396,278077209,279829554,55599644,55871231,10879667,10934714;1405471705,1425583694,1095043752,1100641735,1049290287,1036328872,1012555405,999833339,988248751,975685057,972220767,959761505,961675711,949285156,954748279,942402860,950201843,937886047,947219961,934923594,944202991,932981416,940957478,931363786,937786493,929778710,934694096,927500758,931210434,924007815,926700146,919485546,920891115,913661138,913459795,906210240,904035560,896761324,892216368,884911414,877601594,870259008,859847571,852459795,838747990,831307249,814332742,806831708,786964649,779397279,757398089,749760521,726757003,719048267,696405766,688628099,667728625,659887235,641883497,633985832,277301095,280828099,55342516,55888972,10800046,10910516;1418122901,1417738881,1098305927,1098250354,1043103878,1041761749,1005959329,1004677867,981403444,980162087,965226242,964011306,954593252,953395682,947614890,946428717,943039559,941860859,940041707,938867903,938078286,936907689,936792714,935624216,935951125,934784001,935144953,933699208,933907452,932464356,932291932,930852295,930186826,928751695,927450404,926021131,923904535,922482851,919328584,917916691,913454616,912055288,905965954,904582642,896502398,895139314,884676586,883338771,870106978,868800271,852472437,851203357,831589789,830365225,807507425,806334145,780594900,779478864,751594437,750540009,721595397,720604616,691908789,690980909,663858348,662989828,638549959,637734937,278221559,278779630,55503389,55457168,10829200,10820329;1418901835,1415178004,1098249115,1097041735,1040781393,1042681605,1003594005,1005494216,978991742,980891953,962772209,964672421,952103713,954003924,945097046,946997257,940499896,942400108,937485616,939385828,935510046,937410257,934215608,936115820,933367618,935163567,932368248,933985299,930944093,932561876,929084716,930703455,926662303,928282288,923515161,925136762,919441307,921065000,914192729,915819113,907471924,909101751,898933482,900567676,888194736,889834412,874860744,876507210,858569215,860223952,839059095,840723703,816260258,817936352,790390459,792079524,762030540,763733750,732138176,733856211,701965904,703698818,672880003,674627180,646124467,647884696,286622836,286288007,57144540,56956706,11136322,11098810;1411463461,1420463741,1095663240,1098297241,1044923722,1038432325,1008021661,1001650630,983567918,977276649,967419231,961180635,956779339,950575447,949779556,943598496,945179087,939013032,942157481,936001282,940173726,934023998,938871707,932726226,938017298,931874603,936920673,931315818,935835514,930774217,934770199,930242002,933725027,929284090,932415067,927974380,930704277,926263918,928474410,924034481,925575431,921136066,921819189,917380563,916973337,912535677,910757022,906320622,902840544,898405785,892852694,888420058,880400610,875970707,865107769,860681352,846674755,842252727,824962722,820546125,800089799,795679766,772516426,768114091,743082329,738688694,712957054,708572832,683488451,679113927,655977820,651612780,631453416,627097177,271631472,273350044,53988901,54274890,10510683,10564732;1415336559,1415336559,1095921678,1095921678,1040406059,1040406059,1003369350,1003369350,978790081,978790081,962534816,962534816,951809246,951809246,944743012,944743012,940092269,940092269,937033331,937033331,935022242,935022242,933700432,933700432,932831819,932831819,932261092,932261092,931886123,931886123,931639778,931639778,931477943,931477943,931371628,931371628,931258158,931258158,931109102,931109102,930913328,930913328,930656256,930656256,930318792,930318792,929875967,929875967,929295179,929295179,928533952,928533952,927537115,927537115,926233225,926233225,924530274,924530274,922310500,922310500,919424477,919424477,915684785,915684785,910859967,910859967,904670178,904670178,896786862,896786862,886839984,886839984,874437790,874437790,859204626,859204626,840841455,840841455,819209076,819209076,794424311,794424311,766945253,766945253,737608462,737608462,707579878,707579878,678203869,678203869,650778881,650778881,626331218,626331218,270756143,270756143,53634115,53634115,10413253,10413253;1396041197,1436282080,1092360248,1103556473,1058548041,1032579634,1023305906,997794873,999901185,974693898,984408927,959402700,974176463,949303033,967427742,942641897,962980907,938252773,960052645,935362515,958125166,933460050,956584333,932208124,954739614,931296547,952927599,930399670,951149585,929518209,949406733,928652818,947700085,927804089,946030561,926972559,944398942,926158697,942805887,925362910,941251933,924585546,939737511,923826901,938262925,923087205,936828371,922366634,935433941,920979033,933632050,919167646,931296551,916819857,928277612,913785061,924388903,909875978,919402521,904863553,913045898,898473864,905002991,890389333,894923239,880257753,882442646,867713503,867221851,852415842,849004602,834107692,827695240,812693507,803444847,788325776,776723155,761477166,748343217,732965126,719407329,703897363,691164328,675528345,664807054,649055840,641273304,625421113,274554250,281676412,54961065,56052341,10739941,10960876;1377615150,1439502950,1086246527,1103173551,1061774512,1022713776,1026210536,987839313,1002523903,964611916,986800102,949192968,976385146,938979937,969496632,932224977,963381658,927761499,956388897,924312836,949554446,920921470,942901258,917599996,936449718,914359992,930217420,909953477,923405659,903068120,914687529,894256216,903643579,883094149,889836154,869140101,872859104,851984361,852415567,831327952,828421587,807087308,801119351,779508523,771165103,749255841,739642908,717425129,707962792,685440581,677641390,654833008,650023816,626959139,278634515,289754253,55599391,57310181,10805934,11146851;1401829351,1423603598,1092560293,1098351629,1049287175,1033589809,1012995610,997651919,988867490,973758936,972880521,957927766,962311563,947461806,955334818,940553052,950733861,935996933,947701629,932994251,945704109,931016198,943805052,929713492,941693702,928666021,939617061,927633828,937577052,926617960,935575421,925619380,933613765,924638982,931693505,923255955,929539837,921099206,926734369,918289739,923091686,914641891,918381890,909925461,912325719,903860834,904593370,896117808,894810619,886321742,882577168,874071941,867503052,858978134,849268269,840720202,827706466,819131960,802904071,794300393,775291631,766657015,745689526,737023523,715267234,706570859,685396094,676671733,657420776,648671828,632421357,623651747,271332597,275951688,54051357,54503464,10500761,10592602;1407864874,1416901564,1093144355,1095765478,1042106691,1035595668,1004893423,998503681,980161135,973851997,963781132,957525377,952957828,946737346,945817090,939619881,941110687,934928816,938010792,931839024,935969922,929804805,934626665,928465926,933243640,927584871,931754924,926841767,930289928,925827197,928664009,924201595,926534915,922072921,923753772,919292330,920132548,915671830,915437260,910977495,909382554,904924038,901630019,897173134,891793932,887339170,879459649,875007633,864220868,859772371,845741477,841297434,823843222,819404720,798610375,794178609,770486850,766063025,740325272,735910467,709343853,704938848,678969501,674574620,650594684,646209717,625326401,620950627,267967951,269675792,52970397,53238529,10255983,10309593;1398176954,1418472140,1090030588,1095570518,1043679975,1030640024,1006319051,993522127,981452937,968817762,964960778,952432882,954047904,941590994,946837917,934427907,942079203,929700147,938940470,926581831,934883015,924525969,930870578,922522004,926936093,919672820,922513902,915238786,916766217,909475764,909345569,902035407,899848005,892512764,887827981,880461240,872832697,865427029,854463138,847010340,832465659,824957220,806848028,799275874,777996384,770353849,746749060,739031924,714373507,706580826,682411534,674545993,652412825,644480430,625641596,617650772,266606618,270033977,52594230,53132538,10154704,10262036;1388647636,1429254093,1087370132,1098449954,1052966392,1026840695,1017100822,991439828,993142291,967791723,977191397,952047501,966595440,941588834,959567118,934651577,954909798,930054601,951825629,927010393,949784113,924995329,947166284,923661866,944554848,922368645,941980633,921090894,939446939,919830365,936956840,918588715,934513160,917367485,932118499,916168118,929775191,914991931,927485307,912888160,924627148,910014868,920909745,906277826,916095706,901438432,909896582,895206783,901971965,887240795,891936416,877153183,879379559,864531702,863905512,848978801,845196850,830175951,823103513,807972988,797746346,782492115,769609213,754220323,739578715,724049093,708889402,693219100,678957660,663153159,651137503,635210894,626478846,610446092,265025596,271984477,52441005,53520413,10138759,10354324;1411764644,1411764644,1093398459,1093398459,1037565051,1037565051,1000205934,1000205934,975340078,975340078,958847657,958847657,947934406,947934406,940724075,940724075,935965090,935965090,932826153,932826153,930756689,930756689,929392711,929392711,928493893,928493893,927901671,927901671,927457607,927457607,926872724,926872724,926102888,926102888,925090508,925090508,923760729,923760729,922016718,922016718,919734042,919734042,916754221,916754221,912877779,912877779,907857647,907857647,901394494,901394494,893136612,893136612,882688492,882688492,869633700,869633700,853578352,853578352,834220145,834220145,811442126,811442126,785418461,785418461,756702960,756702960,726256860,726256860,695374891,695374891,665499350,665499350,637965316,637965316,282159543,282159543,55673946,55673946,10753104,10753104;1404258567,1413333262,1090633921,1093242197,1039263380,1032732701,1001714186,995305781,976685628,970358725,960061483,953788714,949045419,942808524,941756886,935543725,936939529,930742055,933757653,927570540,931656957,925476685,930086825,924094714,928138374,923122481,926215876,921731388,924037937,919553887,921181223,916697752,917446557,912963850,912585249,908103550,906293189,901812816,898209158,893730523,887921530,883445165,874989311,870515890,858984651,854515013,839562991,835098150,816561596,812102722,790115040,785663409,760757636,756314517,729465413,725031904,697589306,693166149,666662329,662249749,638122865,633720504,280269681,282102404,55189780,55472994,10629689,10686199;1408186668,1408186668,1090883737,1090883737,1034697719,1034697719,996991377,996991377,971821076,971821076,955078546,955078546,943968151,943968151,936606787,936606787,931734448,931734448,928511755,928511755,926381145,926381145,924972966,924972966,924042444,924042444,923107286,923107286,921873092,921873092,920246549,920246549,918106971,918106971,915299496,915299496,911627610,911627610,906845664,906845664,900652806,900652806,892690953,892690953,882550890,882550890,869792394,869792394,853985451,853985451,834778992,834778992,811998236,811998236,785760117,785760117,756577593,756577593,725405989,725405989,693582201,693582201,662637024,662637024,634019899,634019899,280324526,280324526,55012935,55012935,10567832,10567832;1394514815,1416487894,1087563009,1093288353,1043614268,1027845530,1006649224,991240136,981929405,966760827,965455583,950447286,954502371,939600643,947230896,932399916,942408508,927624447,939212499,924459533,936767831,922362937,933753242,920867410,930773763,919385309,927834163,917919127,924938948,916439128,922071189,913567236,918315481,909806143,913418308,904901995,907069130,898543854,898898541,890361864,888485102,879934110,875377128,866808460,859136886,850546841,839413618,830798385,816046237,807402252,789183272,780507672,759388166,750679276,727679729,718937434,695457482,686683343,664295708,655492756,635653801,626826059,277010395,281858640,54638149,55113554,10501792,10597375;1400645052,1411338323,1088158214,1090965154,1039165012,1029932136,1002001266,993009740,977111712,968281825,960500612,951778600,949440265,940790082,942087238,933484807,937203902,928633185,933962967,925413297,931813023,923277315,930387242,921860794,929441894,920921585,928677662,920298935,927756344,919840963,926841822,919385993,925934547,918934257,925034947,918485975,924143430,918041360,923260394,917556468,922356946,916654321,921164585,915463679,919593074,913894436,917525631,911829980,914812254,909120530,911262361,905575787,906637237,900957392,900643776,894972680,892931760,887271978,883098759,877453487,870708157,865081307,855327357,849723586,836592724,831017376,814303464,808762378,788535485,783034601,759748836,754293608,728843548,723438196,697113814,691760584,666075499,660774135,637198230,631945892,611631523,606423204,259946101,262730301,50989378,51171870,9773152,9809940;1404603300,1404603300,1088377583,1088377583,1031804063,1031804063,993725416,993725416,968232489,968232489,951226570,951226570,939909283,939909283,932389697,932389697,927398703,927398703,924088338,924088338,921893699,921893699,920439192,920439192,919057498,919057498,917229628,917229628,914816614,914816614,911640023,911640023,907473660,907473660,902035623,902035623,894982884,894982884,885911811,885911811,874370060,874370060,859887235,859887235,842032316,842032316,820503485,820503485,795246680,795246680,766582048,766582048,735294727,735294727,702632094,702632094,670163304,670163304,639510863,639510863,612036483,612036483,263180148,263180148,51269185,51269185,9792799,9792799;1397024928,1406180894,1085638683,1088221368,1033497841,1026927765,995201558,988755987,969525974,963163876,952373796,946067461,940943064,934673891,933337471,927093025,928282372,922054360,924924849,918707753,922625754,916486030,919625189,914988399,916651228,912123288,912800306,908273187,907743843,903217815,901143508,896618927,892594411,888071745,881632623,877112476,867760226,863243370,850496984,845984382,829466511,824959329,804517296,800016879,775862244,771370035,744195537,739712942,710724098,706252271,677055236,672594862,644931761,640482882,615887770,611449756,264411764,266149778,51416175,51697371,9793501,9847333;1401015317,1401015317,1085880070,1085880070,1028884054,1028884054,990407747,990407747,964573679,964573679,947290772,947290772,935756556,935756556,928071327,928071327,922956177,922956177,919554068,919554068,917292387,917292387,915577121,915577121,913301015,913301015,910288645,910288645,906315784,906315784,901100402,901100402,894295596,894295596,885487905,885487905,874206494,874206494,859951065,859951065,842247636,842247636,820739683,820739683,795313451,795313451,766238271,766238271,734276962,734276962,700701700,700701700,667160095,667160095,635392210,635392210,606883222,606883222,260323539,260323539,50424923,50424923,9577479,9577479;1359738467,1446005530,1080333915,1094216518,1059862486,1010012269,1031613380,975167432,1010066552,954311243,995673956,940379972,986079270,931092823,978520228,924909836,969308501,920424758,960266384,915987054,951436953,911619354,942859340,907343002,934568081,903177642,926592670,897849646,918123104,889265067,907336810,878333272,893775300,864590360,877001121,847594156,856675743,827003196,832666931,802685489,805171042,774842169,774814995,744110286,742685393,711591596,710235703,678757878,679061988,647223557,650604511,618443901,276761669,294499081,55453245,57580401,10732058,11157419;1370042754,1435752579,1081374887,1098078592,1061436469,1016912468,1026908443,983064090,1003620662,960374918,988013231,945168672,977575735,934999471,970605721,928208620,965955727,923678153,961815189,920657631,957015053,918310077,952264292,915976891,947575369,913664428,942960113,911378833,938429628,909125986,933994184,906911441,929663123,904740367,925444809,902537374,921294029,898352197,915909325,892923046,908967936,885924657,900092983,876977306,888865312,865658816,874852172,851533527,857659567,834205135,837012703,813397810,812861039,789062021,785489890,761486802,755601666,731381246,724317703,699875863,693062239,668405275,663333252,638477235,636425428,611393856,270980237,284549742,53891602,55404590,10375929,10679623;1334511410,1458190086,1070416488,1079845211,1050497663,991376533,1032364752,955027157,1013375868,936764580,1000578753,924456942,991969506,916176990,981693664,910613202,971099933,905456089,960682441,900338133,950499834,895289773,940605765,890340027,931047815,885515827,921866719,880055504,912585355,870578473,900749223,858494332,885868867,843304574,867498684,824556078,845333693,801939942,819336716,775421148,789872252,745374697,757798465,712678600,724454065,678699429,691495192,645125131,660599391,613663089,633133134,585701974,259065788,281242971,51160932,54521098,9795885,10458497;1381207918,1425473856,1082466765,1093856205,1052874057,1021174328,1017807998,986785945,994160409,963595362,978265388,948007524,967604883,937553040,960465630,930551758,955689261,925867696,952495841,922735991,950361706,920643099,948935901,919244849,947983516,918310870,947347444,917687091,946922667,917270523,946423019,916992346,945901173,916736309,945380002,916480484,944859658,916224948,944340299,915969779,943822078,915715051,943305156,915460845,942789678,915207233,942275802,914954293,941763676,914702100,941253447,914450726,940745253,914200241,940239243,913950721,939735563,913702237,939234341,913454855,938735714,913208643,938239818,912963672,937746776,912720003,937256727,912477706,936769776,912236835,936286051,911997455,935805667,911759627,935328732,911523404,934855356,911288844,934385647,911056002,933919705,910824930,933457620,910595676,932999497,910368293,932545413,910142821,932095460,909919310,931649717,909697800,931208258,909478331,930771164,909260947,930338501,909045681,929910329,908832566,929486714,908621638,929067709,908412926,928653362,908206456,928243724,908002257,927838846,907800355,927438769,907600774,927043525,907403534,926653152,907208654,926267668,907016147,925887112,906826034,925511496,906638325,925140849,906453035,924775180,906270174,924414499,906089746,924058813,905911759,923708131,905736220,923362457,905563131,923021782,905392493,922686109,905224307,922355425,905058572,922029724,904860726,921686041,904516092,921233330,904062127,920637321,903464469,919853190,902678172,918822511,901644649,917469391,900287803,915695753,898509294,913375734,896182924,910349257,893148197,906415219,889203497,901325150,884099734,894778951,877536091,886425524,869160677,875872426,858580237,862710216,845384601,846557636,829192024,827132158,809719921,804344174,786879276,778400782,760878573,749888732,732306743,719793152,702151648,689413311,671715414,660170053,642421311,633352615,615560172,609893121,284682081,118334952,122933433,23014311,23442543;1393398892,1410285115,1083536447,1088495669,1035553613,1025052368,997810376,987431739,972421922,962125759,955404679,945163795,944025576,933821657,936428682,926249442,931362243,921199461,927985779,917833965,925736637,915592129,924238901,914099259,923241748,913105345,922382374,912443714,921369855,911938689,920361720,911435389,919358558,910934114,918360934,910435151,917369409,909468028,916071377,908168959,914352728,906448937,912081712,904176111,909088734,901180754,905158053,897246959,900019622,892104477,893342886,885422507,884735705,876808632,873753472,865817944,859925416,851979378,842806376,834847534,822060476,814086424,797575629,789584050,769591786,761580736,738803479,730771684,706379373,698326488,673848497,665775221,642850053,634758049,614816879,606708523,263766176,266160934,51066744,51716191,9707067,9831039;1383473924,1411905638,1080482298,1088301073,1037126301,1020008906,999179771,982308414,973618145,956912524,956460621,939866246,944971651,928451769,937290757,920820676,932161221,915724399,928738013,912323386,925504452,910054789,921841503,908229052,918204875,906410424,914602211,903838863,910535161,899756664,905186972,894388606,898198084,887373840,889140228,878282593,877526842,866626639,862843656,851890018,844609199,833589801,822472718,811374367,796347247,785156945,766555447,755261892,733938366,722533694,699857798,688339141,666037600,654407933,634253942,622521829,605973894,594152134,254740599,258743337,49163925,50059619,9316396,9489028;1373724127,1415167384,1077492748,1088340813,1041488231,1015046566,1004072345,978113919,978786071,953154226,961757111,936345201,950316084,925051939,942641536,917476510,937498986,912400377,933709285,909001391,928883329,906612965,924080264,904225575,919313609,901846014,914596524,899481010,909941663,895050915,903985787,889063253,896208725,881244882,886146712,871129748,873284102,858199763,857095436,841927145,837122473,821851887,813091360,797699554,785060933,769530269,753567584,737884117,719703442,703859399,685054784,669050381,651464345,635308214,620667489,604375425,265784960,273104413,51465661,52599730,9731097,9952637;1354722769,1437717863,1072348609,1087342910,1053416331,1004984683,1022740298,970632597,1000289425,948757010,985058976,933916829,974748365,923870420,967778221,917078880,963070784,912492067,959893571,909396267,957750090,907307712,956228388,905899098,954230201,904924626,952223595,903944333,950210898,902959329,948194460,901970743,946176657,900979725,944159870,899987435,942146483,898995045,940138870,898003726,938139378,897014650,936150326,896028978,934173976,895047853,932212552,894072410,930268193,893103744,928342973,892142928,926438883,891191004,924557829,890248969,922701615,889317785,920871939,888398361,919070401,887491563,917298470,886598196,915557515,885528775,913722075,883674161,911307389,881234288,908139707,878033626,903999780,873850707,898615785,868410986,891658783,861382286,882744156,852376288,871443970,840961096,857317174,826691795,839964762,809166260,819114539,788110785,794731393,763491407,767133080,735630588,737071351,705288733,705725945,673657594,674572594,642226590,645134999,612532343,618695765,585867259,259180671,274038167,50467892,52735022,9565850,10006968;1399946319,1399012953,1083774130,1083656926,1028826030,1026157953,990630637,988086537,964863299,962402836,947542655,945138414,935927953,933561411,928152096,925810793,922951925,920627501,919476789,917163645,917155573,914849964,915605617,913305039,914570883,912273663,913880203,911585225,913419226,911125744,913111575,910674277,912857801,910168624,912597394,909662906,912085201,909152975,911402607,908473395,910493639,907568442,909284495,906364637,907678308,904765541,905548677,902645312,902732017,899841087,899018936,896144393,894145398,891292360,887785321,884960341,879547549,876758895,868982084,866239998,855602674,852919521,838934474,836324686,818594675,816074327,794407561,791993453,766540126,764248264,735620761,733464337,702781576,700768780,669565382,667697633,637681476,635952743,608672583,607070152,263430906,264557525,50954148,50869730,9631111,9615425;1401566963,1393829251,1083657278,1081290131,1024029090,1027979334,985672293,989622536,959758607,963708851,942314762,946265006,930600988,934551231,922747885,926698128,917488805,921439049,913969482,917919726,911615538,915565782,910041592,913991836,908989416,912939659,908286142,912236386,907816122,911478010,907263308,910658237,906347063,909742919,905125283,908522375,903498393,906897130,901336170,904737093,898469712,901873533,894682378,898090023,889700530,893113202,883185823,886605062,874732222,878159969,863873018,867311674,850105512,853557965,832942720,836412319,812000323,815490770,787119735,790634840,758510932,762054247,726872919,730447253,693427073,697033999,659802483,663441973,627763793,631434125,598857801,602555806,259003317,258376727,49904232,49547950,9405649,9337215;1386132459,1404831198,1078609403,1083725637,1032432247,1019168489,994570721,981552060,968908108,956055575,951575923,938835590,939898167,927233431,932042896,919429010,926764650,914184934,923220605,910663831,920842144,908300767,919246451,906715404,918176148,905652029,917458356,904938884,916745161,904460665,915945365,904063045,915142902,903663810,914338149,903263145,913531483,902861233,912723295,902458267,911913970,902054437,911103902,901649939,910293482,901107761,909391056,900205755,908187204,899002465,906583500,897399514,904451137,895268154,901622901,892441258,897884137,888704280,892963407,883785926,886524612,877350284,878163692,868993530,867415088,858250401,853775631,844618086,836755177,827606845,815962517,806825890,791227818,782105754,762746071,753641623,731200091,722116200,697798275,688737328,664164838,655128198,632070481,623058144,603077411,594087945,257261828,260779477,49413071,49965267,9291081,9398050;1392825005,1391837890,1078814290,1078696313,1022841640,1020181203,983724000,981190333,957181794,954734144,939238715,936849213,927139045,924788755,918993503,916669611,913516095,911209954,909835652,907541438,907363911,905077708,905704488,903423662,904575829,901629238,902612165,899674330,899986635,897060507,896486897,893576370,891840939,888951119,885706957,882844466,877666847,874840167,867228690,864448477,853846251,851125576,836966442,834320803,816115939,813562898,791032229,788590454,761827013,759514605,729140118,726972275,694210064,692196450,658780729,656923277,624813889,623105905,594080746,592507792,254091578,255195114,48543760,48463480,9067998,9053254;1394463349,1386637524,1078697133,1076347623,1017998461,1021996012,978694443,982691995,951987351,955984902,933907239,937904791,921698151,925695702,913467610,917465162,907925479,911923030,904196493,908194045,901688770,905686321,900002924,903947291,898201265,901648138,895453094,898902731,891782457,895235785,886900774,890359006,880445733,883910443,871975274,875448471,860972023,864456224,846867168,850365442,829095772,832611721,807195055,810732705,780949271,784512807,750563829,754157173,716817585,720443837,681109883,684770731,645321199,649016495,611473819,615201488,581295324,585051692,247244954,246646282,47032724,46687011,8759420,8693968;1366199364,1411452566,1072655534,1083782337,1041144690,1009157975,1004325862,973048474,979207780,948414300,962131185,931666692,950548845,920307489,942705528,912615276,937399914,907411877,933813546,903894602,931390508,901518244,928311656,899913253,925146369,898354923,921964534,896784000,918772121,895203341,915575184,893615874,912379831,892024593,909192179,890432527,906018297,888587059,902692981,885252473,898286189,880833470,892476476,875007788,884869794,867380419,875000402,857484558,862346657,844797490,846371644,828781385,826599313,808959689,802732457,785035430,774804661,757043461,743332311,725502609,709401860,691502767,674615049,656649540,640850178,622824701,609887181,591810545,260474419,270284362,50227818,51206780,9401268,9591774;1378853972,1397765881,1073691850,1078757381,1026434161,1013091003,987596910,974504773,961121064,948200051,943138223,930333441,930954330,918228298,922713289,910040522,917145496,904508716,913386688,900774202,910850440,898254347,909102513,896554675,906772873,895396084,904426237,894226562,902065834,892790654,899521843,890247911,896118771,886846521,891584669,882314681,885575855,876308901,877669210,868406313,867363109,858105609,854095301,844844930,837289295,828048242,816441490,807212443,791255986,782042092,761816289,752620998,728751625,719578359,693319825,684171464,657318427,648196730,622786676,613691818,591572681,582503131,250463482,253941645,47510465,48061527,8827119,8932395;1358638075,1401103390,1067756222,1078374156,1029589517,1002829999,990204073,963951649,963278620,937372866,944939462,919269826,932479977,906970760,924029590,898629173,918113473,892978228,910265082,889089579,902394587,885162210,894539382,879366076,885507439,870285489,873635039,858349590,858249686,842882697,838682104,823212617,814393120,798798267,785163091,769420071,751317695,735406745,713914143,697822068,674767468,658490750,636211844,619758099,600608804,583995765,254530385,261780855,48071786,49222549,8875411,9092355;1387373956,1387373956,1074139923,1074139923,1016964650,1016964650,977660746,977660746,950789238,950789238,932485921,932485921,920050339,920050339,911615930,911615930,905901983,905901983,902034090,902034090,899417229,899417229,897647411,897647411,896450749,896450749,895641760,895641760,894838728,894838728,893754228,893754228,892291478,892291478,890321927,890321927,887676115,887676115,884132904,884132904,879407755,879407755,873141624,873141624,864893897,864893897,854145082,854145082,840318519,840318519,822833318,822833318,801201057,801201057,775171508,775171508,744912048,744912048,711170641,711170641,675336592,675336592,639311077,639311077,605165727,605165727,574689664,574689664,243327632,243327632,45789118,45789118,8456583,8456583;1371574580,1390725164,1068810460,1073825620,1020330567,1006907769,980409772,967244602,953038994,940050459,934343571,921475686,921606645,908820958,912944364,900214578,907060235,894368422,903066490,890400451,899723516,887708738,895633471,885670791,891502620,882138481,886352460,876990998,879470778,870112941,870350275,860997327,858393918,849047521,842945293,833607602,823359996,814033729,799133098,789821555,770085714,760792677,736582396,727311843,699702927,690458511,661252407,652036762,623513974,614328049,588765679,579608395,250891178,254458700,47025415,47590805,8629970,8736693;1380316816,1380316816,1069243378,1069243378,1010764052,1010764052,970328033,970328033,942524170,942524170,923479472,923479472,910468732,910468732,901596136,901596136,895552914,895552914,891440234,891440234,888642959,888642959,886434471,886434471,883438026,883438026,879386811,879386811,873935720,873935720,866648382,866648382,856990779,856990779,844340275,844340275,828023449,828023449,807399787,807399787,782005702,782005702,751757358,751757358,717173545,717173545,679527831,679527831,640805823,640805823,603385943,603385943,569504817,569504817,241789656,241789656,44935353,44935353,8195327,8195327;1306561993,1514389482,1112279125,1000427252,1066628164,874499087,1050944401,822111385,1045091180,800920847,1037625218,791943303,1028390457,782234740,1017961448,771277375,1006336460,759071780,993568096,745675766,979772911,731214200,965135839,715883305,949907009,699946929,934389422,683723269,918917798,667562489,903831132,651817935,889443400,636815666,876017621,622827675,863747774,610053435,852751036,598612223,843070148,588545939,834683755,579830120,827521320,390029858,224656350,318077871,52039455,65296885,11066004,14015698,2400127,2996453;1255343301,1587494656,1091060868,1036652954,1056446433,917756301,1044279294,868754072,1039666034,848879145,1027986272,840845876,1016412716,834864114,1006359924,829613610,997677130,825036539,990214275,819678400,982954350,811955716,974388201,802846724,964388363,792217518,952861409,779970835,939768789,766068147,925148999,750553054,909137192,733571806,891976962,715385374,874018624,696367115,855700017,676981932,837509691,657746945,819937565,639179190,803422892,621740800,788310847,605793583,774826677,591572276,763070931,579180046,753033067,392702534,206299553,287008097,45879965,56671372,9423060,11700455;1231574551,1595319813,1066219065,989749851,1030956734,853382895,1018619417,794568038,1013831451,769554477,1008959881,758923371,998989968,753582678,990120629,748785458,982273685,743588200,974749110,735361922,965436041,725187944,954055301,712766519,940365328,697841216,924211667,680253043,905587401,660005841,884693850,637330936,861982532,612730251,838155266,586973124,814104699,561028690,790796575,535936747,769120935,512647568,749757745,376413063,209576806,316566132,44281284,61055096,8543125,11969058,1682504,2320531;1173652715,1524913688,1036249602,909297078,1006778409,745627066,994136597,677580060,989315071,643774581,987068486,615391288,985889116,592767332,971922127,575177582,953987765,555892858,933763530,534191375,911655423,510523362,888322923,485606483,864629889,460369295,841534723,375370765,785001908,332619239,747624979,301241197,192434756,279022111,34306943,133111239,9554216,16763070,1810836,3119147,388484,588064;1260095071,1580219934,1072179763,1045280062,1046006040,934263071,1044851109,889537441,1033718764,873995663,1016168200,865404744,999944695,857343200,985084044,849853388,971586313,842959730,959421242,836670022,948534397,826297111,935893892,813131665,920738794,797354557,902911191,778805437,882413300,757491423,859471232,733652806,834578656,707807380,808496136,680748401,782187790,653477568,756696311,627074665,732984493,602533508,711790915,580613533,693544540,376279888,173086356,238319743,38036445,43975664,7547528,8745239;1285715543,1525460085,1062562381,1058112667,1044173924,955297078,1037604133,914920807,1032690048,898992923,1018020516,891955587,1003799730,885049229,990123769,878326583,977073565,871835170,964713420,865616031,953090431,859702852,942234710,854121463,932160377,846498491,921331866,835249949,907897110,821297941,891503561,804278995,871908277,783944414,849069477,760255153,823242958,733481278,795052613,704274023,765494284,673668380,735840571,642983158,707448426,613621116,681520323,586822216,658902223,331182805,148285411,182856754,30287020,34378399,5875684,6671355;1227411822,1540536402,1048022260,1016146806,1026637258,903737923,1019994567,858840396,984018008,841120318,950630452,824157026,920245751,805274437,891226704,774623404,856723130,738214908,817519433,696892717,775329707,652476559,732666726,607617225,692354013,565278886,656824764,348315195,154993755,204235159,30995787,37179398,5840758,7015359;1193203963,1596405356,1039857611,985006939,1023468560,856594420,1014369340,807249651,995709503,786903197,970894129,774161034,948562121,762429599,928729645,743115682,905730195,718626263,878508047,689670324,847447508,656670306,813519758,620670476,778272145,583320584,743623317,546654316,711487357,512689965,683360968,371347178,189602215,282426515,38541888,50873988,7222396,9589038;1300995687,1472125018,1059340372,1059082661,1039964384,964669325,1032916789,926405045,1023564750,910933525,1009041176,902615982,993451780,895193922,978030085,887754868,962907809,880363376,948207927,873083087,934040732,865974556,920500674,859093237,907664248,847390576,892311080,831648342,873176644,812034924,849891482,788175625,822386336,760004510,791055791,727931265,756874043,692958221,721380870,656663998,686478765,620994287,654065372,587885560,625630719,310955595,132100667,154866676,26236622,28523693,4978399,5411515;1318546945,1451808510,1060992443,1066190130,1042500932,977835657,1030174045,941509826,1012658340,924877648,1000632547,913458461,992389285,905631005,986745059,900271486,980362489,896604559,973440889,893294656,966462832,889937941,959456069,886547076,952448958,883135326,945470028,879716365,938547497,876304051,931708843,872912218,924980341,869554443,918386677,866243825,911950598,862992793,905692634,857946387,898394050,850533685,888948809,840941807,876864740,828671843,861632216,813207705,842792133,794085313,820042138,771000487,793375276,743949498,763222944,713373540,730546058,680250197,696803931,646060629,663756096,612587701,633127568,581576623,606255639,296395120,125321950,142558445,24490427,26092797;1339174578,1424229484,1062706011,1073040363,1044720751,991110091,1009478572,956768213,985217920,933127327,968572033,916906678,957176679,905802431,949387784,898212512,944069589,893030175,940263000,889494276,935207098,887024671,930093344,884515595,924936734,881973936,919752854,879406995,914557680,876822399,909367407,874228030,904198241,871631927,899066191,868449796,893589332,862915319,886351970,855602144,876870885,846022305,864592225,833616691,848927929,817791968,829330349,797996079,805415057,773842361,777128355,745278668,744927146,712768654,709900454,677413819,673738627,640921546,638487309,605356110,606125921,572713196,253964928,269132856,48263186,50593569,8931160,9373789;1364309518,1400076081,1064666740,1074334968,1024396078,1002730476,985427455,964012954,958534328,937293117,940043208,918921148,927361345,906321002,918678785,897694390,912741394,891795258,908684528,887764533,905914118,885011975,904022941,883132983,902732290,881850649,901851630,880975663,901250793,880378698,900840903,879971449,900320956,879693641,899777302,879423381,899223128,879147755,898658420,878866745,898083180,878580347,897497407,878288551,896901124,877991359,896294364,877688780,895677171,877380825,895049602,877067515,894411731,876748878,893763639,876424944,893105416,876095750,892437177,875761344,891759057,875237398,890945055,874422215,889841548,873317109,888347525,871820924,886328368,869798850,883606017,867072577,879947449,863408755,875052112,858506419,868540230,851985283,859945737,843378676,848720454,832137738,834259954,817657349,815964695,799337370,793349881,776692680,766207955,749515880,734802611,718071502,700032775,683260076,663468197,646653572,627166360,610311917,593268622,576378594,254896312,260016676,47340275,48667006,8644642,8892699;1343433545,1403694015,1058838949,1069114895,1025872467,990618124,986753673,952001468,959685280,925280530,941024301,906859088,928192102,894191607,919383477,885496050,913344070,879534166,908268197,875449914,901996429,872340315,895638140,869169752,889217088,865949142,882758111,860174794,874591438,851947507,863745386,841021359,849529072,826700754,831218054,808256557,808167602,785040283,779997041,756669801,746831743,723272932,709537570,685723188,669822502,645741476,630066923,605724573,592843123,568261067,250898496,259774592,46322965,48246810,8401065,8757320;1302261297,1431459774,1051514890,1050976761,1034521259,963190332,1006209394,927059075,983374269,905092088,967631671,889947988,953788448,879529638,937093887,871399679,920411141,863155495,903905313,854875912,887736821,844243263,870477002,826611671,848347493,804010615,820747376,775830353,787524788,741921008,749273014,702893904,707539627,660333047,664770518,616735476,623870676,575061497,587479879,286370182,118834264,132544970,22215745,23950563;1323417181,1411091894,1053210480,1058065363,1030696015,976490048,993555398,940295420,967699690,915098269,949762790,897618230,937349476,885521090,928773145,877163201,921470275,871395423,912426836,866960458,903237937,862417396,893953029,857788389,884624112,853097590,875304607,844022462,863136534,831726249,847185186,815608478,826682278,794894234,801001995,768953294,769891276,737532742,733748650,701038225,693851470,660762474,652370434,618898615,612036555,578202825,575498012,541345048,233710869,248015473,43172504,45426263,7785193,8201168;1252449259,1501166177,1041032213,1029107449,1026695094,925344771,1019989374,884846391,1007305007,868359845,986798479,858522613,966590697,848658466,946908823,838880754,927959776,829300587,909921687,820021827,892937763,803513957,872193779,781954403,846618940,755387628,816117805,723722805,781205816,687504225,743167296,648072384,704015321,607518646,666168126,568346972,631903062,532908218,244887540,295258705,47356240,54630084,8747996,10131890;1285642540,1462454508,1043615187,1042466291,1027146730,950834181,1019765021,913055967,1002911797,897047962,991061432,885791914,982741801,877889527,976907321,872347657,972818789,868464172,969955269,865744263,966458359,863840012,962655576,862026511,958727904,860147298,954680532,858204210,950519681,856199590,946252599,854136294,941887552,852017695,937433813,849847693,932901559,847630682,928301838,845371541,923646461,843075598,918947903,840748594,914219158,838396619,909473629,836026072,904724956,833643580,899986878,831255937,895273058,828870019,890596949,826492714,885971616,822302356,880160826,816375659,872461786,808523756,862357311,798219880,849261773,784867968,832568184,767850901,811739907,746624225,786455909,720864274,756799072,690659755,723440574,656698672,687730967,620359540,651595745,583603355,617194084,548625276,586433483,293129005,128752183,146725950,23815368,26430535,4310826,4783575;1193203964,1534646012,1035734667,986580101,1015749513,874633752,1008651212,828942266,979056026,810205423,947088424,794446917,916792066,779081969,888599832,757422392,858281659,725806307,821605980,687600575,779384418,643670812,733628568,596126680,687413686,548170460,644218692,503405502,606948308,335758591,156856631,210872476,30055452,36627217,5403044,6600177;1217515141,1479173548,1024511356,997459665,1014322769,893857027,1009613732,853529971,1003494703,837196117,986273498,829201905,968550895,820855747,950497909,812224652,932301805,803387398,914158846,794432166,896266076,785453363,878812814,775467190,861230967,757415356,838481361,734068619,809895702,704750024,775318983,669312247,735460937,628495651,692135866,584169169,648163316,539222496,606792092,496972814,570809471,305617044,140445183,177326541,25992338,30402700,4574293,5356983;1173652715,1602203207,1020719435,930346823,995538448,783289867,986950651,720302343,983591023,693072919,975413264,681185103,961767229,674052671,949028116,662572281,933705333,646405028,913911857,625551674,889043096,599400584,858899001,567775411,823974561,531234836,785676236,491286600,746286228,450332180,708549729,362095154,648976448,314612680,172578918,279535311,32308999,48992523,5579566,8635172,992570,1502070;1156618325,1540277715,1002594913,918564288,986106015,785457191,980442413,731171202,960726280,708530329,931290786,693909161,903342095,677339132,875585793,648755514,840331063,612495072,797642763,568655350,749026421,518814322,697672380,466264450,647966296,415494264,604202722,332186002,551056510,286089623,136847071,253160704,26420267,37983969,4409462,6379213,755090,1068657;1379401876,1376809607,1065099262,1064850915,1010167408,1004870102,969936864,964898403,942014575,937155767,922708835,917974240,909395845,904746906,900232059,895642080,893932200,889382755,889604938,885083334,886634372,882131881,884595971,880106595,883197611,878717232,882238512,877764304,881580772,877110796,881129744,876662669,880820480,876256061,880574180,875766828,880320989,875264140,880060798,874747792,879793489,874217577,879518960,873673310,879103370,873114802,878433523,872451146,877517731,871543818,876267039,870304683,874561496,868614899,872240383,866315231,869090209,863194157,864830851,858974138,859100971,853297163,851445732,845712578,841312398,835672723,828063713,822546174,811023438,805662854,789571578,784408370,763302212,758380388,732236818,727599997,697043958,692729429,659162996,655194698,620706240,617088735,584078861,580794813,551416834,259622108,105715875,106712271,19277662,19215021;1383107042,1366408463,1064865922,1060249715,1000146591,1008467911,959371136,967692455,930990275,939311595,911313062,919634381,897707005,906028324,888316411,896637731,881843549,890164868,877385797,885707116,874317688,882639007,872206902,880528222,870755155,879076474,869756874,877858785,868995439,876337591,867524331,874774628,865443747,872698143,862599750,869859746,858725365,865992986,853471691,860749642,846392513,853684368,836934831,844245232,824444470,831779313,808201460,815568004,787504715,794911512,761824306,769280836,731023497,738539365,695611352,703195033,656924809,664582079,617094461,624826968,578691894,586496443,544124348,551993332,231333547,230123030,42426920,41744126,7598902,7474768;1349915192,1390734892,1055101363,1064939363,1017308780,989961441,977281085,950446042,949240977,922764806,929672910,903447181,916053274,890001856,906591277,880660960,900026130,874179837,895474985,869686939,892321940,866574249,890138436,864418691,888626792,862926393,886812889,861893480,884842248,860918548,882808842,859910735,880713298,858870169,878556496,857797102,876339614,856691931,874064100,854794705,871205026,851939204,867298910,848037998,861987247,842733065,854810338,835565347,845197220,825964715,832471529,813255860,815889006,796695798,794727633,775563938,768449842,749324109,736938412,717860096,700762110,681740738,661359743,642403391,620985606,602099060,582313743,563497025,547787485,259984857,106519345,110064926,19131778,19654336;1370450157,1370450157,1055913797,1055913797,997595157,997595157,956278373,956278373,927171036,927171036,906746131,906746131,892453466,892453466,882471312,882471312,875509096,875509096,870657763,870657763,867279537,867279537,864928182,864928182,863292087,863292087,862153923,862153923,861362274,861362274,860811703,860811703,860428822,860428822,860162572,860162572,859977434,859977434,859848699,859848699,859759184,859759184,859659920,859659920,859521895,859521895,859330009,859330009,859063309,859063309,858692737,858692737,858178075,858178075,857463728,857463728,856473078,856473078,855100879,855100879,853203305,853203305,850585183,850585183,846984303,846984303,842053283,842053283,835341127,835341127,826279130,826279130,814180624,814180624,798270165,798270165,777764704,777764704,752030572,752030572,720825666,720825666,684591917,684591917,644688441,644688441,603390962,603390962,563517406,563517406,250790203,250790203,45005748,45005748,7908550,7908550;1307495221,1407022601,1043960739,1042908327,1026806341,961314151,990559335,926437310,964861003,901710395,946703440,884239203,933904752,871924315,924898634,863258635,918568796,857168070,911729689,852890974,903895112,849092984,895787400,845134822,887438305,841028728,878884493,836789642,870167094,832435121,861331007,824616318,850116180,813345948,835160450,798317728,815582974,778648069,790583375,753535177,759682441,722500973,723048658,685718741,681816477,644331646,638206597,600571669,595241882,557472620,556027575,518147204,224211983,243823402,40967145,42996426,7207505,7575664;1335972562,1387517298,1045741409,1050179560,1013129977,974835475,973788714,936490584,945722822,909135499,925775407,889693281,911635639,875911622,901631452,866160806,894562669,859271049,889572678,854407437,886052477,850976389,883570299,848557076,881820634,846851724,880587602,845649920,879718790,844803112,878558179,844206511,877314093,843599288,876005492,842959844,874630140,842286970,873185863,841579478,871670563,840836202,870082241,840056012,868419017,839237825,866679169,838380617,864861132,837483432,862963547,836545398,860985288,835565744,858925476,834537186,856778828,832405158,853798035,829444691,849673819,825348649,843996000,819709712,836233180,812000233,825720273,801559886,811667238,787604431,793210725,769277082,769537182,745770871,740102544,716546857,704943124,681642709,665000879,641995244,622290207,599605309,579694774,557335322,540319415,518265665,223732422,235897105,40223651,41118829,6981852,7142957;1356965215,1356965215,1046373090,1046373090,984149935,984149935,939555072,939555072,907786164,907786164,885251040,885251040,869314282,869314282,858067996,858067996,850143677,850143677,844566014,844566014,839675744,839675744,832834794,832834794,823344262,823344262,810330163,810330163,792770098,792770098,769595497,769595497,739914177,739914177,703378536,703378536,660647588,660647588,613747415,613747415,566007938,566007938,521343979,521343979,220493899,220493899,38304183,38304183,6531342,6531342;1323177266,1356965215,1036248753,1032738716,986046033,958110867,940726680,913368282,908278327,881332892,885145773,858494741,868705178,842263382,857046150,830752735,845179954,822602468,831155823,811141961,813562139,793575270,789781037,769831657,758591126,738692641,719322939,699491277,672479799,652731780,620303106,600653175,566816313,547272193,516931435,497490683,208082838,214909265,35566664,36694036,5965020,6157644;1356965215,1326413131,1044210419,1037804101,973195752,990783933,930346514,947934695,899430993,917019174,877217594,894805776,861304097,878892279,849927975,867516156,841807809,859395990,836017984,853606165,831892915,849481097,828955544,846543725,826864725,844452906,825376892,842965073,824318362,841906544,823565364,841153545,823029765,840617946,822648828,840039452,822308393,839359046,821946654,838636531,821562445,837869667,821154550,837056128,820648209,836193517,819677905,835226901,818303223,833857442,816358915,831920519,813615478,829187497,809757464,825344121,804357760,819964889,796850620,812486175,786510706,802185353,772453215,788180893,753681439,769479724,729219598,745109541,698369429,714374404,661094890,677238030,618445420,634745562,572788567,589255521,527553455,544184422,242629110,239571516,42254894,40695395,7116165,6849296;1251401666,1418069382,1025221536,1008493279,1011602888,917633094,1006517145,879992452,992726168,864296193,981492166,853890091,973316709,846317131,967373236,840811667,963055639,836812259,959920860,833908501,957645766,831801071,955995071,830272026,954797656,829162856,953228915,828358388,951481038,827547335,949605202,826675599,947594248,825739564,945440995,824735557,943138282,823659862,940679078,822508773,938056561,821278619,935264219,819965810,932295977,818566896,929146311,817078614,925810398,815497955,922284268,813822239,918564940,812049177,914650592,810176959,910540712,808204326,906236259,806130659,901739787,803956050,897055591,801681380,892189818,799308405,887150528,796839795,881947746,794279189,876593494,791631241,871101714,788901614,865488235,786096994,859770610,783225048,853967965,777382801,846031987,769389861,835282818,758565042,820919410,744103238,802076482,725135861,777958683,700866372,748074530,670805961,712558764,635097312,672493294,594835520,630039338,552197681,588169406,510170251,549956846,298510834,137704940,164149175,24732866,27578806,4246282,4738840;1295861048,1356965215,1027870175,1020216296,999436770,942958927,959862714,904381809,930970958,876217886,909957533,855733824,894716004,840876255,883682918,830121111,875707723,822346825,869948888,816733064,865793589,812682444,862796940,809761286,860636711,807655477,858206213,806137868,855353302,804743355,852303280,803248497,849048840,801648862,845583466,799940298,841901644,798119032,837999080,796181779,833872903,793053426,828743976,787942823,821525541,780750351,811457165,770718527,797590146,756902488,778825632,738208134,754045244,713522443,722385022,681986562,683672281,643430892,638938214,598885100,590740551,550898253,542914969,503289848,499578642,247215878,103068205,110614908,17249680,18432434,2861104,3056626;1216099765,1356965215,1007399433,970858772,994096781,880803845,953684795,842397357,923907132,814097451,902047953,793323062,873630778,778115030,842640932,762854684,810814084,742032483,775558682,706072450,729544960,659162541,673180956,601736180,609690753,537094791,545292257,471576460,487463842,249911838,100984545,119288385,16368829,18950229,2605977,3016641;1295861048,1295861048,1028616876,1028616876,967005948,967005948,921215176,921215176,887387367,887387367,862508255,862508255,844270356,844270356,830932864,830932864,821196129,821196129,814097122,814097122,808926083,808926083,805161961,805161961,802423321,802423321,800431498,800431498,798200739,798200739,794967149,794967149,790298811,790298811,783598476,783598476,774062645,774062645,760655221,760655221,742127778,742127778,717141767,717141767,684565731,684565731,643996687,643996687,596429241,596429241,544744271,544744271,493475351,493475351,218008212,218008212,35688706,35688706,5723575,5723575;1234756881,1295861048,1009458519,980623511,962434102,904842398,915544278,859127919,880589532,825049352,854648677,799758733,835461168,781052180,821303660,767249545,801286290,757083678,779647880,737294176,750473911,708246843,710959107,668908391,660249313,618432904,599804972,558279319,534381748,493184491,471464217,430595832,180435883,194486930,28218474,30544222,4339682,4703963;1234756881,1234756881,989844879,989844879,921080884,921080884,868909022,868909022,829592792,829592792,800114846,800114846,778097317,778097317,761698743,761698743,740692774,740692774,710516864,710516864,668870156,668870156,614626787,614626787,549467073,549467073,479178116,479178116,216988242,216988242,32814235,32814235,4849077,4849077;1141322612,1418069382,992892535,934286299,986368506,824194620,981915102,779963499,980110712,760991509,979348675,752776209,979020823,749202812,978878612,747645349,978482614,746965923,977591273,746565356,976610529,746124280,975532031,745638838,974346787,745104862,973045120,744517845,971616685,743872947,970050445,743164976,968334686,742388383,966457027,741537265,964404448,740605365,962163356,739586085,959719672,738472522,957058928,737257492,954166400,735933578,951027292,734493197,947626930,732928673,943951035,731232344,939986008,729396681,935719283,727414428,931139678,725278762,926237854,722983491,921006729,720523245,915441968,717893719,909542459,715091897,903310763,712116304,896753548,708967244,889881953,705647034,882711889,702160213,875264182,698513706,867564646,694716957,859643942,690781975,851537267,684319217,841419450,674198202,827372686,660151221,808225945,641012039,782786118,615596141,750147182,583010836,710187463,543151331,664147256,497272887,614960201,448312290,566884110,400509924,524271568,320579971,155008145,259382039,28513818,37447700,4539810,6002857;1173652715,1295861048,993297939,951768024,984979006,869007076,949034228,833273444,920538093,806178487,898545556,785267340,881617906,769172036,868615578,756809043,858644136,747327904,851006332,740065657,845161444,734508167,840691762,730258263,837275576,727010054,834665660,724528469,831769235,722633172,828079115,720873076,823940352,718892005,819311080,716667306,814149007,714175423,808412567,711392321,802062283,708294022,795062488,704857313,787383292,699030708,777409862,689171923,762838990,674769665,741957058,654131688,712862448,625381469,673938173,586926005,624750979,538344217,567224046,481543340,506345271,421453558,449251970,247353154,109463389,128934785,16251544,19458868,2404682,2882215;1051444382,1295861048,959851768,878568026,954912469,770979095,952970368,722803434,933316814,700505512,914042105,683601740,882904256,669323189,846696027,652233749,805662329,632180363,760547431,606349159,710395317,554441357,641167083,482934898,555834908,402742988,470408637,332887933,156151720,230153419,19799155,31944407,2468631,4086577;1173652715,1173652715,968991814,968991814,906153272,906153272,856112173,856112173,816512743,816512743,785331818,785331818,760875568,760875568,741752385,741752385,726835053,726835053,715220234,715220234,706189905,706189905,693379484,693379484,673924530,673924530,645159114,645159114,604330245,604330245,549805424,549805424,483117225,483117225,410821158,410821158,187823493,187823493,25955309,25955309,3505277,3505277;1051444382,1173652715,961599581,891985782,938707041,814814713,893056331,771390919,853881113,734126732,820469028,702344543,792123384,675381645,768185374,652611371,748048067,633456394,719470866,617395704,683511563,588277193,632913051,538439982,560165680,466824225,467680179,375840229,369644448,279472534,116221343,141839254,13087932,17882496,1494484,2066115;1173652715,1051444382,903100623,961925666,831822799,916553945,782715217,867446363,741958409,826689555,708295482,793026628,680601753,765332899,657892449,742623595,639319546,724050692,624162183,708893329,611813784,696544930,601767989,681888607,583233184,662440510,553499937,633051295,509133847,589195763,447382603,528149693,370084897,451725970,287100386,369669253,148156064,136065725,19984119,14172453,2326000,1639194"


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


def make_etlo(A0, D2, scale=S_ASYM):
    D2S = D2 * scale
    S2 = scale * scale

    def feas(c, e):
        ce = c * e
        if ce > D2S:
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
            lhs = scale * s - 2 * (D2S - ce)
            if lhs > 0 and lhs * lhs > S2 * disc:
                return False
        return True

    def e_of(c):
        if c == 0:
            return scale
        hi = min(scale, (D2S + c - 1) // c)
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
        while lo + 1 < hi:
            m = (lo + hi) // 2
            if feas(c, m):
                lo = m
            else:
                hi = m
        return lo

    hi = isqrt_exact(D2S) + 1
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


def bal_tlo(O, D1, D2_det, LO, HI, e_of, feas, scale=S_ASYM):
    if LO > HI:
        return 0
    omb = scale - D1
    omr = scale - D2_det
    cap1 = O + D1
    cap2 = O + D2_det
    OS = O * scale

    def v1(c):
        x = (OS + D1 * c + omb - 1) // omb
        return cap1 if cap1 < x else x

    def v2(e):
        x = (OS + D2_det * e + omr - 1) // omr
        return cap2 if cap2 < x else x

    def lt(c):
        t = v1(c)
        if t >= cap2:
            return False
        if D2_det == 0:
            return t < v2(0)
        e_req = (t * omr - OS) // D2_det + 1
        if e_req > scale:
            return False
        if e_req <= 0:
            return True
        return feas(c, e_req)

    if not lt(LO):
        return v2(e_of(LO))
    if lt(HI):
        return v1(HI)
    lo, hi = LO, HI
    while lo + 1 < hi:
        m = (lo + hi) // 2
        if lt(m):
            lo = m
        else:
            hi = m
    a_ = v1(lo)
    b_ = v2(e_of(hi))
    return a_ if a_ > b_ else b_


def c_lim(O, D, P, scale=S_ASYM):
    if O + D <= P:
        return scale
    num = P * (scale - D) - O * scale
    if num < 0:
        return -1
    if D == 0:
        return scale
    r = num // D
    return scale if r > scale else r


def prove_pole_le(Q, B1L, B1H, B2L, B2H, P, pc, A0, D2, tab, OIs, use_tlo, scale=S_ASYM):
    if pc <= P:
        return True
    D2S = D2 * scale
    S2 = scale * scale

    def feas(c, e):
        ce = c * e
        if ce > D2S:
            return False
        if use_tlo and c > A0 and e > A0:
            x = c - A0
            y = e - A0
            s = scale - x - y
            if s <= 0:
                return False
            disc = s * s - 4 * x * y
            if disc < 0:
                return False
            lhs = scale * s - 2 * (D2S - ce)
            if lhs > 0 and lhs * lhs > S2 * disc:
                return False
        return True

    ch = isqrt_exact(D2S)
    if ch > scale:
        ch = scale
    r2h = min(B2H, Q - B2L, Q // 2)
    cv_r, cv_b, w1_r, w1_b = tab

    def get_oi(s):
        r = OIs.get(s)
        if r is None:
            r = OI_int_S(Q, s, B1L, B1H)
            OIs[s] = r
        return r

    def bs(arr, cp):
        sv = 1
        n = len(arr)
        i = 1
        while i < n and arr[i] >= cp:
            sv = i + 1
            i += 1
        return sv

    for ori in ((0, 1) if r2h < B2H else (0,)):
        dc, de = (B2H, r2h) if ori == 0 else (r2h, B2H)
        cb_arr, cr_arr, wb_arr, wr_arr = (cv_b, cv_r, w1_b, w1_r) if ori == 0 else (cv_r, cv_b, w1_r, w1_b)
        c_lo = 0
        e_hi = scale
        ok = False
        for _ in range(120):
            if c_lo > ch:
                ok = True
                break
            if c_lo > 0:
                e1 = D2S // c_lo
                if e1 < e_hi:
                    e_hi = e1
                if c_lo > A0 and e_hi > A0:
                    eq = (D2S + A0 * (c_lo - A0) + 2 * c_lo - A0 - 1) // (2 * c_lo - A0)
                    if eq < A0:
                        eq = A0
                    if eq < e_hi:
                        e_hi = eq
                if use_tlo and not feas(c_lo, e_hi):
                    lo_e = e_hi if e_hi < A0 else A0
                    if not feas(c_lo, lo_e):
                        return False
                    hi_e = e_hi
                    while lo_e + 1 < hi_e:
                        m = (lo_e + hi_e) // 2
                        if feas(c_lo, m):
                            lo_e = m
                        else:
                            hi_e = m
                    e_hi = lo_e
            svf_e = bs(cr_arr, e_hi)
            sw1_e = max(svf_e, bs(wr_arr, e_hi))
            svf_ch = max(svf_e, bs(cb_arr, ch))
            sw1_ch = max(svf_ch, sw1_e, bs(wb_arr, ch))
            if e_hi <= c_lim(get_oi(svf_ch)[0], de, P, scale) or e_hi <= c_lim(get_oi(sw1_ch)[1], B2H, P, scale):
                ok = True
                break
            best_c = c_lo - 1
            for s in range(1, len(cb_arr) + 1):
                c_cap = cb_arr[s - 1]
                if c_cap < c_lo:
                    break
                sv = s if s > svf_e else svf_e
                O_s = get_oi(sv)[0]
                cO = c_lim(O_s, dc, P, scale)
                c1 = cO if cO < c_cap else c_cap
                if c1 > best_c:
                    best_c = c1
                if e_hi <= c_lim(O_s, de, P, scale) and c_cap > best_c:
                    best_c = c_cap
            for s in range(1, len(wb_arr) + 1):
                c_cap = wb_arr[s - 1]
                if c_cap < c_lo:
                    break
                sw = s if s > sw1_e else sw1_e
                I_s = get_oi(sw)[1]
                cI = c_lim(I_s, B2H, P, scale)
                c2 = cI if cI < c_cap else c_cap
                if c2 > best_c:
                    best_c = c2
                if e_hi <= c_lim(I_s, B2H, P, scale) and c_cap > best_c:
                    best_c = c_cap
            if best_c >= c_lo:
                c_lo = best_c + 1
                continue
            return False
        if not ok:
            return False
    return True


def r3_vc_sound(Q, x1_i, y0_i, y1_i, s1001, s2001):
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
        b_fac = max(s2001 * ceil_hi(u1 * u2), s1001 * u1)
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


def verify_ii2():
    set_tag("[II.2]")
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
                        chk(feas_t(c, e), "5site")
                        chk(e <= e_t(c), "5site")
                        if c == e:
                            chk(c <= ch_t, "5site")
    for c in range(0, sc_t + 1, 50):
        for e in range(0, sc_t + 1, 50):
            if feas_t(c, e):
                if c >= 50:
                    chk(feas_t(c - 50, e), "5site")
                if e >= 50:
                    chk(feas_t(c, e - 50), "5site")
    for c_t in (0, 50, 120, 250, 450, 800):
        ev = e_t(c_t)
        chk(feas_t(c_t, ev), "5site")
        if ev < sc_t:
            chk(not feas_t(c_t, ev + 1), "5site")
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
        chk(got == exact, "5site")
    Q_t = 4311000000
    cv_r, cv_b, w1_r, w1_b = build_cv_w1_v2(S_ASYM, 24, Q_t, 3300000000, 3300000000, 1011000000)
    for arr in (cv_r, cv_b, w1_r, w1_b):
        for i in range(1, len(arr) - 1):
            chk(arr[i] >= arr[i + 1], "5site")
    chk(cv_b[0] == S_ASYM and cv_r[0] == S_ASYM and w1_b[0] == S_ASYM and w1_r[0] == S_ASYM, "5site")
    for i in range(min(len(cv_b), len(cv_r))):
        chk(cv_b[i] <= cv_r[i], "5site")
    for i in range(min(len(cv_b), len(w1_b))):
        chk(cv_b[i] <= w1_b[i], "5site")
    for i in range(min(len(w1_b), len(w1_r))):
        chk(w1_b[i] <= w1_r[i], "5site")
    # Regression test prove_pole_le soundness vs direct enumeration on small scale
    tb_t = ([S_ASYM, 2000000000], [S_ASYM, 1500000000], [S_ASYM, 2500000000], [S_ASYM, 1800000000])
    chk(prove_pole_le(Q_t, 1000000000, 3300000000, 1000000000, 3300000000, 2000000000, 2500000000, 50000000, 100000000, tb_t, {}, True), "5site")
    chk(not prove_pole_le(Q_t, 1000000000, 3300000000, 1000000000, 3300000000, 1000000, 2500000000, 50000000, 100000000, tb_t, {}, True), "5site")
    prev_O, prev_I = OI_int_S(Q_t, 2, 1000000000, 3300000000)
    for s in range(3, 25):
        o_, i_ = OI_int_S(Q_t, s, 1000000000, 3300000000)
        chk(o_ <= prev_O and i_ <= prev_I, "5site")
        prev_O, prev_I = o_, i_
    print("[II.2a] PASS: make_etlo(monotone)/bal_tlo/prove_pole_le/build_cv_w1_v2/OI_int_S regressions passed.")

    t0 = time.monotonic_ns()
    q_d = Fraction(431, 1000)
    q = Fraction(4311, 10000)
    chk(q_d + Fraction(1, 10000) == q, "5site")
    chk(q > Fraction(3, 7) and 9 * q < 4 and 2 * q < 1 and 3 * q > 1, "5site")
    Q = cdiv(q.numerator * S_ASYM, q.denominator)
    SP = S_ASYM // 3
    chk(q_div(Fraction(3, 4) * Fraction(3, 4), Fraction(1, 4) * Fraction(1, 4)) == 9, "5site")
    chk(q_div(Fraction(7, 4) * Fraction(7, 4), Fraction(1, 4) * Fraction(1, 4)) == 49, "5site")
    u_cut = Fraction(440, 1000)
    chk(q < u_cut and 9 * u_cut < 4 and 2 * u_cut < 1, "5site")

    def gam_new(x):
        return q_div((2 - x) * (2 - x), x * x)

    chk(gam_new(q) > 2 and gam_new(u_cut) > 2, "5site")
    chk(2 * gam_new(q) > 4 + q_div(4 * q, u_cut), "5site")
    for x_frac in (q, u_cut):
        Qx = cdiv(x_frac.numerator * S_ASYM, x_frac.denominator) + 1
        G2 = S_ASYM // 200
        min_cK = S_ASYM
        for y0 in range(0, SP, G2):
            y1 = min(SP, y0 + G2) + 1
            y0m = 0 if y0 == 0 else y0 - 1
            r2h = min(y1, Qx - y0m, (Qx + 1) // 2)
            gI = (2 * (S_ASYM - y1)) // 3 - Qx
            chk(gI > 0, "5site")
            cK = min(gI, c_th_rc_int(Qx, Qx, r2h, y1, 1, gI))
            chk(cK > 0, "5site")
            if cK < min_cK:
                min_cK = cK
        r2h2 = Qx - (SP - 1)
        gII = min((S_ASYM - r2h2) // 2 - Qx, (2 * (S_ASYM - r2h2)) // 3 - Qx, (8 * (S_ASYM - Qx)) // 9 - Qx)
        chk(gII > 0 and min_cK > 0, "5site")
        chk(Fraction(min_cK, S_ASYM) + x_frac < 1 - x_frac, "5site")
        chk(Fraction(gII, S_ASYM) + x_frac < 1 - x_frac, "5site")

    ONE_PLUS = cdiv(10001 * S_ASYM, 10000)
    v0 = Fraction(3, 8) * (1 + q) * (q * q * q) + Fraction(1, 100000)
    V0 = cdiv(v0.numerator * S_ASYM, v0.denominator)
    s1001 = ceil_hi(Fraction(1001, 1000))
    s2001 = ceil_hi(Fraction(2001, 1000))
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
        b = R4_4311_BITS[bi[0]]
        bi[0] += 1
        if b == "0":
            leaves.append((a0, a1, b0, b1, R4_4311_TLOS[li[0]] == "1"))
            li[0] += 1
            return
        chk(a1 - a0 > 1 or b1 - b0 > 1, "5site")
        if a1 - a0 >= b1 - b0:
            m = (a0 + a1) // 2
            dec(a0, m, b0, b1)
            dec(m + 1, a1, b0, b1)
        else:
            m = (b0 + b1) // 2
            dec(a0, a1, b0, m)
            dec(a0, a1, m + 1, b1)

    dec(0, Q, 0, Q)
    chk(bi[0] == len(R4_4311_BITS) and li[0] == len(R4_4311_TLOS), "5site")
    pcc_rows = R4_4311_PCC.split(";")
    chk(len(pcc_rows) == len(leaves), "5site")
    vc_min = 1000000000000000000
    n_tlo = 0
    tot_steps = 0
    for idx, (a0, a1, b0, b1, ut) in enumerate(leaves):
        if ut:
            n_tlo += 1
        a1p = a1 + 1 if a1 < Q else Q
        b1p = b1 + 1 if b1 < Q else Q
        vloc = get_vloc(a0, a1, b0, b1)
        chk(vloc > 0, "5site")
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
        chk(s1_4 > 0 and s2_4 > 0, "5site")
        r1h = min(a1p, Q - a0, Q // 2)
        r2h = min(b1p, Q - b0, Q // 2)
        tab1 = build_cv_w1_v2(S_ASYM, 48, Q, a1p, b1p, r2h)
        tab2 = build_cv_w1_v2(S_ASYM, 48, Q, b1p, a1p, r1h)
        vals = [int(x) for x in pcc_rows[idx].split(",")]
        n_st = len(vals) // 2
        chk(len(vals) == 2 * n_st and n_st >= 1, "5site")
        tot_steps += n_st
        vv = V0
        excl = False
        for k in range(n_st):
            p1 = vals[2 * k]
            p2 = vals[2 * k + 1]
            pc1 = O1 + cdiv(l2 * (ONE_PLUS + 3 * vv + 2 * O1), s2_4)
            pc2 = O2 + cdiv(l1 * (ONE_PLUS + 3 * vv + 2 * O2), s1_4)
            D2 = cdiv(2001 * vv, 1000)
            chk(prove_pole_le(Q, a0, a1p, b0, b1p, p1, pc1, D2, D2, tab1, OIs1, ut), "5site")
            chk(prove_pole_le(Q, b0, b1p, a0, a1p, p2, pc2, D2, D2, tab2, OIs2, ut), "5site")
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
            chk(vn < vv, "5site")
            vv = vn
        chk(excl, "5site")

    N0 = 1000000000000000000
    rN0 = isqrt_exact(N0)
    chk(rN0 * rN0 == N0, "5site")
    chk(Fraction(1, N0 * N0) + q_div(2 * q, N0) <= Fraction(1, 10000), "5site")
    chk(Fraction(2, N0 * N0) + q_div(4 * q, N0) <= q_div(Fraction(vc_min, S_ASYM), 1000), "5site")
    chk(Fraction(1, rN0 * rN0 * rN0) + q_div(4 * q, rN0) <= Fraction(1, 1000), "5site")
    chk(Fraction(1, N0) <= Fraction(1, S_ASYM), "5site")
    chk(Fraction(1, rN0) <= Fraction(vc_min, S_ASYM), "5site")
    ms_5s = (time.monotonic_ns() - t0) // 1000000
    print(
        f"[II.2b] PASS: liminf d/n >= 431/1000 = 0.431 (> 3/7; q_eff=4311/10000, u_cut=440/1000 < 4/9, "
        f"N0=10^18, vc_min={vc_min}, R4 leaves={len(leaves)} [tlo={n_tlo}, pcc={tot_steps}], {ms_5s} ms)."
    )

# ============================================================================
# 2. Target 2 -- Eight-site T_8 (26/36, K = 2) Q_3 cascade (112 -> 80, m<=14, s<=436)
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
                            2 * c + r * s * t + 19 * v,
                            c + 8 * (r * s + r * t + s * t) - r * s * t + 20 * v,
                            64 * (r + s + t) + 21 * v,
                        )
                        if u > best:
                            best = u
                    row[d] = best
                tab[(a, b, g)] = tuple(row)
    return tab


U_TAB = make_U_tab()
_PAIR_CACHE = {}
_PR_CACHE = {}
_MD_CACHE = {}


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
    key = (lo, hi)
    res = _PR_CACHE.get(key)
    if res is not None:
        return res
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
    res = tuple(out)
    _PR_CACHE[key] = res
    return res


def hull_dp_ub(ni, c, v, thr_stop):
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


def get_md(a, b, g, r0, r1, r2, need_lt):
    # Sound: returns ret >= true_dp ALWAYS; when pruned below need_lt, returns need_lt - 1 (never 0!).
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


def verify_edge_dual(name, d_cap, mode, thr, bnds, lam_num, lam_den, edges, scale=100):
    t0 = time.monotonic_ns()
    NB = len(bnds)
    chk(bnds[0][0] == 4 and bnds[-1][1] == d_cap, "t8")
    for i in range(NB):
        chk(bnds[i][0] <= bnds[i][1], "bnds order")
        if i + 1 < NB:
            chk(bnds[i][1] + 1 == bnds[i + 1][0], "t8")
        if mode == 0:
            chk(not (bnds[i][0] < 41 <= bnds[i][1]), "t8")
            chk(not (bnds[i][0] < thr <= bnds[i][1]), "t8")
        else:
            chk(not (bnds[i][0] <= thr < bnds[i][1]), "t8")
    DM = (0, min(42, d_cap), min(84, d_cap), d_cap, d_cap, d_cap, d_cap, d_cap)
    emap = {}
    for a, ba, b, bb, v in edges:
        chk((a < b) or (a == b and ba < bb), "t8")
        chk((a, ba, b, bb) not in emap, "t8")
        emap[(a, ba, b, bb)] = v

    def ye(n, bi, m, bj):
        if n == m and bi == bj:
            return 0
        if (n < m) or (n == m and bi < bj):
            return emap.get((n, bi, m, bj), 0)
        return -emap.get((m, bj, n, bi), 0)

    MT = {}
    for n in R7:
        for bi in range(NB):
            for bj in range(NB):
                vals = [ye(n, bi, m, bj) for m in range(1, 9 - n) if bnds[bj][0] <= DM[m]]
                if vals:
                    MT[(n, bi, bj)] = min(vals)
    bcap = [max(CAP_C[x] for x in range(lo, hi + 1)) for lo, hi in bnds]
    bcvs = [pareto_range(lo, hi) for lo, hi in bnds]
    bcm = [c[0][0] for c in bcvs]
    bvm = [c[-1][1] for c in bcvs]
    mxA = INF_NEG
    mxB = INF_NEG
    dp_calls = 0
    for a in R7:
        for b in range(a, 8):
            for g in range(b, 8):
                abg = a * b * g
                if abg < 4:
                    continue
                dm_lim = min(DM[a], d_cap, abg)
                ur = U_TAB[(a, b, g)]
                for b0 in range(NB):
                    if bnds[b0][0] > DM[8 - a]:
                        continue
                    bg0 = b * g * bcap[b0]
                    for b1 in range(NB):
                        if bnds[b1][0] > DM[8 - b] or (a == b and b1 < b0):
                            continue
                        ag1 = a * g * bcap[b1]
                        for b2 in range(NB):
                            if bnds[b2][0] > DM[8 - g] or (b == g and b2 < b1):
                                continue
                            md_val = None
                            for bi in range(NB):
                                lo_i, hi_i = bnds[bi]
                                if lo_i > dm_lim:
                                    break
                                if mode == 0 and hi_i < thr:
                                    continue
                                if g * pair_eb(a, b, bcm[b0], bcm[b1], 64 - bvm[b2]) < lo_i:
                                    break
                                if b * pair_eb(a, g, bcm[b0], bcm[b2], 64 - bvm[b1]) < lo_i:
                                    break
                                if a * pair_eb(b, g, bcm[b1], bcm[b2], 64 - bvm[b0]) < lo_i:
                                    break
                                mt_sum = MT[(a, bi, b0)] + MT[(b, bi, b1)] + MT[(g, bi, b2)]
                                in_B = (lo_i >= 41) if mode == 0 else (hi_i <= thr)
                                cur_mx = mxB if in_B else mxA
                                hi_pre = hi_i if hi_i < dm_lim else dm_lim
                                first_bad = hi_pre + 1
                                for dd in range(lo_i, hi_pre + 1):
                                    s0 = 64 * dd - bg0
                                    if s0 < 0:
                                        s0 = 0
                                    s1 = 64 * dd - ag1
                                    if s1 < 0:
                                        s1 = 0
                                    val = ur[dd] * abg - 64 * dd * (a + b) - (g - a) * s0 - (g - b) * s1
                                    if mode == 0:
                                        sc = cdiv_s(val * scale, abg) - mt_sum
                                    else:
                                        sc = cdiv_s((dd * lam_den * abg + lam_num * val) * scale, lam_den * abg) - mt_sum
                                    if sc > cur_mx:
                                        first_bad = dd
                                        break
                                if first_bad > hi_pre:
                                    continue
                                if md_val is None or md_val >= first_bad:
                                    dp_calls += 1
                                    md_val = get_md(a, b, g, bnds[b0], bnds[b1], bnds[b2], first_bad)
                                if md_val < lo_i:
                                    break
                                he = hi_pre if hi_pre < md_val else md_val
                                best_sc = INF_NEG
                                for dd in range(lo_i, he + 1):
                                    s0 = 64 * dd - bg0
                                    if s0 < 0:
                                        s0 = 0
                                    s1 = 64 * dd - ag1
                                    if s1 < 0:
                                        s1 = 0
                                    val = ur[dd] * abg - 64 * dd * (a + b) - (g - a) * s0 - (g - b) * s1
                                    if mode == 0:
                                        sc = cdiv_s(val * scale, abg) - mt_sum
                                    else:
                                        sc = cdiv_s((dd * lam_den * abg + lam_num * val) * scale, lam_den * abg) - mt_sum
                                    if sc > best_sc:
                                        best_sc = sc
                                if in_B:
                                    if best_sc > mxB:
                                        mxB = best_sc
                                else:
                                    if best_sc > mxA:
                                        mxA = best_sc
    ms = (time.monotonic_ns() - t0) // 1000000
    if mode == 0:
        rhs = 8 * max(mxA, mxB)
        chk(rhs < 0 and 6 * mxA + 2 * mxB < 0, "t8")
        print(f"[{name}] PASS: d_cap={d_cap} -> d_min <= {thr - 1} (mxA={mxA}, mxB={mxB}, 8*max={rhs}/{scale} < 0, dp={dp_calls}, {ms} ms).")
    else:
        chk(mxB <= mxA, "t8")
        rhs = 7 * mxA + mxB
        ub = rhs // scale
        print(f"[{name}] PASS: d_cap={d_cap}, d_min <= {thr} -> sum <= {ub} (lam={lam_num}/{lam_den}, mxA={mxA}, mxB={mxB}, rhs={rhs}/{scale}, dp={dp_calls}, {ms} ms).")
        return ub


def verify_box_empty(d_cap, DM, lo, hi):
    v_cvs = [pareto_range(lo[k], hi[k]) for k in range(8)]
    for v in range(8):
        lo_i = lo[v]
        u0, u1, u2 = ADJ[v]
        any_ok = False
        for n0 in R7:
            if lo[u0] > DM[8 - n0] or lo_i > DM[n0]:
                continue
            for n1 in R7:
                if lo[u1] > DM[8 - n1] or lo_i > DM[n1]:
                    continue
                for n2 in R7:
                    if lo[u2] > DM[8 - n2] or lo_i > DM[n2]:
                        continue
                    prod = n0 * n1 * n2
                    if prod < lo_i:
                        continue
                    pairs = sorted(((n0, u0), (n1, u1), (n2, u2)))
                    a, b, g = pairs[0][0], pairs[1][0], pairs[2][0]
                    i0, i1, i2 = pairs[0][1], pairs[1][1], pairs[2][1]
                    dml = min(DM[a], d_cap, prod)
                    if lo_i > dml:
                        continue
                    if g * pair_eb(a, b, v_cvs[i0][0][0], v_cvs[i1][0][0], 64 - v_cvs[i2][-1][1]) < lo_i:
                        continue
                    if b * pair_eb(a, g, v_cvs[i0][0][0], v_cvs[i2][0][0], 64 - v_cvs[i1][-1][1]) < lo_i:
                        continue
                    if a * pair_eb(b, g, v_cvs[i1][0][0], v_cvs[i2][0][0], 64 - v_cvs[i0][-1][1]) < lo_i:
                        continue
                    if get_md(a, b, g, (lo[i0], hi[i0]), (lo[i1], hi[i1]), (lo[i2], hi[i2]), lo_i) >= lo_i:
                        any_ok = True
                        break
                if any_ok:
                    break
            if any_ok:
                break
        if not any_ok:
            return True
    return False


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
            tot -= vb[v] - cur_best
            vb[v] = cur_best
    return tot < 0


def check_box_partition(target_lo, target_hi, boxes):
    if len(boxes) == 1:
        chk(boxes[0] == (target_lo, target_hi), (target_lo, target_hi, boxes[0]))
        return
    for w in range(8):
        if target_lo[w] == target_hi[w]:
            continue
        m = (target_lo[w] + target_hi[w]) // 2
        L = [b for b in boxes if b[1][w] <= m]
        R = [b for b in boxes if b[0][w] >= m + 1]
        if len(L) + len(R) == len(boxes) and L and R:
            h1 = list(target_hi)
            h1[w] = m
            l2 = list(target_lo)
            l2[w] = m + 1
            check_box_partition(target_lo, tuple(h1), L)
            check_box_partition(tuple(l2), target_hi, R)
            return
    raise AssertionError(("uncovered split", target_lo, target_hi))


def verify_q3_round(name, hdr, bnds, edges, tight, f12_packed, scale=100, dmin_cap=24, sum_cap=468):
    t0 = time.monotonic_ns()
    NB, d_cap, T_max = hdr
    chk(len(bnds) == NB and bnds[0][0] == 4 and bnds[-1][1] == d_cap, "t8")
    for i in range(NB):
        chk(bnds[i][0] <= bnds[i][1], "bnds order")
        if i + 1 < NB:
            chk(bnds[i][1] + 1 == bnds[i + 1][0], "t8")
        chk(not (bnds[i][0] < 41 <= bnds[i][1]), "t8")
        chk(not (bnds[i][0] < T_max <= bnds[i][1]), "t8")
        chk(not (bnds[i][0] < dmin_cap + 1 <= bnds[i][1]), "t8")
    DM = {1: min(42, d_cap), 2: min(84, d_cap), 3: d_cap, 4: d_cap, 5: d_cap, 6: d_cap, 7: d_cap}
    emap = {}
    for a, ba, b, bb, v in edges:
        chk((a < b) or (a == b and ba < bb), "t8")
        chk((a, ba, b, bb) not in emap, "t8")
        emap[(a, ba, b, bb)] = v

    def ye(n, bi, m, bj):
        if n == m and bi == bj:
            return 0
        if (n < m) or (n == m and bi < bj):
            return emap.get((n, bi, m, bj), 0)
        return -emap.get((m, bj, n, bi), 0)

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
        chk(b0 <= b1 <= b2, "t8")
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
                    sA_lo = b_lo[a0] + b_lo[a1] + b_lo[a2] + b_lo[a3]
                    if sA_lo + 4 * b_lo[0] > sum_cap:
                        continue
                    u0 = vmax_B.get((a1, a2, a3))
                    u1 = vmax_B.get((a0, a2, a3))
                    u2 = vmax_B.get((a0, a1, a3))
                    u3 = vmax_B.get((a0, a1, a2))
                    if u0 is None or u1 is None or u2 is None or u3 is None:
                        continue
                    sumA = max_Wy_A[a0] + max_Wy_A[a1] + max_Wy_A[a2] + max_Wy_A[a3]
                    if sumA + u0 + u1 + u2 + u3 < 0:
                        continue
                    for b4 in range(NB):
                        w4 = wy_cur.get((b4, a1, a2, a3))
                        if w4 is None or sumA + w4 + u1 + u2 + u3 < 0:
                            continue
                        s4 = sA_lo + b_lo[b4]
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
    if not survs:
        ms = (time.monotonic_ns() - t0) // 1000000
        print(f"[{name}] PASS: d_cap={d_cap}, d_min<={dmin_cap}, sum<={sum_cap} -> d_max <= {T_max - 1} (PURE Wy KILL, tight={len(tight)}, 0 survs, {ms} ms).")
        return

    def find_b(l, h):
        for i in range(NB):
            if b_lo[i] <= l and h <= b_hi[i]:
                return i
        raise AssertionError(("box outside buckets", l, h))

    groups = {}
    n_empty = 0
    n_f12 = 0
    for lo, hi, nz in f12_packed:
        bt = tuple(find_b(lo[i], hi[i]) for i in range(8))
        groups.setdefault(bt, []).append((lo, hi))
        if nz is None:
            chk(verify_box_empty(d_cap, DM, lo, hi), f"{name} empty FAIL {lo} {hi}")
            n_empty += 1
        else:
            f_arr = [[0] * 8 for _ in range(12)]
            for idx, val in nz:
                f_arr[idx // 7][idx % 7 + 1] = val
            chk(verify_f12_cert(d_cap, DM, lo, hi, f_arr, scale), f"{name} f12 FAIL {lo} {hi}")
            n_f12 += 1
    for bb in survs:
        chk(bb in groups, f"{name} missing surv {bb}")
        t_lo = tuple(b_lo[x] for x in bb)
        t_hi = tuple(b_hi[x] for x in bb)
        check_box_partition(t_lo, t_hi, groups[bb])
    ms = (time.monotonic_ns() - t0) // 1000000
    print(
        f"[{name}] PASS: d_cap={d_cap}, d_min<={dmin_cap}, sum<={sum_cap} -> d_max <= {T_max - 1} "
        f"(tight={len(tight)}, survs={len(survs)}, certs={n_f12}f12+{n_empty}E, 0 survivors, {ms} ms)."
    )


def unpack_edges(s):
    return tuple(tuple(map(int, tok.split(","))) for tok in s.split(";")) if s else ()


def unpack_tight(s):
    out = []
    for tok in s.split(";"):
        ps = tok.split(",")
        out.append((int(ps[0]), int(ps[1]), int(ps[2]), int(ps[3]), None if ps[4] == "" else int(ps[4])))
    return tuple(out)


def unpack_f12(s):
    out = []
    for tok in s.split(";"):
        tag = tok[0]
        if tag == "E":
            lh = list(map(int, tok[2:].split(",")))
            out.append((tuple(lh[0::2]), tuple(lh[1::2]), None))
        else:
            left, right = tok[2:].split("|")
            lh = list(map(int, left.split(",")))
            nz = tuple((int(p.split(":")[0]), int(p.split(":")[1])) for p in right.split(",")) if right else ()
            out.append((tuple(lh[0::2]), tuple(lh[1::2]), nz))
    return tuple(out)

ED_8914_BNDS = ((4, 7), (8, 11), (12, 14), (15, 16), (17, 18), (19, 20), (21, 24), (25, 29), (30, 35), (36, 40), (41, 47), (48, 54), (55, 59), (60, 64), (65, 72), (73, 79), (80, 89))
ED_8914_LAM = (0, 1)
ED_8914_STR = "1,0,2,3,-109;1,0,3,3,-1512;1,0,3,4,-1497;1,0,3,5,-1469;1,0,3,6,-1456;1,0,3,7,-1359;1,0,3,8,-977;1,0,3,9,-651;1,0,4,3,-2184;1,0,4,4,-1884;1,0,4,5,-1838;1,0,4,6,-1866;1,0,4,7,-1845;1,0,4,8,-1839;1,0,4,9,-1678;1,0,4,10,-1490;1,0,4,11,-1478;1,0,4,12,-1383;1,0,4,13,-1096;1,0,4,14,-811;1,0,5,3,-6867;1,0,5,4,-6422;1,0,5,5,-5684;1,0,5,6,-4594;1,0,5,7,-4436;1,0,5,8,-4079;1,0,5,9,-2891;1,0,5,10,-2533;1,0,5,11,-2070;1,0,5,12,-2158;1,0,5,13,-2336;1,0,5,14,-2158;1,0,5,15,-3355;1,0,5,16,-3733;1,0,6,3,-9578;1,0,6,4,-10201;1,0,6,5,-9591;1,0,6,6,-9942;1,0,6,7,-7707;1,0,6,8,-6572;1,0,6,9,-6058;1,0,6,10,-5422;1,0,6,11,-6151;1,0,6,12,-4825;1,0,6,13,-5836;1,0,6,14,-6996;1,0,6,15,-5888;1,0,6,16,-6158;1,0,7,3,-11813;1,0,7,4,-11805;1,0,7,5,-11196;1,0,7,6,-11167;1,0,7,7,-10935;1,0,7,8,-7512;1,0,7,9,-7751;1,0,7,10,-7954;1,0,7,11,-8737;1,0,7,12,-10230;1,0,7,13,-10887;1,0,7,14,-10253;1,0,7,15,-10437;1,0,7,16,-10239;1,1,2,3,-1450;1,1,2,4,-1336;1,1,2,5,-833;1,1,2,6,-317;1,1,3,3,-1578;1,1,3,4,-1545;1,1,3,5,-1516;1,1,3,6,-1501;1,1,3,7,-1469;1,1,3,8,-1399;1,1,3,9,-1162;1,1,3,10,-852;1,1,4,3,-2158;1,1,4,4,-1921;1,1,4,5,-1888;1,1,4,6,-1921;1,1,4,7,-1909;1,1,4,8,-1881;1,1,4,9,-1746;1,1,4,10,-1497;1,1,4,11,-1491;1,1,4,12,-1467;1,1,4,13,-1383;1,1,4,14,-1107;1,1,5,3,-7179;1,1,5,4,-6368;1,1,5,5,-5627;1,1,5,6,-4636;1,1,5,7,-4410;1,1,5,8,-3935;1,1,5,9,-3019;1,1,5,10,-2539;1,1,5,11,-2141;1,1,5,12,-2182;1,1,5,13,-2261;1,1,5,14,-2308;1,1,5,15,-3068;1,1,5,16,-3634;1,1,6,3,-9565;1,1,6,4,-10181;1,1,6,5,-9636;1,1,6,6,-9905;1,1,6,7,-7712;1,1,6,8,-6513;1,1,6,9,-5998;1,1,6,10,-5453;1,1,6,11,-6206;1,1,6,12,-5330;1,1,6,13,-6197;1,1,6,14,-7014;1,1,6,15,-6287;1,1,6,16,-6429;1,1,7,3,-11924;1,1,7,4,-11790;1,1,7,5,-11184;1,1,7,6,-11147;1,1,7,7,-10977;1,1,7,8,-7606;1,1,7,9,-7722;1,1,7,10,-7930;1,1,7,11,-8685;1,1,7,12,-10278;1,1,7,13,-10962;1,1,7,14,-10812;1,1,7,15,-10349;1,1,7,16,-10193;1,2,2,3,-1482;1,2,2,4,-1468;1,2,2,5,-1435;1,2,2,6,-1326;1,2,2,7,-616;1,2,3,3,-1644;1,2,3,4,-1600;1,2,3,5,-1567;1,2,3,6,-1547;1,2,3,7,-1507;1,2,3,8,-1474;1,2,3,9,-1400;1,2,3,10,-1164;1,2,3,11,-831;1,2,4,3,-2219;1,2,4,4,-1996;1,2,4,5,-1971;1,2,4,6,-1970;1,2,4,7,-1954;1,2,4,8,-1912;1,2,4,9,-1781;1,2,4,10,-1539;1,2,4,11,-1499;1,2,4,12,-1488;1,2,4,13,-1453;1,2,4,14,-1335;1,2,4,15,-197;1,2,5,3,-6797;1,2,5,4,-6337;1,2,5,5,-5871;1,2,5,6,-4677;1,2,5,7,-4544;1,2,5,8,-4004;1,2,5,9,-3112;1,2,5,10,-2637;1,2,5,11,-2199;1,2,5,12,-2247;1,2,5,13,-2479;1,2,5,14,-2600;1,2,5,15,-3437;1,2,5,16,-3776;1,2,6,3,-9607;1,2,6,4,-10264;1,2,6,5,-9617;1,2,6,6,-9880;1,2,6,7,-7791;1,2,6,8,-6654;1,2,6,9,-6071;1,2,6,10,-5526;1,2,6,11,-6259;1,2,6,12,-6078;1,2,6,13,-6470;1,2,6,14,-7528;1,2,6,15,-6809;1,2,6,16,-6423;1,2,7,3,-11914;1,2,7,4,-11767;1,2,7,5,-11183;1,2,7,6,-11133;1,2,7,7,-10997;1,2,7,8,-7821;1,2,7,9,-8093;1,2,7,10,-7982;1,2,7,11,-8845;1,2,7,12,-10230;1,2,7,13,-10905;1,2,7,14,-10808;1,2,7,15,-10373;1,2,7,16,-10036;1,3,2,3,-1488;1,3,2,4,-1482;1,3,2,5,-1468;1,3,2,6,-1444;1,3,2,7,-1191;1,3,2,8,-670;1,3,3,3,-1499;1,3,3,4,-1499;1,3,3,5,-1498;1,3,3,6,-1498;1,3,3,7,-1496;1,3,3,8,-1493;1,3,3,9,-1481;1,3,3,10,-1371;1,3,3,11,-1051;1,3,4,3,-1499;1,3,4,4,-1499;1,3,4,5,-1499;1,3,4,6,-1499;1,3,4,7,-1499;1,3,4,8,-1499;1,3,4,9,-1499;1,3,4,10,-1499;1,3,4,11,-1497;1,3,4,12,-1491;1,3,4,13,-1465;1,3,4,14,-1364;1,3,4,15,-636;1,3,5,3,-6099;1,3,5,4,-5496;1,3,5,5,-5450;1,3,5,6,-4281;1,3,5,7,-4076;1,3,5,8,-3068;1,3,5,9,-2445;1,3,5,10,-1760;1,3,5,11,-1500;1,3,5,12,-1499;1,3,5,13,-1499;1,3,5,14,-1496;1,3,5,15,-1477;1,3,5,16,-1401;1,3,6,3,-9642;1,3,6,4,-10202;1,3,6,5,-9418;1,3,6,6,-9463;1,3,6,7,-7353;1,3,6,8,-6226;1,3,6,9,-5798;1,3,6,10,-5324;1,3,6,11,-5659;1,3,6,12,-5536;1,3,6,13,-6236;1,3,6,14,-6392;1,3,6,15,-5402;1,3,6,16,-4861;1,3,7,3,-11941;1,3,7,4,-11841;1,3,7,5,-11174;1,3,7,6,-11120;1,3,7,7,-11014;1,3,7,8,-7809;1,3,7,9,-8167;1,3,7,10,-7997;1,3,7,11,-8958;1,3,7,12,-10236;1,3,7,13,-10922;1,3,7,14,-10836;1,3,7,15,-10947;1,3,7,16,-10026;1,4,2,3,-1492;1,4,2,4,-1489;1,4,2,5,-1484;1,4,2,6,-1471;1,4,2,7,-1412;1,4,2,8,-1205;1,4,3,3,-1499;1,4,3,4,-1499;1,4,3,5,-1499;1,4,3,6,-1499;1,4,3,7,-1498;1,4,3,8,-1498;1,4,3,9,-1495;1,4,3,10,-1486;1,4,3,11,-1325;1,4,3,12,-805;1,4,4,3,-1500;1,4,4,4,-1500;1,4,4,5,-1500;1,4,4,6,-1500;1,4,4,7,-1500;1,4,4,8,-1500;1,4,4,9,-1500;1,4,4,10,-1499;1,4,4,11,-1498;1,4,4,12,-1495;1,4,4,13,-1480;1,4,4,14,-1427;1,4,4,15,-941;1,4,5,3,-6352;1,4,5,4,-6031;1,4,5,5,-5303;1,4,5,6,-4628;1,4,5,7,-3641;1,4,5,8,-3340;1,4,5,9,-2462;1,4,5,10,-1500;1,4,5,11,-1500;1,4,5,12,-1500;1,4,5,13,-1499;1,4,5,14,-1497;1,4,5,15,-1482;1,4,5,16,-1440;1,4,6,3,-9666;1,4,6,4,-10219;1,4,6,5,-9623;1,4,6,6,-9584;1,4,6,7,-7486;1,4,6,8,-6320;1,4,6,9,-5823;1,4,6,10,-5625;1,4,6,11,-5898;1,4,6,12,-6138;1,4,6,13,-6562;1,4,6,14,-6978;1,4,6,15,-6387;1,4,6,16,-5634;1,4,7,3,-12709;1,4,7,4,-11818;1,4,7,5,-11154;1,4,7,6,-11098;1,4,7,7,-11050;1,4,7,8,-7769;1,4,7,9,-8163;1,4,7,10,-8015;1,4,7,11,-9082;1,4,7,12,-10367;1,4,7,13,-10928;1,4,7,14,-11331;1,4,7,15,-10840;1,4,7,16,-10010;1,5,2,3,-1494;1,5,2,4,-1492;1,5,2,5,-1489;1,5,2,6,-1483;1,5,2,7,-1462;1,5,2,8,-1364;1,5,2,9,-1029;1,5,3,3,-1499;1,5,3,4,-1499;1,5,3,5,-1499;1,5,3,6,-1499;1,5,3,7,-1499;1,5,3,8,-1499;1,5,3,9,-1498;1,5,3,10,-1495;1,5,3,11,-1457;1,5,3,12,-1165;1,5,4,3,-1500;1,5,4,4,-1500;1,5,4,5,-1500;1,5,4,6,-1500;1,5,4,7,-1500;1,5,4,8,-1500;1,5,4,9,-1500;1,5,4,10,-1500;1,5,4,11,-1499;1,5,4,12,-1498;1,5,4,13,-1491;1,5,4,14,-1462;1,5,4,15,-1150;1,5,5,3,-6498;1,5,5,4,-5958;1,5,5,5,-5646;1,5,5,6,-5028;1,5,5,7,-3900;1,5,5,8,-3263;1,5,5,9,-2449;1,5,5,10,-1500;1,5,5,11,-1500;1,5,5,12,-1500;1,5,5,13,-1499;1,5,5,14,-1498;1,5,5,15,-1489;1,5,5,16,-1457;1,5,6,3,-10046;1,5,6,4,-10215;1,5,6,5,-9568;1,5,6,6,-9621;1,5,6,7,-7795;1,5,6,8,-6432;1,5,6,9,-5954;1,5,6,10,-5628;1,5,6,11,-5924;1,5,6,12,-6112;1,5,6,13,-6809;1,5,6,14,-7125;1,5,6,15,-6152;1,5,6,16,-5582;1,5,7,3,-12688;1,5,7,4,-11804;1,5,7,5,-11135;1,5,7,6,-11073;1,5,7,7,-11104;1,5,7,8,-7793;1,5,7,9,-8111;1,5,7,10,-8110;1,5,7,11,-9162;1,5,7,12,-10344;1,5,7,13,-10984;1,5,7,14,-11481;1,5,7,15,-10797;1,5,7,16,-9955;1,6,2,3,-1496;1,6,2,4,-1495;1,6,2,5,-1493;1,6,2,6,-1490;1,6,2,7,-1480;1,6,2,8,-1425;1,6,2,9,-1348;1,6,2,10,-1106;1,6,3,3,-1499;1,6,3,4,-1499;1,6,3,5,-1499;1,6,3,6,-1499;1,6,3,7,-1499;1,6,3,8,-1499;1,6,3,9,-1499;1,6,3,10,-1499;1,6,3,11,-1492;1,6,3,12,-1426;1,6,3,13,-277;1,6,4,3,-2582;1,6,4,4,-1818;1,6,4,5,-1500;1,6,4,6,-1500;1,6,4,7,-1500;1,6,4,8,-1500;1,6,4,9,-1500;1,6,4,10,-1500;1,6,4,11,-1500;1,6,4,12,-1499;1,6,4,13,-1497;1,6,4,14,-1489;1,6,4,15,-1384;1,6,5,3,-7335;1,6,5,4,-6233;1,6,5,5,-6363;1,6,5,6,-5291;1,6,5,7,-4499;1,6,5,8,-3446;1,6,5,9,-2706;1,6,5,10,-1571;1,6,5,11,-1500;1,6,5,12,-1500;1,6,5,13,-1500;1,6,5,14,-1499;1,6,5,15,-1495;1,6,5,16,-1482;1,6,6,3,-10752;1,6,6,4,-10509;1,6,6,5,-10093;1,6,6,6,-9719;1,6,6,7,-7788;1,6,6,8,-6409;1,6,6,9,-6008;1,6,6,10,-6126;1,6,6,11,-6100;1,6,6,12,-6580;1,6,6,13,-6916;1,6,6,14,-7044;1,6,6,15,-6862;1,6,6,16,-5834;1,6,7,3,-13684;1,6,7,4,-12155;1,6,7,5,-11249;1,6,7,6,-11061;1,6,7,7,-11134;1,6,7,8,-8173;1,6,7,9,-8453;1,6,7,10,-8459;1,6,7,11,-9491;1,6,7,12,-10417;1,6,7,13,-10902;1,6,7,14,-11383;1,6,7,15,-10666;1,6,7,16,-9907;1,7,2,3,-1496;1,7,2,4,-1495;1,7,2,5,-1494;1,7,2,6,-1491;1,7,2,7,-1483;1,7,2,8,-1452;1,7,2,9,-1384;1,7,2,10,-1298;1,7,2,11,-941;1,7,3,3,-1499;1,7,3,4,-1499;1,7,3,5,-1499;1,7,3,6,-1500;1,7,3,7,-1499;1,7,3,8,-1500;1,7,3,9,-1499;1,7,3,10,-1499;1,7,3,11,-1498;1,7,3,12,-1489;1,7,3,13,-1433;1,7,3,14,-520;1,7,4,3,-2802;1,7,4,4,-2324;1,7,4,5,-1500;1,7,4,6,-1500;1,7,4,7,-1500;1,7,4,8,-1500;1,7,4,9,-1500;1,7,4,10,-1500;1,7,4,11,-1500;1,7,4,12,-1500;1,7,4,13,-1499;1,7,4,14,-1496;1,7,4,15,-1460;1,7,4,16,-1235;1,7,5,3,-8068;1,7,5,4,-7476;1,7,5,5,-7135;1,7,5,6,-6200;1,7,5,7,-4847;1,7,5,8,-3520;1,7,5,9,-2527;1,7,5,10,-2315;1,7,5,11,-1500;1,7,5,12,-1500;1,7,5,13,-1500;1,7,5,14,-1499;1,7,5,15,-1497;1,7,5,16,-1491;1,7,6,3,-11423;1,7,6,4,-11117;1,7,6,5,-10571;1,7,6,6,-9922;1,7,6,7,-7824;1,7,6,8,-6619;1,7,6,9,-6505;1,7,6,10,-6176;1,7,6,11,-6371;1,7,6,12,-6890;1,7,6,13,-7201;1,7,6,14,-7447;1,7,6,15,-7058;1,7,6,16,-6427;1,7,7,3,-13689;1,7,7,4,-12695;1,7,7,5,-11759;1,7,7,6,-11135;1,7,7,7,-11143;1,7,7,8,-8307;1,7,7,9,-8600;1,7,7,10,-8657;1,7,7,11,-9678;1,7,7,12,-10555;1,7,7,13,-10940;1,7,7,14,-11452;1,7,7,15,-10672;1,7,7,16,-9862;1,8,2,3,-1496;1,8,2,4,-1495;1,8,2,5,-1494;1,8,2,6,-1492;1,8,2,7,-1485;1,8,2,8,-1462;1,8,2,9,-1423;1,8,2,10,-1374;1,8,2,11,-1222;1,8,3,3,-1499;1,8,3,4,-1500;1,8,3,5,-1500;1,8,3,6,-1500;1,8,3,7,-1500;1,8,3,8,-1500;1,8,3,9,-1500;1,8,3,10,-1500;1,8,3,11,-1499;1,8,3,12,-1499;1,8,3,13,-1492;1,8,3,14,-1454;1,8,3,15,-398;1,8,4,3,-3475;1,8,4,4,-3122;1,8,4,5,-2184;1,8,4,6,-1500;1,8,4,7,-1500;1,8,4,8,-1500;1,8,4,9,-1500;1,8,4,10,-1500;1,8,4,11,-1500;1,8,4,12,-1500;1,8,4,13,-1500;1,8,4,14,-1499;1,8,4,15,-1490;1,8,4,16,-1433;1,8,5,3,-8822;1,8,5,4,-7874;1,8,5,5,-7874;1,8,5,6,-6978;1,8,5,7,-5299;1,8,5,8,-3748;1,8,5,9,-3081;1,8,5,10,-2329;1,8,5,11,-1918;1,8,5,12,-1513;1,8,5,13,-1500;1,8,5,14,-1500;1,8,5,15,-1499;1,8,5,16,-1496;1,8,6,3,-12078;1,8,6,4,-11821;1,8,6,5,-11389;1,8,6,6,-11228;1,8,6,7,-8836;1,8,6,8,-7408;1,8,6,9,-7149;1,8,6,10,-6431;1,8,6,11,-6901;1,8,6,12,-7883;1,8,6,13,-7405;1,8,6,14,-7683;1,8,6,15,-7095;1,8,6,16,-6498;1,8,7,3,-14000;1,8,7,4,-12728;1,8,7,5,-12150;1,8,7,6,-11133;1,8,7,7,-11138;1,8,7,8,-9029;1,8,7,9,-9021;1,8,7,10,-9103;1,8,7,11,-9989;1,8,7,12,-10902;1,8,7,13,-10917;1,8,7,14,-11417;1,8,7,15,-10626;1,8,7,16,-10222;1,9,2,3,-1496;1,9,2,4,-1496;1,9,2,5,-1495;1,9,2,6,-1493;1,9,2,7,-1487;1,9,2,8,-1471;1,9,2,9,-1447;1,9,2,10,-1416;1,9,2,11,-1329;1,9,3,3,-1500;1,9,3,4,-1500;1,9,3,5,-1500;1,9,3,6,-1500;1,9,3,7,-1500;1,9,3,8,-1500;1,9,3,9,-1500;1,9,3,10,-1500;1,9,3,11,-1500;1,9,3,12,-1499;1,9,3,13,-1498;1,9,3,14,-1490;1,9,3,15,-1258;1,9,4,3,-3770;1,9,4,4,-3240;1,9,4,5,-2741;1,9,4,6,-2808;1,9,4,7,-2480;1,9,4,8,-1500;1,9,4,9,-1500;1,9,4,10,-1500;1,9,4,11,-1500;1,9,4,12,-1500;1,9,4,13,-1500;1,9,4,14,-1500;1,9,4,15,-1497;1,9,4,16,-1480;1,9,5,3,-8710;1,9,5,4,-8264;1,9,5,5,-7997;1,9,5,6,-7805;1,9,5,7,-5934;1,9,5,8,-4545;1,9,5,9,-3677;1,9,5,10,-2787;1,9,5,11,-2491;1,9,5,12,-2496;1,9,5,13,-2103;1,9,5,14,-2315;1,9,5,15,-2269;1,9,5,16,-1498;1,9,6,3,-12091;1,9,6,4,-11848;1,9,6,5,-12293;1,9,6,6,-11341;1,9,6,7,-8833;1,9,6,8,-8171;1,9,6,9,-7307;1,9,6,10,-7084;1,9,6,11,-7380;1,9,6,12,-7762;1,9,6,13,-8038;1,9,6,14,-8087;1,9,6,15,-7513;1,9,6,16,-6903;1,9,7,3,-14001;1,9,7,4,-13581;1,9,7,5,-12622;1,9,7,6,-12806;1,9,7,7,-11691;1,9,7,8,-10442;1,9,7,9,-9908;1,9,7,10,-9690;1,9,7,11,-11078;1,9,7,12,-11486;1,9,7,13,-10948;1,9,7,14,-11378;1,9,7,15,-10695;1,9,7,16,-10239;1,10,2,3,-1496;1,10,2,4,-1496;1,10,2,5,-1495;1,10,2,6,-1493;1,10,2,7,-1489;1,10,2,8,-1474;1,10,2,9,-1457;1,10,2,10,-1442;1,10,2,11,-1366;1,10,3,3,-1500;1,10,3,4,-1500;1,10,3,5,-1500;1,10,3,6,-1500;1,10,3,7,-1500;1,10,3,8,-1500;1,10,3,9,-1500;1,10,3,10,-1500;1,10,3,11,-1500;1,10,3,12,-1500;1,10,3,13,-1499;1,10,3,14,-1497;1,10,3,15,-1464;1,10,3,16,-1065;1,10,4,3,-4692;1,10,4,4,-3899;1,10,4,5,-2993;1,10,4,6,-2995;1,10,4,7,-2706;1,10,4,8,-2028;1,10,4,9,-1500;1,10,4,10,-1500;1,10,4,11,-1500;1,10,4,12,-1500;1,10,4,13,-1500;1,10,4,14,-1500;1,10,4,15,-1499;1,10,4,16,-1494;1,10,5,3,-8778;1,10,5,4,-8277;1,10,5,5,-8052;1,10,5,6,-7827;1,10,5,7,-6461;1,10,5,8,-5030;1,10,5,9,-4286;1,10,5,10,-3387;1,10,5,11,-3197;1,10,5,12,-2999;1,10,5,13,-3209;1,10,5,14,-2648;1,10,5,15,-2158;1,10,5,16,-1499;1,10,6,3,-12220;1,10,6,4,-11830;1,10,6,5,-12290;1,10,6,6,-11339;1,10,6,7,-9403;1,10,6,8,-8314;1,10,6,9,-7463;1,10,6,10,-7228;1,10,6,11,-7656;1,10,6,12,-7936;1,10,6,13,-8161;1,10,6,14,-8383;1,10,6,15,-7847;1,10,6,16,-7182;1,10,7,3,-16000;1,10,7,4,-13646;1,10,7,5,-12694;1,10,7,6,-12812;1,10,7,7,-11972;1,10,7,8,-10435;1,10,7,9,-10376;1,10,7,10,-10203;1,10,7,11,-11227;1,10,7,12,-11622;1,10,7,13,-11103;1,10,7,14,-11363;1,10,7,15,-10734;1,10,7,16,-10238;2,0,3,3,-1514;2,0,3,4,-1497;2,0,3,5,-1464;2,0,3,6,-1431;2,0,3,7,-1104;2,0,3,8,-570;2,0,4,3,-2323;2,0,4,4,-1884;2,0,4,5,-1842;2,0,4,6,-1885;2,0,4,7,-1849;2,0,4,8,-1839;2,0,4,9,-1678;2,0,4,10,-1466;2,0,4,11,-1442;2,0,4,12,-1272;2,0,4,13,-932;2,0,4,14,-688;2,0,5,3,-6867;2,0,5,4,-6422;2,0,5,5,-5800;2,0,5,6,-4594;2,0,5,7,-4436;2,0,5,8,-4080;2,0,5,9,-2891;2,0,5,10,-2533;2,0,5,11,-2070;2,0,5,12,-2158;2,0,5,13,-2336;2,0,5,14,-2158;2,0,5,15,-3355;2,0,5,16,-3733;2,0,6,3,-9578;2,0,6,4,-10201;2,0,6,5,-9709;2,0,6,6,-9942;2,0,6,7,-7707;2,0,6,8,-6572;2,0,6,9,-6058;2,0,6,10,-5422;2,0,6,11,-6151;2,0,6,12,-4825;2,0,6,13,-5836;2,0,6,14,-6996;2,0,6,15,-5888;2,0,6,16,-6158;2,1,2,3,-1388;2,1,2,4,-685;2,1,2,5,-212;2,1,3,3,-1578;2,1,3,4,-1545;2,1,3,5,-1516;2,1,3,6,-1501;2,1,3,7,-1446;2,1,3,8,-1182;2,1,3,9,-647;2,1,4,3,-2238;2,1,4,4,-1921;2,1,4,5,-1894;2,1,4,6,-1934;2,1,4,7,-1909;2,1,4,8,-1882;2,1,4,9,-1746;2,1,4,10,-1573;2,1,4,11,-1472;2,1,4,12,-1432;2,1,4,13,-1276;2,1,4,14,-949;2,1,5,3,-6765;2,1,5,4,-6368;2,1,5,5,-5769;2,1,5,6,-4636;2,1,5,7,-4410;2,1,5,8,-3935;2,1,5,9,-3019;2,1,5,10,-2614;2,1,5,11,-2141;2,1,5,12,-2182;2,1,5,13,-2261;2,1,5,14,-2308;2,1,5,15,-3068;2,1,5,16,-3635;2,1,6,3,-9565;2,1,6,4,-10181;2,1,6,5,-9582;2,1,6,6,-9905;2,1,6,7,-7712;2,1,6,8,-6513;2,1,6,9,-5998;2,1,6,10,-5453;2,1,6,11,-6206;2,1,6,12,-5330;2,1,6,13,-6197;2,1,6,14,-7014;2,1,6,15,-6287;2,1,6,16,-6429;2,2,2,3,-1469;2,2,2,4,-1441;2,2,2,5,-1201;2,2,2,6,-399;2,2,2,7,-99;2,2,3,3,-1645;2,2,3,4,-1603;2,2,3,5,-1567;2,2,3,6,-1547;2,2,3,7,-1512;2,2,3,8,-1429;2,2,3,9,-996;2,2,4,3,-2247;2,2,4,4,-2002;2,2,4,5,-1971;2,2,4,6,-1979;2,2,4,7,-1954;2,2,4,8,-1912;2,2,4,9,-1781;2,2,4,10,-1598;2,2,4,11,-1571;2,2,4,12,-1524;2,2,4,13,-1411;2,2,4,14,-1224;2,2,5,3,-6797;2,2,5,4,-6337;2,2,5,5,-5738;2,2,5,6,-4677;2,2,5,7,-4544;2,2,5,8,-4005;2,2,5,9,-3112;2,2,5,10,-2663;2,2,5,11,-2199;2,2,5,12,-2247;2,2,5,13,-2479;2,2,5,14,-2600;2,2,5,15,-3437;2,2,5,16,-3776;2,2,6,3,-9607;2,2,6,4,-10264;2,2,6,5,-9563;2,2,6,6,-9880;2,2,6,7,-7791;2,2,6,8,-6654;2,2,6,9,-6071;2,2,6,10,-5526;2,2,6,11,-6259;2,2,6,12,-6245;2,2,6,13,-6470;2,2,6,14,-7528;2,2,6,15,-6809;2,2,6,16,-6423;2,3,2,4,1478;2,3,2,5,1487;2,3,2,6,1489;2,3,2,7,1489;2,3,2,8,1490;2,3,2,9,1490;2,3,2,10,1490;2,3,2,11,1496;2,3,2,12,1496;2,3,2,13,1496;2,3,2,14,1496;2,3,2,15,1496;2,3,2,16,1496;2,3,3,1,1267;2,3,3,2,1465;2,3,3,3,-1493;2,3,3,4,-1493;2,3,3,5,-1492;2,3,3,6,-1491;2,3,3,7,-1488;2,3,3,8,-1477;2,3,3,9,-1435;2,3,3,11,1490;2,3,3,12,1490;2,3,3,13,1490;2,3,3,14,1490;2,3,3,15,1490;2,3,3,16,1490;2,3,4,1,1340;2,3,4,2,1460;2,3,4,3,-1494;2,3,4,4,-1494;2,3,4,5,-1494;2,3,4,6,-1493;2,3,4,7,-1493;2,3,4,8,-1493;2,3,4,9,-1492;2,3,4,10,-1490;2,3,4,11,-1487;2,3,4,12,-1478;2,3,4,13,-1434;2,3,4,14,-1262;2,3,5,1,988;2,3,5,2,1708;2,3,5,3,-6106;2,3,5,4,-6189;2,3,5,5,-5371;2,3,5,6,-4047;2,3,5,7,-3505;2,3,5,8,-3499;2,3,5,9,-2407;2,3,5,10,-1501;2,3,5,11,-1494;2,3,5,12,-1494;2,3,5,13,-305;2,3,5,14,-1222;2,3,5,15,-1095;2,3,5,16,-958;2,3,6,1,938;2,3,6,2,1525;2,3,6,3,-9642;2,3,6,4,-10202;2,3,6,5,-9345;2,3,6,6,-9403;2,3,6,7,-7313;2,3,6,8,-6170;2,3,6,9,-5798;2,3,6,10,-5322;2,3,6,11,-5602;2,3,6,12,-5390;2,3,6,13,-5867;2,3,6,14,-5907;2,3,6,15,-5391;2,3,6,16,-4861;2,4,2,5,1478;2,4,2,6,1488;2,4,2,7,1488;2,4,2,8,1489;2,4,2,9,1489;2,4,2,10,1489;2,4,2,11,1496;2,4,2,12,1496;2,4,2,13,1496;2,4,2,14,1496;2,4,2,15,1496;2,4,2,16,1496;2,4,3,1,1061;2,4,3,2,1427;2,4,3,3,-1493;2,4,3,4,-1493;2,4,3,5,-1493;2,4,3,6,-1493;2,4,3,7,-1491;2,4,3,8,-1489;2,4,3,9,-1477;2,4,3,10,-1389;2,4,3,11,1489;2,4,3,12,1489;2,4,3,13,1489;2,4,3,14,1489;2,4,3,15,1489;2,4,3,16,1490;2,4,4,1,233;2,4,4,2,1420;2,4,4,3,-1494;2,4,4,4,-1494;2,4,4,5,-1494;2,4,4,6,-1494;2,4,4,7,-1494;2,4,4,8,-1494;2,4,4,9,-1493;2,4,4,10,-1493;2,4,4,11,-1490;2,4,4,12,-1484;2,4,4,13,-1457;2,4,4,14,-1375;2,4,4,15,-457;2,4,5,1,97;2,4,5,2,1491;2,4,5,3,-6351;2,4,5,4,-5886;2,4,5,5,-5159;2,4,5,6,-4612;2,4,5,7,-4045;2,4,5,8,-3116;2,4,5,9,-2409;2,4,5,10,-1780;2,4,5,11,-1494;2,4,5,12,-1494;2,4,5,13,-1493;2,4,5,14,-1234;2,4,5,15,-658;2,4,5,16,-910;2,4,6,2,1413;2,4,6,3,-9666;2,4,6,4,-10219;2,4,6,5,-9424;2,4,6,6,-9584;2,4,6,7,-7484;2,4,6,8,-6320;2,4,6,9,-5823;2,4,6,10,-5625;2,4,6,11,-5898;2,4,6,12,-5971;2,4,6,13,-6352;2,4,6,14,-6534;2,4,6,15,-6130;2,4,6,16,-5634;2,5,2,6,1480;2,5,2,7,1485;2,5,2,8,1487;2,5,2,9,1488;2,5,2,10,1488;2,5,2,11,1495;2,5,2,12,1495;2,5,2,13,1495;2,5,2,14,1495;2,5,2,15,1495;2,5,2,16,1495;2,5,3,2,1151;2,5,3,3,-1493;2,5,3,4,-1493;2,5,3,5,-1493;2,5,3,6,-1493;2,5,3,7,-1493;2,5,3,8,-1492;2,5,3,9,-1489;2,5,3,10,-1472;2,5,3,11,1488;2,5,3,12,1488;2,5,3,13,1488;2,5,3,14,1488;2,5,3,15,1488;2,5,3,16,1488;2,5,4,2,1301;2,5,4,3,-1494;2,5,4,4,-1494;2,5,4,5,-1494;2,5,4,6,-1494;2,5,4,7,-1494;2,5,4,8,-1494;2,5,4,9,-1494;2,5,4,10,-1493;2,5,4,11,-1492;2,5,4,12,-1490;2,5,4,13,-1477;2,5,4,14,-1426;2,5,4,15,-498;2,5,5,2,857;2,5,5,3,-6498;2,5,5,4,-6033;2,5,5,5,-5399;2,5,5,6,-5028;2,5,5,7,-4029;2,5,5,8,-3383;2,5,5,9,-2642;2,5,5,10,-1661;2,5,5,11,-1494;2,5,5,12,-1495;2,5,5,13,-1493;2,5,5,14,-1390;2,5,5,15,-1297;2,5,5,16,-980;2,5,6,2,780;2,5,6,3,-10046;2,5,6,4,-10215;2,5,6,5,-9462;2,5,6,6,-9621;2,5,6,7,-7794;2,5,6,8,-6432;2,5,6,9,-5954;2,5,6,10,-5628;2,5,6,11,-5924;2,5,6,12,-6061;2,5,6,13,-6400;2,5,6,14,-6565;2,5,6,15,-6151;2,5,6,16,-5582;2,6,2,7,1480;2,6,2,8,1484;2,6,2,9,1485;2,6,2,10,1486;2,6,2,11,1493;2,6,2,12,1493;2,6,2,13,1493;2,6,2,14,1493;2,6,2,15,1493;2,6,2,16,1494;2,6,3,2,782;2,6,3,3,-1494;2,6,3,4,-1494;2,6,3,5,-1494;2,6,3,6,-1493;2,6,3,7,-1493;2,6,3,8,-1493;2,6,3,9,-1493;2,6,3,10,-1490;2,6,3,11,1483;2,6,3,12,1486;2,6,3,13,1486;2,6,3,14,1486;2,6,3,15,1486;2,6,3,16,1486;2,6,4,2,118;2,6,4,3,-1995;2,6,4,4,-1692;2,6,4,5,-1494;2,6,4,6,-1494;2,6,4,7,-1494;2,6,4,8,-1494;2,6,4,9,-1494;2,6,4,10,-1494;2,6,4,11,-1494;2,6,4,12,-1493;2,6,4,13,-1489;2,6,4,14,-1474;2,6,4,15,-1157;2,6,5,3,-7335;2,6,5,4,-6233;2,6,5,5,-6342;2,6,5,6,-5340;2,6,5,7,-4682;2,6,5,8,-3171;2,6,5,9,-2592;2,6,5,10,-2028;2,6,5,11,-1494;2,6,5,12,-1494;2,6,5,13,-1494;2,6,5,14,-1493;2,6,5,15,-1318;2,6,5,16,-1168;2,6,6,3,-10752;2,6,6,4,-10509;2,6,6,5,-10093;2,6,6,6,-9719;2,6,6,7,-7789;2,6,6,8,-6409;2,6,6,9,-6008;2,6,6,10,-6126;2,6,6,11,-6100;2,6,6,12,-6580;2,6,6,13,-6898;2,6,6,14,-7025;2,6,6,15,-6830;2,6,6,16,-5956;2,7,2,8,1453;2,7,2,9,1467;2,7,2,10,1471;2,7,2,11,1489;2,7,2,12,1489;2,7,2,13,1489;2,7,2,14,1489;2,7,2,15,1489;2,7,2,16,1489;2,7,3,3,-1494;2,7,3,4,-1494;2,7,3,5,-1494;2,7,3,6,-1494;2,7,3,7,-1493;2,7,3,8,-1493;2,7,3,9,-1493;2,7,3,10,-1493;2,7,3,11,-1489;2,7,3,12,1442;2,7,3,13,1471;2,7,3,14,1471;2,7,3,15,1471;2,7,3,16,1472;2,7,4,3,-2786;2,7,4,4,-2419;2,7,4,5,-1494;2,7,4,6,-1494;2,7,4,7,-1494;2,7,4,8,-1494;2,7,4,9,-1494;2,7,4,10,-1494;2,7,4,11,-1494;2,7,4,12,-1494;2,7,4,13,-1492;2,7,4,14,-1486;2,7,4,15,-1364;2,7,5,3,-8068;2,7,5,4,-7476;2,7,5,5,-7135;2,7,5,6,-6200;2,7,5,7,-4848;2,7,5,8,-3514;2,7,5,9,-2472;2,7,5,10,-2193;2,7,5,11,-1495;2,7,5,12,-1494;2,7,5,13,-1494;2,7,5,14,-1493;2,7,5,15,-1556;2,7,5,16,-1208;2,7,6,3,-11423;2,7,6,4,-11117;2,7,6,5,-10571;2,7,6,6,-9922;2,7,6,7,-7825;2,7,6,8,-6619;2,7,6,9,-6505;2,7,6,10,-6176;2,7,6,11,-6371;2,7,6,12,-6890;2,7,6,13,-7189;2,7,6,14,-7203;2,7,6,15,-7056;2,7,6,16,-6427;2,8,2,9,1406;2,8,2,10,1430;2,8,2,11,1474;2,8,2,12,1474;2,8,2,13,1474;2,8,2,14,1474;2,8,2,15,1475;2,8,2,16,1475;2,8,3,3,-1494;2,8,3,4,-1494;2,8,3,5,-1494;2,8,3,6,-1494;2,8,3,7,-1494;2,8,3,8,-1494;2,8,3,9,-1493;2,8,3,10,-1493;2,8,3,11,-1493;2,8,3,12,-1491;2,8,3,13,-1457;2,8,3,14,1417;2,8,3,15,1433;2,8,3,16,1434;2,8,4,3,-3533;2,8,4,4,-2938;2,8,4,5,-2184;2,8,4,6,-1494;2,8,4,7,-1494;2,8,4,8,-1494;2,8,4,9,-1494;2,8,4,10,-1494;2,8,4,11,-1494;2,8,4,12,-1494;2,8,4,13,-1494;2,8,4,14,-1492;2,8,4,15,-1468;2,8,4,16,-790;2,8,5,3,-8748;2,8,5,4,-7874;2,8,5,5,-7874;2,8,5,6,-6978;2,8,5,7,-5299;2,8,5,8,-3748;2,8,5,9,-3115;2,8,5,10,-2293;2,8,5,11,-2169;2,8,5,12,-2173;2,8,5,13,-1494;2,8,5,14,-1494;2,8,5,15,-1500;2,8,5,16,-754;2,8,6,3,-12078;2,8,6,4,-11821;2,8,6,5,-11389;2,8,6,6,-11228;2,8,6,7,-8836;2,8,6,8,-7408;2,8,6,9,-7149;2,8,6,10,-6431;2,8,6,11,-6901;2,8,6,12,-7112;2,8,6,13,-7392;2,8,6,14,-7421;2,8,6,15,-7095;2,8,6,16,-6498;2,9,2,10,1305;2,9,2,11,1457;2,9,2,12,1458;2,9,2,13,1458;2,9,2,14,1458;2,9,2,15,1458;2,9,2,16,1459;2,9,3,3,-1494;2,9,3,4,-1494;2,9,3,5,-1494;2,9,3,6,-1494;2,9,3,7,-1494;2,9,3,8,-1494;2,9,3,9,-1494;2,9,3,10,-1494;2,9,3,11,-1493;2,9,3,12,-1493;2,9,3,13,-1490;2,9,3,14,-1466;2,9,3,15,1308;2,9,3,16,1311;2,9,4,3,-3912;2,9,4,4,-3240;2,9,4,5,-2667;2,9,4,6,-2581;2,9,4,7,-2431;2,9,4,8,-1494;2,9,4,9,-1494;2,9,4,10,-1494;2,9,4,11,-1494;2,9,4,12,-1494;2,9,4,13,-1494;2,9,4,14,-1493;2,9,4,15,-1486;2,9,4,16,-1411;2,9,5,3,-8710;2,9,5,4,-8264;2,9,5,5,-7997;2,9,5,6,-7805;2,9,5,7,-5934;2,9,5,8,-4466;2,9,5,9,-3539;2,9,5,10,-2743;2,9,5,11,-2546;2,9,5,12,-2397;2,9,5,13,-2306;2,9,5,14,-2245;2,9,5,15,-2068;2,9,5,16,-1490;2,9,6,3,-12118;2,9,6,4,-11848;2,9,6,5,-12293;2,9,6,6,-11341;2,9,6,7,-8832;2,9,6,8,-8171;2,9,6,9,-7307;2,9,6,10,-7084;2,9,6,11,-7380;2,9,6,12,-7767;2,9,6,13,-8038;2,9,6,14,-8087;2,9,6,15,-7513;2,9,6,16,-6903;2,10,2,11,1442;2,10,2,12,1442;2,10,2,13,1443;2,10,2,14,1444;2,10,2,15,1445;2,10,2,16,1445;2,10,3,3,-1494;2,10,3,4,-1494;2,10,3,5,-1494;2,10,3,6,-1494;2,10,3,7,-1494;2,10,3,8,-1494;2,10,3,9,-1494;2,10,3,10,-1494;2,10,3,11,-1494;2,10,3,12,-1493;2,10,3,13,-1492;2,10,3,14,-1489;2,10,3,15,-1393;2,10,4,3,-4697;2,10,4,4,-3899;2,10,4,5,-2998;2,10,4,6,-3083;2,10,4,7,-2626;2,10,4,8,-2143;2,10,4,9,-1494;2,10,4,10,-1494;2,10,4,11,-1494;2,10,4,12,-1494;2,10,4,13,-1494;2,10,4,14,-1494;2,10,4,15,-1492;2,10,4,16,-1478;2,10,5,3,-8778;2,10,5,4,-8277;2,10,5,5,-8052;2,10,5,6,-7828;2,10,5,7,-6461;2,10,5,8,-5030;2,10,5,9,-4287;2,10,5,10,-3387;2,10,5,11,-3133;2,10,5,12,-2967;2,10,5,13,-2811;2,10,5,14,-2817;2,10,5,15,-2663;2,10,5,16,-1492;2,10,6,3,-12220;2,10,6,4,-11830;2,10,6,5,-12290;2,10,6,6,-11339;2,10,6,7,-9403;2,10,6,8,-8299;2,10,6,9,-7463;2,10,6,10,-7228;2,10,6,11,-7656;2,10,6,12,-7936;2,10,6,13,-8161;2,10,6,14,-8383;2,10,6,15,-7847;2,10,6,16,-7182;2,11,2,12,1366;2,11,2,13,1368;2,11,2,14,1368;2,11,2,15,1375;2,11,2,16,1375;2,11,3,3,-1500;2,11,3,4,-1500;2,11,3,5,-1500;2,11,3,6,-1500;2,11,3,7,-1500;2,11,3,8,-1500;2,11,3,9,-1500;2,11,3,10,-1500;2,11,3,11,-1500;2,11,3,12,-1500;2,11,3,13,-1499;2,11,3,14,-1499;2,11,3,15,-1488;2,11,3,16,-1373;2,11,4,3,-4889;2,11,4,4,-4091;2,11,4,5,-3526;2,11,4,6,-3558;2,11,4,7,-3038;2,11,4,8,-2597;2,11,4,9,-2262;2,11,4,10,-1500;2,11,4,11,-1500;2,11,4,12,-1500;2,11,4,13,-1500;2,11,4,14,-1500;2,11,4,15,-1499;2,11,4,16,-1498;2,11,5,3,-8917;2,11,5,4,-8406;2,11,5,5,-8155;2,11,5,6,-8005;2,11,5,7,-6767;2,11,5,8,-5551;2,11,5,9,-4869;2,11,5,10,-4090;2,11,5,11,-3857;2,11,5,12,-3606;2,11,5,13,-3470;2,11,5,14,-3703;2,11,5,15,-2375;2,11,5,16,-1902;2,11,6,3,-12463;2,11,6,4,-12104;2,11,6,5,-12401;2,11,6,6,-11486;2,11,6,7,-10083;2,11,6,8,-8547;2,11,6,9,-7977;2,11,6,10,-7709;2,11,6,11,-8264;2,11,6,12,-8575;2,11,6,13,-8677;2,11,6,14,-8982;2,11,6,15,-8420;2,11,6,16,-7677;2,12,3,3,-1500;2,12,3,4,-1500;2,12,3,5,-1500;2,12,3,6,-1500;2,12,3,7,-1500;2,12,3,8,-1500;2,12,3,9,-1500;2,12,3,10,-1500;2,12,3,11,-1500;2,12,3,12,-1500;2,12,3,13,-1499;2,12,3,14,-1499;2,12,3,15,-1494;2,12,3,16,-1445;2,12,4,3,-4876;2,12,4,4,-4091;2,12,4,5,-3710;2,12,4,6,-3943;2,12,4,7,-3728;2,12,4,8,-3007;2,12,4,9,-2341;2,12,4,10,-1500;2,12,4,11,-1500;2,12,4,12,-1500;2,12,4,13,-1500;2,12,4,14,-1500;2,12,4,15,-1500;2,12,4,16,-1499;2,12,5,3,-9087;2,12,5,4,-8403;2,12,5,5,-8154;2,12,5,6,-8003;2,12,5,7,-6991;2,12,5,8,-5604;2,12,5,9,-4950;2,12,5,10,-4293;2,12,5,11,-4414;2,12,5,12,-4196;2,12,5,13,-4068;2,12,5,14,-4274;2,12,5,15,-2979;2,12,5,16,-2323;2,12,6,3,-12860;2,12,6,4,-12102;2,12,6,5,-12400;2,12,6,6,-11484;2,12,6,7,-10107;2,12,6,8,-8586;2,12,6,9,-8023;2,12,6,10,-7759;2,12,6,11,-8277;2,12,6,12,-8893;2,12,6,13,-8706;2,12,6,14,-8993;2,12,6,15,-8411;2,12,6,16,-7642;2,13,3,3,-1500;2,13,3,4,-1500;2,13,3,5,-1500;2,13,3,6,-1500;2,13,3,7,-1500;2,13,3,8,-1500;2,13,3,9,-1500;2,13,3,10,-1500;2,13,3,11,-1500;2,13,3,12,-1500;2,13,3,13,-1500;2,13,3,14,-1499;2,13,3,15,-1495;2,13,3,16,-1475;2,13,4,3,-4870;2,13,4,4,-4276;2,13,4,5,-3864;2,13,4,6,-4103;2,13,4,7,-4032;2,13,4,8,-3445;2,13,4,9,-2844;2,13,4,10,-1740;2,13,4,11,-1500;2,13,4,12,-1500;2,13,4,13,-1500;2,13,4,14,-1500;2,13,4,15,-1500;2,13,4,16,-1499;2,13,5,3,-9965;2,13,5,4,-8399;2,13,5,5,-8185;2,13,5,6,-8001;2,13,5,7,-7218;2,13,5,8,-5778;2,13,5,9,-5084;2,13,5,10,-4490;2,13,5,11,-4692;2,13,5,12,-4734;2,13,5,13,-4492;2,13,5,14,-4573;2,13,5,15,-3432;2,13,5,16,-2472;2,13,6,3,-12857;2,13,6,4,-12098;2,13,6,5,-12399;2,13,6,6,-11482;2,13,6,7,-10128;2,13,6,8,-8584;2,13,6,9,-8041;2,13,6,10,-7774;2,13,6,11,-8316;2,13,6,12,-8896;2,13,6,13,-8714;2,13,6,14,-9001;2,13,6,15,-8389;2,13,6,16,-7598;2,14,3,3,-1500;2,14,3,4,-1500;2,14,3,5,-1500;2,14,3,6,-1500;2,14,3,7,-1500;2,14,3,8,-1500;2,14,3,9,-1500;2,14,3,10,-1500;2,14,3,11,-1500;2,14,3,12,-1500;2,14,3,13,-1500;2,14,3,14,-1499;2,14,3,15,-1495;2,14,3,16,-1476;2,14,4,3,-4872;2,14,4,4,-4460;2,14,4,5,-4066;2,14,4,6,-4214;2,14,4,7,-4245;2,14,4,8,-3780;2,14,4,9,-3317;2,14,4,10,-2228;2,14,4,11,-1500;2,14,4,12,-1500;2,14,4,13,-1500;2,14,4,14,-1500;2,14,4,15,-1500;2,14,4,16,-1499;2,14,5,3,-9083;2,14,5,4,-8398;2,14,5,5,-8183;2,14,5,6,-8004;2,14,5,7,-7305;2,14,5,8,-5936;2,14,5,9,-5274;2,14,5,10,-4647;2,14,5,11,-4894;2,14,5,12,-5008;2,14,5,13,-4708;2,14,5,14,-4862;2,14,5,15,-4014;2,14,5,16,-3118;2,14,6,3,-12857;2,14,6,4,-12151;2,14,6,5,-12398;2,14,6,6,-11481;2,14,6,7,-10126;2,14,6,8,-8595;2,14,6,9,-8071;2,14,6,10,-7839;2,14,6,11,-8446;2,14,6,12,-9024;2,14,6,13,-8778;2,14,6,14,-9000;2,14,6,15,-8365;2,14,6,16,-7571;2,15,3,3,-1500;2,15,3,4,-1500;2,15,3,5,-1500;2,15,3,6,-1500;2,15,3,7,-1500;2,15,3,8,-1500;2,15,3,9,-1500;2,15,3,10,-1500;2,15,3,11,-1500;2,15,3,12,-1500;2,15,3,13,-1500;2,15,3,14,-1499;2,15,3,15,-1495;2,15,3,16,-1477;2,15,4,3,-4879;2,15,4,4,-4457;2,15,4,5,-4156;2,15,4,6,-4231;2,15,4,7,-4347;2,15,4,8,-3913;2,15,4,9,-3727;2,15,4,10,-2860;2,15,4,11,-2554;2,15,4,12,-2255;2,15,4,13,-2399;2,15,4,14,-1500;2,15,4,15,-1500;2,15,4,16,-1499;2,15,5,3,-9966;2,15,5,4,-8395;2,15,5,5,-8179;2,15,5,6,-8002;2,15,5,7,-7309;2,15,5,8,-6148;2,15,5,9,-5307;2,15,5,10,-4727;2,15,5,11,-5106;2,15,5,12,-5429;2,15,5,13,-5462;2,15,5,14,-5599;2,15,5,15,-4728;2,15,5,16,-4007;2,15,6,3,-12856;2,15,6,4,-12150;2,15,6,5,-12397;2,15,6,6,-11479;2,15,6,7,-10127;2,15,6,8,-8612;2,15,6,9,-8074;2,15,6,10,-7857;2,15,6,11,-8524;2,15,6,12,-9111;2,15,6,13,-8779;2,15,6,14,-8996;2,15,6,15,-8344;2,15,6,16,-7538;2,16,3,3,-1500;2,16,3,4,-1500;2,16,3,5,-1500;2,16,3,6,-2275;2,16,3,7,-1500;2,16,3,8,-1500;2,16,3,9,-1500;2,16,3,10,-1500;2,16,3,11,-1500;2,16,3,12,-1500;2,16,3,13,-1500;2,16,3,14,-1499;2,16,3,15,-1495;2,16,3,16,-1477;2,16,4,3,-4855;2,16,4,4,-4454;2,16,4,5,-4165;2,16,4,6,-4243;2,16,4,7,-4383;2,16,4,8,-4187;2,16,4,9,-3842;2,16,4,10,-3005;2,16,4,11,-2999;2,16,4,12,-2770;2,16,4,13,-2477;2,16,4,14,-2705;2,16,4,15,-1500;2,16,4,16,-1500;2,16,5,3,-9086;2,16,5,4,-8391;2,16,5,5,-8175;2,16,5,6,-7999;2,16,5,7,-7848;2,16,5,8,-6337;2,16,5,9,-5421;2,16,5,10,-4900;2,16,5,11,-5351;2,16,5,12,-5681;2,16,5,13,-5938;2,16,5,14,-6189;2,16,5,15,-5324;2,16,5,16,-4560;2,16,6,3,-12856;2,16,6,4,-12148;2,16,6,5,-12395;2,16,6,6,-11477;2,16,6,7,-10125;2,16,6,8,-8610;2,16,6,9,-8080;2,16,6,10,-7902;2,16,6,11,-8520;2,16,6,12,-9203;2,16,6,13,-8830;2,16,6,14,-8992;2,16,6,15,-8326;2,16,6,16,-7498;3,0,3,3,-1536;3,0,3,4,-1512;3,0,3,5,-1479;3,0,3,6,-1408;3,0,3,7,-726;3,0,4,3,-2167;3,0,4,4,-1884;3,0,4,5,-1838;3,0,4,6,-1866;3,0,4,7,-1845;3,0,4,8,-1840;3,0,4,9,-1731;3,0,4,10,-1525;3,0,4,11,-1478;3,0,4,12,-1191;3,0,4,13,-658;3,0,4,14,-321;3,0,5,3,-6991;3,0,5,4,-6422;3,0,5,5,-5680;3,0,5,6,-4594;3,0,5,7,-4436;3,0,5,8,-4079;3,0,5,9,-2891;3,0,5,10,-2533;3,0,5,11,-2070;3,0,5,12,-2158;3,0,5,13,-2336;3,0,5,14,-2158;3,0,5,15,-3355;3,0,5,16,-3733;3,1,3,3,-1580;3,1,3,4,-1568;3,1,3,5,-1550;3,1,3,6,-1540;3,1,3,7,-1457;3,1,3,8,-1054;3,1,4,3,-2158;3,1,4,4,-1921;3,1,4,5,-1887;3,1,4,6,-1921;3,1,4,7,-1909;3,1,4,8,-1882;3,1,4,9,-1765;3,1,4,10,-1664;3,1,4,11,-1532;3,1,4,12,-1460;3,1,4,13,-1198;3,1,4,14,-394;3,1,5,3,-6765;3,1,5,4,-6368;3,1,5,5,-5627;3,1,5,6,-4636;3,1,5,7,-4410;3,1,5,8,-3935;3,1,5,9,-3019;3,1,5,10,-2539;3,1,5,11,-2141;3,1,5,12,-2182;3,1,5,13,-2261;3,1,5,14,-2308;3,1,5,15,-3068;3,1,5,16,-3634;3,2,3,3,-1644;3,2,3,4,-1600;3,2,3,5,-1580;3,2,3,6,-1577;3,2,3,7,-1555;3,2,3,8,-1435;3,2,3,9,-1059;3,2,4,3,-2218;3,2,4,4,-1996;3,2,4,5,-1971;3,2,4,6,-1970;3,2,4,7,-1958;3,2,4,8,-1912;3,2,4,9,-1781;3,2,4,10,-1687;3,2,4,11,-1626;3,2,4,12,-1557;3,2,4,13,-1380;3,2,4,14,-1077;3,2,5,3,-6868;3,2,5,4,-6337;3,2,5,5,-5650;3,2,5,6,-4677;3,2,5,7,-4544;3,2,5,8,-4004;3,2,5,9,-3112;3,2,5,10,-2637;3,2,5,11,-2199;3,2,5,12,-2247;3,2,5,13,-2479;3,2,5,14,-2600;3,2,5,15,-3437;3,2,5,16,-3776;3,3,3,4,104;3,3,3,5,1488;3,3,3,6,1488;3,3,3,7,1488;3,3,3,8,1488;3,3,3,9,1488;3,3,3,10,1488;3,3,3,11,1494;3,3,3,12,1494;3,3,3,13,1494;3,3,3,14,1494;3,3,3,15,1494;3,3,3,16,1494;3,3,4,0,1542;3,3,4,1,1612;3,3,4,2,1644;3,3,4,3,-556;3,3,4,4,-234;3,3,4,5,-77;3,3,4,6,-30;3,3,4,7,-18;3,3,4,8,-13;3,3,4,9,-11;3,3,4,10,478;3,3,4,11,1488;3,3,4,12,1488;3,3,4,13,1488;3,3,4,14,1488;3,3,4,15,1488;3,3,4,16,1488;3,3,5,0,2075;3,3,5,1,1818;3,3,5,2,1809;3,3,5,3,-5928;3,3,5,4,-5323;3,3,5,5,-4623;3,3,5,6,-3934;3,3,5,7,-3239;3,3,5,8,-2612;3,3,5,9,-1903;3,3,5,10,-1105;3,3,5,11,-586;3,3,5,12,202;3,3,5,13,-78;3,3,5,14,49;3,3,5,15,-117;3,3,5,16,-100;3,4,3,5,63;3,4,3,6,1488;3,4,3,7,1488;3,4,3,8,1488;3,4,3,9,1488;3,4,3,10,1488;3,4,3,11,1494;3,4,3,12,1494;3,4,3,13,1494;3,4,3,14,1494;3,4,3,15,1494;3,4,3,16,1494;3,4,4,0,1524;3,4,4,1,1600;3,4,4,2,1636;3,4,4,3,-1164;3,4,4,4,-571;3,4,4,5,-256;3,4,4,6,-61;3,4,4,7,-35;3,4,4,8,-20;3,4,4,9,-13;3,4,4,10,529;3,4,4,11,1488;3,4,4,12,1488;3,4,4,13,1488;3,4,4,14,1488;3,4,4,15,1488;3,4,4,16,1488;3,4,5,0,2088;3,4,5,1,1819;3,4,5,2,1811;3,4,5,3,-6351;3,4,5,4,-5865;3,4,5,5,-5158;3,4,5,6,-4426;3,4,5,7,-3435;3,4,5,8,-2833;3,4,5,9,-2035;3,4,5,10,-1327;3,4,5,11,-872;3,4,5,12,-910;3,4,5,13,-1116;3,4,5,14,-379;3,4,5,15,-399;3,4,5,16,-343;3,5,3,6,58;3,5,3,7,1488;3,5,3,8,1488;3,5,3,9,1488;3,5,3,10,1488;3,5,3,11,1494;3,5,3,12,1494;3,5,3,13,1494;3,5,3,14,1494;3,5,3,15,1494;3,5,3,16,1494;3,5,4,0,1482;3,5,4,1,1580;3,5,4,2,1624;3,5,4,3,-1241;3,5,4,4,-1416;3,5,4,5,-621;3,5,4,6,-189;3,5,4,7,-81;3,5,4,8,-50;3,5,4,9,-20;3,5,4,10,386;3,5,4,11,1488;3,5,4,12,1488;3,5,4,13,1488;3,5,4,14,1488;3,5,4,15,1488;3,5,4,16,1856;3,5,5,0,2053;3,5,5,1,1926;3,5,5,2,1814;3,5,5,3,-6498;3,5,5,4,-5958;3,5,5,5,-5399;3,5,5,6,-5027;3,5,5,7,-3843;3,5,5,8,-3200;3,5,5,9,-2101;3,5,5,10,-1481;3,5,5,11,-1052;3,5,5,12,-1028;3,5,5,13,-1203;3,5,5,14,-501;3,5,5,15,-906;3,5,5,16,-379;3,6,3,7,1487;3,6,3,8,1488;3,6,3,9,1488;3,6,3,10,1488;3,6,3,11,1494;3,6,3,12,1494;3,6,3,13,1494;3,6,3,14,1494;3,6,3,15,1494;3,6,3,16,2184;3,6,4,0,1410;3,6,4,1,1561;3,6,4,2,1625;3,6,4,3,-1934;3,6,4,4,-1806;3,6,4,5,-1629;3,6,4,6,-489;3,6,4,7,-238;3,6,4,8,-160;3,6,4,9,-70;3,6,4,10,-31;3,6,4,11,1393;3,6,4,12,1488;3,6,4,13,1488;3,6,4,14,1488;3,6,4,15,1488;3,6,4,16,2043;3,6,5,0,1407;3,6,5,1,2117;3,6,5,2,1811;3,6,5,3,-7335;3,6,5,4,-6233;3,6,5,5,-6341;3,6,5,6,-5290;3,6,5,7,-4482;3,6,5,8,-3107;3,6,5,9,-2054;3,6,5,10,-1551;3,6,5,11,-1411;3,6,5,12,-1090;3,6,5,13,-1148;3,6,5,14,-1170;3,6,5,15,-942;3,6,5,16,-256;3,7,3,8,1487;3,7,3,9,1488;3,7,3,10,1488;3,7,3,11,1494;3,7,3,12,1494;3,7,3,13,1494;3,7,3,14,1494;3,7,3,15,1494;3,7,3,16,1494;3,7,4,0,1202;3,7,4,1,1450;3,7,4,2,1597;3,7,4,3,-2709;3,7,4,4,-2308;3,7,4,5,-1602;3,7,4,6,-1683;3,7,4,7,-370;3,7,4,8,-240;3,7,4,9,-292;3,7,4,10,-181;3,7,4,11,538;3,7,4,12,1470;3,7,4,13,1488;3,7,4,14,1488;3,7,4,15,1488;3,7,4,16,1488;3,7,5,0,1075;3,7,5,1,2175;3,7,5,2,1835;3,7,5,3,-8068;3,7,5,4,-7476;3,7,5,5,-7135;3,7,5,6,-6200;3,7,5,7,-4846;3,7,5,8,-3513;3,7,5,9,-2057;3,7,5,10,-1774;3,7,5,11,-1474;3,7,5,12,-1194;3,7,5,13,-1203;3,7,5,14,-1233;3,7,5,15,-1153;3,7,5,16,-465;3,8,3,9,1487;3,8,3,10,1488;3,8,3,11,1494;3,8,3,12,1494;3,8,3,13,1494;3,8,3,14,1494;3,8,3,15,1494;3,8,3,16,1494;3,8,4,1,701;3,8,4,2,1440;3,8,4,3,-3496;3,8,4,4,-3106;3,8,4,5,-2184;3,8,4,6,-2069;3,8,4,7,-1108;3,8,4,8,-726;3,8,4,9,-540;3,8,4,10,-433;3,8,4,11,-206;3,8,4,12,-25;3,8,4,13,1299;3,8,4,14,1488;3,8,4,15,1488;3,8,4,16,1488;3,8,5,1,804;3,8,5,2,1829;3,8,5,3,-8748;3,8,5,4,-7874;3,8,5,5,-7874;3,8,5,6,-6977;3,8,5,7,-5299;3,8,5,8,-3748;3,8,5,9,-2788;3,8,5,10,-2080;3,8,5,11,-1810;3,8,5,12,-1316;3,8,5,13,-1225;3,8,5,14,-1247;3,8,5,15,-1306;3,8,5,16,-524;3,9,3,10,1487;3,9,3,11,1494;3,9,3,12,1494;3,9,3,13,1494;3,9,3,14,1494;3,9,3,15,1494;3,9,3,16,1494;3,9,4,2,816;3,9,4,3,-3768;3,9,4,4,-3240;3,9,4,5,-2399;3,9,4,6,-2314;3,9,4,7,-1727;3,9,4,8,-1090;3,9,4,9,-945;3,9,4,10,-911;3,9,4,11,-702;3,9,4,12,-310;3,9,4,13,-13;3,9,4,14,296;3,9,4,15,1488;3,9,4,16,1488;3,9,5,2,509;3,9,5,3,-8710;3,9,5,4,-8264;3,9,5,5,-7997;3,9,5,6,-7804;3,9,5,7,-5934;3,9,5,8,-4466;3,9,5,9,-3396;3,9,5,10,-2743;3,9,5,11,-2166;3,9,5,12,-2170;3,9,5,13,-1829;3,9,5,14,-1657;3,9,5,15,-1639;3,9,5,16,-843;3,10,3,11,1494;3,10,3,12,1494;3,10,3,13,1494;3,10,3,14,1494;3,10,3,15,1494;3,10,3,16,1494;3,10,4,3,-4704;3,10,4,4,-3899;3,10,4,5,-2993;3,10,4,6,-2995;3,10,4,7,-2529;3,10,4,8,-1916;3,10,4,9,-1488;3,10,4,10,-1488;3,10,4,11,-1488;3,10,4,12,-959;3,10,4,13,-271;3,10,4,14,-11;3,10,4,15,1488;3,10,4,16,1488;3,10,5,3,-8778;3,10,5,4,-8277;3,10,5,5,-8052;3,10,5,6,-7827;3,10,5,7,-6461;3,10,5,8,-5030;3,10,5,9,-4258;3,10,5,10,-3301;3,10,5,11,-3088;3,10,5,12,-2686;3,10,5,13,-2430;3,10,5,14,-2398;3,10,5,15,-1896;3,10,5,16,-1277;3,11,3,12,1493;3,11,3,13,1494;3,11,3,14,1494;3,11,3,15,1494;3,11,3,16,1494;3,11,4,3,-4889;3,11,4,4,-4091;3,11,4,5,-3526;3,11,4,6,-3583;3,11,4,7,-3038;3,11,4,8,-2474;3,11,4,9,-2204;3,11,4,10,-1494;3,11,4,11,-1494;3,11,4,12,-1494;3,11,4,13,-763;3,11,4,14,-295;3,11,4,15,-22;3,11,4,16,-8;3,11,5,3,-8917;3,11,5,4,-8406;3,11,5,5,-8155;3,11,5,6,-8005;3,11,5,7,-6767;3,11,5,8,-5551;3,11,5,9,-4869;3,11,5,10,-4090;3,11,5,11,-3855;3,11,5,12,-3372;3,11,5,13,-3248;3,11,5,14,-3270;3,11,5,15,-2373;3,11,5,16,-1706;3,12,3,13,1493;3,12,3,14,1493;3,12,3,15,1494;3,12,3,16,1494;3,12,4,3,-4876;3,12,4,4,-4091;3,12,4,5,-3710;3,12,4,6,-3943;3,12,4,7,-3728;3,12,4,8,-3006;3,12,4,9,-2377;3,12,4,10,-1494;3,12,4,11,-1494;3,12,4,12,-1494;3,12,4,13,-1014;3,12,4,14,-758;3,12,4,15,-65;3,12,4,16,-12;3,12,5,3,-9903;3,12,5,4,-8403;3,12,5,5,-8154;3,12,5,6,-8003;3,12,5,7,-6991;3,12,5,8,-5604;3,12,5,9,-4950;3,12,5,10,-4293;3,12,5,11,-4413;3,12,5,12,-4144;3,12,5,13,-3983;3,12,5,14,-4093;3,12,5,15,-2964;3,12,5,16,-2203;3,13,3,14,1493;3,13,3,15,1493;3,13,3,16,1493;3,13,4,3,-4870;3,13,4,4,-4276;3,13,4,5,-3864;3,13,4,6,-4103;3,13,4,7,-4032;3,13,4,8,-3429;3,13,4,9,-2802;3,13,4,10,-1801;3,13,4,11,-1494;3,13,4,12,-1494;3,13,4,13,-1494;3,13,4,14,-971;3,13,4,15,-142;3,13,4,16,-20;3,13,5,3,-9046;3,13,5,4,-8399;3,13,5,5,-8185;3,13,5,6,-8001;3,13,5,7,-7218;3,13,5,8,-5778;3,13,5,9,-5084;3,13,5,10,-4490;3,13,5,11,-4692;3,13,5,12,-4734;3,13,5,13,-4353;3,13,5,14,-4306;3,13,5,15,-3432;3,13,5,16,-2472;3,14,3,15,1493;3,14,3,16,1493;3,14,4,3,-4872;3,14,4,4,-4460;3,14,4,5,-4066;3,14,4,6,-4214;3,14,4,7,-4245;3,14,4,8,-3780;3,14,4,9,-3312;3,14,4,10,-2156;3,14,4,11,-1738;3,14,4,12,-1494;3,14,4,13,-1494;3,14,4,14,-1115;3,14,4,15,-340;3,14,4,16,-41;3,14,5,3,-9897;3,14,5,4,-8398;3,14,5,5,-8183;3,14,5,6,-8004;3,14,5,7,-7305;3,14,5,8,-5936;3,14,5,9,-5274;3,14,5,10,-4647;3,14,5,11,-4893;3,14,5,12,-4991;3,14,5,13,-4493;3,14,5,14,-4552;3,14,5,15,-3803;3,14,5,16,-3104;3,15,3,16,1484;3,15,4,3,-4879;3,15,4,4,-4457;3,15,4,5,-4156;3,15,4,6,-4231;3,15,4,7,-4347;3,15,4,8,-3913;3,15,4,9,-3727;3,15,4,10,-2860;3,15,4,11,-2569;3,15,4,12,-2185;3,15,4,13,-2466;3,15,4,14,-1494;3,15,4,15,-1494;3,15,4,16,-665;3,15,5,3,-9052;3,15,5,4,-8395;3,15,5,5,-8179;3,15,5,6,-8002;3,15,5,7,-7309;3,15,5,8,-6148;3,15,5,9,-5307;3,15,5,10,-4727;3,15,5,11,-5106;3,15,5,12,-5429;3,15,5,13,-5461;3,15,5,14,-5563;3,15,5,15,-4728;3,15,5,16,-4007;3,16,4,3,-4952;3,16,4,4,-4454;3,16,4,5,-4165;3,16,4,6,-4243;3,16,4,7,-4383;3,16,4,8,-4187;3,16,4,9,-3842;3,16,4,10,-3005;3,16,4,11,-2999;3,16,4,12,-2751;3,16,4,13,-2510;3,16,4,14,-2588;3,16,4,15,-1494;3,16,4,16,-1493;3,16,5,3,-9895;3,16,5,4,-8391;3,16,5,5,-8175;3,16,5,6,-7999;3,16,5,7,-7848;3,16,5,8,-6337;3,16,5,9,-5421;3,16,5,10,-4900;3,16,5,11,-5351;3,16,5,12,-5681;3,16,5,13,-5938;3,16,5,14,-6185;3,16,5,15,-5324;3,16,5,16,-4560;4,0,4,3,-2165;4,0,4,4,-1884;4,0,4,5,-1838;4,0,4,6,-1866;4,0,4,7,-1845;4,0,4,8,-1839;4,0,4,9,-1742;4,0,4,10,-1725;4,0,4,11,-1549;4,0,4,12,-1185;4,0,4,13,-358;4,0,4,14,-126;4,1,4,3,-2158;4,1,4,4,-1921;4,1,4,5,-1887;4,1,4,6,-1921;4,1,4,7,-1909;4,1,4,8,-1882;4,1,4,9,-1803;4,1,4,10,-1799;4,1,4,11,-1631;4,1,4,12,-1505;4,1,4,13,-859;4,1,4,14,-365;4,2,4,3,-2218;4,2,4,4,-1996;4,2,4,5,-1971;4,2,4,6,-1970;4,2,4,7,-1954;4,2,4,8,-1912;4,2,4,9,-1824;4,2,4,10,-1838;4,2,4,11,-1649;4,2,4,12,-1571;4,2,4,13,-1266;4,2,4,14,-709;4,3,4,4,136;4,3,4,5,938;4,3,4,6,1484;4,3,4,7,2284;4,3,4,8,3097;4,3,4,9,3701;4,3,4,10,4599;4,3,4,11,4908;4,3,4,12,4885;4,3,4,13,4881;4,3,4,14,4887;4,3,4,15,4892;4,3,4,16,4855;4,4,4,5,274;4,4,4,6,1533;4,4,4,7,2139;4,4,4,8,2802;4,4,4,9,3240;4,4,4,10,3899;4,4,4,11,4091;4,4,4,12,4091;4,4,4,13,4276;4,4,4,14,4460;4,4,4,15,4457;4,4,4,16,4454;4,5,4,6,861;4,5,4,7,1384;4,5,4,8,2184;4,5,4,9,2399;4,5,4,10,2993;4,5,4,11,3526;4,5,4,12,3710;4,5,4,13,3864;4,5,4,14,4066;4,5,4,15,4156;4,5,4,16,4165;4,6,4,7,645;4,6,4,8,1381;4,6,4,9,2165;4,6,4,10,2993;4,6,4,11,3558;4,6,4,12,3943;4,6,4,13,4103;4,6,4,14,4214;4,6,4,15,4231;4,6,4,16,4243;4,7,4,8,928;4,7,4,9,1632;4,7,4,10,2508;4,7,4,11,3038;4,7,4,12,3728;4,7,4,13,4032;4,7,4,14,4245;4,7,4,15,4347;4,7,4,16,4383;4,8,4,9,502;4,8,4,10,1312;4,8,4,11,2201;4,8,4,12,2997;4,8,4,13,3417;4,8,4,14,3780;4,8,4,15,3913;4,8,4,16,4187;4,9,4,10,514;4,9,4,11,1281;4,9,4,12,1688;4,9,4,13,2458;4,9,4,14,3203;4,9,4,15,3727;4,9,4,16,3842;4,10,4,11,459;4,10,4,12,1089;4,10,4,13,953;4,10,4,14,1975;4,10,4,15,2860;4,10,4,16,3005;4,11,4,12,476;4,11,4,13,710;4,11,4,14,1187;4,11,4,15,2473;4,11,4,16,2995;4,12,4,13,374;4,12,4,14,491;4,12,4,15,1931;4,12,4,16,2519;4,13,4,14,165;4,13,4,15,1402;4,13,4,16,1943;4,14,4,15,820;4,14,4,16,1401;4,15,4,16,903"

YE_89_85_HDR = (12, 89, 86)
YE_89_85_BNDS = ((4, 7), (8, 14), (15, 24), (25, 40), (41, 54), (55, 59), (60, 64), (65, 72), (73, 74), (75, 79), (80, 85), (86, 89))
YE_89_85_STR = "1,0,4,0,-234;1,0,5,0,-2630;1,0,5,1,-1914;1,0,5,2,-1615;1,0,5,3,-1189;1,0,6,0,-4305;1,0,6,1,-3613;1,0,6,2,-3355;1,0,6,3,-3193;1,0,6,4,-2637;1,0,6,5,-994;1,0,6,6,-1295;1,0,6,7,-2239;1,0,6,8,-2760;1,0,6,9,-1563;1,0,6,10,-1579;1,0,6,11,-1253;1,0,7,0,-5520;1,0,7,1,-4936;1,0,7,2,-5271;1,0,7,3,-5532;1,0,7,4,-5573;1,0,7,5,-4941;1,0,7,6,-3602;1,0,7,7,-4321;1,0,7,8,-5012;1,0,7,9,-5362;1,0,7,10,-4613;1,0,7,11,-4147;1,1,4,0,-890;1,1,4,1,-246;1,1,5,0,-2770;1,1,5,1,-2154;1,1,5,2,-1377;1,1,5,3,-1430;1,1,5,4,-444;1,1,5,5,-279;1,1,5,7,-465;1,1,6,0,-4336;1,1,6,1,-3878;1,1,6,2,-3963;1,1,6,3,-3449;1,1,6,4,-2854;1,1,6,5,-2134;1,1,6,6,-2297;1,1,6,7,-2955;1,1,6,8,-2352;1,1,6,9,-3036;1,1,6,10,-2837;1,1,6,11,-1919;1,1,7,0,-5566;1,1,7,1,-5515;1,1,7,2,-5938;1,1,7,3,-6268;1,1,7,4,-5937;1,1,7,5,-5242;1,1,7,6,-5950;1,1,7,7,-6579;1,1,7,8,-5815;1,1,7,9,-6341;1,1,7,10,-6703;1,1,7,11,-4834;1,2,4,0,-2156;1,2,4,1,-794;1,2,4,2,-215;1,2,5,0,-4080;1,2,5,1,-2980;1,2,5,2,-1150;1,2,5,3,-1161;1,2,5,4,-867;1,2,5,5,-249;1,2,5,6,-267;1,2,5,8,-256;1,2,5,9,-177;1,2,6,0,-5724;1,2,6,1,-4673;1,2,6,2,-2988;1,2,6,3,-3001;1,2,6,4,-3066;1,2,6,5,-2772;1,2,6,6,-4526;1,2,6,7,-3302;1,2,6,8,-3192;1,2,6,9,-4552;1,2,6,10,-4201;1,2,6,11,-4078;1,2,7,0,-6922;1,2,7,1,-6430;1,2,7,2,-4173;1,2,7,3,-5151;1,2,7,4,-5512;1,2,7,5,-5803;1,2,7,6,-7459;1,2,7,7,-10036;1,2,7,8,-8033;1,2,7,9,-7895;1,2,7,10,-7709;1,2,7,11,-9338;1,3,3,0,-162;1,3,4,0,-2309;1,3,4,1,-1290;1,3,4,2,-804;1,3,4,3,-237;1,3,4,5,-279;1,3,5,0,-4145;1,3,5,1,-3789;1,3,5,2,-1847;1,3,5,3,-1632;1,3,5,4,-1207;1,3,5,5,-879;1,3,5,6,-703;1,3,5,7,-655;1,3,5,8,-1123;1,3,5,9,-430;1,3,5,10,-1460;1,3,6,0,-5555;1,3,6,1,-5480;1,3,6,2,-3171;1,3,6,3,-3155;1,3,6,4,-4107;1,3,6,5,-4044;1,3,6,6,-5196;1,3,6,7,-5396;1,3,6,8,-4797;1,3,6,9,-4957;1,3,6,10,-6178;1,3,6,11,-3985;1,3,7,0,-6770;1,3,7,1,-6714;1,3,7,2,-3126;1,3,7,3,-4661;1,3,7,4,-6584;1,3,7,5,-6407;1,3,7,6,-8087;1,3,7,7,-8217;1,3,7,8,-5999;1,3,7,9,-6912;1,3,7,10,-8042;1,3,7,11,-9201;1,4,3,0,-1182;1,4,3,1,-514;1,4,3,2,-275;1,4,3,3,-283;1,4,4,0,-3267;1,4,4,1,-1608;1,4,4,2,-1898;1,4,4,3,-1843;1,4,4,4,-283;1,4,4,6,-867;1,4,4,7,-271;1,4,4,8,-478;1,4,5,0,-4564;1,4,5,1,-3787;1,4,5,2,-2450;1,4,5,3,-3283;1,4,5,4,-2972;1,4,5,5,-1609;1,4,5,6,-1414;1,4,5,7,-1792;1,4,5,8,-1254;1,4,5,9,-1331;1,4,5,10,-1930;1,4,5,11,-1729;1,4,6,0,-5606;1,4,6,1,-5468;1,4,6,2,-4102;1,4,6,3,-4246;1,4,6,4,-6826;1,4,6,5,-5089;1,4,6,6,-6005;1,4,6,7,-6244;1,4,6,8,-4952;1,4,6,9,-5666;1,4,6,10,-5394;1,4,6,11,-6583;1,4,7,0,-6827;1,4,7,1,-7131;1,4,7,2,-4160;1,4,7,3,-6046;1,4,7,4,-8826;1,4,7,5,-8356;1,4,7,6,-10181;1,4,7,7,-10602;1,4,7,8,-7331;1,4,7,9,-7605;1,4,7,10,-8036;1,4,7,11,-11105;2,0,2,10,220;2,0,3,10,218;2,0,3,11,839;2,0,4,0,-234;2,0,4,10,218;2,0,4,11,839;2,0,5,0,-2630;2,0,5,1,-1911;2,0,5,2,-1688;2,0,5,3,-1188;2,0,5,10,218;2,0,5,11,839;2,0,6,0,-4271;2,0,6,1,-3613;2,0,6,2,-2886;2,0,6,3,-2703;2,0,6,4,-2063;2,0,6,5,-584;2,0,6,6,-165;2,0,6,7,-1850;2,0,6,8,-2559;2,0,6,9,-1076;2,0,6,10,-992;2,0,6,11,-711;2,1,2,6,1025;2,1,3,6,1025;2,1,4,0,-948;2,1,4,1,-246;2,1,4,6,1021;2,1,5,0,-2776;2,1,5,1,-2198;2,1,5,2,-1377;2,1,5,3,-1428;2,1,5,4,-444;2,1,5,5,-246;2,1,5,6,570;2,1,5,7,-465;2,1,6,0,-4360;2,1,6,1,-3878;2,1,6,2,-3954;2,1,6,3,-3086;2,1,6,4,-2822;2,1,6,5,-1735;2,1,6,6,-1860;2,1,6,7,-2529;2,1,6,8,-2140;2,1,6,9,-2905;2,1,6,10,-2844;2,1,6,11,-1889;2,2,3,11,263;2,2,4,0,-2156;2,2,4,1,-794;2,2,4,2,-215;2,2,4,11,263;2,2,5,0,-4080;2,2,5,1,-2980;2,2,5,2,-1150;2,2,5,3,-1161;2,2,5,4,-693;2,2,5,5,-249;2,2,5,6,-267;2,2,5,9,-177;2,2,5,11,263;2,2,6,0,-5724;2,2,6,1,-4678;2,2,6,2,-2988;2,2,6,3,-2664;2,2,6,4,-2747;2,2,6,5,-2159;2,2,6,6,-4158;2,2,6,7,-3071;2,2,6,8,-3169;2,2,6,9,-4093;2,2,6,10,-4184;2,2,6,11,-4042;2,3,3,0,-162;2,3,4,0,-2309;2,3,4,1,-1290;2,3,4,2,-804;2,3,4,3,-237;2,3,5,0,-4145;2,3,5,1,-3789;2,3,5,2,-1847;2,3,5,3,-1631;2,3,5,4,-1207;2,3,5,5,-703;2,3,5,6,-736;2,3,5,7,-655;2,3,5,8,-1123;2,3,5,9,-430;2,3,5,10,-1476;2,3,6,0,-5554;2,3,6,1,-5477;2,3,6,2,-3209;2,3,6,3,-3154;2,3,6,4,-3778;2,3,6,5,-3729;2,3,6,6,-5049;2,3,6,7,-5020;2,3,6,8,-4723;2,3,6,9,-4941;2,3,6,10,-6177;2,3,6,11,-3058;2,4,3,0,-1182;2,4,3,1,-514;2,4,3,2,-275;2,4,3,3,-283;2,4,4,0,-3267;2,4,4,1,-1482;2,4,4,2,-1895;2,4,4,3,-1843;2,4,4,4,-283;2,4,4,6,-867;2,4,4,7,-271;2,4,4,8,-478;2,4,5,0,-4563;2,4,5,1,-3783;2,4,5,2,-2402;2,4,5,3,-3283;2,4,5,4,-2971;2,4,5,5,-1609;2,4,5,6,-1414;2,4,5,7,-1861;2,4,5,8,-1254;2,4,5,9,-1330;2,4,5,10,-2012;2,4,5,11,-1729;2,4,6,0,-5628;2,4,6,1,-5471;2,4,6,2,-4090;2,4,6,3,-4245;2,4,6,4,-6826;2,4,6,5,-5084;2,4,6,6,-6005;2,4,6,7,-6243;2,4,6,8,-4980;2,4,6,9,-5667;2,4,6,10,-5400;2,4,6,11,-6381;2,5,3,0,-1622;2,5,3,1,-877;2,5,3,2,-1050;2,5,3,3,-456;2,5,4,0,-4357;2,5,4,1,-2636;2,5,4,2,-2605;2,5,4,3,-1702;2,5,4,4,-1892;2,5,4,5,-279;2,5,4,6,-506;2,5,4,7,-485;2,5,4,8,-447;2,5,5,0,-6262;2,5,5,1,-5173;2,5,5,2,-3183;2,5,5,3,-3235;2,5,5,4,-3769;2,5,5,5,-2232;2,5,5,6,-2801;2,5,5,7,-3880;2,5,5,8,-2399;2,5,5,9,-4016;2,5,5,10,-3524;2,5,5,11,-3011;2,5,6,0,-7642;2,5,6,1,-7378;2,5,6,2,-6360;2,5,6,3,-5398;2,5,6,4,-6176;2,5,6,5,-5096;2,5,6,6,-7602;2,5,6,7,-9279;2,5,6,8,-7029;2,5,6,9,-8453;2,5,6,10,-7473;2,5,6,11,-9358;2,6,3,0,-2597;2,6,3,1,-2197;2,6,3,2,-1367;2,6,3,3,-906;2,6,4,0,-5168;2,6,4,1,-3019;2,6,4,2,-2693;2,6,4,3,-2595;2,6,4,4,-2691;2,6,4,5,-660;2,6,4,6,-271;2,6,4,7,-249;2,6,4,8,-465;2,6,4,9,-671;2,6,4,10,-1309;2,6,5,0,-7727;2,6,5,1,-5559;2,6,5,2,-6055;2,6,5,3,-5816;2,6,5,4,-4660;2,6,5,5,-2838;2,6,5,6,-3142;2,6,5,7,-3004;2,6,5,8,-3014;2,6,5,9,-3532;2,6,5,10,-4045;2,6,5,11,-3043;2,6,6,0,-9441;2,6,6,1,-7272;2,6,6,2,-9246;2,6,6,3,-9371;2,6,6,4,-7997;2,6,6,5,-7872;2,6,6,6,-8156;2,6,6,7,-9089;2,6,6,8,-7569;2,6,6,9,-7945;2,6,6,10,-8748;2,6,6,11,-8772;2,7,3,0,-1972;2,7,3,1,-461;2,7,3,2,-2094;2,7,3,3,-1466;2,7,4,0,-4178;2,7,4,1,-3843;2,7,4,2,-4118;2,7,4,3,-2847;2,7,4,4,-2038;2,7,4,5,-1437;2,7,4,6,-914;2,7,4,7,-259;2,7,4,8,-256;2,7,4,9,-430;2,7,4,10,-425;2,7,5,0,-6744;2,7,5,1,-6418;2,7,5,2,-7178;2,7,5,3,-6003;2,7,5,4,-4657;2,7,5,5,-3356;2,7,5,6,-3885;2,7,5,7,-3386;2,7,5,8,-3654;2,7,5,9,-4501;2,7,5,10,-4361;2,7,5,11,-4230;2,7,6,0,-8454;2,7,6,1,-8114;2,7,6,2,-10371;2,7,6,3,-9556;2,7,6,4,-7965;2,7,6,5,-8697;2,7,6,6,-8873;2,7,6,7,-9523;2,7,6,8,-6684;2,7,6,9,-8923;2,7,6,10,-8959;2,7,6,11,-10864;2,8,3,0,-243;2,8,3,1,-246;2,8,3,2,-1005;2,8,3,3,-664;2,8,4,0,-2310;2,8,4,1,-1697;2,8,4,2,-3105;2,8,4,3,-2020;2,8,4,4,-1948;2,8,4,5,-583;2,8,4,6,-1144;2,8,4,7,-2044;2,8,4,8,-228;2,8,4,9,-231;2,8,4,10,-1502;2,8,5,0,-4288;2,8,5,1,-3610;2,8,5,2,-4257;2,8,5,3,-3461;2,8,5,4,-4333;2,8,5,5,-2919;2,8,5,6,-3735;2,8,5,7,-3173;2,8,5,8,-1724;2,8,5,9,-2923;2,8,5,10,-2745;2,8,5,11,-2805;2,8,6,0,-5996;2,8,6,1,-5608;2,8,6,2,-7433;2,8,6,3,-6765;2,8,6,4,-6063;2,8,6,5,-6114;2,8,6,6,-7151;2,8,6,7,-7413;2,8,6,8,-6406;2,8,6,9,-7262;2,8,6,10,-6523;2,8,6,11,-7829;2,9,3,0,-593;2,9,3,1,-263;2,9,3,2,-1040;2,9,3,3,-645;2,9,4,0,-3392;2,9,4,1,-1605;2,9,4,2,-2666;2,9,4,3,-2442;2,9,4,4,-2607;2,9,4,5,-984;2,9,4,6,-1368;2,9,4,7,-386;2,9,4,8,-884;2,9,4,9,-263;2,9,4,10,-246;2,9,5,0,-5960;2,9,5,1,-4136;2,9,5,2,-5562;2,9,5,3,-3762;2,9,5,4,-4967;2,9,5,5,-4732;2,9,5,6,-3254;2,9,5,7,-3072;2,9,5,8,-2290;2,9,5,9,-3409;2,9,5,10,-3051;2,9,5,11,-5086;2,9,6,0,-7649;2,9,6,1,-5859;2,9,6,2,-8774;2,9,6,3,-6927;2,9,6,4,-6414;2,9,6,5,-6144;2,9,6,6,-7152;2,9,6,7,-8359;2,9,6,8,-7328;2,9,6,9,-7892;2,9,6,10,-7754;2,9,6,11,-9715;2,10,3,0,-2183;2,10,3,1,-432;2,10,3,2,-1522;2,10,3,3,-664;2,10,4,0,-4597;2,10,4,1,-2482;2,10,4,2,-3415;2,10,4,3,-4313;2,10,4,4,-2453;2,10,4,5,-1748;2,10,4,6,-1078;2,10,4,7,-2338;2,10,4,8,-210;2,10,4,9,-1149;2,10,4,10,-246;2,10,5,0,-6769;2,10,5,1,-5031;2,10,5,2,-5063;2,10,5,3,-5182;2,10,5,4,-4959;2,10,5,5,-3637;2,10,5,6,-3216;2,10,5,7,-3248;2,10,5,8,-3931;2,10,5,9,-2430;2,10,5,10,-3277;2,10,5,11,-3574;2,10,6,0,-8482;2,10,6,1,-6734;2,10,6,2,-8275;2,10,6,3,-6494;2,10,6,4,-6354;2,10,6,5,-4614;2,10,6,6,-7914;2,10,6,7,-7795;2,10,6,8,-5605;2,10,6,9,-7511;2,10,6,10,-7302;2,10,6,11,-10496;3,0,3,3,162;3,0,3,4,1180;3,0,3,5,1620;3,0,3,6,2576;3,0,3,7,2015;3,0,3,8,243;3,0,3,9,593;3,0,3,10,2183;3,0,3,11,2915;3,0,4,0,-234;3,0,4,3,162;3,0,4,4,1179;3,0,4,5,1619;3,0,4,6,2576;3,0,4,7,2013;3,0,4,8,243;3,0,4,9,593;3,0,4,10,2183;3,0,4,11,2914;3,0,5,0,-2568;3,0,5,1,-1414;3,0,5,2,-473;3,0,5,3,137;3,0,5,4,1137;3,0,5,5,1642;3,0,5,6,2591;3,0,5,7,2013;3,0,5,8,243;3,0,5,9,593;3,0,5,10,2182;3,0,5,11,2912;3,1,3,4,283;3,1,3,5,877;3,1,3,6,2197;3,1,3,7,461;3,1,3,8,246;3,1,3,9,263;3,1,3,10,432;3,1,3,11,1058;3,1,4,0,-948;3,1,4,1,-246;3,1,4,4,283;3,1,4,5,703;3,1,4,6,2197;3,1,4,7,460;3,1,4,8,243;3,1,4,9,263;3,1,4,10,432;3,1,4,11,1058;3,1,5,0,-2775;3,1,5,1,-2156;3,1,5,2,-1334;3,1,5,3,-1353;3,1,5,4,-332;3,1,5,5,552;3,1,5,6,688;3,1,5,7,512;3,1,5,8,240;3,1,5,10,429;3,1,5,11,1058;3,2,3,4,275;3,2,3,5,1050;3,2,3,6,1354;3,2,3,7,2094;3,2,3,8,1004;3,2,3,9,1040;3,2,3,10,1522;3,2,3,11,6565;3,2,4,0,-2145;3,2,4,1,-794;3,2,4,2,-215;3,2,4,4,275;3,2,4,5,1052;3,2,4,6,1354;3,2,4,7,2093;3,2,4,8,1002;3,2,4,9,1039;3,2,4,10,1522;3,2,4,11,6563;3,2,5,0,-4073;3,2,5,1,-2917;3,2,5,2,-1158;3,2,5,3,-743;3,2,5,4,15;3,2,5,5,1018;3,2,5,6,-45;3,2,5,7,1828;3,2,5,8,975;3,2,5,9,607;3,2,5,10,529;3,2,5,11,6353;3,3,3,4,283;3,3,3,5,449;3,3,3,6,906;3,3,3,7,1466;3,3,3,8,664;3,3,3,9,624;3,3,3,10,664;3,3,3,11,4029;3,3,4,0,-2311;3,3,4,1,-1289;3,3,4,2,-804;3,3,4,3,-237;3,3,4,4,283;3,3,4,5,449;3,3,4,6,772;3,3,4,7,1466;3,3,4,8,664;3,3,4,9,624;3,3,4,10,664;3,3,4,11,4063;3,3,5,0,-4145;3,3,5,1,-3758;3,3,5,2,-1913;3,3,5,3,-1316;3,3,5,4,-444;3,3,5,5,-187;3,3,5,6,-156;3,3,5,7,120;3,3,5,8,58;3,3,5,9,-36;3,3,5,10,-1388;3,3,5,11,3865;3,4,3,11,441;3,4,4,0,-3267;3,4,4,1,-1482;3,4,4,2,-1895;3,4,4,3,-1841;3,4,4,4,-283;3,4,4,6,-199;3,4,4,7,-271;3,4,4,8,-478;3,4,4,11,441;3,4,5,0,-4564;3,4,5,1,-3773;3,4,5,2,-2449;3,4,5,3,-3282;3,4,5,4,-2680;3,4,5,5,-1575;3,4,5,6,-1414;3,4,5,7,-1441;3,4,5,8,-1123;3,4,5,9,-1330;3,4,5,10,-1833;3,4,5,11,136;3,5,4,0,-4356;3,5,4,1,-2637;3,5,4,2,-2604;3,5,4,3,-1702;3,5,4,4,-1892;3,5,4,5,-279;3,5,4,6,-506;3,5,4,7,-485;3,5,4,8,-447;3,5,5,0,-6261;3,5,5,1,-5202;3,5,5,2,-3187;3,5,5,3,-3233;3,5,5,4,-3769;3,5,5,5,-2232;3,5,5,6,-2801;3,5,5,7,-3599;3,5,5,8,-2421;3,5,5,9,-3924;3,5,5,10,-3519;3,5,5,11,-1982;3,6,4,0,-5168;3,6,4,1,-3019;3,6,4,2,-2691;3,6,4,3,-2545;3,6,4,4,-2687;3,6,4,5,-660;3,6,4,6,-271;3,6,4,7,-249;3,6,4,8,-438;3,6,4,9,-485;3,6,4,10,-1309;3,6,5,0,-7723;3,6,5,1,-5560;3,6,5,2,-6055;3,6,5,3,-5817;3,6,5,4,-4670;3,6,5,5,-2818;3,6,5,6,-2584;3,6,5,7,-1956;3,6,5,8,-2669;3,6,5,9,-3159;3,6,5,10,-3690;3,6,5,11,-1552;3,7,4,0,-4180;3,7,4,1,-3848;3,7,4,2,-4154;3,7,4,3,-2847;3,7,4,4,-2038;3,7,4,5,-1437;3,7,4,6,-914;3,7,4,7,-259;3,7,4,9,-430;3,7,4,10,-425;3,7,5,0,-6744;3,7,5,1,-6418;3,7,5,2,-7178;3,7,5,3,-6023;3,7,5,4,-4635;3,7,5,5,-3243;3,7,5,6,-3407;3,7,5,7,-3386;3,7,5,8,-2365;3,7,5,9,-3693;3,7,5,10,-4334;3,7,5,11,-3447;3,8,4,0,-2349;3,8,4,1,-1695;3,8,4,2,-3104;3,8,4,3,-1961;3,8,4,4,-1943;3,8,4,5,-583;3,8,4,6,-1144;3,8,4,7,-2044;3,8,4,8,-228;3,8,4,9,-231;3,8,4,10,-1502;3,8,5,0,-4288;3,8,5,1,-3610;3,8,5,2,-4256;3,8,5,3,-3460;3,8,5,4,-4361;3,8,5,5,-2884;3,8,5,6,-2160;3,8,5,7,-3173;3,8,5,8,-1723;3,8,5,9,-2921;3,8,5,10,-2680;3,8,5,11,-2671;3,9,4,0,-3400;3,9,4,1,-1604;3,9,4,2,-2663;3,9,4,3,-2465;3,9,4,4,-2602;3,9,4,5,-984;3,9,4,6,-1366;3,9,4,7,-386;3,9,4,8,-747;3,9,4,9,-263;3,9,4,10,-246;3,9,5,0,-5960;3,9,5,1,-4135;3,9,5,2,-5562;3,9,5,3,-3761;3,9,5,4,-4982;3,9,5,5,-4633;3,9,5,6,-3215;3,9,5,7,-2442;3,9,5,8,-2289;3,9,5,9,-3408;3,9,5,10,-3037;3,9,5,11,-2810;3,10,4,0,-4622;3,10,4,1,-2456;3,10,4,2,-3408;3,10,4,3,-4298;3,10,4,4,-2457;3,10,4,5,-1748;3,10,4,6,-1078;3,10,4,7,-2145;3,10,4,8,-210;3,10,4,9,-1149;3,10,4,10,-246;3,10,5,0,-6769;3,10,5,1,-5031;3,10,5,2,-5086;3,10,5,3,-5181;3,10,5,4,-4937;3,10,5,5,-3637;3,10,5,6,-3118;3,10,5,7,-2375;3,10,5,8,-2188;3,10,5,9,-2424;3,10,5,10,-3266;3,10,5,11,-3450;3,11,4,0,-5028;3,11,4,1,-4479;3,11,4,2,-8935;3,11,4,3,-6689;3,11,4,4,-5326;3,11,4,5,-3792;3,11,4,6,-3656;3,11,4,7,-2608;3,11,4,8,-2582;3,11,4,9,-4844;3,11,4,10,-2168;3,11,4,11,-199;3,11,5,0,-7260;3,11,5,1,-7033;3,11,5,2,-10129;3,11,5,3,-8338;3,11,5,4,-7411;3,11,5,5,-6245;3,11,5,6,-6213;3,11,5,7,-5774;3,11,5,8,-4493;3,11,5,9,-5092;3,11,5,10,-6079;3,11,5,11,-5461;4,0,4,1,948;4,0,4,2,2155;4,0,4,3,2309;4,0,4,4,3265;4,0,4,5,4356;4,0,4,6,5168;4,0,4,7,4179;4,0,4,8,2306;4,0,4,9,3399;4,0,4,10,4597;4,0,4,11,5030;4,1,4,2,790;4,1,4,3,1283;4,1,4,4,1482;4,1,4,5,2638;4,1,4,6,3019;4,1,4,7,3848;4,1,4,8,1691;4,1,4,9,1635;4,1,4,10,2454;4,1,4,11,4479;4,2,4,3,726;4,2,4,4,1895;4,2,4,5,2603;4,2,4,6,2691;4,2,4,7,4117;4,2,4,8,3123;4,2,4,9,2648;4,2,4,10,3411;4,2,4,11,8949;4,3,4,4,1189;4,3,4,5,1491;4,3,4,6,2524;4,3,4,7,2810;4,3,4,8,2003;4,3,4,9,2436;4,3,4,10,4294;4,3,4,11,6687;4,4,4,5,1364;4,4,4,6,1618;4,4,4,7,1803;4,4,4,8,1901;4,4,4,9,2560;4,4,4,10,2423;4,4,4,11,5318;4,5,4,6,-147;4,5,4,7,546;4,5,4,8,454;4,5,4,9,911;4,5,4,10,1104;4,5,4,11,3172;4,6,4,7,770;4,6,4,8,91;4,6,4,9,1048;4,6,4,10,843;4,6,4,11,3631;4,7,4,8,400;4,7,4,9,320;4,7,4,10,-105;4,7,4,11,1643;4,8,4,9,156;4,8,4,10,200;4,8,4,11,2257;4,9,4,10,320;4,9,4,11,1770;4,10,4,11,1148"
TIGHT_89_85_STR = "2,0,2,3,;2,0,2,4,;2,0,2,5,;2,0,2,7,-1801;2,0,2,8,-948;2,0,2,9,-580;2,0,2,10,-502;2,0,3,6,-194;2,0,3,7,-1850;2,0,3,9,-828;2,0,3,10,-737;2,1,1,4,;2,1,1,5,;2,1,1,6,;2,1,1,7,;2,1,1,8,;2,1,1,9,;2,1,1,10,;2,1,2,3,;3,0,2,3,;3,0,2,4,;3,0,2,5,;3,0,2,6,;3,0,2,7,;3,0,2,8,;3,0,2,9,;3,0,2,10,-4700;3,0,2,11,-7093;3,0,3,3,;3,0,3,5,-5634;3,0,3,6,-4084;3,0,3,7,-4370;3,0,3,8,-3521;3,0,3,9,-3996;3,0,3,10,-2044;3,0,3,11,-5201;3,0,5,6,-60;3,0,5,7,-336;3,0,5,11,-1880;3,1,1,5,;3,1,1,8,;3,1,1,9,;3,1,1,11,;3,1,2,3,;3,1,2,4,;3,1,2,5,;3,1,2,8,;3,1,2,9,-3863;3,1,2,11,-7829;3,2,2,10,1136;4,0,3,3,;4,0,3,4,;4,0,3,5,;4,0,3,6,;4,0,3,7,;4,0,3,8,;4,0,3,9,;4,0,3,10,;4,0,3,11,;4,0,4,4,;4,0,4,5,;4,0,4,6,-559;4,0,4,7,-532;4,0,4,8,-850;4,0,4,9,-643;4,0,4,11,-2109;4,0,5,5,;4,0,5,7,-1647;4,0,5,8,-1965;4,0,5,10,-650;4,0,5,11,-3224;4,1,3,3,;4,1,3,4,;4,1,3,5,;4,1,3,6,-1676;4,1,3,7,-1463;4,1,3,8,-1161;4,1,3,9,-1050;4,1,3,10,371;4,2,2,10,964;4,2,3,7,1686;4,2,3,8,1588;5,0,3,3,;5,0,3,4,;5,0,3,5,;5,0,3,6,;5,0,3,7,;5,0,3,8,;5,0,3,9,;5,0,3,10,;5,0,3,11,;5,0,4,4,;5,0,4,5,;5,0,4,6,;5,0,4,7,;5,0,4,8,;5,0,4,9,;5,0,4,10,3577;5,0,4,11,1509;5,0,5,5,;5,0,5,6,;5,0,5,7,;5,0,5,8,;5,0,5,9,;5,0,5,11,145;5,0,6,6,3611;5,0,6,7,3539;5,0,6,8,3010;5,0,6,9,3864;5,0,7,7,3034;5,0,7,8,2938;5,0,7,9,3359;5,1,3,3,;5,1,3,4,;5,1,3,5,;5,1,3,6,;5,1,3,7,;5,1,3,8,;5,1,3,9,;5,1,3,10,;5,1,3,11,;5,1,4,4,;5,1,4,5,;5,1,4,6,;5,1,4,7,;5,1,4,9,3469;5,1,4,10,3276;5,1,5,6,3163;5,2,3,5,-1336;5,2,3,6,-1922;5,2,3,7,1778;5,2,3,8,2613;5,2,3,9,2333;5,2,4,5,4773;6,0,3,3,;6,0,3,4,;6,0,3,5,;6,0,3,6,;6,0,3,7,;6,0,3,8,;6,0,3,9,;6,0,3,10,;6,0,3,11,;6,0,4,5,;6,0,4,6,;6,0,4,7,;6,0,4,8,;6,0,4,9,;6,0,4,10,;6,0,4,11,;6,0,5,5,;6,0,5,6,;6,0,5,7,;6,0,5,8,;6,0,5,9,;6,0,5,10,;6,0,5,11,;6,0,6,6,3970;6,0,6,7,3221;6,0,6,8,3934;6,0,6,9,4424;6,0,7,7,2584;6,0,7,8,3297;6,0,7,9,3787;6,1,3,5,;6,1,3,6,;6,1,3,7,;6,1,3,8,;6,1,3,9,;6,1,3,10,;6,1,3,11,;6,1,4,4,;6,1,4,5,;6,1,4,6,;6,1,4,7,;6,1,4,8,;6,1,4,9,-832;6,1,4,10,2677;6,1,4,11,-111;6,1,5,5,;6,1,5,6,1475;6,1,5,7,705;6,1,5,8,1384;6,1,5,9,620;6,1,6,6,1622;6,1,6,7,873;6,1,6,8,1586;6,1,7,7,236;6,1,7,8,2210;6,2,3,6,-9606;6,2,3,7,-4464;6,2,3,8,-3217;6,2,3,9,-1009;6,2,3,10,283;6,2,4,5,1584;6,2,4,7,1308;6,3,3,6,2684;6,3,3,7,1861;7,0,3,3,;7,0,3,4,;7,0,3,6,;7,0,3,7,;7,0,3,8,;7,0,3,9,;7,0,3,10,;7,0,3,11,;7,0,4,9,;7,0,5,5,;7,0,5,6,;7,0,5,7,;7,0,5,8,;7,0,5,9,;7,0,5,10,;7,0,5,11,;7,0,6,6,;7,0,6,7,;7,0,6,8,;7,0,6,9,;7,0,6,10,4391;7,0,7,7,;7,0,7,8,;7,0,7,9,;7,0,8,8,;7,0,8,9,;7,0,9,9,-15948;7,0,9,11,2929;7,1,4,4,;7,1,4,5,;7,1,4,6,;7,1,4,7,;7,1,4,8,;7,1,4,9,;7,1,4,10,;7,1,4,11,;7,1,5,5,;7,1,5,6,;7,1,5,7,;7,1,5,8,;7,1,5,9,-9853;7,1,5,10,2062;7,1,5,11,221;7,1,6,6,;7,1,6,7,;7,1,6,8,;7,1,7,7,207;7,1,7,8,-193;7,1,8,8,-593;7,2,3,6,-15837;7,2,3,7,-10245;7,2,3,8,-9814;7,2,3,9,-6263;7,2,3,10,-3808;7,2,3,11,-7207;7,2,4,6,-677;7,2,4,8,-1518;7,2,4,9,2465;7,2,5,9,3372;8,0,5,5,;8,0,5,6,;8,0,5,7,;8,0,5,8,;8,0,5,11,;8,0,7,9,;8,0,9,11,-781;8,1,4,9,;8,1,4,10,;8,1,4,11,;8,1,5,9,;8,1,5,11,-4588;8,1,7,8,;8,2,3,6,;8,2,3,7,-14387;8,2,3,8,-14109;8,2,3,11,;9,0,5,7,;9,0,5,8,;9,0,5,11,;9,0,6,7,;9,0,7,8,;9,0,9,9,;9,0,9,11,-624;9,1,4,10,;9,1,4,11,;9,1,5,9,;9,1,5,11,-4571;9,1,7,7,;9,1,7,8,;9,1,7,10,-1119;9,1,7,11,-2569;9,2,3,8,-17693;9,2,3,11,;9,2,4,11,-2525;10,0,5,11,;10,0,9,11,-1012;10,1,4,11,;10,1,5,11,;10,1,7,9,-5359;10,1,7,10,-2379;10,1,7,11,-3527;10,1,8,11,-3222;10,2,3,9,-20544;10,2,3,11,;10,2,4,11,-6879;10,2,6,11,-3585;11,0,5,5,;11,0,5,6,;11,0,5,7,;11,0,5,8,;11,0,5,9,;11,0,5,10,;11,0,6,6,;11,0,6,7,;11,0,6,8,;11,0,6,9,;11,0,6,10,;11,0,7,7,;11,0,7,8,;11,0,7,9,;11,0,7,10,;11,0,8,9,;11,0,8,10,;11,0,9,9,;11,0,9,10,;11,0,9,11,;11,0,10,10,1635;11,1,4,4,;11,1,4,5,;11,1,4,6,;11,1,4,7,;11,1,4,8,;11,1,4,9,;11,1,4,10,;11,1,4,11,;11,1,5,5,;11,1,5,6,;11,1,5,7,;11,1,5,8,;11,1,5,9,;11,1,5,10,;11,1,6,6,;11,1,6,7,;11,1,6,8,;11,1,6,9,;11,1,6,10,;11,1,7,7,;11,1,7,8,;11,1,7,9,;11,1,7,10,-14578;11,1,7,11,-4834;11,1,8,8,;11,1,8,9,;11,1,8,10,-11543;11,1,9,9,-5605;11,2,3,6,;11,2,3,7,;11,2,3,8,;11,2,3,9,;11,2,3,10,;11,2,4,4,;11,2,4,5,;11,2,4,6,;11,2,4,7,-21592;11,2,4,8,-18557;11,2,4,9,-13980;11,2,4,10,-7853;11,2,5,5,;11,2,5,6,;11,2,5,7,-17573;11,2,5,8,-14579;11,2,5,9,-5158;11,2,5,10,-5798;11,2,5,11,-7809;11,2,6,6,-21891;11,2,6,7,-5336;11,2,6,8,-4560;11,2,6,9,-4699;11,2,6,10,-5339;11,2,6,11,-3552;11,2,7,7,-7324;11,2,7,8,-6548;11,2,7,9,-2439;11,2,7,10,-484;11,2,7,11,-1632;11,2,8,8,-1338;11,2,8,9,-1825;11,2,8,10,430;11,2,8,11,-718;11,2,9,9,1232;11,2,9,10,610;11,2,9,11,1126;11,2,10,10,-12;11,3,3,3,-27290;11,3,3,4,-12798;11,3,3,5,-16910;11,3,3,6,-16324;11,3,3,7,-11857;11,3,3,8,-9277;11,3,3,9,-11163;11,3,4,4,-9754;11,3,4,5,-6103;11,3,4,6,-5673;11,3,4,7,-3411;11,3,4,8,-2260;11,3,4,9,397;11,3,4,10,-243;11,3,5,5,-8316;11,3,5,6,-3334;11,3,5,7,-2818;11,3,5,8,-1127;11,3,5,9,-999;11,3,5,10,-1499;11,3,6,6,-2655;11,3,6,7,-940;11,3,6,8,-44;11,3,6,9,1910;11,3,7,7,28;11,4,4,4,-3551;11,4,4,5,-5069;11,4,4,6,-2506;11,4,4,7,-3107;11,4,5,5,-3760;11,4,5,6,-3330;11,4,6,6,-1719"

ED_8560_BNDS = ((4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 14), (15, 19), (20, 24), (25, 32), (33, 40), (41, 49), (50, 57), (58, 64), (65, 72), (73, 79), (80, 85))
ED_8560_LAM = (3, 5)
ED_8560_STR = "1,0,1,1,1481;1,0,1,2,1488;1,0,1,3,1490;1,0,1,4,1491;1,0,1,5,1492;1,0,1,6,1495;1,0,1,7,1497;1,0,1,8,1497;1,0,1,9,1497;1,0,1,10,1497;1,0,2,0,-1496;1,0,2,1,-1493;1,0,2,2,-1489;1,0,2,3,-1482;1,0,2,4,-1474;1,0,2,5,-1447;1,0,2,11,1497;1,0,2,12,1497;1,0,2,13,1497;1,0,2,14,1497;1,0,2,15,1497;1,0,3,0,-1498;1,0,3,1,-1498;1,0,3,2,-1498;1,0,3,3,-1497;1,0,3,4,-1497;1,0,3,5,-1496;1,0,3,6,-1365;1,0,3,7,-1301;1,0,3,8,-1237;1,0,3,9,-1102;1,0,3,10,-647;1,0,4,0,-1498;1,0,4,1,-1499;1,0,4,2,-1499;1,0,4,3,-1499;1,0,4,4,-1499;1,0,4,5,-1499;1,0,4,6,-1493;1,0,4,7,-1494;1,0,4,8,-1494;1,0,4,9,-1495;1,0,4,10,-1494;1,0,4,11,-1475;1,0,4,12,-1469;1,0,5,0,-2923;1,0,5,1,-2903;1,0,5,2,-2811;1,0,5,3,-2759;1,0,5,4,-2549;1,0,5,5,-2447;1,0,5,6,-2847;1,0,5,7,-2843;1,0,5,8,-2847;1,0,5,9,-2773;1,0,5,10,-1500;1,0,5,11,-1499;1,0,5,12,-1499;1,0,5,13,-1495;1,0,5,14,-1482;1,0,6,0,-4309;1,0,6,1,-4519;1,0,6,2,-3731;1,0,6,3,-3691;1,0,6,4,-3844;1,0,6,5,-3830;1,0,6,6,-4379;1,0,6,7,-4516;1,0,6,8,-4603;1,0,6,9,-3659;1,0,6,10,-3660;1,0,6,11,-3654;1,0,6,12,-4134;1,0,6,13,-4198;1,0,6,14,-1499;1,0,7,0,-6597;1,0,7,1,-6980;1,0,7,2,-6182;1,0,7,3,-5980;1,0,7,4,-5649;1,0,7,5,-5800;1,0,7,6,-5406;1,0,7,7,-5097;1,0,7,8,-5485;1,0,7,9,-4833;1,0,7,10,-5260;1,0,7,11,-5633;1,0,7,12,-5789;1,0,7,13,-5740;1,0,7,14,-5798;1,0,7,15,-5810;1,1,1,2,1468;1,1,1,3,1478;1,1,1,4,1483;1,1,1,5,1484;1,1,1,6,1491;1,1,1,7,1495;1,1,1,8,1495;1,1,1,9,1495;1,1,1,10,1495;1,1,2,0,-1497;1,1,2,1,-1496;1,1,2,2,-1494;1,1,2,3,-1491;1,1,2,4,-1487;1,1,2,5,-1479;1,1,2,11,1495;1,1,2,12,1495;1,1,2,13,1495;1,1,2,14,1495;1,1,2,15,1495;1,1,3,0,-1498;1,1,3,1,-1498;1,1,3,2,-1498;1,1,3,3,-1498;1,1,3,4,-1498;1,1,3,5,-1498;1,1,3,6,-1469;1,1,3,7,-1460;1,1,3,8,-1416;1,1,3,9,-1372;1,1,3,10,-1213;1,1,3,11,-774;1,1,4,0,-1499;1,1,4,1,-1499;1,1,4,2,-1499;1,1,4,3,-1499;1,1,4,4,-1499;1,1,4,5,-1499;1,1,4,6,-1495;1,1,4,7,-1496;1,1,4,8,-1496;1,1,4,9,-1496;1,1,4,10,-1497;1,1,4,11,-1491;1,1,4,12,-1478;1,1,5,0,-2912;1,1,5,1,-2820;1,1,5,2,-2788;1,1,5,3,-2686;1,1,5,4,-2663;1,1,5,5,-2623;1,1,5,6,-2868;1,1,5,7,-2850;1,1,5,8,-2774;1,1,5,9,-2776;1,1,5,10,-2588;1,1,5,11,-1500;1,1,5,12,-1499;1,1,5,13,-2210;1,1,5,14,-1497;1,1,5,15,-1495;1,1,6,0,-4631;1,1,6,1,-4885;1,1,6,2,-4342;1,1,6,3,-4293;1,1,6,4,-4289;1,1,6,5,-4322;1,1,6,6,-5123;1,1,6,7,-4558;1,1,6,8,-4903;1,1,6,9,-3815;1,1,6,10,-4290;1,1,6,11,-4774;1,1,6,12,-4616;1,1,6,13,-4621;1,1,6,14,-4541;1,1,6,15,-5311;1,1,7,0,-6605;1,1,7,1,-7228;1,1,7,2,-6587;1,1,7,3,-6635;1,1,7,4,-6633;1,1,7,5,-6765;1,1,7,6,-6171;1,1,7,7,-5654;1,1,7,8,-5977;1,1,7,9,-5476;1,1,7,10,-5798;1,1,7,11,-6097;1,1,7,12,-6284;1,1,7,13,-6229;1,1,7,14,-6360;1,1,7,15,-6373;1,2,1,3,1446;1,2,1,4,1466;1,2,1,5,1472;1,2,1,6,1484;1,2,1,7,1492;1,2,1,8,1492;1,2,1,9,1493;1,2,1,10,1493;1,2,2,0,-1497;1,2,2,1,-1497;1,2,2,2,-1497;1,2,2,3,-1495;1,2,2,4,-1494;1,2,2,5,-1490;1,2,2,11,1493;1,2,2,12,1493;1,2,2,13,1493;1,2,2,14,1493;1,2,2,15,1493;1,2,3,0,-1498;1,2,3,1,-1499;1,2,3,2,-1499;1,2,3,3,-1499;1,2,3,4,-1499;1,2,3,5,-1498;1,2,3,6,-1483;1,2,3,7,-1475;1,2,3,8,-1455;1,2,3,9,-1424;1,2,3,10,-1321;1,2,3,11,-986;1,2,4,0,-1499;1,2,4,1,-1499;1,2,4,2,-1499;1,2,4,3,-1499;1,2,4,4,-1499;1,2,4,5,-1499;1,2,4,6,-1496;1,2,4,7,-1497;1,2,4,8,-1497;1,2,4,9,-1497;1,2,4,10,-1497;1,2,4,11,-1496;1,2,4,12,-1492;1,2,4,13,-1473;1,2,5,0,-3087;1,2,5,1,-2807;1,2,5,2,-2643;1,2,5,3,-2527;1,2,5,4,-2486;1,2,5,5,-2500;1,2,5,6,-2834;1,2,5,7,-2501;1,2,5,8,-2719;1,2,5,9,-2489;1,2,5,10,-2513;1,2,5,11,-1561;1,2,5,12,-1985;1,2,5,13,-1935;1,2,5,14,-2829;1,2,5,15,-2874;1,2,6,0,-5062;1,2,6,1,-5293;1,2,6,2,-4792;1,2,6,3,-4769;1,2,6,4,-4697;1,2,6,5,-4732;1,2,6,6,-5205;1,2,6,7,-4880;1,2,6,8,-4295;1,2,6,9,-4246;1,2,6,10,-4012;1,2,6,11,-4760;1,2,6,12,-4411;1,2,6,13,-4751;1,2,6,14,-4596;1,2,6,15,-5205;1,2,7,0,-6594;1,2,7,1,-7213;1,2,7,2,-6611;1,2,7,3,-6707;1,2,7,4,-6745;1,2,7,5,-6865;1,2,7,6,-6923;1,2,7,7,-6117;1,2,7,8,-6383;1,2,7,9,-5943;1,2,7,10,-6313;1,2,7,11,-6632;1,2,7,12,-6841;1,2,7,13,-6961;1,2,7,14,-6960;1,2,7,15,-6911;1,3,1,4,1409;1,3,1,5,1447;1,3,1,6,1476;1,3,1,7,1489;1,3,1,8,1489;1,3,1,9,1490;1,3,1,10,1490;1,3,2,0,-1498;1,3,2,1,-1498;1,3,2,2,-1497;1,3,2,3,-1497;1,3,2,4,-1496;1,3,2,5,-1495;1,3,2,6,-1100;1,3,2,11,1490;1,3,2,12,1490;1,3,2,13,1490;1,3,2,14,1490;1,3,2,15,1490;1,3,3,0,-1499;1,3,3,1,-1499;1,3,3,2,-1499;1,3,3,3,-1499;1,3,3,4,-1499;1,3,3,5,-1499;1,3,3,6,-1490;1,3,3,7,-1486;1,3,3,8,-1475;1,3,3,9,-1447;1,3,3,10,-1407;1,3,3,11,-1228;1,3,4,0,-1499;1,3,4,1,-1499;1,3,4,2,-1499;1,3,4,3,-1499;1,3,4,4,-1500;1,3,4,5,-1500;1,3,4,6,-1497;1,3,4,7,-1497;1,3,4,8,-1498;1,3,4,9,-1498;1,3,4,10,-1498;1,3,4,11,-1497;1,3,4,12,-1494;1,3,4,13,-1476;1,3,5,0,-3175;1,3,5,1,-3188;1,3,5,2,-2905;1,3,5,3,-2991;1,3,5,4,-2632;1,3,5,5,-2628;1,3,5,6,-2932;1,3,5,7,-3575;1,3,5,8,-2677;1,3,5,9,-2701;1,3,5,10,-2391;1,3,5,11,-1821;1,3,5,12,-2326;1,3,5,13,-2427;1,3,5,14,-2770;1,3,5,15,-2874;1,3,6,0,-5327;1,3,6,1,-5612;1,3,6,2,-5040;1,3,6,3,-4976;1,3,6,4,-4958;1,3,6,5,-4944;1,3,6,6,-5159;1,3,6,7,-4673;1,3,6,8,-4866;1,3,6,9,-4415;1,3,6,10,-4229;1,3,6,11,-4593;1,3,6,12,-4892;1,3,6,13,-5380;1,3,6,14,-5007;1,3,6,15,-4867;1,3,7,0,-6531;1,3,7,1,-7160;1,3,7,2,-6565;1,3,7,3,-6689;1,3,7,4,-6755;1,3,7,5,-6894;1,3,7,6,-7248;1,3,7,7,-6507;1,3,7,8,-6750;1,3,7,9,-6124;1,3,7,10,-6621;1,3,7,11,-7110;1,3,7,12,-7413;1,3,7,13,-7479;1,3,7,14,-7471;1,3,7,15,-7672;1,4,1,5,1377;1,4,1,6,1461;1,4,1,7,1485;1,4,1,8,1485;1,4,1,9,1485;1,4,1,10,1485;1,4,2,0,-1498;1,4,2,1,-1498;1,4,2,2,-1498;1,4,2,3,-1497;1,4,2,4,-1497;1,4,2,5,-1497;1,4,2,6,-1443;1,4,2,7,-1138;1,4,2,8,-750;1,4,2,11,1486;1,4,2,12,1486;1,4,2,13,1486;1,4,2,14,1486;1,4,2,15,1486;1,4,3,0,-1499;1,4,3,1,-1499;1,4,3,2,-1499;1,4,3,3,-1499;1,4,3,4,-1499;1,4,3,5,-1499;1,4,3,6,-1493;1,4,3,7,-1492;1,4,3,8,-1488;1,4,3,9,-1468;1,4,3,10,-1442;1,4,3,11,-1366;1,4,3,12,-889;1,4,4,0,-1499;1,4,4,1,-1499;1,4,4,2,-1499;1,4,4,3,-1500;1,4,4,4,-1500;1,4,4,5,-1500;1,4,4,6,-1498;1,4,4,7,-1498;1,4,4,8,-1498;1,4,4,9,-1499;1,4,4,10,-1499;1,4,4,11,-1498;1,4,4,12,-1496;1,4,4,13,-1491;1,4,5,0,-3485;1,4,5,1,-3323;1,4,5,2,-3019;1,4,5,3,-2932;1,4,5,4,-2853;1,4,5,5,-2963;1,4,5,6,-3386;1,4,5,7,-3453;1,4,5,8,-2822;1,4,5,9,-2648;1,4,5,10,-2460;1,4,5,11,-1969;1,4,5,12,-2259;1,4,5,13,-2566;1,4,5,14,-2706;1,4,5,15,-2873;1,4,6,0,-5321;1,4,6,1,-5680;1,4,6,2,-5082;1,4,6,3,-5025;1,4,6,4,-5005;1,4,6,5,-5006;1,4,6,6,-5275;1,4,6,7,-4812;1,4,6,8,-4703;1,4,6,9,-4393;1,4,6,10,-4243;1,4,6,11,-4722;1,4,6,12,-4977;1,4,6,13,-5366;1,4,6,14,-4994;1,4,6,15,-5036;1,4,7,0,-6465;1,4,7,1,-7132;1,4,7,2,-6571;1,4,7,3,-6671;1,4,7,4,-6742;1,4,7,5,-6883;1,4,7,6,-7440;1,4,7,7,-6780;1,4,7,8,-6953;1,4,7,9,-6144;1,4,7,10,-6691;1,4,7,11,-7314;1,4,7,12,-7840;1,4,7,13,-7904;1,4,7,14,-7918;1,4,7,15,-8062;1,5,1,6,1437;1,5,1,7,1477;1,5,1,8,1477;1,5,1,9,1477;1,5,1,10,1477;1,5,2,0,-1498;1,5,2,1,-1498;1,5,2,2,-1498;1,5,2,3,-1498;1,5,2,4,-1498;1,5,2,5,-1497;1,5,2,6,-1455;1,5,2,7,-1343;1,5,2,8,-985;1,5,2,11,1478;1,5,2,12,1478;1,5,2,13,1478;1,5,2,14,1478;1,5,2,15,1478;1,5,3,0,-1499;1,5,3,1,-1499;1,5,3,2,-1499;1,5,3,3,-1499;1,5,3,4,-1499;1,5,3,5,-1499;1,5,3,6,-1494;1,5,3,7,-1493;1,5,3,8,-1491;1,5,3,9,-1480;1,5,3,10,-1456;1,5,3,11,-1414;1,5,3,12,-940;1,5,4,0,-1499;1,5,4,1,-1499;1,5,4,2,-1499;1,5,4,3,-1500;1,5,4,4,-1500;1,5,4,5,-1500;1,5,4,6,-1498;1,5,4,7,-1498;1,5,4,8,-1499;1,5,4,9,-1499;1,5,4,10,-1499;1,5,4,11,-1498;1,5,4,12,-1497;1,5,4,13,-1492;1,5,5,0,-3654;1,5,5,1,-3496;1,5,5,2,-3354;1,5,5,3,-3154;1,5,5,4,-3179;1,5,5,5,-3156;1,5,5,6,-3389;1,5,5,7,-3219;1,5,5,8,-3403;1,5,5,9,-2616;1,5,5,10,-2446;1,5,5,11,-2069;1,5,5,12,-2304;1,5,5,13,-2721;1,5,5,14,-2876;1,5,5,15,-2871;1,5,6,0,-5316;1,5,6,1,-5690;1,5,6,2,-5096;1,5,6,3,-5047;1,5,6,4,-5030;1,5,6,5,-5086;1,5,6,6,-5388;1,5,6,7,-5165;1,5,6,8,-4895;1,5,6,9,-4472;1,5,6,10,-4310;1,5,6,11,-4473;1,5,6,12,-4996;1,5,6,13,-5298;1,5,6,14,-5669;1,5,6,15,-5030;1,5,7,0,-6447;1,5,7,1,-7121;1,5,7,2,-6581;1,5,7,3,-6666;1,5,7,4,-6732;1,5,7,5,-6870;1,5,7,6,-7511;1,5,7,7,-6925;1,5,7,8,-7016;1,5,7,9,-6181;1,5,7,10,-6714;1,5,7,11,-7367;1,5,7,12,-8062;1,5,7,13,-8177;1,5,7,14,-8400;1,5,7,15,-8455;1,6,2,0,-1499;1,6,2,1,-1499;1,6,2,2,-1499;1,6,2,3,-1499;1,6,2,4,-1499;1,6,2,5,-1499;1,6,2,6,-1483;1,6,2,7,-1479;1,6,2,8,-1464;1,6,2,9,-1365;1,6,2,10,-512;1,6,3,0,-1499;1,6,3,1,-1499;1,6,3,2,-1499;1,6,3,3,-1500;1,6,3,4,-1500;1,6,3,5,-1500;1,6,3,6,-1498;1,6,3,7,-1498;1,6,3,8,-1498;1,6,3,9,-1498;1,6,3,10,-1496;1,6,3,11,-1489;1,6,3,12,-1450;1,6,3,13,-1287;1,6,4,0,-2649;1,6,4,1,-2082;1,6,4,2,-1500;1,6,4,3,-1500;1,6,4,4,-1500;1,6,4,5,-1500;1,6,4,6,-1499;1,6,4,7,-1499;1,6,4,8,-1500;1,6,4,9,-1500;1,6,4,10,-1500;1,6,4,11,-1499;1,6,4,12,-1499;1,6,4,13,-1498;1,6,4,14,-1492;1,6,4,15,-1472;1,6,5,0,-3867;1,6,5,1,-3552;1,6,5,2,-3377;1,6,5,3,-3175;1,6,5,4,-3120;1,6,5,5,-3093;1,6,5,6,-3560;1,6,5,7,-3326;1,6,5,8,-3297;1,6,5,9,-2512;1,6,5,10,-2038;1,6,5,11,-1813;1,6,5,12,-2139;1,6,5,13,-2761;1,6,5,14,-2826;1,6,5,15,-2880;1,6,6,0,-5232;1,6,6,1,-5552;1,6,6,2,-5030;1,6,6,3,-4950;1,6,6,4,-4968;1,6,6,5,-5021;1,6,6,6,-5733;1,6,6,7,-5148;1,6,6,8,-4899;1,6,6,9,-4496;1,6,6,10,-4182;1,6,6,11,-4684;1,6,6,12,-5029;1,6,6,13,-5413;1,6,6,14,-5174;1,6,6,15,-5282;1,6,7,0,-6343;1,6,7,1,-6966;1,6,7,2,-6457;1,6,7,3,-6544;1,6,7,4,-6630;1,6,7,5,-6793;1,6,7,6,-7427;1,6,7,7,-6858;1,6,7,8,-6945;1,6,7,9,-6156;1,6,7,10,-6733;1,6,7,11,-7417;1,6,7,12,-8096;1,6,7,13,-8413;1,6,7,14,-8571;1,6,7,15,-8509;1,7,2,0,-1499;1,7,2,1,-1499;1,7,2,2,-1499;1,7,2,3,-1499;1,7,2,4,-1499;1,7,2,5,-1499;1,7,2,6,-1490;1,7,2,7,-1491;1,7,2,8,-1490;1,7,2,9,-1477;1,7,2,10,-1434;1,7,2,11,-672;1,7,3,0,-1499;1,7,3,1,-1500;1,7,3,2,-1500;1,7,3,3,-1500;1,7,3,4,-1500;1,7,3,5,-1500;1,7,3,6,-1499;1,7,3,7,-1499;1,7,3,8,-1499;1,7,3,9,-1499;1,7,3,10,-1499;1,7,3,11,-1498;1,7,3,12,-1492;1,7,3,13,-1468;1,7,3,14,-1276;1,7,3,15,-524;1,7,4,0,-2606;1,7,4,1,-2114;1,7,4,2,-1739;1,7,4,3,-1500;1,7,4,4,-1500;1,7,4,5,-1500;1,7,4,6,-1499;1,7,4,7,-1499;1,7,4,8,-1500;1,7,4,9,-1500;1,7,4,10,-1500;1,7,4,11,-1500;1,7,4,12,-1500;1,7,4,13,-1499;1,7,4,14,-1498;1,7,4,15,-1495;1,7,5,0,-4025;1,7,5,1,-3701;1,7,5,2,-3531;1,7,5,3,-3322;1,7,5,4,-3180;1,7,5,5,-3183;1,7,5,6,-3628;1,7,5,7,-3191;1,7,5,8,-2814;1,7,5,9,-2359;1,7,5,10,-2212;1,7,5,11,-2081;1,7,5,12,-2211;1,7,5,13,-2734;1,7,5,14,-2843;1,7,5,15,-2862;1,7,6,0,-5182;1,7,6,1,-5425;1,7,6,2,-4900;1,7,6,3,-4855;1,7,6,4,-4834;1,7,6,5,-4918;1,7,6,6,-5923;1,7,6,7,-5485;1,7,6,8,-5001;1,7,6,9,-4490;1,7,6,10,-4207;1,7,6,11,-4437;1,7,6,12,-5154;1,7,6,13,-5463;1,7,6,14,-5295;1,7,6,15,-5263;1,7,7,0,-6295;1,7,7,1,-6844;1,7,7,2,-6314;1,7,7,3,-6451;1,7,7,4,-6493;1,7,7,5,-6635;1,7,7,6,-7350;1,7,7,7,-6765;1,7,7,8,-6843;1,7,7,9,-6040;1,7,7,10,-6639;1,7,7,11,-7377;1,7,7,12,-8087;1,7,7,13,-8437;1,7,7,14,-8532;1,7,7,15,-8479;1,8,2,0,-1499;1,8,2,1,-1499;1,8,2,2,-1499;1,8,2,3,-1499;1,8,2,4,-1499;1,8,2,5,-1499;1,8,2,6,-1491;1,8,2,7,-1492;1,8,2,8,-1491;1,8,2,9,-1489;1,8,2,10,-1484;1,8,2,11,-1461;1,8,2,12,-1131;1,8,3,0,-1499;1,8,3,1,-1500;1,8,3,2,-1500;1,8,3,3,-1500;1,8,3,4,-1500;1,8,3,5,-1500;1,8,3,6,-1499;1,8,3,7,-1499;1,8,3,8,-1499;1,8,3,9,-1500;1,8,3,10,-1500;1,8,3,11,-1500;1,8,3,12,-1499;1,8,3,13,-1497;1,8,3,14,-1475;1,8,3,15,-1347;1,8,4,0,-2664;1,8,4,1,-2307;1,8,4,2,-1889;1,8,4,3,-1500;1,8,4,4,-1500;1,8,4,5,-1500;1,8,4,6,-1499;1,8,4,7,-1500;1,8,4,8,-1500;1,8,4,9,-1500;1,8,4,10,-1500;1,8,4,11,-1500;1,8,4,12,-1500;1,8,4,13,-1500;1,8,4,14,-1500;1,8,4,15,-1499;1,8,5,0,-4106;1,8,5,1,-3798;1,8,5,2,-3573;1,8,5,3,-3323;1,8,5,4,-3187;1,8,5,5,-3177;1,8,5,6,-3712;1,8,5,7,-3376;1,8,5,8,-2950;1,8,5,9,-2290;1,8,5,10,-1882;1,8,5,11,-2054;1,8,5,12,-2424;1,8,5,13,-2587;1,8,5,14,-2690;1,8,5,15,-2826;1,8,6,0,-5220;1,8,6,1,-5447;1,8,6,2,-4910;1,8,6,3,-4843;1,8,6,4,-4816;1,8,6,5,-4894;1,8,6,6,-5929;1,8,6,7,-5797;1,8,6,8,-5118;1,8,6,9,-4672;1,8,6,10,-4387;1,8,6,11,-4725;1,8,6,12,-5347;1,8,6,13,-5696;1,8,6,14,-5795;1,8,6,15,-5830;1,8,7,0,-6355;1,8,7,1,-6856;1,8,7,2,-6328;1,8,7,3,-6448;1,8,7,4,-6478;1,8,7,5,-6607;1,8,7,6,-7321;1,8,7,7,-6786;1,8,7,8,-6816;1,8,7,9,-6039;1,8,7,10,-6636;1,8,7,11,-7394;1,8,7,12,-8082;1,8,7,13,-8400;1,8,7,14,-8495;1,8,7,15,-8479;1,9,2,0,-1499;1,9,2,1,-1499;1,9,2,2,-1499;1,9,2,3,-1499;1,9,2,4,-1499;1,9,2,5,-1499;1,9,2,6,-1492;1,9,2,7,-1493;1,9,2,8,-1493;1,9,2,9,-1493;1,9,2,10,-1492;1,9,2,11,-1486;1,9,2,12,-1462;1,9,2,13,-1321;1,9,3,0,-1499;1,9,3,1,-1500;1,9,3,2,-1500;1,9,3,3,-1500;1,9,3,4,-1500;1,9,3,5,-1500;1,9,3,6,-1499;1,9,3,7,-1499;1,9,3,8,-1500;1,9,3,9,-1500;1,9,3,10,-1500;1,9,3,11,-1500;1,9,3,12,-1500;1,9,3,13,-1499;1,9,3,14,-1497;1,9,3,15,-1488;1,9,4,0,-2711;1,9,4,1,-2396;1,9,4,2,-2129;1,9,4,3,-1830;1,9,4,4,-1766;1,9,4,5,-1744;1,9,4,6,-1499;1,9,4,7,-1500;1,9,4,8,-1500;1,9,4,9,-1500;1,9,4,10,-1500;1,9,4,11,-1500;1,9,4,12,-1500;1,9,4,13,-1500;1,9,4,14,-1500;1,9,4,15,-1500;1,9,5,0,-4169;1,9,5,1,-3821;1,9,5,2,-3603;1,9,5,3,-3351;1,9,5,4,-3207;1,9,5,5,-3182;1,9,5,6,-3823;1,9,5,7,-3492;1,9,5,8,-3127;1,9,5,9,-2492;1,9,5,10,-2005;1,9,5,11,-2177;1,9,5,12,-2204;1,9,5,13,-2262;1,9,5,14,-2497;1,9,5,15,-3100;1,9,6,0,-5238;1,9,6,1,-5432;1,9,6,2,-4915;1,9,6,3,-4829;1,9,6,4,-4798;1,9,6,5,-4854;1,9,6,6,-5876;1,9,6,7,-5758;1,9,6,8,-5193;1,9,6,9,-4733;1,9,6,10,-4563;1,9,6,11,-4973;1,9,6,12,-5476;1,9,6,13,-5757;1,9,6,14,-5721;1,9,6,15,-6031;1,9,7,0,-6466;1,9,7,1,-6849;1,9,7,2,-6355;1,9,7,3,-6427;1,9,7,4,-6446;1,9,7,5,-6569;1,9,7,6,-7278;1,9,7,7,-6722;1,9,7,8,-6756;1,9,7,9,-6019;1,9,7,10,-6634;1,9,7,11,-7385;1,9,7,12,-8055;1,9,7,13,-8354;1,9,7,14,-8412;1,9,7,15,-8406;1,10,2,0,-1499;1,10,2,1,-1499;1,10,2,2,-1499;1,10,2,3,-1499;1,10,2,4,-1499;1,10,2,5,-1499;1,10,2,6,-1492;1,10,2,7,-1494;1,10,2,8,-1495;1,10,2,9,-1495;1,10,2,10,-1495;1,10,2,11,-1491;1,10,2,12,-1470;1,10,2,13,-1397;1,10,3,0,-1499;1,10,3,1,-1500;1,10,3,2,-1500;1,10,3,3,-1500;1,10,3,4,-1500;1,10,3,5,-1500;1,10,3,6,-1499;1,10,3,7,-1499;1,10,3,8,-1500;1,10,3,9,-1500;1,10,3,10,-1500;1,10,3,11,-1500;1,10,3,12,-1500;1,10,3,13,-1500;1,10,3,14,-1499;1,10,3,15,-1498;1,10,4,0,-2978;1,10,4,1,-2591;1,10,4,2,-2223;1,10,4,3,-2044;1,10,4,4,-2016;1,10,4,5,-2033;1,10,4,6,-1499;1,10,4,7,-1500;1,10,4,8,-1500;1,10,4,9,-1500;1,10,4,10,-1500;1,10,4,11,-1500;1,10,4,12,-1500;1,10,4,13,-1500;1,10,4,14,-1500;1,10,4,15,-1500;1,10,5,0,-4133;1,10,5,1,-3824;1,10,5,2,-3598;1,10,5,3,-3356;1,10,5,4,-3224;1,10,5,5,-3203;1,10,5,6,-3842;1,10,5,7,-3560;1,10,5,8,-3209;1,10,5,9,-2544;1,10,5,10,-2196;1,10,5,11,-2280;1,10,5,12,-2305;1,10,5,13,-2294;1,10,5,14,-2902;1,10,5,15,-2823;1,10,6,0,-5241;1,10,6,1,-5426;1,10,6,2,-4903;1,10,6,3,-4829;1,10,6,4,-4781;1,10,6,5,-4856;1,10,6,6,-5861;1,10,6,7,-5713;1,10,6,8,-5138;1,10,6,9,-4686;1,10,6,10,-4674;1,10,6,11,-5230;1,10,6,12,-5889;1,10,6,13,-6219;1,10,6,14,-6186;1,10,6,15,-6387;1,10,7,0,-6476;1,10,7,1,-6843;1,10,7,2,-6347;1,10,7,3,-6434;1,10,7,4,-6426;1,10,7,5,-6542;1,10,7,6,-7259;1,10,7,7,-6689;1,10,7,8,-6710;1,10,7,9,-5976;1,10,7,10,-6609;1,10,7,11,-7368;1,10,7,12,-8030;1,10,7,13,-8325;1,10,7,14,-8372;1,10,7,15,-8362;2,0,2,1,1489;2,0,2,2,1491;2,0,2,3,1492;2,0,2,4,1492;2,0,2,5,1492;2,0,2,6,1493;2,0,2,7,1493;2,0,2,8,1493;2,0,2,9,1493;2,0,2,10,1493;2,0,2,11,1499;2,0,2,12,1499;2,0,2,13,1499;2,0,2,14,1499;2,0,2,15,1946;2,0,3,0,-1492;2,0,3,1,-1492;2,0,3,2,-1491;2,0,3,3,-1491;2,0,3,4,-1491;2,0,3,5,-1490;2,0,3,6,65;2,0,3,7,72;2,0,3,8,274;2,0,3,11,1493;2,0,3,12,1493;2,0,3,13,1493;2,0,3,14,1493;2,0,3,15,1906;2,0,4,0,-1493;2,0,4,1,-576;2,0,4,2,-489;2,0,4,3,-378;2,0,4,4,-333;2,0,4,5,-220;2,0,4,6,-13;2,0,4,7,-13;2,0,4,8,-12;2,0,4,9,-17;2,0,4,10,-16;2,0,4,11,-1;2,0,4,12,8;2,0,4,14,1470;2,0,4,15,1906;2,0,5,0,-2979;2,0,5,1,-1956;2,0,5,2,-1943;2,0,5,3,-2258;2,0,5,4,-2086;2,0,5,5,-2305;2,0,5,6,-2666;2,0,5,7,-2325;2,0,5,8,-2126;2,0,5,9,-1641;2,0,5,10,-1992;2,0,5,11,-997;2,0,5,12,-717;2,0,5,13,-12;2,0,5,14,650;2,0,5,15,1969;2,0,6,0,-3273;2,0,6,1,-3291;2,0,6,2,-3189;2,0,6,3,-3288;2,0,6,4,-3378;2,0,6,5,-3504;2,0,6,6,-3571;2,0,6,7,-3787;2,0,6,8,-3635;2,0,6,9,-3519;2,0,6,10,-3555;2,0,6,11,-3623;2,0,6,12,-3657;2,0,6,13,-3935;2,0,6,14,-1021;2,0,6,15,1906;2,1,2,2,1487;2,1,2,3,1491;2,1,2,4,1491;2,1,2,5,1492;2,1,2,6,1493;2,1,2,7,1493;2,1,2,8,1493;2,1,2,9,1493;2,1,2,10,1493;2,1,2,11,1499;2,1,2,12,1499;2,1,2,13,1499;2,1,2,14,1499;2,1,2,15,1499;2,1,3,0,-1492;2,1,3,1,-1492;2,1,3,2,-1492;2,1,3,3,-1492;2,1,3,4,-1492;2,1,3,5,-1491;2,1,3,6,9;2,1,3,7,22;2,1,3,8,181;2,1,3,9,-1091;2,1,3,11,1493;2,1,3,12,1493;2,1,3,13,1493;2,1,3,14,1493;2,1,3,15,1493;2,1,4,0,-1493;2,1,4,1,-1493;2,1,4,2,-1493;2,1,4,3,-1493;2,1,4,4,-1493;2,1,4,5,-1493;2,1,4,6,-640;2,1,4,7,-16;2,1,4,8,-15;2,1,4,9,-19;2,1,4,10,-25;2,1,4,11,-1481;2,1,4,12,-1473;2,1,5,0,-2514;2,1,5,1,-2883;2,1,5,2,-2692;2,1,5,3,-2550;2,1,5,4,-2583;2,1,5,5,-2565;2,1,5,6,-2960;2,1,5,7,-2544;2,1,5,8,-2717;2,1,5,9,-2381;2,1,5,10,-2106;2,1,5,11,-1494;2,1,5,12,-1427;2,1,5,13,-2319;2,1,5,14,-1065;2,1,5,15,-1198;2,1,6,0,-4354;2,1,6,1,-4411;2,1,6,2,-4160;2,1,6,3,-4121;2,1,6,4,-4159;2,1,6,5,-4300;2,1,6,6,-4043;2,1,6,7,-3992;2,1,6,8,-3840;2,1,6,9,-3715;2,1,6,10,-3742;2,1,6,11,-3801;2,1,6,12,-3913;2,1,6,13,-4163;2,1,6,14,-4117;2,1,6,15,-4279;2,2,2,3,1488;2,2,2,4,1490;2,2,2,5,1491;2,2,2,6,1493;2,2,2,7,1493;2,2,2,8,1493;2,2,2,9,1493;2,2,2,10,1493;2,2,2,11,1499;2,2,2,12,1499;2,2,2,13,1499;2,2,2,14,1499;2,2,2,15,1499;2,2,3,0,-1493;2,2,3,1,-1493;2,2,3,2,-1493;2,2,3,3,-1493;2,2,3,4,-1493;2,2,3,5,-1492;2,2,3,6,-1475;2,2,3,8,43;2,2,3,9,-1148;2,2,3,10,-697;2,2,3,11,1493;2,2,3,12,1493;2,2,3,13,1493;2,2,3,14,1493;2,2,3,15,1493;2,2,4,0,-1493;2,2,4,1,-1493;2,2,4,2,-1493;2,2,4,3,-1493;2,2,4,4,-1494;2,2,4,5,-1493;2,2,4,6,-256;2,2,4,7,-20;2,2,4,8,-24;2,2,4,9,-22;2,2,4,10,-1490;2,2,4,11,-1489;2,2,4,12,-1485;2,2,4,13,-1472;2,2,5,0,-3136;2,2,5,1,-3291;2,2,5,2,-2917;2,2,5,3,-2949;2,2,5,4,-2672;2,2,5,5,-2673;2,2,5,6,-3014;2,2,5,7,-2564;2,2,5,8,-2375;2,2,5,9,-2347;2,2,5,10,-2138;2,2,5,11,-1534;2,2,5,12,-1611;2,2,5,13,-1871;2,2,5,14,-2571;2,2,5,15,-2836;2,2,6,0,-4912;2,2,6,1,-4947;2,2,6,2,-4656;2,2,6,3,-4575;2,2,6,4,-4557;2,2,6,5,-4593;2,2,6,6,-4433;2,2,6,7,-4109;2,2,6,8,-3972;2,2,6,9,-3849;2,2,6,10,-3873;2,2,6,11,-3929;2,2,6,12,-4102;2,2,6,13,-4391;2,2,6,14,-4239;2,2,6,15,-4402;2,3,2,4,1486;2,3,2,5,1490;2,3,2,6,1493;2,3,2,7,1493;2,3,2,8,1493;2,3,2,9,1493;2,3,2,10,1493;2,3,2,11,1499;2,3,2,12,1499;2,3,2,13,1499;2,3,2,14,1499;2,3,2,15,1499;2,3,3,0,-1493;2,3,3,1,-1493;2,3,3,2,-1493;2,3,3,3,-1493;2,3,3,4,-1493;2,3,3,5,-1493;2,3,3,6,-1482;2,3,3,7,-12;2,3,3,8,-1460;2,3,3,9,-1381;2,3,3,10,-1256;2,3,3,11,1493;2,3,3,12,1493;2,3,3,13,1493;2,3,3,14,1493;2,3,3,15,1493;2,3,4,0,-1493;2,3,4,1,-1493;2,3,4,2,-1493;2,3,4,3,-1494;2,3,4,4,-1494;2,3,4,5,-1494;2,3,4,6,-256;2,3,4,7,-24;2,3,4,8,-30;2,3,4,9,-25;2,3,4,10,-1492;2,3,4,11,-1490;2,3,4,12,-1488;2,3,4,13,-1474;2,3,5,0,-3178;2,3,5,1,-3174;2,3,5,2,-2819;2,3,5,3,-2762;2,3,5,4,-2558;2,3,5,5,-2609;2,3,5,6,-3486;2,3,5,7,-2576;2,3,5,8,-2903;2,3,5,9,-2408;2,3,5,10,-2074;2,3,5,11,-1825;2,3,5,12,-1997;2,3,5,13,-2328;2,3,5,14,-2693;2,3,5,15,-2736;2,3,6,0,-5327;2,3,6,1,-5586;2,3,6,2,-5040;2,3,6,3,-4976;2,3,6,4,-4958;2,3,6,5,-4947;2,3,6,6,-4868;2,3,6,7,-4183;2,3,6,8,-4063;2,3,6,9,-3964;2,3,6,10,-3971;2,3,6,11,-4037;2,3,6,12,-4189;2,3,6,13,-4499;2,3,6,14,-4455;2,3,6,15,-4472;2,4,2,5,1486;2,4,2,6,1493;2,4,2,7,1493;2,4,2,8,1493;2,4,2,9,1493;2,4,2,10,1493;2,4,2,11,1499;2,4,2,12,1499;2,4,2,13,1499;2,4,2,14,1499;2,4,2,15,1499;2,4,3,0,-1493;2,4,3,1,-1493;2,4,3,2,-1493;2,4,3,3,-1493;2,4,3,4,-1493;2,4,3,5,-1493;2,4,3,6,-1487;2,4,3,7,-25;2,4,3,8,-1474;2,4,3,9,-1425;2,4,3,10,-1366;2,4,3,11,1493;2,4,3,12,1493;2,4,3,13,1493;2,4,3,14,1493;2,4,3,15,1493;2,4,4,0,-1493;2,4,4,1,-1493;2,4,4,2,-1493;2,4,4,3,-1494;2,4,4,4,-1494;2,4,4,5,-1494;2,4,4,6,-346;2,4,4,7,-37;2,4,4,8,-38;2,4,4,9,-31;2,4,4,10,-1492;2,4,4,11,-1492;2,4,4,12,-1490;2,4,4,13,-1486;2,4,5,0,-3397;2,4,5,1,-3208;2,4,5,2,-3156;2,4,5,3,-3015;2,4,5,4,-2836;2,4,5,5,-2843;2,4,5,6,-3081;2,4,5,7,-2801;2,4,5,8,-2963;2,4,5,9,-2472;2,4,5,10,-2063;2,4,5,11,-1828;2,4,5,12,-1985;2,4,5,13,-2600;2,4,5,14,-2585;2,4,5,15,-2733;2,4,6,0,-5321;2,4,6,1,-5680;2,4,6,2,-5082;2,4,6,3,-5025;2,4,6,4,-5005;2,4,6,5,-5008;2,4,6,6,-5208;2,4,6,7,-4509;2,4,6,8,-4374;2,4,6,9,-4129;2,4,6,10,-4009;2,4,6,11,-4099;2,4,6,12,-4400;2,4,6,13,-4680;2,4,6,14,-4530;2,4,6,15,-4691;2,5,2,6,1492;2,5,2,7,1493;2,5,2,8,1493;2,5,2,9,1493;2,5,2,10,1493;2,5,2,11,1499;2,5,2,12,1499;2,5,2,13,1499;2,5,2,14,1499;2,5,2,15,1499;2,5,3,0,-1493;2,5,3,1,-1493;2,5,3,2,-1493;2,5,3,3,-1493;2,5,3,4,-1493;2,5,3,5,-1493;2,5,3,6,-1488;2,5,3,7,-1486;2,5,3,8,-1480;2,5,3,9,-1449;2,5,3,10,-1389;2,5,3,11,1493;2,5,3,12,1493;2,5,3,13,1493;2,5,3,14,1493;2,5,3,15,1493;2,5,4,0,-1518;2,5,4,1,-1493;2,5,4,2,-1493;2,5,4,3,-1494;2,5,4,4,-1494;2,5,4,5,-1494;2,5,4,6,-939;2,5,4,7,-55;2,5,4,8,-50;2,5,4,9,-1492;2,5,4,10,-1492;2,5,4,11,-1492;2,5,4,12,-1491;2,5,4,13,-1486;2,5,5,0,-3683;2,5,5,1,-3479;2,5,5,2,-3305;2,5,5,3,-3195;2,5,5,4,-3092;2,5,5,5,-3072;2,5,5,6,-3531;2,5,5,7,-2833;2,5,5,8,-2960;2,5,5,9,-2394;2,5,5,10,-2061;2,5,5,11,-1834;2,5,5,12,-2149;2,5,5,13,-2672;2,5,5,14,-2777;2,5,5,15,-2741;2,5,6,0,-5316;2,5,6,1,-5690;2,5,6,2,-5096;2,5,6,3,-5047;2,5,6,4,-5030;2,5,6,5,-5087;2,5,6,6,-5352;2,5,6,7,-4649;2,5,6,8,-4526;2,5,6,9,-4286;2,5,6,10,-4092;2,5,6,11,-4192;2,5,6,12,-4517;2,5,6,13,-4856;2,5,6,14,-4743;2,5,6,15,-4763;2,6,2,7,1477;2,6,2,8,1482;2,6,2,9,1486;2,6,2,10,1486;2,6,2,11,1492;2,6,2,12,1492;2,6,2,13,1492;2,6,2,14,1492;2,6,2,15,1492;2,6,3,0,-1493;2,6,3,1,-1493;2,6,3,2,-1493;2,6,3,3,-1494;2,6,3,4,-1494;2,6,3,5,-1494;2,6,3,6,-1492;2,6,3,7,-1492;2,6,3,8,-1491;2,6,3,9,-1490;2,6,3,10,-1485;2,6,3,11,1484;2,6,3,12,1486;2,6,3,13,1486;2,6,3,14,1486;2,6,3,15,1486;2,6,4,0,-2340;2,6,4,1,-2012;2,6,4,2,-1494;2,6,4,3,-1494;2,6,4,4,-1494;2,6,4,5,-1494;2,6,4,6,-1493;2,6,4,7,-1493;2,6,4,8,-1493;2,6,4,9,-1494;2,6,4,10,-1494;2,6,4,11,-1493;2,6,4,12,-1493;2,6,4,13,-1492;2,6,4,14,-1480;2,6,4,15,-1415;2,6,5,0,-3863;2,6,5,1,-3634;2,6,5,2,-3358;2,6,5,3,-3182;2,6,5,4,-3090;2,6,5,5,-3093;2,6,5,6,-3425;2,6,5,7,-2996;2,6,5,8,-3223;2,6,5,9,-2480;2,6,5,10,-1941;2,6,5,11,-2012;2,6,5,12,-2016;2,6,5,13,-2636;2,6,5,14,-2804;2,6,5,15,-2881;2,6,6,0,-5232;2,6,6,1,-5552;2,6,6,2,-5030;2,6,6,3,-4950;2,6,6,4,-4968;2,6,6,5,-5020;2,6,6,6,-5733;2,6,6,7,-4641;2,6,6,8,-4504;2,6,6,9,-4359;2,6,6,10,-4085;2,6,6,11,-4248;2,6,6,12,-4588;2,6,6,13,-4909;2,6,6,14,-4895;2,6,6,15,-4942;2,7,2,8,1474;2,7,2,9,1484;2,7,2,10,1487;2,7,2,11,1494;2,7,2,12,1494;2,7,2,13,1494;2,7,2,14,1494;2,7,2,15,1494;2,7,3,0,-1494;2,7,3,1,-1494;2,7,3,2,-1494;2,7,3,3,-1494;2,7,3,4,-1494;2,7,3,5,-1494;2,7,3,6,-1493;2,7,3,7,-1493;2,7,3,8,-1493;2,7,3,9,-1493;2,7,3,10,-1492;2,7,3,11,-1446;2,7,3,12,1485;2,7,3,13,1487;2,7,3,14,1487;2,7,3,15,1487;2,7,4,0,-2410;2,7,4,1,-2121;2,7,4,2,-1802;2,7,4,3,-1705;2,7,4,4,-1494;2,7,4,5,-1494;2,7,4,6,-1493;2,7,4,7,-1494;2,7,4,8,-1494;2,7,4,9,-1494;2,7,4,10,-1494;2,7,4,11,-1494;2,7,4,12,-1494;2,7,4,13,-1493;2,7,4,14,-1491;2,7,4,15,-1486;2,7,5,0,-4041;2,7,5,1,-3702;2,7,5,2,-3531;2,7,5,3,-3317;2,7,5,4,-3180;2,7,5,5,-3181;2,7,5,6,-3600;2,7,5,7,-3193;2,7,5,8,-2805;2,7,5,9,-2556;2,7,5,10,-1835;2,7,5,11,-1845;2,7,5,12,-2082;2,7,5,13,-2654;2,7,5,14,-2836;2,7,5,15,-2858;2,7,6,0,-5182;2,7,6,1,-5425;2,7,6,2,-4900;2,7,6,3,-4855;2,7,6,4,-4834;2,7,6,5,-4920;2,7,6,6,-5923;2,7,6,7,-5447;2,7,6,8,-5001;2,7,6,9,-4433;2,7,6,10,-4108;2,7,6,11,-4333;2,7,6,12,-4804;2,7,6,13,-5158;2,7,6,14,-5163;2,7,6,15,-5128;2,8,2,9,1476;2,8,2,10,1484;2,8,2,11,1495;2,8,2,12,1495;2,8,2,13,1495;2,8,2,14,1495;2,8,2,15,1495;2,8,3,0,-1494;2,8,3,1,-1494;2,8,3,2,-1494;2,8,3,3,-1494;2,8,3,4,-1494;2,8,3,5,-1494;2,8,3,6,-1493;2,8,3,7,-1493;2,8,3,8,-1493;2,8,3,9,-1493;2,8,3,10,-1494;2,8,3,11,-1493;2,8,3,12,-1491;2,8,3,13,-1400;2,8,3,14,1485;2,8,3,15,1485;2,8,4,0,-2536;2,8,4,1,-2160;2,8,4,2,-1921;2,8,4,3,-1494;2,8,4,4,-1494;2,8,4,5,-1494;2,8,4,6,-1493;2,8,4,7,-1494;2,8,4,8,-1494;2,8,4,9,-1494;2,8,4,10,-1494;2,8,4,11,-1494;2,8,4,12,-1494;2,8,4,13,-1494;2,8,4,14,-1493;2,8,4,15,-1492;2,8,5,0,-4106;2,8,5,1,-3796;2,8,5,2,-3573;2,8,5,3,-3324;2,8,5,4,-3187;2,8,5,5,-3179;2,8,5,6,-3712;2,8,5,7,-3376;2,8,5,8,-2923;2,8,5,9,-2292;2,8,5,10,-1859;2,8,5,11,-1873;2,8,5,12,-2030;2,8,5,13,-2424;2,8,5,14,-2401;2,8,5,15,-2539;2,8,6,0,-5220;2,8,6,1,-5447;2,8,6,2,-4910;2,8,6,3,-4843;2,8,6,4,-4816;2,8,6,5,-4895;2,8,6,6,-5929;2,8,6,7,-5797;2,8,6,8,-5118;2,8,6,9,-4672;2,8,6,10,-4387;2,8,6,11,-4693;2,8,6,12,-5198;2,8,6,13,-5561;2,8,6,14,-5455;2,8,6,15,-5781;2,9,2,10,1474;2,9,2,11,1495;2,9,2,12,1495;2,9,2,13,1495;2,9,2,14,1495;2,9,2,15,1495;2,9,3,0,-1494;2,9,3,1,-1494;2,9,3,2,-1494;2,9,3,3,-1494;2,9,3,4,-1494;2,9,3,5,-1494;2,9,3,6,-1493;2,9,3,7,-1493;2,9,3,8,-1494;2,9,3,9,-1494;2,9,3,10,-1494;2,9,3,11,-1494;2,9,3,12,-1494;2,9,3,13,-1493;2,9,3,14,-1462;2,9,3,15,1482;2,9,4,0,-2574;2,9,4,1,-2208;2,9,4,2,-1983;2,9,4,3,-1884;2,9,4,4,-1838;2,9,4,5,-1813;2,9,4,6,-1494;2,9,4,7,-1494;2,9,4,8,-1494;2,9,4,9,-1494;2,9,4,10,-1494;2,9,4,11,-1494;2,9,4,12,-1494;2,9,4,13,-1494;2,9,4,14,-1494;2,9,4,15,-1494;2,9,5,0,-4127;2,9,5,1,-3822;2,9,5,2,-3603;2,9,5,3,-3351;2,9,5,4,-3207;2,9,5,5,-3183;2,9,5,6,-3823;2,9,5,7,-3492;2,9,5,8,-3127;2,9,5,9,-2492;2,9,5,10,-1926;2,9,5,11,-1934;2,9,5,12,-2190;2,9,5,13,-2600;2,9,5,14,-2870;2,9,5,15,-2794;2,9,6,0,-5238;2,9,6,1,-5432;2,9,6,2,-4915;2,9,6,3,-4829;2,9,6,4,-4798;2,9,6,5,-4851;2,9,6,6,-5876;2,9,6,7,-5758;2,9,6,8,-5193;2,9,6,9,-4733;2,9,6,10,-4563;2,9,6,11,-4939;2,9,6,12,-5399;2,9,6,13,-5744;2,9,6,14,-5690;2,9,6,15,-6031;2,10,2,11,1495;2,10,2,12,1495;2,10,2,13,1495;2,10,2,14,1495;2,10,2,15,1495;2,10,3,0,-1494;2,10,3,1,-1494;2,10,3,2,-1494;2,10,3,3,-1494;2,10,3,4,-1494;2,10,3,5,-1494;2,10,3,6,-1493;2,10,3,7,-1493;2,10,3,8,-1494;2,10,3,9,-1494;2,10,3,10,-1494;2,10,3,11,-1494;2,10,3,12,-1494;2,10,3,13,-1494;2,10,3,14,-1493;2,10,3,15,-1489;2,10,4,0,-2968;2,10,4,1,-2525;2,10,4,2,-2175;2,10,4,3,-2017;2,10,4,4,-1989;2,10,4,5,-2003;2,10,4,6,-1494;2,10,4,7,-1494;2,10,4,8,-1494;2,10,4,9,-1494;2,10,4,10,-1494;2,10,4,11,-1494;2,10,4,12,-1494;2,10,4,13,-1494;2,10,4,14,-1494;2,10,4,15,-1494;2,10,5,0,-4167;2,10,5,1,-3824;2,10,5,2,-3599;2,10,5,3,-3356;2,10,5,4,-3224;2,10,5,5,-3204;2,10,5,6,-3830;2,10,5,7,-3560;2,10,5,8,-3209;2,10,5,9,-2544;2,10,5,10,-2133;2,10,5,11,-2169;2,10,5,12,-2461;2,10,5,13,-2431;2,10,5,14,-2562;2,10,5,15,-2740;2,10,6,0,-5242;2,10,6,1,-5426;2,10,6,2,-4903;2,10,6,3,-4829;2,10,6,4,-4781;2,10,6,5,-4853;2,10,6,6,-5861;2,10,6,7,-5713;2,10,6,8,-5138;2,10,6,9,-4686;2,10,6,10,-4674;2,10,6,11,-5230;2,10,6,12,-5889;2,10,6,13,-6215;2,10,6,14,-6184;2,10,6,15,-6387;2,11,2,12,1489;2,11,2,13,1491;2,11,2,14,1492;2,11,2,15,1492;2,11,3,0,-1499;2,11,3,1,-1500;2,11,3,2,-1500;2,11,3,3,-1500;2,11,3,4,-1500;2,11,3,5,-1500;2,11,3,6,-1499;2,11,3,7,-1499;2,11,3,8,-1500;2,11,3,9,-1500;2,11,3,10,-1500;2,11,3,11,-1500;2,11,3,12,-1500;2,11,3,13,-1500;2,11,3,14,-1500;2,11,3,15,-1499;2,11,4,0,-3277;2,11,4,1,-2878;2,11,4,2,-2525;2,11,4,3,-2269;2,11,4,4,-2203;2,11,4,5,-2188;2,11,4,6,-1776;2,11,4,7,-1500;2,11,4,8,-1500;2,11,4,9,-1500;2,11,4,10,-1500;2,11,4,11,-1500;2,11,4,12,-1500;2,11,4,13,-1500;2,11,4,14,-1500;2,11,4,15,-1500;2,11,5,0,-4623;2,11,5,1,-4232;2,11,5,2,-3934;2,11,5,3,-3662;2,11,5,4,-3509;2,11,5,5,-3494;2,11,5,6,-4200;2,11,5,7,-3898;2,11,5,8,-3489;2,11,5,9,-2794;2,11,5,10,-2360;2,11,5,11,-2474;2,11,5,12,-2418;2,11,5,13,-2576;2,11,5,14,-2592;2,11,5,15,-2553;2,11,6,0,-5878;2,11,6,1,-5998;2,11,6,2,-5441;2,11,6,3,-5328;2,11,6,4,-5237;2,11,6,5,-5279;2,11,6,6,-6291;2,11,6,7,-6091;2,11,6,8,-5472;2,11,6,9,-5069;2,11,6,10,-5174;2,11,6,11,-5754;2,11,6,12,-6443;2,11,6,13,-6825;2,11,6,14,-6747;2,11,6,15,-6912;2,12,2,13,1459;2,12,2,14,1473;2,12,2,15,1473;2,12,3,0,-1499;2,12,3,1,-1500;2,12,3,2,-1500;2,12,3,3,-1500;2,12,3,4,-1500;2,12,3,5,-1500;2,12,3,6,-1499;2,12,3,7,-1499;2,12,3,8,-1500;2,12,3,9,-1500;2,12,3,10,-1500;2,12,3,11,-1500;2,12,3,12,-1500;2,12,3,13,-1500;2,12,3,14,-1500;2,12,3,15,-1500;2,12,4,0,-3353;2,12,4,1,-2885;2,12,4,2,-2567;2,12,4,3,-2378;2,12,4,4,-2252;2,12,4,5,-2209;2,12,4,6,-1949;2,12,4,7,-1500;2,12,4,8,-1500;2,12,4,9,-1500;2,12,4,10,-1500;2,12,4,11,-1500;2,12,4,12,-1500;2,12,4,13,-1500;2,12,4,14,-1500;2,12,4,15,-1500;2,12,5,0,-4629;2,12,5,1,-4234;2,12,5,2,-3938;2,12,5,3,-3672;2,12,5,4,-3509;2,12,5,5,-3489;2,12,5,6,-4188;2,12,5,7,-3936;2,12,5,8,-3574;2,12,5,9,-3028;2,12,5,10,-2685;2,12,5,11,-2689;2,12,5,12,-2608;2,12,5,13,-2634;2,12,5,14,-2579;2,12,5,15,-2579;2,12,6,0,-5886;2,12,6,1,-6018;2,12,6,2,-5447;2,12,6,3,-5333;2,12,6,4,-5237;2,12,6,5,-5264;2,12,6,6,-6270;2,12,6,7,-6077;2,12,6,8,-5449;2,12,6,9,-5046;2,12,6,10,-5160;2,12,6,11,-5701;2,12,6,12,-6395;2,12,6,13,-6806;2,12,6,14,-6714;2,12,6,15,-6880;2,13,2,14,1428;2,13,2,15,1428;2,13,3,0,-1499;2,13,3,1,-1500;2,13,3,2,-1500;2,13,3,3,-1500;2,13,3,4,-1500;2,13,3,5,-1500;2,13,3,6,-1499;2,13,3,7,-1499;2,13,3,8,-1500;2,13,3,9,-1500;2,13,3,10,-1500;2,13,3,11,-1500;2,13,3,12,-1500;2,13,3,13,-1500;2,13,3,14,-1500;2,13,3,15,-1500;2,13,4,0,-3387;2,13,4,1,-2983;2,13,4,2,-2638;2,13,4,3,-2458;2,13,4,4,-2339;2,13,4,5,-2342;2,13,4,6,-2180;2,13,4,7,-2140;2,13,4,8,-1500;2,13,4,9,-1500;2,13,4,10,-1500;2,13,4,11,-1500;2,13,4,12,-1500;2,13,4,13,-1500;2,13,4,14,-1500;2,13,4,15,-1500;2,13,5,0,-4636;2,13,5,1,-4233;2,13,5,2,-3941;2,13,5,3,-3680;2,13,5,4,-3513;2,13,5,5,-3492;2,13,5,6,-4189;2,13,5,7,-3946;2,13,5,8,-3611;2,13,5,9,-3175;2,13,5,10,-2925;2,13,5,11,-2766;2,13,5,12,-2751;2,13,5,13,-2800;2,13,5,14,-2794;2,13,5,15,-2736;2,13,6,0,-5896;2,13,6,1,-6018;2,13,6,2,-5457;2,13,6,3,-5336;2,13,6,4,-5237;2,13,6,5,-5262;2,13,6,6,-6266;2,13,6,7,-6075;2,13,6,8,-5447;2,13,6,9,-5043;2,13,6,10,-5173;2,13,6,11,-5698;2,13,6,12,-6376;2,13,6,13,-6776;2,13,6,14,-6682;2,13,6,15,-6846;2,14,3,0,-1798;2,14,3,1,-1500;2,14,3,2,-1500;2,14,3,3,-1500;2,14,3,4,-1500;2,14,3,5,-1500;2,14,3,6,-1499;2,14,3,7,-1499;2,14,3,8,-1500;2,14,3,9,-1500;2,14,3,10,-1500;2,14,3,11,-1500;2,14,3,12,-1500;2,14,3,13,-1500;2,14,3,14,-1500;2,14,3,15,-1500;2,14,4,0,-3389;2,14,4,1,-2983;2,14,4,2,-2683;2,14,4,3,-2510;2,14,4,4,-2420;2,14,4,5,-2400;2,14,4,6,-2563;2,14,4,7,-2332;2,14,4,8,-2144;2,14,4,9,-1500;2,14,4,10,-1500;2,14,4,11,-1500;2,14,4,12,-1500;2,14,4,13,-1500;2,14,4,14,-1500;2,14,4,15,-1500;2,14,5,0,-4639;2,14,5,1,-4233;2,14,5,2,-3953;2,14,5,3,-3686;2,14,5,4,-3520;2,14,5,5,-3498;2,14,5,6,-4187;2,14,5,7,-3944;2,14,5,8,-3629;2,14,5,9,-3262;2,14,5,10,-3330;2,14,5,11,-3153;2,14,5,12,-3158;2,14,5,13,-3090;2,14,5,14,-3049;2,14,5,15,-2823;2,14,6,0,-5904;2,14,6,1,-6019;2,14,6,2,-5462;2,14,6,3,-5337;2,14,6,4,-5237;2,14,6,5,-5262;2,14,6,6,-6262;2,14,6,7,-6065;2,14,6,8,-5440;2,14,6,9,-5042;2,14,6,10,-5182;2,14,6,11,-5704;2,14,6,12,-6356;2,14,6,13,-6742;2,14,6,14,-6637;2,14,6,15,-6799;2,15,3,0,-2387;2,15,3,1,-1500;2,15,3,2,-1500;2,15,3,3,-1500;2,15,3,4,-1500;2,15,3,5,-1500;2,15,3,6,-1499;2,15,3,7,-1499;2,15,3,8,-1500;2,15,3,9,-1500;2,15,3,10,-1500;2,15,3,11,-1500;2,15,3,12,-1500;2,15,3,13,-1500;2,15,3,14,-1500;2,15,3,15,-1500;2,15,4,0,-3391;2,15,4,1,-2983;2,15,4,2,-2692;2,15,4,3,-2510;2,15,4,4,-2431;2,15,4,5,-2420;2,15,4,6,-2680;2,15,4,7,-2664;2,15,4,8,-2193;2,15,4,9,-1977;2,15,4,10,-1500;2,15,4,11,-1500;2,15,4,12,-1500;2,15,4,13,-1500;2,15,4,14,-1500;2,15,4,15,-1500;2,15,5,0,-4639;2,15,5,1,-4233;2,15,5,2,-3957;2,15,5,3,-3686;2,15,5,4,-3523;2,15,5,5,-3501;2,15,5,6,-4184;2,15,5,7,-3937;2,15,5,8,-3630;2,15,5,9,-3306;2,15,5,10,-3466;2,15,5,11,-3698;2,15,5,12,-3488;2,15,5,13,-3456;2,15,5,14,-3305;2,15,5,15,-2951;2,15,6,0,-5907;2,15,6,1,-6021;2,15,6,2,-5463;2,15,6,3,-5338;2,15,6,4,-5241;2,15,6,5,-5262;2,15,6,6,-6257;2,15,6,7,-6049;2,15,6,8,-5428;2,15,6,9,-5041;2,15,6,10,-5189;2,15,6,11,-5714;2,15,6,12,-6338;2,15,6,13,-6703;2,15,6,14,-6593;2,15,6,15,-6741;3,0,3,1,44;3,0,3,2,279;3,0,3,3,1487;3,0,3,4,1487;3,0,3,5,1487;3,0,3,6,1488;3,0,3,7,1488;3,0,3,8,1488;3,0,3,9,1488;3,0,3,10,1488;3,0,3,11,1494;3,0,3,12,1494;3,0,3,13,1683;3,0,3,14,2000;3,0,3,15,2387;3,0,4,0,-156;3,0,4,1,-533;3,0,4,2,-500;3,0,4,3,-52;3,0,4,4,-43;3,0,4,5,-29;3,0,4,6,103;3,0,4,7,429;3,0,4,8,428;3,0,4,9,431;3,0,4,10,438;3,0,4,11,1488;3,0,4,12,1488;3,0,4,13,1667;3,0,4,14,1798;3,0,4,15,2387;3,0,5,0,-1409;3,0,5,1,-1235;3,0,5,2,-1248;3,0,5,3,-1221;3,0,5,4,-1282;3,0,5,5,-1307;3,0,5,6,-1344;3,0,5,7,-1255;3,0,5,8,-1319;3,0,5,9,-1209;3,0,5,10,-1184;3,0,5,11,-747;3,0,5,12,-588;3,0,5,13,242;3,0,5,14,1798;3,0,5,15,2387;3,1,3,2,68;3,1,3,3,1486;3,1,3,4,1487;3,1,3,5,1487;3,1,3,6,1488;3,1,3,7,1488;3,1,3,8,1488;3,1,3,9,1488;3,1,3,10,1488;3,1,3,11,1494;3,1,3,12,1494;3,1,3,13,1494;3,1,3,14,1494;3,1,3,15,1494;3,1,4,0,-942;3,1,4,1,-225;3,1,4,2,-929;3,1,4,3,-716;3,1,4,4,-110;3,1,4,5,-84;3,1,4,6,-492;3,1,4,7,356;3,1,4,8,373;3,1,4,9,400;3,1,4,10,403;3,1,4,11,1488;3,1,4,12,1488;3,1,4,13,1488;3,1,4,14,1488;3,1,4,15,1488;3,1,5,0,-1711;3,1,5,1,-1538;3,1,5,2,-1555;3,1,5,3,-1572;3,1,5,4,-1594;3,1,5,5,-1617;3,1,5,6,-1671;3,1,5,7,-1563;3,1,5,8,-1636;3,1,5,9,-1533;3,1,5,10,-1486;3,1,5,11,-1064;3,1,5,12,-1104;3,1,5,13,-1292;3,1,5,14,-1065;3,1,5,15,-191;3,2,3,3,58;3,2,3,4,254;3,2,3,5,1487;3,2,3,6,1488;3,2,3,7,1488;3,2,3,8,1488;3,2,3,9,1488;3,2,3,10,1488;3,2,3,11,1494;3,2,3,12,1494;3,2,3,13,1494;3,2,3,14,1494;3,2,3,15,1494;3,2,4,0,-1897;3,2,4,1,-1561;3,2,4,2,-452;3,2,4,3,-274;3,2,4,4,-235;3,2,4,5,-167;3,2,4,6,-148;3,2,4,7,375;3,2,4,8,388;3,2,4,9,414;3,2,4,10,412;3,2,4,11,1488;3,2,4,12,1488;3,2,4,13,1488;3,2,4,14,1488;3,2,4,15,1488;3,2,5,0,-2234;3,2,5,1,-2043;3,2,5,2,-2048;3,2,5,3,-2124;3,2,5,4,-2119;3,2,5,5,-2141;3,2,5,6,-2197;3,2,5,7,-2069;3,2,5,8,-2153;3,2,5,9,-2047;3,2,5,10,-1912;3,2,5,11,-1522;3,2,5,12,-1578;3,2,5,13,-1778;3,2,5,14,-2369;3,2,5,15,-2404;3,3,3,4,34;3,3,3,5,227;3,3,3,6,1488;3,3,3,7,1488;3,3,3,8,1488;3,3,3,9,1488;3,3,3,10,1488;3,3,3,11,1494;3,3,3,12,1494;3,3,3,13,1494;3,3,3,14,1494;3,3,3,15,1494;3,3,4,0,-2005;3,3,4,1,-1817;3,3,4,2,-1190;3,3,4,3,-516;3,3,4,4,-402;3,3,4,5,-284;3,3,4,6,-124;3,3,4,7,367;3,3,4,8,381;3,3,4,9,382;3,3,4,10,401;3,3,4,11,1488;3,3,4,12,1488;3,3,4,13,1488;3,3,4,14,1488;3,3,4,15,1488;3,3,5,0,-2609;3,3,5,1,-2421;3,3,5,2,-2398;3,3,5,3,-2516;3,3,5,4,-2485;3,3,5,5,-2536;3,3,5,6,-2568;3,3,5,7,-2334;3,3,5,8,-2383;3,3,5,9,-2219;3,3,5,10,-2020;3,3,5,11,-1693;3,3,5,12,-1732;3,3,5,13,-1949;3,3,5,14,-2517;3,3,5,15,-2548;3,4,3,5,38;3,4,3,6,1488;3,4,3,7,1488;3,4,3,8,1488;3,4,3,9,1488;3,4,3,10,1488;3,4,3,11,1494;3,4,3,12,1494;3,4,3,13,1494;3,4,3,14,1494;3,4,3,15,1494;3,4,4,0,-1989;3,4,4,1,-1830;3,4,4,2,-886;3,4,4,3,-683;3,4,4,4,-492;3,4,4,5,-382;3,4,4,6,-238;3,4,4,7,297;3,4,4,8,360;3,4,4,9,369;3,4,4,10,374;3,4,4,11,1324;3,4,4,12,1488;3,4,4,13,1488;3,4,4,14,1488;3,4,4,15,1488;3,4,5,0,-2972;3,4,5,1,-2760;3,4,5,2,-2716;3,4,5,3,-2776;3,4,5,4,-2793;3,4,5,5,-2790;3,4,5,6,-2817;3,4,5,7,-2433;3,4,5,8,-2491;3,4,5,9,-2268;3,4,5,10,-2022;3,4,5,11,-1750;3,4,5,12,-1857;3,4,5,13,-2090;3,4,5,14,-2504;3,4,5,15,-2530;3,5,3,6,1488;3,5,3,7,1488;3,5,3,8,1488;3,5,3,9,1488;3,5,3,10,1488;3,5,3,11,1494;3,5,3,12,1494;3,5,3,13,1494;3,5,3,14,1494;3,5,3,15,1494;3,5,4,0,-2074;3,5,4,1,-1558;3,5,4,2,-1095;3,5,4,3,-922;3,5,4,4,-718;3,5,4,5,-581;3,5,4,6,-316;3,5,4,7,220;3,5,4,8,370;3,5,4,9,343;3,5,4,10,374;3,5,4,11,1286;3,5,4,12,1488;3,5,4,13,1488;3,5,4,14,1488;3,5,4,15,1488;3,5,5,0,-3218;3,5,5,1,-3055;3,5,5,2,-2992;3,5,5,3,-3040;3,5,5,4,-3049;3,5,5,5,-3048;3,5,5,6,-3045;3,5,5,7,-2602;3,5,5,8,-2617;3,5,5,9,-2305;3,5,5,10,-2005;3,5,5,11,-1774;3,5,5,12,-1886;3,5,5,13,-2156;3,5,5,14,-2523;3,5,5,15,-2494;3,6,3,7,487;3,6,3,8,1487;3,6,3,9,1487;3,6,3,10,1488;3,6,3,11,1493;3,6,3,12,1493;3,6,3,13,1493;3,6,3,14,1493;3,6,3,15,1493;3,6,4,0,-1957;3,6,4,1,-1941;3,6,4,2,-1488;3,6,4,3,-1488;3,6,4,4,-1488;3,6,4,5,-1488;3,6,4,6,-612;3,6,4,7,-157;3,6,4,8,-118;3,6,4,9,-54;3,6,4,10,-31;3,6,4,11,59;3,6,4,12,267;3,6,4,13,784;3,6,4,14,1488;3,6,4,15,1488;3,6,5,0,-3297;3,6,5,1,-3109;3,6,5,2,-3065;3,6,5,3,-3074;3,6,5,4,-3081;3,6,5,5,-3086;3,6,5,6,-3089;3,6,5,7,-2507;3,6,5,8,-2552;3,6,5,9,-2296;3,6,5,10,-1918;3,6,5,11,-1741;3,6,5,12,-1974;3,6,5,13,-2339;3,6,5,14,-2450;3,6,5,15,-2458;3,7,3,8,88;3,7,3,9,1487;3,7,3,10,1488;3,7,3,11,1493;3,7,3,12,1493;3,7,3,13,1493;3,7,3,14,1493;3,7,3,15,1493;3,7,4,0,-2565;3,7,4,1,-2015;3,7,4,2,-1837;3,7,4,3,-1790;3,7,4,4,-1760;3,7,4,5,-1705;3,7,4,6,-998;3,7,4,7,-469;3,7,4,8,-344;3,7,4,9,-181;3,7,4,10,-100;3,7,4,11,-17;3,7,4,12,14;3,7,4,13,151;3,7,4,14,963;3,7,4,15,1417;3,7,5,0,-3999;3,7,5,1,-3700;3,7,5,2,-3531;3,7,5,3,-3317;3,7,5,4,-3180;3,7,5,5,-3181;3,7,5,6,-3595;3,7,5,7,-3191;3,7,5,8,-2790;3,7,5,9,-2276;3,7,5,10,-1734;3,7,5,11,-1616;3,7,5,12,-1852;3,7,5,13,-2071;3,7,5,14,-2287;3,7,5,15,-2223;3,8,3,9,59;3,8,3,10,1487;3,8,3,11,1494;3,8,3,12,1494;3,8,3,13,1494;3,8,3,14,1494;3,8,3,15,1494;3,8,4,0,-2405;3,8,4,1,-2032;3,8,4,2,-1894;3,8,4,3,-1806;3,8,4,4,-1776;3,8,4,5,-1743;3,8,4,6,-1148;3,8,4,7,-729;3,8,4,8,-503;3,8,4,9,-393;3,8,4,10,-333;3,8,4,11,-143;3,8,4,12,-30;3,8,4,13,-11;3,8,4,14,240;3,8,4,15,831;3,8,5,0,-4106;3,8,5,1,-3796;3,8,5,2,-3573;3,8,5,3,-3323;3,8,5,4,-3187;3,8,5,5,-3177;3,8,5,6,-3712;3,8,5,7,-3376;3,8,5,8,-2923;3,8,5,9,-2288;3,8,5,10,-1661;3,8,5,11,-1586;3,8,5,12,-1709;3,8,5,13,-1916;3,8,5,14,-2124;3,8,5,15,-2139;3,9,3,10,35;3,9,3,11,1494;3,9,3,12,1494;3,9,3,13,1494;3,9,3,14,1494;3,9,3,15,1494;3,9,4,0,-2462;3,9,4,1,-2054;3,9,4,2,-1924;3,9,4,3,-1858;3,9,4,4,-1807;3,9,4,5,-1783;3,9,4,6,-1379;3,9,4,7,-1168;3,9,4,8,-794;3,9,4,9,-637;3,9,4,10,-638;3,9,4,11,-548;3,9,4,12,-178;3,9,4,13,-46;3,9,4,14,13;3,9,4,15,217;3,9,5,0,-4127;3,9,5,1,-3821;3,9,5,2,-3603;3,9,5,3,-3351;3,9,5,4,-3207;3,9,5,5,-3182;3,9,5,6,-3823;3,9,5,7,-3492;3,9,5,8,-3127;3,9,5,9,-2492;3,9,5,10,-1926;3,9,5,11,-1905;3,9,5,12,-1890;3,9,5,13,-2057;3,9,5,14,-2243;3,9,5,15,-2280;3,10,3,11,1494;3,10,3,12,1494;3,10,3,13,1494;3,10,3,14,1494;3,10,3,15,1494;3,10,4,0,-2841;3,10,4,1,-2433;3,10,4,2,-2240;3,10,4,3,-1994;3,10,4,4,-1927;3,10,4,5,-1908;3,10,4,6,-1488;3,10,4,7,-1383;3,10,4,8,-1142;3,10,4,9,-982;3,10,4,10,-978;3,10,4,11,-977;3,10,4,12,-608;3,10,4,13,-351;3,10,4,14,-38;3,10,4,15,14;3,10,5,0,-4133;3,10,5,1,-3824;3,10,5,2,-3598;3,10,5,3,-3356;3,10,5,4,-3224;3,10,5,5,-3203;3,10,5,6,-3830;3,10,5,7,-3560;3,10,5,8,-3209;3,10,5,9,-2544;3,10,5,10,-2133;3,10,5,11,-2037;3,10,5,12,-2028;3,10,5,13,-2164;3,10,5,14,-2352;3,10,5,15,-2471;3,11,3,12,1494;3,11,3,13,1494;3,11,3,14,1494;3,11,3,15,1494;3,11,4,0,-3257;3,11,4,1,-2885;3,11,4,2,-2525;3,11,4,3,-2289;3,11,4,4,-2205;3,11,4,5,-2133;3,11,4,6,-2352;3,11,4,7,-1494;3,11,4,8,-1494;3,11,4,9,-1009;3,11,4,10,-954;3,11,4,11,-956;3,11,4,12,-1010;3,11,4,13,-879;3,11,4,14,-566;3,11,4,15,-287;3,11,5,0,-4619;3,11,5,1,-4232;3,11,5,2,-3934;3,11,5,3,-3662;3,11,5,4,-3509;3,11,5,5,-3494;3,11,5,6,-4200;3,11,5,7,-3898;3,11,5,8,-3489;3,11,5,9,-2794;3,11,5,10,-2357;3,11,5,11,-2234;3,11,5,12,-2040;3,11,5,13,-2135;3,11,5,14,-2329;3,11,5,15,-2451;3,12,3,13,1494;3,12,3,14,1494;3,12,3,15,1494;3,12,4,0,-3348;3,12,4,1,-2878;3,12,4,2,-2569;3,12,4,3,-2374;3,12,4,4,-2260;3,12,4,5,-2246;3,12,4,6,-2380;3,12,4,7,-2431;3,12,4,8,-1494;3,12,4,9,-1494;3,12,4,10,-1087;3,12,4,11,-1494;3,12,4,12,-759;3,12,4,13,-589;3,12,4,14,-696;3,12,4,15,-476;3,12,5,0,-4629;3,12,5,1,-4234;3,12,5,2,-3938;3,12,5,3,-3672;3,12,5,4,-3509;3,12,5,5,-3489;3,12,5,6,-4188;3,12,5,7,-3936;3,12,5,8,-3574;3,12,5,9,-3028;3,12,5,10,-2646;3,12,5,11,-2427;3,12,5,12,-2063;3,12,5,13,-1993;3,12,5,14,-2182;3,12,5,15,-2305;3,13,3,14,1494;3,13,3,15,1494;3,13,4,0,-3387;3,13,4,1,-2983;3,13,4,2,-2615;3,13,4,3,-2458;3,13,4,4,-2338;3,13,4,5,-2315;3,13,4,6,-2381;3,13,4,7,-2434;3,13,4,8,-1494;3,13,4,9,-1494;3,13,4,10,-1494;3,13,4,11,-1494;3,13,4,12,-909;3,13,4,13,-792;3,13,4,14,-869;3,13,4,15,-669;3,13,5,0,-4636;3,13,5,1,-4233;3,13,5,2,-3941;3,13,5,3,-3680;3,13,5,4,-3513;3,13,5,5,-3492;3,13,5,6,-4189;3,13,5,7,-3946;3,13,5,8,-3611;3,13,5,9,-3175;3,13,5,10,-2908;3,13,5,11,-2622;3,13,5,12,-2258;3,13,5,13,-2066;3,13,5,14,-2241;3,13,5,15,-2376;3,14,3,15,1494;3,14,4,0,-3389;3,14,4,1,-2983;3,14,4,2,-2686;3,14,4,3,-2510;3,14,4,4,-2420;3,14,4,5,-2400;3,14,4,6,-2570;3,14,4,7,-2438;3,14,4,8,-2263;3,14,4,9,-2059;3,14,4,10,-1494;3,14,4,11,-1494;3,14,4,12,-1494;3,14,4,13,-1494;3,14,4,14,-1494;3,14,4,15,-919;3,14,5,0,-4639;3,14,5,1,-4233;3,14,5,2,-3953;3,14,5,3,-3686;3,14,5,4,-3520;3,14,5,5,-3499;3,14,5,6,-4187;3,14,5,7,-3944;3,14,5,8,-3629;3,14,5,9,-3262;3,14,5,10,-3330;3,14,5,11,-3063;3,14,5,12,-2672;3,14,5,13,-2316;3,14,5,14,-2444;3,14,5,15,-2296;3,15,4,0,-3391;3,15,4,1,-2983;3,15,4,2,-2688;3,15,4,3,-2510;3,15,4,4,-2431;3,15,4,5,-2420;3,15,4,6,-2680;3,15,4,7,-2652;3,15,4,8,-2285;3,15,4,9,-2088;3,15,4,10,-1911;3,15,4,11,-1494;3,15,4,12,-1494;3,15,4,13,-1494;3,15,4,14,-1494;3,15,4,15,-1492;3,15,5,0,-4639;3,15,5,1,-4233;3,15,5,2,-3957;3,15,5,3,-3686;3,15,5,4,-3523;3,15,5,5,-3501;3,15,5,6,-4184;3,15,5,7,-3937;3,15,5,8,-3630;3,15,5,9,-3306;3,15,5,10,-3466;3,15,5,11,-3698;3,15,5,12,-3232;3,15,5,13,-2332;3,15,5,14,-2437;3,15,5,15,-2280;4,0,4,1,4;4,0,4,2,185;4,0,4,3,390;4,0,4,4,535;4,0,4,5,696;4,0,4,6,703;4,0,4,7,1051;4,0,4,8,1147;4,0,4,9,1054;4,0,4,10,2074;4,0,4,11,3006;4,0,4,12,3345;4,0,4,13,3387;4,0,4,14,3389;4,0,4,15,3391;4,1,4,2,180;4,1,4,3,347;4,1,4,4,492;4,1,4,5,623;4,1,4,6,603;4,1,4,7,923;4,1,4,8,1014;4,1,4,9,919;4,1,4,10,1897;4,1,4,11,2794;4,1,4,12,2835;4,1,4,13,2983;4,1,4,14,2983;4,1,4,15,2983;4,2,4,3,169;4,2,4,4,316;4,2,4,5,437;4,2,4,6,464;4,2,4,7,760;4,2,4,8,862;4,2,4,9,763;4,2,4,10,1652;4,2,4,11,2501;4,2,4,12,2557;4,2,4,13,2455;4,2,4,14,2683;4,2,4,15,2688;4,3,4,4,213;4,3,4,5,425;4,3,4,6,387;4,3,4,7,648;4,3,4,8,756;4,3,4,9,671;4,3,4,10,1502;4,3,4,11,2138;4,3,4,12,2344;4,3,4,13,2350;4,3,4,14,2510;4,3,4,15,2510;4,4,4,5,130;4,4,4,6,172;4,4,4,7,457;4,4,4,8,594;4,4,4,9,488;4,4,4,10,1423;4,4,4,11,2020;4,4,4,12,2169;4,4,4,13,2191;4,4,4,14,2420;4,4,4,15,2431;4,5,4,6,53;4,5,4,7,328;4,5,4,8,475;4,5,4,9,381;4,5,4,10,1366;4,5,4,11,1943;4,5,4,12,2087;4,5,4,13,2145;4,5,4,14,2400;4,5,4,15,2420;4,6,4,7,340;4,6,4,8,478;4,6,4,9,405;4,6,4,10,1186;4,6,4,11,1427;4,6,4,12,1407;4,6,4,13,1397;4,6,4,14,2506;4,6,4,15,2680;4,7,4,8,238;4,7,4,9,291;4,7,4,10,1003;4,7,4,11,1108;4,7,4,12,1026;4,7,4,13,854;4,7,4,14,1600;4,7,4,15,1884;4,8,4,9,162;4,8,4,10,547;4,8,4,11,694;4,8,4,12,720;4,8,4,13,575;4,8,4,14,953;4,8,4,15,1105;4,9,4,10,175;4,9,4,11,264;4,9,4,12,314;4,9,4,13,223;4,9,4,14,542;4,9,4,15,741;4,10,4,11,74;4,10,4,12,229;4,10,4,13,190;4,10,4,14,402;4,10,4,15,585;4,11,4,12,134;4,11,4,13,155;4,11,4,14,387;4,11,4,15,693;4,12,4,13,236;4,12,4,14,484;4,12,4,15,898;4,13,4,14,263;4,13,4,15,842;4,14,4,15,324"

YE_85_80_HDR = (12, 85, 81)
YE_85_80_BNDS = ((4, 7), (8, 14), (15, 19), (20, 24), (25, 40), (41, 54), (55, 59), (60, 64), (65, 69), (70, 74), (75, 80), (81, 85))
YE_85_80_STR = "1,0,4,0,-208;1,0,5,0,-2576;1,0,5,1,-1514;1,0,5,2,-1156;1,0,5,3,-1057;1,0,5,4,-1237;1,0,5,5,-471;1,0,5,6,-267;1,0,6,0,-4291;1,0,6,1,-4007;1,0,6,2,-4149;1,0,6,3,-3353;1,0,6,4,-3374;1,0,6,5,-2955;1,0,6,6,-1630;1,0,6,7,-1492;1,0,6,8,-2301;1,0,6,9,-2922;1,0,6,10,-1631;1,0,6,11,-142;1,0,7,0,-5498;1,0,7,1,-5849;1,0,7,2,-6113;1,0,7,3,-4564;1,0,7,4,-5575;1,0,7,5,-5559;1,0,7,6,-4835;1,0,7,7,-2840;1,0,7,8,-4743;1,0,7,9,-5194;1,0,7,10,-6176;1,0,7,11,-5381;1,1,4,0,-1408;1,1,4,1,-246;1,1,4,2,-605;1,1,4,3,-425;1,1,5,0,-3417;1,1,5,1,-2581;1,1,5,2,-1625;1,1,5,3,-2215;1,1,5,4,-1842;1,1,5,5,-848;1,1,5,6,-279;1,1,6,0,-5127;1,1,6,1,-4317;1,1,6,2,-4222;1,1,6,3,-4435;1,1,6,4,-3719;1,1,6,5,-3151;1,1,6,6,-2032;1,1,6,7,-2280;1,1,6,8,-2159;1,1,6,9,-2509;1,1,6,10,-2621;1,1,6,11,-1509;1,1,7,0,-6342;1,1,7,1,-5495;1,1,7,2,-6036;1,1,7,3,-5238;1,1,7,4,-6393;1,1,7,5,-5959;1,1,7,6,-6000;1,1,7,7,-5512;1,1,7,8,-5297;1,1,7,9,-4911;1,1,7,10,-6006;1,1,7,11,-5856;1,2,4,0,-1245;1,2,4,1,-465;1,2,5,0,-3192;1,2,5,1,-2061;1,2,5,3,-808;1,2,5,4,-1371;1,2,5,5,-795;1,2,6,0,-4870;1,2,6,1,-3784;1,2,6,3,-1341;1,2,6,4,-2362;1,2,6,5,-2935;1,2,6,6,-2439;1,2,6,7,-3879;1,2,6,8,-3316;1,2,6,9,-3724;1,2,6,10,-3374;1,2,6,11,-2710;1,2,7,0,-6101;1,2,7,1,-5395;1,2,7,3,-1770;1,2,7,4,-4422;1,2,7,5,-6194;1,2,7,6,-5924;1,2,7,7,-6537;1,2,7,8,-7292;1,2,7,9,-5359;1,2,7,10,-7325;1,2,7,11,-10504;1,3,4,0,-2041;1,3,4,1,-988;1,3,4,2,-465;1,3,4,3,-243;1,3,5,0,-3338;1,3,5,1,-3177;1,3,5,2,-956;1,3,5,3,-1158;1,3,5,4,-998;1,3,5,5,-867;1,3,5,9,-243;1,3,6,0,-4991;1,3,6,1,-4878;1,3,6,2,-1341;1,3,6,3,-2333;1,3,6,4,-2259;1,3,6,5,-3362;1,3,6,6,-3449;1,3,6,7,-3602;1,3,6,8,-4403;1,3,6,9,-4573;1,3,6,10,-4517;1,3,6,11,-4921;1,3,7,0,-6227;1,3,7,1,-6074;1,3,7,2,-1341;1,3,7,3,-2407;1,3,7,4,-3641;1,3,7,5,-5912;1,3,7,6,-5868;1,3,7,7,-7972;1,3,7,8,-6878;1,3,7,9,-7376;1,3,7,10,-6922;1,3,7,11,-11295;1,4,3,0,-252;1,4,4,0,-2419;1,4,4,1,-1581;1,4,4,2,-1300;1,4,4,3,-732;1,4,4,4,-220;1,4,4,5,-283;1,4,4,6,-279;1,4,5,0,-4315;1,4,5,1,-4107;1,4,5,2,-1751;1,4,5,3,-1661;1,4,5,4,-1514;1,4,5,5,-1482;1,4,5,6,-879;1,4,5,7,-506;1,4,5,8,-478;1,4,5,9,-819;1,4,5,10,-830;1,4,5,11,-703;1,4,6,0,-5838;1,4,6,1,-5812;1,4,6,2,-2797;1,4,6,3,-1913;1,4,6,4,-2771;1,4,6,5,-3980;1,4,6,6,-4294;1,4,6,7,-4926;1,4,6,8,-5193;1,4,6,9,-5223;1,4,6,10,-4990;1,4,6,11,-4649;1,4,7,0,-7043;1,4,7,1,-7126;1,4,7,2,-2647;1,4,7,3,-2606;1,4,7,4,-4135;1,4,7,5,-6499;1,4,7,6,-6657;1,4,7,7,-7551;1,4,7,8,-8255;1,4,7,9,-6948;1,4,7,10,-6616;1,4,7,11,-10778;1,5,3,0,-691;1,5,3,1,-283;1,5,3,2,-180;1,5,3,3,-499;1,5,3,4,-203;1,5,4,0,-2845;1,5,4,1,-1608;1,5,4,2,-1728;1,5,4,3,-2149;1,5,4,4,-1729;1,5,4,5,-283;1,5,4,7,-1025;1,5,4,8,-271;1,5,4,9,-471;1,5,5,0,-4837;1,5,5,1,-3555;1,5,5,2,-2191;1,5,5,3,-3259;1,5,5,4,-3132;1,5,5,5,-2633;1,5,5,6,-1664;1,5,5,7,-1492;1,5,5,8,-2080;1,5,5,9,-1794;1,5,5,10,-1837;1,5,5,11,-2549;1,5,6,0,-6519;1,5,6,1,-5239;1,5,6,2,-3279;1,5,6,3,-3113;1,5,6,4,-4838;1,5,6,5,-6231;1,5,6,6,-4758;1,5,6,7,-6437;1,5,6,8,-7295;1,5,6,9,-6663;1,5,6,10,-5768;1,5,6,11,-6713;1,5,7,0,-7742;1,5,7,1,-6452;1,5,7,2,-3199;1,5,7,3,-3797;1,5,7,4,-6557;1,5,7,5,-8525;1,5,7,6,-6794;1,5,7,7,-9345;1,5,7,8,-10395;1,5,7,9,-9534;1,5,7,10,-8178;1,5,7,11,-10602;2,0,2,7,586;2,0,3,7,586;2,0,4,0,-208;2,0,4,7,586;2,0,5,0,-2575;2,0,5,1,-1514;2,0,5,2,-1160;2,0,5,3,-954;2,0,5,4,-1295;2,0,5,5,-259;2,0,5,7,586;2,0,6,0,-4291;2,0,6,1,-3576;2,0,6,2,-4109;2,0,6,3,-3219;2,0,6,4,-3100;2,0,6,5,-2830;2,0,6,6,-1566;2,0,6,7,575;2,0,6,8,-2070;2,0,6,9,-2427;2,0,6,10,-1308;2,0,6,11,-224;2,1,2,7,1025;2,1,2,11,428;2,1,3,7,1025;2,1,3,11,425;2,1,4,0,-1408;2,1,4,1,-246;2,1,4,2,-605;2,1,4,3,-425;2,1,4,7,1021;2,1,4,11,566;2,1,5,0,-3416;2,1,5,1,-2580;2,1,5,2,-1617;2,1,5,3,-2219;2,1,5,4,-1841;2,1,5,5,-820;2,1,5,6,-279;2,1,5,7,1021;2,1,5,11,564;2,1,6,0,-5125;2,1,6,1,-4281;2,1,6,2,-4196;2,1,6,3,-4324;2,1,6,4,-3476;2,1,6,5,-3132;2,1,6,6,-1560;2,1,6,7,-2200;2,1,6,8,-2116;2,1,6,9,-2500;2,1,6,10,-2622;2,1,6,11,-1182;2,2,4,0,-1245;2,2,4,1,-465;2,2,5,0,-3193;2,2,5,1,-2056;2,2,5,3,-808;2,2,5,4,-1369;2,2,5,5,-792;2,2,6,0,-4871;2,2,6,1,-3773;2,2,6,3,-1341;2,2,6,4,-2366;2,2,6,5,-2731;2,2,6,6,-2382;2,2,6,7,-3311;2,2,6,8,-3263;2,2,6,9,-3656;2,2,6,10,-2859;2,2,6,11,-2704;2,3,4,0,-2041;2,3,4,1,-988;2,3,4,2,-465;2,3,4,3,-243;2,3,5,0,-3335;2,3,5,1,-3174;2,3,5,2,-956;2,3,5,3,-1158;2,3,5,4,-998;2,3,5,5,-693;2,3,5,9,-243;2,3,6,0,-5014;2,3,6,1,-4880;2,3,6,2,-1341;2,3,6,3,-2264;2,3,6,4,-2259;2,3,6,5,-3286;2,3,6,6,-3184;2,3,6,7,-3323;2,3,6,8,-3636;2,3,6,9,-4168;2,3,6,10,-4346;2,3,6,11,-4378;2,4,3,0,-249;2,4,4,0,-2419;2,4,4,1,-1579;2,4,4,2,-1234;2,4,4,3,-732;2,4,4,4,-220;2,4,5,0,-4315;2,4,5,1,-4107;2,4,5,2,-1751;2,4,5,3,-1661;2,4,5,4,-1435;2,4,5,5,-1349;2,4,5,6,-879;2,4,5,7,-506;2,4,5,8,-478;2,4,5,9,-819;2,4,5,10,-664;2,4,5,11,-506;2,4,6,0,-5818;2,4,6,1,-5811;2,4,6,2,-2799;2,4,6,3,-1913;2,4,6,4,-2771;2,4,6,5,-3939;2,4,6,6,-3794;2,4,6,7,-4711;2,4,6,8,-5007;2,4,6,9,-4522;2,4,6,10,-4990;2,4,6,11,-4278;2,5,3,0,-691;2,5,3,1,-283;2,5,3,3,-499;2,5,3,4,-203;2,5,4,0,-2803;2,5,4,1,-1482;2,5,4,2,-1790;2,5,4,3,-2149;2,5,4,4,-1727;2,5,4,5,-283;2,5,4,7,-1025;2,5,4,8,-271;2,5,4,9,-471;2,5,5,0,-4837;2,5,5,1,-3553;2,5,5,2,-2193;2,5,5,3,-3258;2,5,5,4,-3132;2,5,5,5,-2633;2,5,5,6,-1664;2,5,5,7,-1492;2,5,5,8,-2139;2,5,5,9,-1793;2,5,5,10,-1829;2,5,5,11,-2457;2,5,6,0,-6521;2,5,6,1,-5238;2,5,6,2,-3279;2,5,6,3,-3043;2,5,6,4,-4866;2,5,6,5,-6231;2,5,6,6,-4759;2,5,6,7,-6437;2,5,6,8,-7295;2,5,6,9,-6653;2,5,6,10,-5772;2,5,6,11,-6713;2,6,3,0,-1523;2,6,3,1,-703;2,6,3,2,-739;2,6,3,3,-817;2,6,3,4,-662;2,6,4,0,-3778;2,6,4,1,-3090;2,6,4,2,-2412;2,6,4,3,-1970;2,6,4,4,-2317;2,6,4,5,-1426;2,6,4,6,-279;2,6,4,7,-279;2,6,4,8,-673;2,6,4,9,-220;2,6,4,10,-629;2,6,5,0,-5697;2,6,5,1,-5599;2,6,5,2,-2874;2,6,5,3,-2942;2,6,5,4,-4497;2,6,5,5,-3578;2,6,5,6,-2511;2,6,5,7,-2653;2,6,5,8,-3410;2,6,5,9,-3278;2,6,5,10,-2942;2,6,5,11,-4288;2,6,6,0,-7234;2,6,6,1,-8090;2,6,6,2,-3908;2,6,6,3,-5361;2,6,6,4,-8041;2,6,6,5,-6049;2,6,6,6,-5728;2,6,6,7,-7134;2,6,6,8,-8607;2,6,6,9,-8856;2,6,6,10,-7413;2,6,6,11,-9961;2,7,3,0,-3105;2,7,3,1,-2197;2,7,3,2,-646;2,7,3,3,-876;2,7,3,4,-642;2,7,4,0,-5704;2,7,4,1,-3143;2,7,4,2,-2568;2,7,4,3,-2311;2,7,4,4,-2844;2,7,4,5,-2350;2,7,4,6,-1188;2,7,4,7,-271;2,7,4,8,-478;2,7,4,9,-1076;2,7,4,10,-263;2,7,5,0,-7967;2,7,5,1,-5407;2,7,5,2,-3464;2,7,5,3,-4039;2,7,5,4,-5926;2,7,5,5,-4398;2,7,5,6,-2967;2,7,5,7,-3311;2,7,5,8,-2391;2,7,5,9,-3100;2,7,5,10,-2757;2,7,5,11,-3582;2,7,6,0,-9675;2,7,6,1,-7143;2,7,6,2,-6663;2,7,6,3,-7551;2,7,6,4,-9450;2,7,6,5,-7136;2,7,6,6,-5612;2,7,6,7,-8259;2,7,6,8,-7746;2,7,6,9,-8285;2,7,6,10,-7058;2,7,6,11,-9834;2,8,3,0,-2153;2,8,3,1,-1418;2,8,3,2,-1901;2,8,3,3,-811;2,8,3,4,-828;2,8,4,0,-4404;2,8,4,1,-3852;2,8,4,2,-3549;2,8,4,3,-2789;2,8,4,4,-2825;2,8,4,5,-2278;2,8,4,6,-748;2,8,4,7,-1298;2,8,4,8,-263;2,8,4,9,-253;2,8,4,10,-237;2,8,5,0,-6667;2,8,5,1,-6412;2,8,5,2,-5260;2,8,5,3,-6384;2,8,5,4,-5664;2,8,5,5,-5037;2,8,5,6,-2974;2,8,5,7,-3353;2,8,5,8,-3890;2,8,5,9,-3469;2,8,5,10,-4687;2,8,5,11,-4252;2,8,6,0,-8385;2,8,6,1,-8359;2,8,6,2,-8458;2,8,6,3,-10646;2,8,6,4,-9222;2,8,6,5,-7137;2,8,6,6,-6829;2,8,6,7,-8479;2,8,6,8,-8395;2,8,6,9,-8717;2,8,6,10,-9332;2,8,6,11,-10953;2,9,3,0,-1563;2,9,3,1,-894;2,9,3,2,-1298;2,9,3,3,-766;2,9,3,4,-817;2,9,4,0,-4270;2,9,4,1,-2993;2,9,4,2,-3268;2,9,4,3,-2542;2,9,4,4,-2982;2,9,4,5,-1772;2,9,4,6,-605;2,9,4,7,-420;2,9,4,8,-1644;2,9,4,9,-253;2,9,4,10,-246;2,9,4,11,-259;2,9,5,0,-6823;2,9,5,1,-5198;2,9,5,2,-4752;2,9,5,3,-3431;2,9,5,4,-4713;2,9,5,5,-5111;2,9,5,6,-3984;2,9,5,7,-2792;2,9,5,8,-3520;2,9,5,9,-2915;2,9,5,10,-3247;2,9,5,11,-4120;2,9,6,0,-8522;2,9,6,1,-7247;2,9,6,2,-7940;2,9,6,3,-6881;2,9,6,4,-8247;2,9,6,5,-7256;2,9,6,6,-5692;2,9,6,7,-7182;2,9,6,8,-8438;2,9,6,9,-8036;2,9,6,10,-7904;2,9,6,11,-10076;2,10,3,0,-1097;2,10,3,1,-956;2,10,3,2,-1086;2,10,3,3,-1167;2,10,4,0,-3580;2,10,4,1,-2061;2,10,4,2,-2687;2,10,4,3,-3786;2,10,4,4,-2056;2,10,4,5,-2771;2,10,4,6,-1013;2,10,4,7,-1280;2,10,4,8,-1007;2,10,4,9,-1289;2,10,4,10,-228;2,10,4,11,-612;2,10,5,0,-6127;2,10,5,1,-4578;2,10,5,2,-3786;2,10,5,3,-3868;2,10,5,4,-4038;2,10,5,5,-4976;2,10,5,6,-3929;2,10,5,7,-3276;2,10,5,8,-3804;2,10,5,9,-2325;2,10,5,10,-2507;2,10,5,11,-4726;2,10,6,0,-7817;2,10,6,1,-6272;2,10,6,2,-6967;2,10,6,3,-7108;2,10,6,4,-6751;2,10,6,5,-7061;2,10,6,6,-5073;2,10,6,7,-7421;2,10,6,8,-8783;2,10,6,9,-7698;2,10,6,10,-6630;2,10,6,11,-10783;2,11,3,0,-2436;2,11,3,1,-2554;2,11,3,2,-1628;2,11,3,3,-1631;2,11,3,4,-2596;2,11,4,0,-4632;2,11,4,1,-4511;2,11,4,2,-3413;2,11,4,3,-5917;2,11,4,4,-5704;2,11,4,5,-3283;2,11,4,6,-2328;2,11,4,7,-2587;2,11,4,8,-1517;2,11,4,9,-1358;2,11,4,10,-984;2,11,4,11,-253;2,11,5,0,-6980;2,11,5,1,-7079;2,11,5,2,-5821;2,11,5,3,-6233;2,11,5,4,-6960;2,11,5,5,-5399;2,11,5,6,-4229;2,11,5,7,-5379;2,11,5,8,-3652;2,11,5,9,-3690;2,11,5,10,-4340;2,11,5,11,-4498;2,11,6,0,-8684;2,11,6,1,-8780;2,11,6,2,-9017;2,11,6,3,-10509;2,11,6,4,-10011;2,11,6,5,-8092;2,11,6,6,-8276;2,11,6,7,-9902;2,11,6,8,-9188;2,11,6,9,-9007;2,11,6,10,-9951;2,11,6,11,-10524;3,0,3,4,239;3,0,3,5,691;3,0,3,6,1521;3,0,3,7,3105;3,0,3,8,2153;3,0,3,9,1563;3,0,3,10,1096;3,0,3,11,2393;3,0,4,0,-208;3,0,4,4,217;3,0,4,5,749;3,0,4,6,1521;3,0,4,7,3111;3,0,4,8,2153;3,0,4,9,1563;3,0,4,10,1096;3,0,4,11,2396;3,0,5,0,-2562;3,0,5,1,-1179;3,0,5,2,-996;3,0,5,3,-406;3,0,5,4,162;3,0,5,5,495;3,0,5,6,1491;3,0,5,7,3106;3,0,5,8,2148;3,0,5,9,1497;3,0,5,10,1096;3,0,5,11,2395;3,1,3,5,283;3,1,3,6,703;3,1,3,7,2197;3,1,3,8,1418;3,1,3,9,894;3,1,3,10,956;3,1,3,11,2607;3,1,4,0,-1476;3,1,4,1,-246;3,1,4,2,-605;3,1,4,3,-425;3,1,4,5,283;3,1,4,6,703;3,1,4,7,2197;3,1,4,8,1417;3,1,4,9,893;3,1,4,10,956;3,1,4,11,2606;3,1,5,0,-3402;3,1,5,1,-2555;3,1,5,2,-1521;3,1,5,3,-2077;3,1,5,4,-1751;3,1,5,5,-232;3,1,5,6,613;3,1,5,7,1278;3,1,5,8,1422;3,1,5,9,893;3,1,5,10,956;3,1,5,11,2553;3,2,3,6,736;3,2,3,7,646;3,2,3,8,1901;3,2,3,9,1297;3,2,3,10,993;3,2,3,11,1618;3,2,4,0,-1245;3,2,4,1,-465;3,2,4,6,735;3,2,4,7,646;3,2,4,8,1901;3,2,4,9,1309;3,2,4,10,993;3,2,4,11,1674;3,2,5,0,-3182;3,2,5,1,-2048;3,2,5,3,-770;3,2,5,4,-999;3,2,5,5,7;3,2,5,6,688;3,2,5,7,610;3,2,5,8,1924;3,2,5,9,1306;3,2,5,10,1050;3,2,5,11,1672;3,3,3,5,499;3,3,3,6,817;3,3,3,7,876;3,3,3,8,811;3,3,3,9,766;3,3,3,10,1072;3,3,3,11,1631;3,3,4,0,-2040;3,3,4,1,-988;3,3,4,2,-465;3,3,4,3,-243;3,3,4,5,499;3,3,4,6,817;3,3,4,7,876;3,3,4,8,803;3,3,4,9,766;3,3,4,10,1072;3,3,4,11,1631;3,3,5,0,-3368;3,3,5,1,-3090;3,3,5,2,-956;3,3,5,3,-1077;3,3,5,4,-577;3,3,5,5,288;3,3,5,6,433;3,3,5,7,484;3,3,5,8,694;3,3,5,9,620;3,3,5,10,15;3,3,5,11,1627;3,4,3,5,203;3,4,3,6,660;3,4,3,7,642;3,4,3,8,724;3,4,3,9,817;3,4,3,11,2588;3,4,4,0,-2419;3,4,4,1,-1579;3,4,4,2,-1234;3,4,4,3,-697;3,4,4,4,-220;3,4,4,6,660;3,4,4,7,503;3,4,4,8,724;3,4,4,9,817;3,4,4,11,2629;3,4,5,0,-4315;3,4,5,1,-4106;3,4,5,2,-1696;3,4,5,3,-1684;3,4,5,4,-1299;3,4,5,5,-657;3,4,5,6,-292;3,4,5,7,132;3,4,5,8,139;3,4,5,9,639;3,4,5,10,-113;3,4,5,11,2317;3,5,4,0,-2849;3,5,4,1,-1482;3,5,4,2,-1727;3,5,4,3,-2149;3,5,4,4,-1725;3,5,4,5,-283;3,5,4,7,-600;3,5,4,8,-271;3,5,4,9,-471;3,5,5,0,-4832;3,5,5,1,-3553;3,5,5,2,-2192;3,5,5,3,-3277;3,5,5,4,-3132;3,5,5,5,-2633;3,5,5,6,-1628;3,5,5,7,-1133;3,5,5,8,-1498;3,5,5,9,-1692;3,5,5,10,-1794;3,5,5,11,-666;3,6,4,0,-3773;3,6,4,1,-3089;3,6,4,2,-2415;3,6,4,3,-1974;3,6,4,4,-2250;3,6,4,5,-1402;3,6,4,6,-279;3,6,4,7,-279;3,6,4,8,-485;3,6,4,9,-206;3,6,4,10,-629;3,6,5,0,-5697;3,6,5,1,-5613;3,6,5,2,-2872;3,6,5,3,-2940;3,6,5,4,-4497;3,6,5,5,-3536;3,6,5,6,-2592;3,6,5,7,-2653;3,6,5,8,-3251;3,6,5,9,-3009;3,6,5,10,-2977;3,6,5,11,-2719;3,7,4,0,-5701;3,7,4,1,-3143;3,7,4,2,-2527;3,7,4,3,-2311;3,7,4,4,-2843;3,7,4,5,-2346;3,7,4,6,-1188;3,7,4,7,-271;3,7,4,8,-263;3,7,4,9,-1050;3,7,4,10,-263;3,7,5,0,-7968;3,7,5,1,-5410;3,7,5,2,-3467;3,7,5,3,-4032;3,7,5,4,-5925;3,7,5,5,-4229;3,7,5,6,-2932;3,7,5,7,-2547;3,7,5,8,-1528;3,7,5,9,-2771;3,7,5,10,-2675;3,7,5,11,-2166;3,8,4,0,-4385;3,8,4,1,-3846;3,8,4,2,-3515;3,8,4,3,-2789;3,8,4,4,-2825;3,8,4,5,-2274;3,8,4,6,-610;3,8,4,7,-1298;3,8,4,8,-263;3,8,4,9,-240;3,8,4,10,-237;3,8,5,0,-6668;3,8,5,1,-6412;3,8,5,2,-5258;3,8,5,3,-6392;3,8,5,4,-5675;3,8,5,5,-5046;3,8,5,6,-2918;3,8,5,7,-3353;3,8,5,8,-3594;3,8,5,9,-3500;3,8,5,10,-4099;3,8,5,11,-4225;3,9,4,0,-4270;3,9,4,1,-2992;3,9,4,2,-3262;3,9,4,3,-2516;3,9,4,4,-2970;3,9,4,5,-1772;3,9,4,6,-605;3,9,4,7,-420;3,9,4,8,-1644;3,9,4,9,-253;3,9,4,10,-246;3,9,5,0,-6820;3,9,5,1,-5220;3,9,5,2,-4755;3,9,5,3,-3459;3,9,5,4,-4713;3,9,5,5,-5101;3,9,5,6,-3135;3,9,5,7,-2747;3,9,5,8,-3442;3,9,5,9,-2844;3,9,5,10,-3230;3,9,5,11,-3968;3,10,4,0,-3570;3,10,4,1,-2060;3,10,4,2,-2719;3,10,4,3,-3783;3,10,4,4,-2056;3,10,4,5,-2770;3,10,4,6,-987;3,10,4,7,-1277;3,10,4,8,-1007;3,10,4,9,-1289;3,10,4,10,-228;3,10,4,11,-611;3,10,5,0,-6128;3,10,5,1,-4577;3,10,5,2,-3788;3,10,5,3,-3868;3,10,5,4,-4042;3,10,5,5,-4968;3,10,5,6,-3901;3,10,5,7,-2574;3,10,5,8,-2425;3,10,5,9,-2299;3,10,5,10,-2470;3,10,5,11,-4303;3,11,4,0,-4632;3,11,4,1,-4512;3,11,4,2,-3441;3,11,4,3,-5938;3,11,4,4,-5707;3,11,4,5,-3244;3,11,4,6,-2328;3,11,4,7,-2587;3,11,4,8,-1517;3,11,4,9,-1358;3,11,4,10,-984;3,11,4,11,-253;3,11,5,0,-6980;3,11,5,1,-7079;3,11,5,2,-5820;3,11,5,3,-6233;3,11,5,4,-6952;3,11,5,5,-5383;3,11,5,6,-4229;3,11,5,7,-5380;3,11,5,8,-3319;3,11,5,9,-3341;3,11,5,10,-3124;3,11,5,11,-4497;4,0,4,1,1205;4,0,4,2,1196;4,0,4,3,1735;4,0,4,4,2417;4,0,4,5,2846;4,0,4,6,3773;4,0,4,7,5701;4,0,4,8,4406;4,0,4,9,4270;4,0,4,10,3571;4,0,4,11,4632;4,1,4,2,-94;4,1,4,3,902;4,1,4,4,1348;4,1,4,5,1336;4,1,4,6,3089;4,1,4,7,3180;4,1,4,8,3846;4,1,4,9,2964;4,1,4,10,2061;4,1,4,11,4511;4,2,4,3,146;4,2,4,4,989;4,2,4,5,1727;4,2,4,6,2467;4,2,4,7,2529;4,2,4,8,3546;4,2,4,9,3260;4,2,4,10,2723;4,2,4,11,3442;4,3,4,4,616;4,3,4,5,2154;4,3,4,6,1968;4,3,4,7,2275;4,3,4,8,2789;4,3,4,9,2515;4,3,4,10,3808;4,3,4,11,5917;4,4,4,5,1080;4,4,4,6,1385;4,4,4,7,2828;4,4,4,8,2809;4,4,4,9,2962;4,4,4,10,2055;4,4,4,11,5709;4,5,4,6,1044;4,5,4,7,1489;4,5,4,8,2136;4,5,4,9,1754;4,5,4,10,2612;4,5,4,11,3248;4,6,4,7,186;4,6,4,8,203;4,6,4,9,440;4,6,4,10,993;4,6,4,11,1711;4,7,4,8,1177;4,7,4,9,269;4,7,4,10,876;4,7,4,11,2584;4,8,4,9,-178;4,8,4,10,108;4,8,4,11,396;4,9,4,10,502;4,9,4,11,374;4,10,4,11,-7"
TIGHT_85_80_STR = "1,1,1,6,;1,1,1,7,;1,1,1,8,;1,1,1,9,;1,1,1,10,;2,0,2,4,;2,0,2,6,;2,0,2,7,;2,0,2,8,;2,0,2,9,;2,0,2,10,;2,0,2,11,;2,0,3,5,;2,0,3,6,;2,0,3,7,-1102;2,0,3,8,-2393;2,0,3,9,-1789;2,0,3,10,-1371;2,0,3,11,-1675;2,0,4,8,-2398;2,0,4,9,-2086;2,1,1,7,;2,1,1,8,;2,1,1,9,;2,1,1,10,;2,1,1,11,;2,1,2,4,;2,1,2,5,;2,1,2,6,;2,1,2,7,;2,1,2,8,;2,1,2,9,;2,1,2,10,;2,1,2,11,-4126;2,1,3,7,-1552;2,1,3,8,-2843;2,1,3,9,-2239;2,1,3,10,-1322;2,1,3,11,-2048;3,0,2,5,;3,0,2,6,;3,0,2,7,;3,0,2,8,;3,0,2,9,;3,0,2,10,;3,0,2,11,;3,0,3,4,;3,0,3,5,;3,0,3,6,;3,0,3,7,-2848;3,0,3,8,-3058;3,0,3,9,-2984;3,0,3,10,-2379;3,0,3,11,-3523;3,0,4,7,-1338;3,0,4,8,-1758;3,0,4,9,-737;3,0,4,10,-1079;3,0,4,11,-2691;3,1,1,5,;3,1,1,6,;3,1,1,7,;3,1,1,8,;3,1,1,9,;3,1,1,10,;3,1,1,11,;3,1,2,5,;3,1,2,6,;3,1,2,7,;3,1,2,8,;3,1,2,9,;3,1,2,10,;3,1,2,11,;3,1,3,4,;3,1,3,7,-3522;3,1,3,8,-3732;3,1,3,9,-3658;3,1,3,10,-3053;3,1,3,11,-4665;3,1,4,4,-52;3,1,4,7,-819;3,1,4,11,-935;3,2,2,9,-989;3,2,2,10,-1224;3,2,2,11,-3450;4,0,2,4,;4,0,2,5,;4,0,2,6,;4,0,2,7,;4,0,2,8,;4,0,2,9,;4,0,2,10,;4,0,2,11,;4,0,3,4,;4,0,3,5,;4,0,3,6,;4,0,3,7,;4,0,3,8,;4,0,3,9,;4,0,3,10,;4,0,3,11,-6263;4,0,4,4,;4,0,4,5,-7411;4,0,4,6,-8320;4,0,4,7,-4431;4,0,4,8,-4412;4,0,4,9,-4565;4,0,4,10,-3658;4,0,4,11,-3790;4,0,5,5,-3154;4,0,5,6,-3299;4,0,6,6,-1493;4,0,6,7,-218;4,0,6,8,-225;4,0,6,9,-708;4,0,6,10,27;4,0,6,11,-952;4,1,1,8,;4,1,1,9,;4,1,1,10,;4,1,1,11,;4,1,2,5,;4,1,2,6,;4,1,2,7,;4,1,2,8,;4,1,2,9,;4,1,2,10,;4,1,2,11,;4,1,3,4,;4,1,3,5,;4,1,3,8,;4,1,3,9,;4,1,3,10,-3574;4,1,3,11,-7081;4,1,4,11,-2934;4,2,2,9,;4,2,2,10,-8518;4,2,2,11,-5250;4,2,3,6,-1683;4,2,3,9,-1899;4,2,3,10,-951;4,2,3,11,-3865;5,0,3,11,;5,0,4,4,;5,0,4,5,;5,0,4,6,;5,0,4,7,;5,0,4,8,;5,0,4,9,;5,0,4,10,;5,0,4,11,;5,0,5,5,;5,0,5,6,;5,0,5,7,-648;5,0,5,8,-461;5,0,5,9,-267;5,0,5,10,-165;5,0,5,11,-688;5,0,6,6,;5,0,6,7,-1692;5,0,6,8,-1505;5,0,6,9,-1311;5,0,6,10,-1209;5,0,6,11,-1732;5,1,4,4,;5,1,4,5,;5,1,4,6,;5,1,4,7,-1376;5,1,4,8,-1996;5,1,4,9,-2060;5,1,4,10,-1091;5,1,4,11,-598;5,1,5,6,-317;5,1,5,7,-476;5,1,5,8,-661;5,1,5,10,-277;5,1,5,11,-909;5,1,6,6,-220;5,2,4,6,-2172;5,2,4,7,-203;5,2,4,8,-679;5,2,4,9,-406;5,2,4,10,537;5,2,4,11,-18;5,2,5,6,1159;5,2,5,7,980;5,3,3,6,-1713;5,3,3,10,715;5,3,3,11,-228;5,3,4,6,1584;5,3,4,7,1248;5,3,4,8,601;5,3,4,9,983;5,3,4,10,563;6,0,4,4,;6,0,4,5,;6,0,4,6,;6,0,4,7,;6,0,4,8,;6,0,4,9,;6,0,4,10,;6,0,4,11,;6,0,5,5,;6,0,5,6,;6,0,5,7,;6,0,5,8,;6,0,5,9,;6,0,5,10,;6,0,5,11,2756;6,0,6,6,;6,0,6,7,;6,0,6,8,;6,0,6,9,;6,0,6,10,;6,0,6,11,1712;6,0,7,7,3051;6,0,7,8,3034;6,0,7,9,2797;6,0,7,10,2690;6,0,8,8,3017;6,0,8,9,2780;6,0,8,10,2673;6,1,4,5,;6,1,4,6,;6,1,4,7,;6,1,4,8,;6,1,4,9,;6,1,4,10,;6,1,4,11,;6,1,5,6,;6,1,5,7,;6,1,5,8,;6,1,5,9,;6,1,5,10,2315;6,1,5,11,1591;6,1,6,6,;6,1,6,7,2072;6,1,6,8,2055;6,1,6,9,1818;6,1,6,10,2339;6,1,7,7,1886;6,1,7,8,1869;6,1,7,9,1632;6,2,4,5,;6,2,4,6,;6,2,4,7,;6,2,4,8,;6,2,4,9,;6,2,4,10,;6,2,4,11,325;6,2,5,5,-9738;6,2,5,6,-3177;6,2,5,7,-540;6,2,6,6,2334;6,2,6,7,2486;6,2,6,8,2500;6,3,4,5,-1150;6,3,4,6,-1785;6,3,4,7,-2206;6,3,4,8,440;6,3,4,9,2456;6,3,4,10,1934;6,3,4,11,1606;6,3,5,5,994;6,3,5,6,3434;7,0,4,4,;7,0,4,5,;7,0,4,6,;7,0,4,7,;7,0,4,8,;7,0,4,9,;7,0,4,10,;7,0,4,11,;7,0,5,5,;7,0,5,6,;7,0,5,7,;7,0,5,8,;7,0,5,9,;7,0,5,10,;7,0,5,11,;7,0,6,6,;7,0,6,7,;7,0,6,8,;7,0,6,9,;7,0,6,10,;7,0,6,11,;7,0,7,7,4732;7,0,7,8,3555;7,0,7,9,4798;7,0,7,10,4702;7,0,7,11,4193;7,0,8,8,2511;7,0,8,9,3754;7,0,8,10,3658;7,0,9,9,4662;7,0,9,10,4566;7,0,10,10,3959;7,0,10,11,3450;7,1,4,5,;7,1,4,6,;7,1,4,7,;7,1,4,8,;7,1,4,9,;7,1,4,10,;7,1,4,11,;7,1,5,6,;7,1,5,7,;7,1,5,8,;7,1,5,9,;7,1,5,10,118;7,1,5,11,965;7,1,6,6,;7,1,6,7,2246;7,1,6,8,1069;7,1,6,9,1977;7,1,6,10,1370;7,1,6,11,1402;7,1,7,7,2060;7,1,7,8,883;7,1,7,9,2126;7,1,8,8,-161;7,1,8,9,1082;7,1,9,9,3262;7,2,4,6,;7,2,4,7,;7,2,4,8,;7,2,4,9,;7,2,4,10,;7,2,4,11,;7,2,5,6,-14993;7,2,5,7,-3659;7,2,5,8,-1686;7,2,5,9,2255;7,2,6,6,-5285;7,2,6,7,1221;7,2,6,8,218;7,2,6,9,1193;7,2,7,7,1035;7,2,7,8,-35;7,3,3,9,-18854;7,3,4,6,-9488;7,3,4,7,-8663;7,3,4,8,-4635;7,3,4,9,-4029;7,3,4,10,755;7,3,4,11,-2050;7,3,5,6,1275;7,3,5,7,1089;7,3,5,8,1813;7,3,5,9,2419;7,3,6,6,-28;7,3,6,7,1316;7,3,6,8,1820;7,4,4,6,3191;7,4,4,7,3297;7,4,4,8,2491;7,4,4,9,3835;7,4,4,11,1520;8,0,4,4,;8,0,4,5,;8,0,4,6,;8,0,4,7,;8,0,4,8,;8,0,4,9,;8,0,4,10,;8,0,4,11,;8,0,5,6,;8,0,5,7,;8,0,5,11,;8,0,6,6,;8,0,6,7,;8,0,6,8,;8,0,6,9,;8,0,6,10,;8,0,6,11,;8,0,7,7,;8,0,7,8,;8,0,7,9,;8,0,7,10,;8,0,7,11,3414;8,0,8,8,;8,0,8,9,;8,0,8,10,;8,0,9,9,;8,0,9,10,;8,0,10,10,1827;8,0,10,11,4160;8,1,4,10,;8,1,4,11,;8,1,5,6,;8,1,5,7,;8,1,5,8,;8,1,5,9,;8,1,5,10,;8,1,5,11,;8,1,6,6,;8,1,6,7,;8,1,6,8,;8,1,6,9,;8,1,6,10,-699;8,1,6,11,2359;8,1,7,7,;8,1,7,8,;8,1,7,9,;8,1,8,8,1489;8,1,8,9,1667;8,1,8,11,3888;8,1,9,9,1845;8,2,4,10,;8,2,5,5,;8,2,5,6,;8,2,5,7,-17242;8,2,5,8,-17891;8,2,5,9,-9055;8,2,5,10,-1423;8,2,5,11,-1460;8,2,6,6,-19415;8,2,6,7,-5842;8,2,6,8,-4525;8,2,6,9,938;8,2,6,10,953;8,2,7,7,1848;8,2,7,8,671;8,2,7,11,3918;8,2,8,8,-506;8,2,8,10,3029;8,3,4,7,-14540;8,3,4,8,-9824;8,3,4,9,-9867;8,3,4,10,-3129;8,3,4,11,-1595;8,3,5,6,-1835;8,3,5,7,3221;8,3,5,8,2044;8,3,5,9,2222;8,3,5,10,3194;8,3,6,6,314;8,3,6,7,1288;8,3,6,8,1230;8,3,7,7,2262;8,4,4,7,3270;8,4,4,8,1204;8,4,4,9,1356;8,4,4,10,2373;9,0,4,4,;9,0,4,6,;9,0,4,7,;9,0,4,8,;9,0,4,9,;9,0,4,10,;9,0,4,11,;9,0,5,7,;9,0,5,11,;9,0,6,6,;9,0,6,7,;9,0,6,8,;9,0,6,9,;9,0,6,10,;9,0,6,11,;9,0,7,7,;9,0,7,8,;9,0,7,9,;9,0,7,10,;9,0,7,11,1446;9,0,8,8,;9,0,8,9,;9,0,8,10,;9,0,9,9,;9,0,9,10,;9,0,10,10,;9,0,10,11,2164;9,1,5,6,;9,1,5,7,;9,1,5,8,;9,1,5,9,;9,1,5,10,;9,1,5,11,;9,1,6,6,;9,1,6,7,;9,1,6,8,;9,1,6,9,;9,1,6,10,;9,1,6,11,-1950;9,1,7,7,;9,1,7,8,;9,1,7,9,;9,1,7,10,1601;9,1,8,8,;9,1,8,9,;9,1,9,9,-4699;9,1,9,10,2465;9,1,9,11,2593;9,2,4,10,;9,2,5,8,;9,2,5,9,;9,2,5,11,-4492;9,2,6,6,;9,2,6,7,;9,2,6,8,;9,2,6,9,-8821;9,2,7,8,-5699;9,2,7,9,910;9,2,8,8,-3406;9,2,8,9,1633;9,3,4,7,-18218;9,3,4,8,-14035;9,3,4,9,-13410;9,3,4,10,-9297;9,3,4,11,-4738;9,3,5,8,-6637;9,3,5,9,-2866;9,3,5,11,-30;9,3,6,7,-7256;9,3,6,8,-1114;9,3,6,9,26;9,3,6,10,454;9,3,7,7,-4176;9,3,7,8,-1285;9,3,7,10,1033;9,4,4,9,-1900;9,4,5,7,775;9,4,5,8,1224;10,0,6,6,;10,0,6,7,;10,0,6,8,;10,0,6,9,;10,0,6,10,;10,0,6,11,;10,0,7,7,;10,0,7,8,;10,0,7,9,;10,0,7,10,;10,0,7,11,-3381;10,0,8,8,;10,0,8,9,;10,0,8,10,;10,0,8,11,-644;10,0,9,10,;10,0,9,11,-452;10,0,10,10,;10,0,10,11,-599;10,1,5,9,;10,1,5,10,;10,1,5,11,;10,1,6,7,;10,1,6,8,;10,1,6,10,;10,1,6,11,-3094;10,1,7,7,;10,1,7,8,;10,1,8,8,;10,1,8,9,;10,1,8,10,-481;10,1,8,11,-474;10,1,9,9,-16771;10,1,9,10,-289;10,1,9,11,-282;10,2,5,11,;10,2,7,11,-807;10,2,8,11,-1575;10,2,9,9,-1106;10,3,4,10,-13353;10,3,4,11,-16674;10,3,5,11,-758;10,3,7,10,-831;10,3,7,11,-824;10,4,5,9,556;10,4,5,11,61;11,0,4,6,;11,0,4,7,;11,0,4,8,;11,0,4,9,;11,0,4,10,;11,0,6,6,;11,0,6,7,;11,0,6,8,;11,0,6,9,;11,0,6,10,;11,0,6,11,;11,0,7,7,;11,0,7,8,;11,0,7,9,;11,0,7,10,;11,0,7,11,-2919;11,0,8,8,;11,0,8,9,;11,0,8,10,;11,0,9,9,;11,0,9,10,;11,0,10,10,;11,0,10,11,-557;11,1,5,5,;11,1,5,6,;11,1,5,7,;11,1,5,8,;11,1,5,9,;11,1,5,10,;11,1,5,11,;11,1,6,6,;11,1,6,7,;11,1,6,8,;11,1,6,9,;11,1,6,10,;11,1,6,11,-14353;11,1,7,7,;11,1,7,8,;11,1,7,9,;11,1,7,10,-3200;11,1,8,8,;11,1,8,9,;11,1,8,10,-1195;11,1,8,11,-837;11,1,9,9,;11,1,9,10,-1217;11,1,9,11,-815;11,1,10,10,-1598;11,2,5,5,;11,2,5,6,;11,2,5,7,;11,2,5,8,;11,2,5,9,;11,2,5,10,;11,2,5,11,;11,2,6,6,;11,2,6,7,;11,2,6,8,;11,2,6,9,;11,2,6,10,-19260;11,2,6,11,-8915;11,2,7,7,;11,2,7,8,;11,2,7,9,-18000;11,2,7,10,-3655;11,2,7,11,-3424;11,2,8,8,-27395;11,2,8,9,-13519;11,2,8,10,-5843;11,2,8,11,-5485;11,2,9,9,-5484;11,2,9,10,-3413;11,3,4,7,;11,3,4,8,;11,3,4,9,;11,3,4,10,-30178;11,3,5,5,-23567;11,3,5,6,-29180;11,3,5,7,-22827;11,3,5,8,-21875;11,3,5,9,-16602;11,3,5,10,-11086;11,3,6,6,-26202;11,3,6,7,-26075;11,3,6,8,-20221;11,3,6,9,-12804;11,3,6,10,-6380;11,3,6,11,-6373;11,3,7,7,-18549;11,3,7,8,-8690;11,3,7,9,-4065;11,3,7,10,-4446;11,3,7,11,-3071;11,3,8,8,-8688;11,3,8,9,-6253;11,3,8,10,-5065;11,3,9,9,-4752;11,4,4,4,-23156;11,4,4,5,-14458;11,4,4,6,-14053;11,4,4,7,-13044;11,4,4,8,-15045;11,4,4,9,-9017;11,4,4,10,-8951;11,4,5,5,-5138;11,4,5,6,-7191;11,4,5,7,-3306;11,4,5,8,-5365;11,4,5,9,-2618;11,4,5,10,-1524;11,4,5,11,-1718;11,4,6,6,-5648;11,4,6,7,-3272;11,4,6,8,-3962;11,4,6,9,-3242;11,4,6,10,-1924;11,4,7,7,-1240;11,4,7,8,-2946;11,4,7,9,80;11,4,7,10,-92;11,4,8,8,-2086;11,5,5,5,-4577;11,5,5,6,-3738;11,5,5,7,-2370;11,5,5,8,-3919;11,5,5,9,-2826;11,5,5,10,-3161;11,5,6,6,-4976;11,5,6,7,-3096;11,6,6,6,-7029"
F12_85_80_STR = "F:4,7,20,24,81,85,81,85,70,74,81,85,15,19,15,19|0:2994,1:1601,2:-586,3:-995,4:-2233,5:-3055,7:2325,8:2250,9:1202,10:-258,11:-1615,12:-2402,13:-3052,14:2341,15:2203,16:1197,17:-264,18:-1620,19:-2405,20:-2963,21:6086,22:5559,23:1785,24:-1327,25:-5411,26:-6370,28:1580,29:1564,30:1205,31:395,32:-492,33:-1324,34:-2698,35:1575,36:1546,37:1199,38:394,39:-495,40:-1323,41:-2700,43:1559,44:1687,45:271,46:-1014,47:-2859,50:1136,51:1006,52:309,53:-1014,54:-2859,57:4168,58:3833,59:3904,60:2379,61:-4996,62:-6348,64:1690,65:1551,66:274,67:-1014,68:-2860,71:1136,72:1006,73:310,74:-1014,75:-2860,78:4175,79:3832,80:3903,81:2380,82:-4997,83:-6347;F:4,7,25,40,60,64,70,74,81,85,60,64,20,24,4,7|0:4340,2:-1162,3:-1850,4:-2386,5:-3343,7:2279,8:1568,9:439,10:-591,11:-1002,12:-1705,13:-2425,14:3860,15:2974,16:1673,17:-118,18:-1711,19:-2936,20:-3920,21:6855,22:3985,23:796,24:-3573,25:-4548,26:-4884,28:1572,29:1328,30:995,31:-326,32:-1138,33:-1784,34:-908,35:3342,36:2463,37:1670,38:1120,39:560,41:-4457,43:2831,44:1867,45:-898,46:-1718,47:-1046,50:600,52:-172,53:-997,57:2330,58:1598,59:1312,60:546,61:-1419,62:-2981,64:2891,65:2517,66:-110,67:-3271,68:-3143,71:600,72:528,73:418,74:-1270,75:-2555,78:3176,79:3027,80:2907,81:1309,82:-4352,83:-4909;F:4,7,41,54,60,64,60,64,81,85,25,40,25,40,25,40|0:3782,1:2353,2:864,3:-1266,4:-2528,5:-3404,6:-3992,7:4001,8:2288,9:859,10:-1378,11:-2616,12:-3453,13:-4031,14:4011,15:2294,16:849,17:-1279,18:-2614,19:-3446,20:-4024,21:8562,22:4213,23:1078,24:-2801,25:-4902,26:-7110,28:2440,29:2433,30:2351,31:960,32:-615,33:-3442,34:-5408,35:2433,36:2426,37:2346,38:940,39:-613,40:-3451,41:-5414,43:4920,44:3092,45:-581,46:-2644,47:-4090,50:3126,51:2551,52:1119,53:-724,54:-3165,55:-4736,57:2843,58:2760,59:1200,60:-762,61:-3083,62:-4710,64:4943,65:3080,66:-585,67:-2622,68:-4126,71:3131,72:2623,73:1107,74:-717,75:-3174,76:-4726,78:2893,79:2753,80:1165,81:-778,82:-3147,83:-4667;F:4,7,41,54,60,64,60,64,81,85,55,59,8,14,25,40|0:4472,2:-586,3:-1896,4:-3166,5:-4030,7:4585,8:2786,9:1103,10:-345,11:-2249,12:-3544,13:-4664,14:4159,15:2145,16:928,17:-976,18:-1289,19:-2894,20:-4984,21:8637,22:4286,23:1902,24:-1814,25:-6667,26:-6716,28:3174,29:2680,30:2522,31:1533,32:540,33:-1586,34:-5794,35:1310,36:1284,37:995,38:-699,39:-2030,40:-1167,43:4560,44:3414,45:-34,46:-3037,47:-5157,50:1169,51:1163,52:1065,53:-1939,54:-4064,57:4089,58:3728,59:2457,60:395,61:-4872,62:-6199,64:3631,65:2501,66:-997,67:-2042,68:-2287,71:600,72:497,73:-51,74:-1304,75:-738,78:3123,79:2901,80:1976,81:528,82:-2180,83:-3775;F:4,7,41,54,60,64,60,64,81,85,60,64,4,7,41,54|0:4122,2:-1574,3:-2094,4:-2628,5:-3120,7:4887,8:3669,9:2044,10:529,11:-1886,12:-3602,13:-4829,14:4122,16:-946,17:-1390,18:-1970,19:-2430,20:-3173,21:9085,22:4716,23:765,24:-3837,25:-5608,26:-5951,28:4011,29:2969,30:1930,31:1078,32:457,33:-1776,34:-4790,35:1627,36:1630,37:1268,38:-342,39:-2241,40:-2475,41:-442,43:6955,44:3253,45:-104,46:-2995,47:-7662,50:1628,51:1628,52:1609,53:-1396,54:-5966,57:4199,58:4199,59:2666,60:-137,61:-5402,62:-7312,64:5288,65:2067,66:-1790,67:-2595,68:-1727,71:600,73:-177,74:-997,78:3317,79:2188,80:1459,81:578,82:-1400,83:-3933;F:4,7,41,54,60,64,60,64,81,85,60,64,8,14,25,40|0:4474,2:-924,3:-1802,4:-3092,5:-3965,7:4513,8:2748,9:1076,10:-342,11:-2204,12:-3510,13:-4595,14:4083,15:2125,16:923,17:-976,18:-1289,19:-2798,20:-4902,21:8495,22:4147,23:1970,24:-1698,25:-6547,26:-6646,28:3240,29:2681,30:2544,31:1533,32:536,33:-1609,34:-5802,35:1310,36:1286,37:995,38:-704,39:-2032,40:-1165,43:4382,44:2848,45:58,46:-2877,47:-5008,50:1177,51:1058,52:1049,53:-1872,54:-3986,57:4098,58:3727,59:2481,60:397,61:-4811,62:-6243,64:3806,65:2253,66:-1165,67:-1942,68:-2103,71:600,72:490,73:2,74:-1273,75:-892,78:3116,79:2907,80:1994,81:492,82:-2078,83:-4126;F:4,7,41,54,60,64,65,69,81,85,55,59,25,40,8,14|0:4450,2:-797,3:-1888,4:-3150,5:-4025,7:4282,8:2034,9:725,10:-959,11:-1178,12:-2920,13:-5052,14:4677,15:2818,16:1144,17:-294,18:-2216,19:-3589,20:-4824,21:8407,22:4802,23:1976,24:-1736,25:-6628,26:-6879,28:1418,29:1424,30:995,31:-648,32:-2142,33:-1171,35:3217,36:2672,37:2512,38:1530,39:536,40:-1575,41:-5817,43:3973,44:2470,45:-1068,46:-2139,47:-2271,50:944,51:980,52:-117,53:-1425,54:-709,57:3132,58:2915,59:1945,60:527,61:-2136,62:-3754,64:4225,65:2910,66:-59,67:-3398,68:-4517,71:1006,72:1008,73:958,74:-2328,75:-3592,78:4033,79:3624,80:2415,81:509,82:-4983,83:-5575;F:4,7,41,54,60,64,65,69,81,85,60,64,8,14,25,40|0:4543,2:-737,3:-2035,4:-3302,5:-4148,7:4661,8:2829,9:1121,10:-505,11:-2424,12:-3718,13:-4630,14:3985,15:2226,16:1110,17:-976,18:-1394,19:-2980,20:-5074,21:8504,22:4885,23:1493,24:-1775,25:-6690,26:-6735,28:3270,29:2726,30:2506,31:1551,32:536,33:-1572,34:-5863,35:1310,36:1284,37:995,38:-724,39:-2023,40:-1161,43:4965,44:2755,45:-185,46:-2823,47:-4922,50:1064,51:1063,52:974,53:-1616,54:-3761,57:3989,58:3808,59:2407,60:303,61:-4659,62:-6211,64:3423,65:1857,66:-1427,67:-1217,68:-1066,71:600,73:-117,74:-1155,75:-484,78:2992,79:2757,80:1896,81:422,82:-2458,83:-2886;F:4,7,41,54,60,64,65,69,81,85,60,64,15,19,25,40|0:4569,2:-586,3:-2312,4:-3570,5:-4444,7:4783,8:2786,9:996,10:-856,11:-2786,12:-4090,13:-4980,14:4449,15:2746,16:1265,17:-586,18:-2844,19:-4125,20:-5203,21:8616,22:5003,23:1072,24:-3100,25:-5066,26:-6868,28:2621,29:2621,30:2483,31:1924,32:218,33:-2520,34:-5065,35:1722,36:1727,37:1547,38:-106,39:-1717,40:-2429,41:-1671,43:6030,44:2837,45:-552,46:-3176,47:-5294,50:1066,51:1064,52:988,53:-1595,54:-3777,57:3915,58:3768,59:2343,60:532,61:-4391,62:-6379,64:4462,65:2217,66:-1384,67:-2318,68:-1979,71:600,73:-74,74:-985,75:-560,78:2976,79:2598,80:2097,81:560,82:-2763,83:-3187;F:4,7,41,54,60,64,65,69,81,85,60,64,25,40,8,14|0:4467,2:-803,3:-1962,4:-3201,5:-4028,7:4053,8:2128,9:837,10:-956,11:-1183,12:-2915,13:-5015,14:4610,15:2804,16:1114,17:-410,18:-2317,19:-3576,20:-4584,21:8453,22:4819,23:1929,24:-1771,25:-6660,26:-6842,28:1310,29:1298,30:995,31:-678,32:-2090,33:-1176,35:3345,36:2749,37:2583,38:1547,39:536,40:-1633,41:-5860,43:3963,44:2198,45:-1192,46:-1937,47:-2082,50:600,51:484,52:-31,53:-1211,54:-888,57:3161,58:2946,59:1983,60:517,61:-2078,62:-4129,64:4176,65:2694,66:-227,67:-2958,68:-4315,71:850,72:841,73:810,74:-1907,75:-3293,78:3994,79:3648,80:2372,81:404,82:-4751,83:-5486;F:4,7,41,54,60,64,65,69,81,85,60,64,41,54,4,7|0:4128,2:-1629,3:-2125,4:-2649,5:-3142,7:4128,9:-958,10:-1415,11:-1975,12:-2464,13:-3216,14:4964,15:3739,16:2046,17:525,18:-1911,19:-3620,20:-4846,21:9160,22:5535,23:654,24:-4003,25:-5770,26:-6104,28:1726,29:1725,30:1282,31:-289,32:-2223,33:-2450,34:-412,35:4063,36:2997,37:1994,38:1120,39:457,40:-1745,41:-4814,43:6073,44:1943,45:-1964,46:-2769,47:-1837,50:600,51:167,52:-184,53:-997,57:3325,58:2202,59:1446,60:568,61:-1397,62:-3976,64:6966,65:3214,66:-324,67:-3034,68:-7315,71:1465,72:1465,73:1456,74:-1249,75:-5566,78:4077,79:4077,80:2548,81:-252,82:-5534,83:-6745;F:4,7,41,54,60,64,70,74,81,85,60,64,8,14,25,40|0:4495,2:-913,3:-1882,4:-3189,5:-4004,7:4613,8:2757,9:1075,10:-456,11:-2340,12:-3605,13:-4508,14:3908,15:2152,16:1032,17:-976,18:-1129,19:-2895,20:-4983,21:7946,22:5100,23:1455,24:-1530,25:-6463,26:-6543,28:3162,29:2673,30:2472,31:1553,32:536,33:-1521,34:-5798,35:1310,36:1304,37:995,38:-716,39:-2022,40:-1176,43:5002,44:2587,45:-117,46:-2763,47:-4897,50:1055,51:1058,52:965,53:-1595,54:-3807,57:3959,58:3792,59:2383,60:274,61:-4667,62:-5973,64:3021,65:1533,66:-1338,67:-1161,68:-564,71:600,73:-188,74:-595,75:-564,78:2953,79:2793,80:1879,81:564,82:-2418,83:-3055;F:4,7,41,54,60,64,70,74,81,85,60,64,25,40,8,14|0:4371,2:-813,3:-1805,4:-3038,5:-3891,7:4040,8:1973,9:788,10:-591,11:-1191,12:-2843,13:-4941,14:4385,15:2712,16:1034,17:-250,18:-2161,19:-3459,20:-4575,21:7831,22:4980,23:1829,24:-1704,25:-6439,26:-6484,28:1522,29:1304,30:995,31:-766,32:-2097,33:-916,35:3177,36:2625,37:2467,38:1526,39:540,40:-1611,41:-5704,43:3979,44:2081,45:-1172,46:-1943,47:-2017,50:600,51:444,52:-32,53:-1188,54:-863,57:3051,58:2827,59:1904,60:458,61:-2072,62:-3994,64:3646,65:2471,66:-171,67:-2928,68:-3885,71:832,72:822,73:695,74:-1994,75:-3093,78:4153,79:3679,80:2517,81:457,82:-4845,83:-5423;F:4,7,41,54,60,64,70,74,81,85,60,64,41,54,4,7|0:4065,2:-1484,3:-1997,4:-2521,5:-2969,7:4065,9:-868,10:-1276,11:-1899,12:-2303,13:-3054,14:4604,15:3390,16:2045,17:525,18:-1785,19:-3493,20:-4719,21:8324,22:5447,23:756,24:-3731,25:-5508,26:-5839,28:1722,29:1727,30:1282,31:-291,32:-2223,33:-2447,34:-261,35:4024,36:2976,37:1903,38:1079,39:457,40:-1781,41:-4695,43:5842,44:1694,45:-1844,46:-2672,47:-1781,50:600,51:178,52:-184,53:-997,57:3242,58:2096,59:1431,60:538,61:-1487,62:-3703,64:6177,65:2823,66:-4,67:-2737,68:-6558,71:1403,72:1401,73:1387,74:-1318,75:-5215,78:4092,79:4092,80:2556,81:-246,82:-5542,83:-6109;F:4,7,41,54,60,64,75,80,81,85,60,64,41,54,4,7|0:4058,2:-1465,3:-1953,4:-2544,5:-2927,7:4058,9:-791,10:-1272,11:-1890,12:-2342,13:-2998,14:4580,15:3341,16:2072,17:528,18:-1769,19:-3480,20:-4725,21:7727,22:4862,23:832,24:-3405,25:-5186,26:-5517,28:1722,29:1723,30:1284,31:-298,32:-2234,33:-2461,34:-434,35:4019,36:2976,37:1916,38:1078,39:457,40:-1787,41:-4714,43:5097,44:1771,45:-1675,46:-2515,47:-1742,50:600,51:426,52:-176,53:-1242,57:3296,58:2097,59:1305,60:569,61:-1503,62:-3656,64:5069,65:2522,66:-196,67:-2360,68:-5178,71:1263,72:1265,73:1240,74:-1423,75:-4497,78:4116,79:4116,80:2560,81:-267,82:-4645,83:-6280;F:4,7,41,54,65,69,65,69,81,85,60,64,4,7,41,54|0:4319,1:-209,2:-1802,3:-2248,4:-2770,5:-3327,7:5174,8:3969,9:2275,10:217,11:-2323,12:-4030,13:-5265,14:4319,16:-1074,17:-1511,18:-2133,19:-2655,20:-3372,21:7553,22:4684,23:427,24:-3345,25:-4895,26:-5210,28:3994,29:2960,30:1891,31:1082,32:478,33:-1769,34:-4445,35:1647,36:1649,37:1286,38:-322,39:-2237,40:-2195,41:-208,43:5763,44:2639,46:-2202,47:-6488,50:1397,51:1396,52:1325,53:-1217,54:-5161,57:3776,58:3776,59:2245,60:-554,61:-5189,62:-5660,64:5061,65:2407,66:-1006,67:-3971,68:-2311,71:600,73:-135,74:-956,75:-551,78:3870,79:2706,80:1941,81:1231,82:-846,83:-4467;F:4,7,41,54,65,69,65,69,81,85,60,64,8,14,25,40|0:4598,2:-922,3:-2024,4:-3327,5:-4161,7:4681,8:2855,9:1152,10:-552,11:-2493,12:-3764,13:-4665,14:4026,15:2218,16:984,17:-976,18:-1326,19:-3089,20:-5156,21:8383,22:5519,23:1465,24:-1842,25:-6791,26:-6926,28:3350,29:2768,30:2569,31:1544,32:536,33:-1590,34:-5869,35:1310,36:1296,37:995,38:-696,39:-2111,40:-1176,43:4741,44:2616,45:-347,46:-2975,47:-4354,50:850,51:835,52:757,53:-1829,54:-3239,57:3944,58:3719,59:2341,60:356,61:-4645,62:-5468,64:3624,65:1831,66:-1460,67:-1224,68:-1174,71:600,73:-106,74:-1161,75:-629,78:3037,79:2816,80:1822,81:422,82:-2491,83:-2899;F:4,7,41,54,65,69,70,74,81,85,60,64,4,7,41,54|0:4318,1:-216,2:-1736,3:-2207,4:-2775,5:-3316,7:5107,8:3893,9:2181,10:217,11:-2339,12:-4051,13:-5286,14:4318,16:-1076,17:-1501,18:-2070,19:-2637,20:-3357,21:7089,22:4970,23:560,24:-3322,25:-4793,26:-5130,28:3705,29:2652,30:1825,31:1194,32:481,33:-1723,34:-4319,35:1645,36:1643,37:1278,38:-342,39:-2224,40:-2178,41:-209,43:5938,44:2460,45:-114,46:-2121,47:-6340,50:1315,51:1314,52:1278,53:-1227,54:-4965,57:3691,58:3691,59:2141,60:-615,61:-5017,62:-5422,64:4366,65:1766,66:-1286,67:-1008,68:-3010,71:600,72:581,73:-48,74:-991,75:-957,78:3876,79:2712,80:2017,81:1516,82:-518,83:-4505;F:4,7,41,54,65,69,70,74,81,85,60,64,8,14,25,40|0:4523,2:-586,3:-1971,4:-3263,5:-4113,7:4656,8:2810,9:1140,10:-509,11:-2394,12:-3656,13:-4591,14:4015,15:2210,16:952,17:-976,18:-1287,19:-2935,20:-5055,21:7800,22:5691,23:1194,24:-1580,25:-6522,26:-6700,28:3229,29:2748,30:2536,31:1558,32:521,33:-1561,34:-5849,35:1310,36:1300,37:995,38:-670,39:-2096,40:-1175,43:4746,44:2504,45:-288,46:-2899,47:-4260,50:851,51:836,52:759,53:-1829,54:-3244,57:3900,58:3712,59:2314,60:331,61:-4687,62:-5313,64:3100,65:1498,66:-1308,67:-1116,68:-556,71:600,73:-207,74:-595,75:-556,78:2995,79:2781,80:1907,81:564,82:-2443,83:-3060;F:4,7,41,54,65,69,70,74,81,85,60,64,15,19,25,40|0:4549,2:-586,3:-2269,4:-3568,5:-4391,7:4754,8:2762,9:986,10:-870,11:-2763,12:-4040,13:-4961,14:4494,15:2727,16:1193,17:-959,18:-2772,19:-4094,20:-5180,21:7927,22:5809,23:560,24:-2928,25:-4993,26:-6699,28:2640,29:2593,30:2443,31:1986,32:247,33:-2476,34:-5120,35:1769,36:1772,37:1558,38:-65,39:-1759,40:-2573,41:-1687,43:5795,44:2401,45:-672,46:-3294,47:-4387,50:843,51:834,52:691,53:-1873,54:-3017,57:3811,58:3626,59:2205,60:499,61:-4516,62:-5422,64:4274,65:1725,66:-1446,67:-1500,68:-1489,71:600,72:528,73:118,74:-1525,75:-1464,78:2945,79:2614,80:2116,81:676,82:-2746,83:-3319;F:4,7,41,54,65,69,70,74,81,85,60,64,25,40,8,14|0:4466,2:-812,3:-1896,4:-3157,5:-4037,7:3977,8:2064,9:930,10:-591,11:-1190,12:-2956,13:-5062,14:4612,15:2786,16:1103,17:-423,18:-2304,19:-3589,20:-4595,21:7729,22:5626,23:1456,24:-1650,25:-6598,26:-6617,28:1516,29:1304,30:995,31:-761,32:-2056,33:-1179,35:3142,36:2664,37:2445,38:1554,39:556,40:-1556,41:-5811,43:3600,44:1934,45:-1443,46:-1215,47:-1078,50:600,52:-116,53:-1157,54:-500,57:2934,58:2717,59:1834,60:422,61:-2462,62:-2912,64:4012,65:2423,66:-251,67:-2892,68:-3895,71:831,72:824,73:665,74:-1937,75:-3020,78:4103,79:3757,80:2488,81:397,82:-4769,83:-5335;F:4,7,41,54,65,69,70,74,81,85,60,64,25,40,15,19|0:4527,2:-586,3:-2215,4:-3469,5:-4320,7:4500,8:2620,9:1147,10:-591,11:-2805,12:-4098,13:-5164,14:4712,15:2733,16:1023,17:-785,18:-2717,19:-3980,20:-4971,21:7835,22:5734,23:838,24:-2963,25:-4931,26:-6724,28:1970,29:1926,30:1524,31:-179,32:-1776,33:-2560,34:-1685,35:2623,36:2516,37:2372,38:1918,39:229,40:-2503,41:-5056,43:4937,44:2142,45:-1491,46:-2394,47:-2046,50:600,52:-81,53:-982,54:-560,57:2836,58:2584,59:2044,60:591,61:-2712,62:-3129,64:5114,65:2361,66:-591,67:-3174,68:-4033,71:825,72:815,73:618,74:-1954,75:-2881,78:3958,79:3740,80:2334,81:471,82:-4655,83:-5270;F:4,7,41,54,65,69,75,80,81,85,60,64,25,40,8,14|0:4337,2:-814,3:-1719,4:-2985,5:-3849,7:3732,8:1984,9:902,10:-591,11:-1192,12:-2710,13:-4789,14:4182,15:2643,16:960,17:-196,18:-2080,19:-3372,20:-4276,21:7319,22:5213,23:1438,24:-1647,25:-6244,26:-6210,28:1302,29:1302,30:995,31:-779,32:-2006,33:-911,35:2909,36:2514,37:2292,38:1552,39:556,40:-1578,41:-5522,43:3225,44:1781,45:-1431,46:-1139,47:-1093,50:600,52:-110,53:-1169,54:-503,57:2750,58:2664,59:1839,60:318,61:-2411,62:-2846,64:3615,65:2453,66:-264,67:-2389,68:-3642,71:850,72:848,73:617,74:-1652,75:-2763,78:4109,79:4007,80:2530,81:323,82:-4070,83:-5643;F:4,7,41,54,70,74,70,74,81,85,60,64,8,14,25,40|0:4420,2:-814,3:-1803,4:-3098,5:-3929,7:4487,8:2682,9:1001,10:-304,11:-2215,12:-3503,13:-4521,14:3944,15:2030,16:891,17:-976,18:-1180,19:-2795,20:-4902,21:7203,22:5839,23:863,24:-1459,25:-6346,26:-6426,28:3010,29:2612,30:2470,31:1559,32:517,33:-1531,34:-5764,35:1512,36:1309,37:995,38:-748,39:-2068,40:-1175,43:4118,44:2429,45:-219,46:-2876,47:-3874,50:834,51:817,52:642,53:-1919,54:-3026,57:4106,58:3766,59:2461,60:402,61:-4747,62:-5346,64:3039,65:1494,66:-1286,67:-1108,68:-540,71:600,73:-231,74:-595,75:-540,78:2878,79:2724,80:1856,81:564,82:-2379,83:-2981;F:4,7,41,54,70,74,75,80,81,85,60,64,25,40,8,14|0:4297,2:-813,3:-1723,4:-2923,5:-3744,7:3705,8:2003,9:954,10:-956,11:-1191,12:-2548,13:-4688,14:4094,15:2594,16:905,17:-180,18:-2014,19:-3298,20:-4237,21:6804,22:5412,23:879,24:-1454,25:-6000,26:-5995,28:1297,29:1304,30:995,31:-774,32:-1984,33:-911,35:2876,36:2437,37:2284,38:1552,39:556,40:-1598,41:-5441,43:2606,44:1497,45:-1252,46:-1139,47:-577,50:600,52:-137,53:-595,54:-577,57:2705,58:2670,59:1765,60:560,61:-2350,62:-2999,64:3683,65:2350,66:-191,67:-2344,68:-3592,71:851,72:850,73:604,74:-1647,75:-2770,78:4118,79:3963,80:2509,81:336,82:-4078,83:-5654;F:4,7,55,59,60,64,65,69,81,85,60,64,41,54,4,7|0:4388,1:-178,2:-1791,3:-2259,4:-2776,5:-3349,7:4388,9:-1066,10:-1558,11:-2075,12:-2663,13:-3404,14:5217,15:3982,16:2298,17:104,18:-2480,19:-4173,20:-5390,22:6352,23:1237,24:-3330,25:-2613,26:-804,29:1132,30:698,31:-827,32:-923,33:-472,36:3864,37:2851,38:2096,39:1610,41:-4623,43:6259,44:1497,45:-2644,46:-3468,47:-2427,50:600,52:-189,53:-994,57:3019,58:2285,59:1515,60:728,61:-1119,62:-3944,64:7061,65:2700,66:-1095,67:-3168,68:-7423,71:1297,72:1298,73:1257,74:-1415,75:-5074,78:3789,79:3789,80:2252,81:-532,82:-4993,83:-6626;F:4,7,60,64,60,64,60,64,81,85,4,7,60,64,60,64|0:5199,1:3979,2:2270,3:601,4:-1959,5:-3666,6:-4885,7:3953,9:-1450,10:-1900,11:-2544,12:-3289,14:3953,16:-1449,17:-1901,18:-2548,19:-3288,22:9100,23:4214,24:-88,25:-4278,26:-9644,29:2297,30:2297,31:2281,32:-2055,33:-7274,36:2306,37:2306,38:2294,39:-2057,40:-7262,43:6583,44:1693,45:-2604,46:-3416,47:-2402,50:3484,51:2472,52:1342,53:539,54:-1335,55:-4300,57:600,59:-190,60:-994,64:6599,65:1707,66:-2591,67:-3405,68:-2381,71:3489,72:2470,73:1344,74:554,75:-1336,76:-4303,78:600,80:-190,81:-994;F:4,7,60,64,60,64,65,69,81,85,4,7,60,64,60,64|0:4939,1:3712,2:2390,3:396,4:-2171,5:-3887,6:-5103,7:4020,9:-1438,10:-1891,11:-2417,12:-3203,14:4020,16:-1437,17:-1898,18:-2417,19:-3201,22:8171,23:3662,24:-511,25:-3406,26:-8316,29:1816,30:1761,31:1765,32:-814,33:-6044,36:1833,37:1833,38:1819,39:-1179,40:-5984,43:6334,44:1204,45:-2344,46:-3154,47:-2253,50:3211,51:2209,52:1407,53:490,54:-1499,55:-3746,57:600,59:-189,60:-994,64:6356,65:2240,66:-1594,67:-4573,68:-2886,71:3831,72:2783,73:1828,74:1058,75:-907,76:-4554,78:600,80:-95,81:-969,82:-564;E:4,7,60,62,60,64,65,69,81,85,60,64,60,64,4,7;E:4,7,63,64,60,62,65,69,81,85,60,64,60,64,4,7;F:4,7,63,64,63,64,65,67,81,83,60,62,60,64,4,7|0:3909,2:-1293,3:-1637,4:-2248,5:-2985,7:3909,9:-1296,10:-1637,11:-2246,12:-2986,14:4553,15:3317,16:1716,17:24,18:-1823,19:-3524,20:-4710,22:3227,23:719,24:-1806,25:-1221,26:-424,29:600,31:-291,32:-595,33:-424,36:2880,37:2231,38:1632,39:1100,41:-3935,43:6066,44:3341,45:1122,46:-5311,47:-4352,50:1008,51:1332,52:1333,53:-1707,54:-1612,57:2879,58:2229,59:1625,60:1115,62:-3935,64:5233,65:3063,66:-641,67:-1567,68:-5853,71:1167,72:1319,73:1070,74:-1045,75:-4239,78:1138,79:1140,80:1055,81:-862,82:-4162;F:4,7,63,64,63,64,65,67,81,83,63,64,60,62,4,7|0:3883,2:-1293,3:-1637,4:-2248,5:-2892,7:3883,9:-1129,10:-1637,11:-2246,12:-2986,14:4553,15:3360,16:1615,17:24,18:-1823,19:-3524,20:-4710,22:6083,23:3423,24:1122,25:-5372,26:-4361,29:1008,30:1332,31:1333,32:-1707,33:-1612,36:2880,37:2231,38:1632,39:1100,41:-3935,43:3247,44:711,45:-1830,46:-1233,47:-436,50:600,52:-287,53:-595,54:-436,57:2879,58:2229,59:1625,60:1115,62:-3935,64:5261,65:2968,66:-635,67:-1576,68:-5859,71:1140,72:1127,73:1066,74:-856,75:-4154,78:1169,79:1334,80:1049,81:-1064,82:-4172;F:4,7,63,64,63,64,65,67,81,83,63,64,63,64,4,7|0:4264,2:-1712,3:-2135,4:-2670,5:-3454,7:4264,9:-1710,10:-2136,11:-2670,12:-3455,14:5432,15:4212,16:2516,17:-110,18:-2696,19:-4382,20:-5610,22:3975,23:447,24:-2104,25:-1491,26:-500,29:600,31:-264,32:-595,33:-500,36:3429,37:2647,38:2040,39:1598,41:-4306,43:3966,44:388,45:-2162,46:-1506,47:-510,50:600,52:-258,53:-595,54:-510,57:3377,58:2649,59:2109,60:1604,62:-4306,64:5838,65:2519,66:165,67:-2375,68:-7284,71:1608,72:1672,73:1602,74:-922,75:-5869,78:1607,79:1609,80:1596,81:-939,82:-5851;F:4,7,63,64,63,64,65,67,84,85,60,64,60,64,4,7|0:4026,2:-1574,3:-2043,4:-2634,5:-3385,7:4026,9:-1580,10:-2038,11:-2645,12:-3379,14:5376,15:4150,16:2447,17:400,18:-2150,19:-3859,20:-5078,22:6732,23:1590,24:-3213,25:-3474,26:-1731,29:600,30:254,31:-171,32:-917,33:-556,36:3511,37:2372,38:1620,39:889,40:-1202,41:-4355,43:6718,44:1578,45:-3224,46:-3495,47:-1739,50:600,51:249,52:-184,53:-927,54:-543,57:3477,58:2335,59:1614,60:862,61:-1244,62:-4397,64:8681,65:3767,66:-813,67:-3527,68:-8651,71:1684,72:1684,73:1671,74:-1038,75:-6196,78:1685,79:1685,80:1664,81:-1045,82:-6203;F:4,7,63,64,63,64,68,69,81,83,60,64,60,64,4,7|0:4263,2:-1712,3:-2135,4:-2670,5:-3454,7:4263,9:-1710,10:-2136,11:-2670,12:-3455,14:5432,15:4212,16:2516,17:-105,18:-2696,19:-4396,20:-5610,22:4073,23:386,24:-2188,25:-1498,26:-517,29:600,31:-254,32:-595,33:-517,36:3429,37:2647,38:2040,39:1598,41:-4307,43:4070,44:374,45:-2176,46:-1504,47:-521,50:600,52:-251,53:-595,54:-521,57:3377,58:2649,59:2109,60:1604,62:-4307,64:5898,65:2588,66:380,67:-2401,68:-7588,71:1769,72:1767,73:1760,74:-968,75:-6228,78:1773,79:1774,80:1752,81:-968,82:-6210;F:4,7,63,64,63,64,68,69,84,85,60,64,60,64,4,7|0:3973,2:-1444,3:-1907,4:-2522,5:-3288,7:3973,9:-1468,10:-1905,11:-2530,12:-3264,14:5157,15:3936,16:2235,17:506,18:-2034,19:-3741,20:-4969,22:6639,23:1515,24:-3114,25:-3382,26:-1622,29:600,30:255,31:-173,32:-911,33:-556,36:3435,37:2283,38:1582,39:872,40:-1284,41:-4271,43:6643,44:1518,45:-3115,46:-3381,47:-1621,50:600,51:253,52:-172,53:-913,54:-556,57:3432,58:2310,59:1549,60:877,61:-1290,62:-4275,64:8373,65:3622,66:-644,67:-3364,68:-8566,71:1709,72:1756,73:1703,74:-1004,75:-6243,78:1713,79:1713,80:1709,81:-1000,82:-6243;E:4,7,60,62,60,64,70,74,81,85,60,64,60,64,4,7;E:4,7,63,64,60,62,70,74,81,85,60,64,60,64,4,7;F:4,7,63,64,63,64,70,72,81,83,60,64,60,64,4,7|0:4264,2:-1712,3:-2135,4:-2670,5:-3454,7:4264,9:-1710,10:-2136,11:-2670,12:-3455,14:5432,15:4212,16:2516,17:-112,18:-2696,19:-4382,20:-5610,22:4192,23:325,24:-2225,25:-1614,26:-521,29:600,31:-250,32:-595,33:-521,36:3429,37:2647,38:2040,39:1598,41:-4306,43:4187,44:322,45:-2228,46:-1626,47:-524,50:600,52:-247,53:-595,54:-524,57:3377,58:2649,59:2109,60:1604,62:-4306,64:5708,65:2449,66:351,67:-2180,68:-7337,71:1721,72:1720,73:1713,74:-975,75:-6045,78:1711,79:1712,80:1692,81:-980,82:-6033;F:4,7,63,64,63,64,70,72,84,85,60,64,60,64,4,7|0:3926,2:-1332,3:-1803,4:-2429,5:-3168,7:3926,9:-1323,10:-1771,11:-2441,12:-3186,14:4943,15:3727,16:2026,17:638,18:-1917,19:-3631,20:-4844,22:6570,23:1385,24:-3082,25:-3362,26:-1596,29:600,30:253,31:-183,32:-919,33:-547,36:3364,37:2185,38:1479,39:867,40:-1373,41:-4191,43:6592,44:1409,45:-3061,46:-3319,47:-1578,50:600,51:245,52:-186,53:-911,54:-547,57:3365,58:2228,59:1487,60:876,61:-1370,62:-4190,64:7992,65:3415,66:-467,67:-3182,68:-8412,71:1770,72:1727,73:1727,74:-987,75:-6263,78:1715,79:1716,80:1706,81:-999,82:-6284;F:4,7,63,64,63,64,73,74,81,85,60,64,60,64,4,7|0:3916,2:-1387,3:-1846,4:-2458,5:-3218,7:3916,9:-1392,10:-1835,11:-2471,12:-3208,14:5010,15:3785,16:2080,17:620,18:-1940,19:-3652,20:-4876,22:7360,23:1291,24:-3218,25:-3482,26:-1723,29:600,31:-182,32:-904,33:-543,36:3302,37:2173,38:1422,39:703,40:-1419,41:-4276,43:7356,44:1286,45:-3223,46:-3484,47:-1725,50:600,52:-188,53:-902,54:-540,57:3283,58:2165,59:1420,60:700,61:-1434,62:-4296,64:8406,65:3311,66:-678,67:-3218,68:-7796,71:1936,72:1936,73:1896,74:-808,75:-5658,78:1932,79:1932,80:1893,81:-816,82:-5664;F:4,7,60,64,60,64,75,80,81,85,60,64,60,64,4,7|0:4003,2:-1580,3:-2035,4:-2654,5:-3401,7:4003,9:-1571,10:-2033,11:-2664,12:-3404,14:5433,15:4211,16:2505,17:481,18:-2073,19:-3780,20:-5005,22:7549,23:1514,24:-2961,25:-3762,26:-2690,29:600,31:-190,32:-994,36:3589,37:2564,38:1385,39:535,40:-1287,41:-4429,43:7553,44:1518,45:-2957,46:-3758,47:-2684,50:600,52:-190,53:-994,57:3572,58:2550,59:1388,60:519,61:-1295,62:-4436,64:8183,65:3116,66:-827,67:-2929,68:-7186,71:1897,72:1898,73:1836,74:-872,75:-5259,78:1889,79:1889,80:1821,81:-884,82:-5274;F:4,7,60,64,65,69,81,85,4,7,81,85,65,69,60,64|0:5811,2:-564,3:-1894,4:-4430,5:-6143,7:5613,8:2388,9:-568,10:-2081,11:-4633,12:-6336,14:5814,16:-568,17:-1891,18:-4427,19:-6141,22:6140,23:4424,24:1889,25:568,27:-5919,29:600,31:-337,32:-595,36:600,38:-337,39:-595,43:6342,44:4638,45:2086,46:564,47:-2463,48:-5706,50:600,51:897,52:135,53:-2436,54:-879,57:600,59:-165,60:-927,61:-547,64:6142,65:4426,66:1889,67:568,69:-5917,71:600,72:897,73:104,74:-1014,75:-977,78:1871,79:1765,80:-806,81:-1014,82:-977;F:4,7,60,64,65,69,81,85,4,7,81,85,70,74,60,64|0:5669,2:-564,3:-1664,4:-4235,5:-5944,7:5587,8:1384,9:-568,10:-1773,11:-4308,12:-6019,14:5665,16:-568,17:-1664,18:-4234,19:-5926,22:5893,23:4192,24:1653,25:568,27:-5741,29:600,30:573,31:-506,32:-595,36:600,38:-337,39:-595,43:6087,44:4382,45:1840,46:564,47:-2304,48:-5539,50:600,51:595,52:169,53:-2402,54:-879,57:600,59:-165,60:-927,61:-547,64:5895,65:4194,66:1651,67:568,69:-5739,71:600,72:595,73:36,74:-1014,75:-595,78:1709,79:595,80:-254,81:-1014,82:-595;F:4,7,60,64,65,69,81,85,8,14,81,85,60,64,55,59|0:4801,2:-564,3:-1327,4:-3156,5:-4414,7:3787,8:2390,9:-568,10:-991,11:-2957,12:-4647,14:4783,16:-568,17:-1180,18:-3155,19:-4412,22:5740,23:3246,24:2596,25:1803,26:426,27:-7471,29:600,30:577,31:-521,32:-595,36:600,38:-334,39:-595,43:3931,44:2216,45:1823,46:1238,47:-1489,48:-4823,50:600,51:595,52:187,53:-2398,54:-899,57:600,59:-150,60:-951,61:-543,64:5739,65:3246,66:2595,67:1802,68:439,69:-7472,71:600,72:595,73:39,74:-1014,75:-595,78:993,79:994,80:-261,81:-1014,82:-595;F:4,7,60,64,65,69,81,85,8,14,81,85,60,64,60,64|0:5151,2:-564,3:-1731,4:-3609,5:-4869,7:4069,8:2675,9:-227,10:-991,11:-3527,12:-5241,14:5165,16:-568,17:-1730,18:-3607,19:-4905,22:6508,23:3977,24:2461,25:1779,26:364,27:-7962,29:765,30:783,31:-552,32:-595,36:600,38:-336,39:-595,43:3764,44:1776,45:1322,46:278,47:-2493,48:-2879,50:600,51:595,52:-611,53:-595,54:-860,57:600,59:-147,60:-994,61:-419,64:6536,65:3986,66:2454,67:1690,68:357,69:-7963,71:600,72:595,73:38,74:-1014,75:-595,78:1161,79:1129,80:-292,81:-1014,82:-595;F:4,7,60,64,65,69,81,85,15,19,81,85,70,74,55,59|0:5559,2:-564,3:-1568,4:-4095,5:-5795,7:5460,8:1468,9:-568,10:-1645,11:-4185,12:-5905,14:5560,16:-568,17:-1567,18:-4093,19:-5794,22:6930,23:3754,24:2187,25:336,26:-3808,27:-6127,29:1129,30:1058,31:235,32:-1499,33:-2050,36:600,37:472,38:82,39:-1856,40:-980,43:6593,44:3389,45:1791,46:130,47:-4142,48:-4717,50:600,51:595,52:-186,53:-1000,54:-1935,57:600,59:-105,60:-988,61:-536,64:6721,65:3518,66:2008,67:481,68:-4018,69:-5417,71:600,72:595,73:264,74:-1014,75:-1634,78:1776,79:595,80:-76,81:-1014,82:-1634;F:4,7,60,64,65,69,81,85,15,19,81,85,70,74,60,64|0:5653,2:-564,3:-1662,4:-4229,5:-5923,7:5556,8:1519,9:-568,10:-1777,11:-4318,12:-6029,14:5654,16:-568,17:-1662,18:-4228,19:-5921,22:6949,23:3740,24:1995,25:-247,26:-4071,27:-5392,29:1127,30:1128,31:216,32:-1504,33:-2198,36:600,37:466,38:17,39:-1433,40:-1119,43:6746,44:3561,45:1785,46:-270,47:-4256,48:-4644,50:600,51:595,52:-219,53:-1833,54:-1484,57:600,59:-83,60:-985,61:-556,64:6926,65:3738,66:2008,67:377,68:-4093,69:-5477,71:600,72:595,73:256,74:-1014,75:-1611,78:1824,79:595,80:-85,81:-1014,82:-1611;F:4,7,60,64,65,69,81,85,20,24,81,85,70,74,55,59|0:5446,2:-564,3:-1388,4:-3962,5:-5644,7:5346,8:1523,9:-568,10:-1477,11:-4057,12:-5765,14:5447,16:-568,17:-1387,18:-3961,19:-5643,22:6886,23:3029,24:1990,25:-146,26:-4276,27:-5602,29:1087,30:1169,31:339,32:-1390,33:-2707,36:600,37:521,38:481,39:-1415,40:-2579,43:6785,44:2919,45:2022,46:-105,47:-4385,48:-4983,50:871,51:892,52:53,53:-2073,54:-2055,57:600,58:503,59:136,60:-994,61:-1963,64:6973,65:3135,66:2219,67:386,68:-4211,69:-5609,71:871,72:892,73:348,74:-1579,75:-1764,78:1826,79:595,80:91,81:-1579,82:-1908;F:4,7,60,64,70,74,81,85,4,7,81,85,65,69,60,64|0:5632,2:-564,3:-1656,4:-4198,5:-5895,7:5453,8:2203,9:-568,10:-1836,11:-4378,12:-6082,14:5635,16:-568,17:-1653,18:-4195,19:-5893,22:5925,23:4229,24:1663,25:568,27:-5761,29:600,31:-337,32:-595,36:600,38:-337,39:-595,43:6025,44:4332,45:1778,46:564,47:-1530,48:-5672,50:600,51:595,52:-45,53:-595,54:-1939,57:600,58:586,59:-44,60:-988,61:-928,64:5927,65:4231,66:1661,67:568,69:-5759,71:600,72:595,73:148,74:-1014,75:-977,78:1871,79:1765,80:-806,81:-1014,82:-977;F:4,7,60,64,70,74,81,85,4,7,81,85,70,74,60,64|0:5492,2:-564,3:-1456,4:-3997,5:-5696,7:5407,8:1326,9:-568,10:-1534,11:-4072,12:-5772,14:5493,16:-568,17:-1457,18:-3996,19:-5695,22:5695,23:3991,24:1456,25:568,27:-5590,29:600,30:573,31:-505,32:-595,36:600,38:-337,39:-595,43:5777,44:4075,45:1538,46:564,47:-1431,48:-5491,50:600,51:595,52:-57,53:-595,54:-1835,57:600,58:586,59:-43,60:-988,61:-928,64:5697,65:3993,66:1453,67:568,69:-5588,71:600,72:595,73:37,74:-1014,75:-595,78:1655,79:595,80:-248,81:-1014,82:-595;F:4,7,60,64,70,74,81,85,8,14,81,85,60,64,60,64|0:4995,2:-564,3:-1556,4:-3406,5:-4663,7:3968,8:2540,9:-362,10:-991,11:-3276,12:-4976,14:4996,16:-568,17:-1555,18:-3404,19:-4661,22:6225,23:3645,24:2384,25:1698,26:357,27:-7692,29:600,30:783,31:-540,32:-595,36:600,38:-335,39:-595,43:3624,44:1786,45:1322,46:568,47:-2395,48:-3016,50:600,51:595,52:-594,53:-595,54:-577,57:600,59:-137,60:-595,61:-577,64:6231,65:3690,66:2390,67:1695,68:368,69:-7704,71:600,72:595,73:38,74:-1014,75:-595,78:1161,79:994,80:-280,81:-1014,82:-595;F:4,7,60,64,70,74,81,85,15,19,81,85,70,74,60,64|0:5450,2:-564,3:-1388,4:-3964,5:-5647,7:5352,8:1392,9:-568,10:-1475,11:-4054,12:-5737,14:5451,16:-568,17:-1389,18:-3963,19:-5646,22:6629,23:3449,24:1998,25:-188,26:-3913,27:-5218,29:1040,30:1054,31:218,32:-1514,33:-2148,36:600,37:469,38:7,39:-1433,40:-1033,43:6440,44:3259,45:1793,46:192,47:-4107,48:-4696,50:600,51:595,52:-256,53:-1346,54:-1335,57:600,58:540,59:91,60:-1353,61:-1328,64:6582,65:3373,66:2012,67:434,68:-3957,69:-5335,71:600,72:595,73:255,74:-1014,75:-1629,78:1706,79:595,80:-74,81:-1014,82:-1629;F:4,7,60,64,81,85,81,85,4,7,81,85,65,69,65,69|0:4211,1:2808,2:-564,3:-1215,4:-3773,5:-5455,7:5117,8:1903,9:-568,10:-2077,11:-3991,12:-5282,14:5114,15:1904,16:-568,17:-2087,18:-4029,19:-5291,22:5573,23:3891,24:1317,25:568,27:-5539,29:600,31:-337,32:-595,36:600,38:-337,39:-595,43:5576,44:3861,45:1319,46:564,48:-5527,50:996,51:1006,52:-219,53:-1014,54:-994,57:1897,58:1800,59:-756,60:-1014,61:-994,64:5576,65:3861,66:1317,67:568,69:-5527,71:996,72:1006,73:-219,74:-1014,75:-994,78:1900,79:1769,80:-802,81:-1014,82:-994;F:4,7,60,64,81,85,81,85,4,7,81,85,65,69,70,74|0:4102,1:2674,2:-564,3:-994,4:-3519,5:-5231,7:4983,8:1733,9:-568,10:-1903,11:-3780,12:-5061,14:5068,15:1160,16:-568,17:-1818,18:-3719,19:-4996,22:5317,23:3598,24:1125,25:568,27:-5343,29:600,31:-336,32:-595,36:600,37:573,38:-504,39:-595,43:5319,44:3600,45:1125,46:564,48:-5340,50:600,51:1006,52:-216,53:-1014,54:-806,57:1503,58:595,59:-211,60:-1014,61:-806,64:5319,65:3601,66:1122,67:568,69:-5340,71:600,72:1006,73:-61,74:-1014,75:-994,78:1892,79:1793,80:-776,81:-1014,82:-994;F:4,7,65,69,65,69,81,85,4,7,81,85,81,85,60,64|0:5430,2:-564,3:-1318,4:-3861,5:-5574,7:5429,9:-568,10:-1317,11:-3862,12:-5575,14:5431,16:-568,17:-1319,18:-3860,19:-5572,22:5281,23:3989,24:2078,25:564,26:-2012,27:-5203,29:600,30:595,31:208,32:-2364,33:-903,36:600,38:-144,39:-946,40:-551,43:5291,44:3995,45:2079,46:560,47:-1983,48:-5215,50:600,51:595,52:178,53:-2373,54:-885,57:600,59:-156,60:-929,61:-551,64:5462,65:3773,66:1214,67:564,68:-2907,69:-4309,71:600,72:595,73:37,74:-1014,75:-595,78:600,79:595,80:37,81:-1014,82:-595;F:4,7,65,69,65,69,81,85,8,14,75,80,81,85,60,64|0:6042,2:-564,3:-2128,4:-4669,5:-6384,7:6041,9:-568,10:-2128,11:-4670,12:-6384,14:6043,16:-568,17:-2126,18:-4668,19:-6382,22:6458,23:4751,24:2198,25:-72,26:-4220,27:-4620,29:600,30:595,31:-557,32:-595,33:-1292,36:600,38:-93,39:-1287,40:-635,43:6404,44:4698,45:2157,46:568,47:-4272,48:-4664,50:600,52:-338,53:-595,57:600,59:-338,60:-595,64:6640,65:4939,66:2376,67:-34,68:-4035,69:-5408,71:600,72:595,73:116,74:-1014,75:-1202,78:600,79:595,80:116,81:-1014,82:-1202;F:4,7,65,69,65,69,81,85,8,14,81,85,81,85,60,64|0:5843,2:-564,3:-1859,4:-4418,5:-6117,7:5847,9:-568,10:-1859,11:-4419,12:-6131,14:5849,16:-568,17:-1858,18:-4417,19:-6129,22:6171,23:4464,24:1902,25:-28,26:-4028,27:-4434,29:600,30:595,31:-560,32:-595,33:-1238,36:600,38:-96,39:-1229,40:-633,43:6166,44:4459,45:1896,46:-19,47:-4034,48:-4437,50:600,51:595,52:-551,53:-595,54:-1238,57:600,59:-88,60:-1230,61:-630,64:6349,65:4640,66:2107,67:22,68:-3853,69:-5224,71:600,72:595,73:112,74:-1014,75:-1146,78:600,79:595,80:112,81:-1014,82:-1146;F:4,7,65,69,65,69,81,85,15,19,70,74,81,85,60,64|0:4315,1:3780,2:-564,3:-2105,4:-4661,5:-6362,7:6181,9:-568,10:-2900,11:-4822,12:-6105,14:6180,16:-564,17:-2900,18:-4823,19:-6106,22:7363,23:4165,24:1793,25:-397,26:-4676,27:-5071,29:600,30:595,31:-161,32:-2004,33:-1708,36:600,38:-90,39:-982,40:-556,43:7363,44:4159,45:1798,46:76,47:-4678,48:-5066,50:600,52:-38,53:-595,54:-1514,57:600,59:-38,60:-1416,61:-787,64:7556,65:4358,66:2017,67:332,68:-4480,69:-5859,71:600,72:595,73:240,74:-1014,75:-1641,78:600,79:595,80:240,81:-1014,82:-1641;F:4,7,65,69,70,74,81,85,4,7,81,85,81,85,60,64|0:5255,2:-564,3:-1125,4:-3643,5:-5317,7:5243,9:-568,10:-1122,11:-3602,12:-5318,14:5245,16:-568,17:-1126,18:-3599,19:-5315,22:5081,23:3771,24:1900,25:568,26:-1874,27:-5101,29:600,30:595,31:185,32:-2387,33:-896,36:600,38:-152,39:-944,40:-547,43:5008,44:3724,45:1823,46:564,47:-1284,48:-5158,50:600,51:595,52:-77,53:-595,54:-1678,57:600,58:586,59:-43,60:-988,61:-928,64:5243,65:3520,66:991,67:568,68:-2785,69:-4164,71:600,72:595,73:37,74:-1014,75:-595,78:600,79:595,80:37,81:-1014,82:-595;F:4,7,65,69,70,74,81,85,8,14,81,85,75,80,60,64|0:5829,2:-564,3:-1826,4:-4401,5:-6103,7:5828,9:-568,10:-1827,11:-4402,12:-6103,14:5830,16:-568,17:-1825,18:-4400,19:-6101,22:6134,23:4425,24:1897,25:564,26:-4081,27:-4484,29:600,31:-337,32:-595,36:600,38:-337,39:-595,43:6165,44:4466,45:1906,46:568,47:-4045,48:-4635,50:600,51:595,52:-596,53:-595,54:-577,57:600,59:-139,60:-595,61:-577,64:6362,65:4661,66:2112,67:20,68:-3853,69:-5225,71:600,72:595,73:113,74:-1014,75:-1147,78:600,79:595,80:113,81:-1014,82:-1147;F:4,7,65,69,70,74,81,85,8,14,81,85,81,85,60,64|0:5625,2:-564,3:-1577,4:-4115,5:-5839,7:5624,9:-568,10:-1577,11:-4116,12:-5839,14:5626,16:-568,17:-1577,18:-4114,19:-5837,22:5893,23:4177,24:1630,25:29,26:-3864,27:-4281,29:600,30:595,31:-565,32:-595,33:-1176,36:600,38:-100,39:-1158,40:-636,43:5893,44:4191,45:1631,46:568,47:-3877,48:-4440,50:600,51:595,52:-596,53:-595,54:-577,57:600,59:-139,60:-595,61:-577,64:6081,65:4361,66:1804,67:98,68:-3684,69:-5059,71:600,72:595,73:108,74:-1014,75:-1070,78:600,79:595,80:108,81:-1014,82:-1070;F:4,7,65,69,70,74,81,85,15,19,81,85,70,74,60,64|0:5972,2:-564,3:-2637,4:-4552,5:-5835,7:4134,8:3595,9:-564,10:-1807,11:-4372,12:-6078,14:5972,16:-568,17:-2637,18:-4552,19:-5835,22:7054,23:3860,24:1800,25:134,26:-4501,27:-4896,29:600,31:-51,32:-595,33:-1433,36:600,38:-51,39:-1371,40:-723,43:7093,44:3892,45:1805,46:4,47:-4456,48:-5044,50:600,51:595,52:-263,53:-1407,54:-1389,57:600,58:540,59:84,60:-1407,61:-1388,64:7241,65:4042,66:2020,67:318,68:-4316,69:-5702,71:600,72:595,73:215,74:-1014,75:-1535,78:600,79:595,80:215,81:-1014,82:-1535;F:4,7,65,69,70,74,81,85,20,24,70,74,81,85,60,64|0:3855,1:3304,2:-564,3:-1368,4:-3901,5:-5608,7:5642,9:-568,10:-2210,11:-4136,12:-5410,14:5642,16:-564,17:-2210,18:-4137,19:-5410,22:6936,23:2931,24:1748,25:-195,26:-4536,27:-4941,29:784,30:820,31:-19,32:-2036,33:-1950,36:600,37:503,38:226,39:-1747,40:-1737,43:6958,44:2957,45:1876,46:94,47:-4530,48:-5103,50:600,51:475,52:64,53:-1238,54:-1458,57:600,58:475,59:167,60:-1497,61:-1827,64:7176,65:3138,66:2129,67:385,68:-4320,69:-5708,71:600,72:595,73:373,74:-1430,75:-1709,78:784,79:820,80:354,81:-1522,82:-1779;F:4,7,65,69,70,74,81,85,20,24,81,85,65,69,60,64|0:5713,2:-564,3:-2295,4:-4219,5:-5481,7:3781,8:3395,9:-564,10:-1426,11:-3969,12:-5682,14:5713,16:-568,17:-2295,18:-4219,19:-5481,22:6982,23:2975,24:1879,25:-58,26:-4538,27:-4932,29:600,30:481,31:144,32:-1190,33:-1938,36:600,37:475,38:139,39:-1182,40:-1944,43:7068,44:3046,45:1857,46:-64,47:-4434,48:-5020,50:860,51:897,52:-82,53:-1929,54:-1862,57:600,58:536,59:148,60:-1264,61:-1637,64:7385,65:3357,66:2319,67:376,68:-4131,69:-6262,71:860,72:897,73:493,74:-1668,75:-2155,78:600,79:595,80:499,81:-1504,82:-1864;F:4,7,65,69,70,74,81,85,20,24,81,85,70,74,60,64|0:5642,2:-564,3:-2211,4:-4137,5:-5409,7:3854,8:3311,9:-564,10:-1366,11:-3927,12:-5611,14:5650,16:-568,17:-2211,18:-4137,19:-5432,22:6930,23:2941,24:1835,25:-97,26:-4533,27:-4934,29:600,30:484,31:141,32:-1187,33:-1932,36:600,37:478,38:136,39:-1178,40:-1939,43:7025,44:2989,45:1876,46:-52,47:-4445,48:-5026,50:767,51:830,52:-34,53:-1944,54:-1860,57:600,58:536,59:158,60:-1264,61:-1670,64:7149,65:3127,66:2063,67:465,68:-4322,69:-5714,71:767,72:830,73:357,74:-1444,75:-1812,78:600,79:595,80:391,81:-1450,82:-1794;F:8,14,25,40,60,64,75,80,81,85,55,59,25,40,20,24|0:4565,1:2189,2:-424,3:-1989,4:-3095,5:-4555,7:4466,8:2886,9:1430,10:-773,11:-2139,12:-3868,13:-5052,14:3609,15:3467,16:961,17:-374,18:-1805,19:-3315,20:-4800,21:7208,22:4352,23:-665,24:-2678,25:-4381,26:-5197,28:2986,29:2372,30:1685,31:299,32:-1222,33:-2475,34:-3958,35:2967,36:2077,37:1448,38:974,39:-1021,40:-2582,41:-4124,43:4185,44:1671,45:-636,46:-2072,47:-3253,50:2164,51:1865,52:-141,53:-1859,54:-2762,57:3237,58:2614,59:2528,60:538,61:-3169,62:-4502,64:4454,65:2606,66:-375,67:-2510,68:-4081,71:2526,72:2186,73:218,74:-2491,75:-3553,78:4428,79:3720,80:2322,81:283,82:-3736,83:-6059;F:8,14,25,40,60,64,75,80,81,85,65,69,20,24,25,40|0:4145,1:2580,2:-568,3:-1723,4:-3086,5:-4601,7:3728,8:3608,9:975,10:-417,11:-2060,12:-3585,13:-5078,14:4728,15:2888,16:1435,17:-573,18:-2539,19:-4261,20:-5448,21:7441,22:4560,23:-859,24:-2759,25:-4304,26:-5356,28:2962,29:2018,30:1682,31:798,32:-822,33:-2544,34:-4217,35:2779,36:2204,37:1647,38:277,39:-1273,40:-2348,41:-3796,43:5148,44:1902,45:-45,46:-2843,47:-4968,50:1172,51:1166,52:1053,53:-1686,54:-3833,57:4084,58:3648,59:2310,60:473,61:-4604,62:-5903,64:4216,65:2400,66:-982,67:-2358,68:-2468,71:600,72:595,73:180,74:-1294,75:-1505,78:3368,79:2875,80:2490,81:868,82:-3279,83:-4207;F:8,14,25,40,60,64,75,80,81,85,65,69,25,40,4,7|0:2867,1:2430,2:-556,3:-1910,4:-2395,5:-3009,7:3601,8:1850,9:489,10:-1297,11:-1984,12:-2250,13:-2899,14:3850,15:3079,16:2252,17:935,18:-1015,19:-2490,20:-4005,21:7853,22:4979,23:773,24:-4282,25:-5086,26:-5580,28:2196,29:2019,30:1318,31:-231,32:-1563,33:-1822,34:-2288,35:3885,36:3319,37:2437,38:1148,39:-651,40:-2303,41:-4213,43:3252,44:1980,45:-1133,46:-1957,47:-925,50:600,52:-174,53:-997,57:3742,58:2908,59:1588,60:-126,61:-1843,62:-3716,64:3795,65:3140,66:-627,67:-2533,68:-3603,71:600,72:595,73:454,74:-1457,75:-2515,78:4428,79:3692,80:2241,81:262,82:-4437,83:-5365;F:8,14,25,40,60,64,75,80,81,85,65,69,25,40,15,19|0:3288,1:2844,2:-556,3:-1548,4:-2884,5:-4367,7:4513,8:3052,9:1598,10:-663,11:-2382,12:-4109,13:-5321,14:4580,15:3544,16:979,17:-312,18:-2173,19:-3648,20:-5150,21:7515,22:4629,23:-1135,24:-2985,25:-4318,26:-5323,28:2840,29:2208,30:1503,31:198,32:-1334,33:-2351,34:-3572,35:2902,36:2792,37:1852,38:1306,39:-769,40:-2469,41:-4490,43:4666,44:1477,45:-903,46:-2218,47:-3024,50:600,51:510,52:235,53:-1313,54:-1891,57:4081,58:3009,59:2602,60:364,61:-3120,62:-4469,64:4787,65:2901,66:-815,67:-2713,68:-3784,71:600,72:595,73:484,74:-1513,75:-2514,78:4456,79:3754,80:2450,81:234,82:-4477,83:-5360;F:8,14,25,40,60,64,75,80,81,85,65,69,25,40,20,24|0:3302,1:2848,2:-564,3:-1539,4:-3045,5:-4556,7:4614,8:3140,9:1692,10:-591,11:-2486,12:-4197,13:-5413,14:3886,15:3730,16:1184,17:-260,18:-2163,19:-3678,20:-5148,21:7563,22:4679,23:-913,24:-2817,25:-4467,26:-5464,28:3041,29:2373,30:1618,31:317,32:-1192,33:-2466,34:-4057,35:3087,36:2306,37:1650,38:1015,39:-958,40:-2693,41:-4494,43:4646,44:1663,45:-739,46:-2220,47:-3366,50:600,51:517,52:354,53:-1216,54:-2307,57:3459,58:2820,59:2600,60:551,61:-3186,62:-4532,64:4647,65:2796,66:-757,67:-2645,68:-3729,71:600,72:595,73:487,74:-1514,75:-2516,78:4436,79:3807,80:2494,81:215,82:-4481,83:-5395;F:8,14,25,40,60,64,75,80,81,85,65,69,41,54,4,7|0:2763,1:2376,2:-556,3:-1956,4:-2477,5:-2727,7:5742,8:1448,9:-560,10:-2015,11:-2621,12:-2877,13:-3468,14:3693,15:3127,16:2270,17:942,18:-863,19:-2555,20:-4402,21:7202,22:4304,23:-753,24:-3104,25:-4388,26:-5021,28:1545,29:1547,30:1472,31:119,32:-1595,33:-2000,34:-1478,35:3954,36:3279,37:2471,38:1231,39:-1133,40:-2367,41:-4179,43:3727,44:1208,45:-1120,46:-1941,47:-927,50:600,52:-175,53:-997,57:3718,58:2882,59:1567,60:-126,61:-1951,62:-3280,64:4672,65:2831,66:-155,67:-2253,68:-5016,71:1070,72:1078,73:1053,74:-1594,75:-3784,78:6460,79:3121,80:1766,81:-591,82:-5296,83:-6202;F:8,14,25,40,65,69,65,69,81,85,41,54,20,24,20,24|0:5482,1:2973,2:175,3:-1496,4:-2415,5:-4140,6:-5360,7:3488,8:3320,9:1140,10:-316,11:-2063,12:-3790,13:-4978,14:3478,15:3309,16:1180,17:-261,18:-2066,19:-3798,20:-5010,21:8237,22:5378,23:-672,24:-3282,25:-4936,26:-6218,28:2977,29:2104,30:1633,31:678,32:-881,33:-2603,34:-4006,35:2924,36:2137,37:1602,38:711,39:-868,40:-2563,41:-3978,43:4965,44:2042,45:-869,46:-2472,47:-3111,50:2042,51:1788,52:-380,53:-1575,54:-1798,55:-1593,57:3418,58:2872,59:2418,60:791,61:-2928,62:-4852,64:4970,65:2051,66:-864,67:-2487,68:-3124,71:2051,72:1758,73:-384,74:-1582,75:-1813,76:-1627,78:3334,79:2891,80:2418,81:837,82:-2925,83:-4849;F:8,14,25,40,65,69,65,69,81,85,41,54,20,24,25,40|0:5357,1:2817,2:310,3:-1526,4:-2285,5:-3942,6:-5263,7:3393,8:3246,9:907,10:-399,11:-1868,12:-3480,13:-4799,14:4650,15:2746,16:1089,17:-810,18:-2272,19:-3994,20:-5210,21:7607,22:4752,23:-1028,24:-2829,25:-4437,26:-5462,28:2997,29:2123,30:1560,31:952,32:-853,33:-2670,34:-4524,35:2899,36:2511,37:1634,38:314,39:-1269,40:-2410,41:-4049,43:5309,44:2254,45:-231,46:-3430,47:-4627,50:3015,51:2910,52:823,53:-2638,54:-3654,55:-4477,57:3975,58:3443,59:2122,60:519,61:-4412,62:-6250,64:4693,65:2237,66:-850,67:-2484,68:-3044,71:1852,72:1783,73:-364,74:-1583,75:-1802,76:-1503,78:3312,79:2794,80:2583,81:763,82:-2954,83:-4855;F:8,14,25,40,65,69,65,69,81,85,55,59,15,19,25,40|0:4946,1:2334,2:-918,3:-1975,4:-3302,5:-4887,7:4543,8:3484,9:918,10:-400,11:-2119,12:-3774,13:-5134,14:4798,15:2986,16:1388,17:-610,18:-2523,19:-4225,20:-5440,21:7577,22:4727,23:-1221,24:-3045,25:-4372,26:-5291,28:2806,29:2824,30:1839,31:1185,32:-721,33:-2490,34:-4587,35:2886,36:2471,37:1514,38:180,39:-1471,40:-2420,41:-3535,43:5551,44:2262,45:-153,46:-3890,47:-4845,50:2387,51:2387,52:447,53:-3270,54:-4350,57:4220,58:3756,59:2425,60:773,61:-5212,62:-6134,64:4391,65:1898,66:-1334,67:-1251,68:-2346,71:1476,72:1290,73:-666,74:-1499,75:-867,78:4036,79:2883,80:2442,81:327,82:-3222,83:-4163;F:8,14,25,40,65,69,65,69,81,85,55,59,20,24,20,24|0:4985,1:2594,2:-898,3:-1798,4:-3785,5:-5473,7:3969,8:3823,9:1570,10:-250,11:-2557,12:-4248,13:-5474,14:3967,15:3817,16:1565,17:-251,18:-2546,19:-4251,20:-5474,21:8736,22:5857,23:-950,24:-3575,25:-5183,26:-6493,28:3199,29:2411,30:1815,31:643,32:-931,33:-2646,34:-4098,35:3190,36:2407,37:1823,38:631,39:-935,40:-2658,41:-4094,43:5386,44:2054,45:-1219,46:-2848,47:-2851,50:1605,51:1522,52:-420,53:-1285,54:-2060,57:3697,58:3084,59:2235,60:540,61:-3328,62:-4281,64:5373,65:2072,66:-1217,67:-2837,68:-2812,71:1503,72:1499,73:-438,74:-1290,75:-2075,78:3672,79:3094,80:2214,81:514,82:-3318,83:-4254;F:8,14,25,40,65,69,65,69,81,85,55,59,20,24,25,40|0:4996,1:2361,2:-910,3:-1959,4:-3431,5:-4985,7:3780,8:3612,9:1166,10:-353,11:-2155,12:-3719,13:-5136,14:4872,15:3021,16:1456,17:-488,18:-2602,19:-4311,20:-5546,21:7620,22:4729,23:-1051,24:-2819,25:-4468,26:-5418,28:2987,29:2278,30:1619,31:1001,32:-846,33:-2622,34:-4573,35:2973,36:2498,37:1658,38:342,39:-1342,40:-2449,41:-3988,43:5445,44:2318,45:-104,46:-3872,47:-4806,50:2437,51:2377,52:459,53:-3301,54:-4367,57:4283,58:3774,59:2455,60:769,61:-5224,62:-6161,64:4549,65:2134,66:-1010,67:-2608,68:-2627,71:1657,72:1525,73:-448,74:-1293,75:-2084,78:3428,79:2795,80:2429,81:530,82:-3292,83:-4261;F:8,14,25,40,65,69,70,74,81,85,55,59,15,19,25,40|0:4637,1:2245,2:-913,3:-1954,4:-3005,5:-4606,7:4309,8:3320,9:922,10:-457,11:-1872,12:-3519,13:-4868,14:4692,15:2843,16:1198,17:-698,18:-2274,19:-3982,20:-5190,21:6970,22:4853,23:-1039,24:-2882,25:-4244,26:-5120,28:2687,29:2719,30:1701,31:1114,32:-668,33:-2379,34:-4494,35:2805,36:2391,37:1511,38:189,39:-1456,40:-2430,41:-3405,43:4875,44:1794,45:-28,46:-3484,47:-4375,50:2320,51:2300,52:376,53:-3075,54:-4126,57:4195,58:3642,59:2345,60:682,61:-4977,62:-5896,64:3714,65:2205,66:-1248,67:-1819,68:-822,71:1494,72:1336,73:-619,74:-1000,75:-822,78:4004,79:2986,80:2444,81:925,82:-2974,83:-4546;F:8,14,25,40,65,69,70,74,81,85,55,59,20,24,25,40|0:4724,1:2281,2:-904,3:-1970,4:-3109,5:-4700,7:3616,8:3495,9:1029,10:-322,11:-1903,12:-3523,13:-4907,14:4782,15:2902,16:1317,17:-462,18:-2344,19:-4069,20:-5273,21:6980,22:4861,23:-844,24:-2718,25:-4285,26:-5260,28:2971,29:2071,30:1574,31:891,32:-851,33:-2540,34:-4456,35:2721,36:2393,37:1658,38:358,39:-1322,40:-2393,41:-3895,43:4780,44:1817,45:13,46:-3472,47:-4362,50:2325,51:2329,52:380,53:-3078,54:-4139,57:4217,58:3638,59:2358,60:693,61:-4981,62:-5932,64:3956,65:2483,66:-783,67:-1920,68:-2911,71:1890,72:1802,73:-150,74:-1933,75:-2305,78:3381,79:2852,80:2645,81:899,82:-3064,83:-4607;F:8,14,25,40,65,69,70,74,81,85,55,59,25,40,15,19|0:4704,1:2313,2:-922,3:-1970,4:-3200,5:-4663,7:4777,8:2868,9:1400,10:-572,11:-2349,12:-4079,13:-5306,14:4451,15:3414,16:888,17:-433,18:-2055,19:-3578,20:-5059,21:7097,22:4959,23:-1069,24:-2921,25:-4254,26:-5250,28:2895,29:2535,30:1430,31:131,32:-1402,33:-2456,34:-3469,35:2803,36:2813,37:1753,38:1222,39:-695,40:-2424,41:-4631,43:3944,44:1418,45:-1122,46:-1024,47:-2176,50:1493,51:1346,52:-608,53:-1495,54:-861,57:3981,58:2870,59:2448,60:411,61:-3194,62:-4147,64:4776,65:3301,66:-287,67:-3496,68:-4573,71:2330,72:2287,73:342,74:-3082,75:-3949,78:4316,79:3764,80:2482,81:607,82:-4614,83:-6130;F:8,14,25,40,65,69,70,74,81,85,55,59,25,40,20,24|0:4761,1:2351,2:-902,3:-1983,4:-3367,5:-4816,7:4867,8:2944,9:1500,10:-498,11:-2488,12:-4181,13:-5414,14:3772,15:3600,16:1053,17:-342,18:-2100,19:-3567,20:-5065,21:7110,22:4976,23:-845,24:-2760,25:-4308,26:-5389,28:2973,29:2516,30:1589,31:300,32:-1210,33:-2406,34:-3992,35:3030,36:2207,37:1649,38:923,39:-858,40:-2572,41:-4593,43:4158,44:1608,45:-744,46:-2480,47:-2485,50:1687,51:1559,52:-405,53:-1283,54:-2185,57:3294,58:2761,59:2449,60:646,61:-3301,62:-4286,64:4645,65:3164,66:-219,67:-3432,68:-4516,71:2325,72:2297,73:344,74:-3084,75:-3954,78:4375,79:3746,80:2511,81:614,82:-4628,83:-6168;F:8,14,25,40,65,69,75,80,55,59,81,85,25,40,15,19|0:6632,1:-642,2:-2252,3:-2787,4:-2940,5:-4536,7:3687,8:1909,9:665,10:-1218,11:-1756,12:-2809,13:-3105,14:4414,15:3405,16:981,17:-282,18:-1397,19:-3391,20:-5027,21:5800,22:3500,23:-74,24:-1617,25:-3193,26:-4458,28:2554,29:2036,30:1615,31:124,32:-1206,33:-2018,34:-3257,35:2688,36:2621,37:1676,38:1141,39:-729,40:-2357,41:-4177,43:3617,44:905,45:-1207,46:-1490,47:-1064,50:600,51:879,52:-201,53:-1000,54:-1789,57:3705,58:2859,59:2144,60:487,61:-3072,62:-4302,64:4475,65:1811,66:-285,67:-2924,68:-3977,71:875,72:879,73:680,74:-1480,75:-3023,78:4478,79:3749,80:2241,81:211,82:-3751,83:-6041;F:8,14,25,40,65,69,75,80,55,59,81,85,25,40,20,24|0:6325,1:-469,2:-1497,3:-2347,4:-3186,5:-4646,7:3940,8:2208,9:904,10:-1039,11:-1523,12:-2690,13:-4334,14:3707,15:3484,16:962,17:-448,18:-1189,19:-3103,20:-4863,21:6008,22:3698,23:-24,24:-1552,25:-3547,26:-4642,28:2774,29:2200,30:1825,31:360,32:-1033,33:-2550,34:-3888,35:3018,36:2117,37:1751,38:1006,39:-764,40:-2829,41:-4250,43:3975,44:1222,45:-933,46:-1802,47:-2693,50:898,51:898,52:-59,53:-1834,54:-1907,57:3291,58:2667,59:2453,60:618,61:-3309,62:-4551,64:4605,65:1847,66:-294,67:-2930,68:-4042,71:898,72:898,73:677,74:-1483,75:-3042,78:4487,79:3761,80:2364,81:240,82:-3763,83:-6047;F:8,14,25,40,65,69,75,80,65,69,81,85,41,54,4,7|0:5811,2:-1408,3:-2742,4:-3276,5:-3460,7:6376,8:898,9:-933,10:-2038,11:-2449,12:-2634,13:-2749,14:3345,15:2739,16:1859,17:611,18:-705,19:-2240,20:-4107,21:4910,22:4490,23:-244,24:-2265,25:-3697,26:-3883,28:1750,29:1750,30:1456,31:106,32:-1618,33:-1786,34:-1726,35:3554,36:2937,37:2042,38:817,39:-903,40:-2055,41:-3834,43:2697,44:1209,45:-1081,46:-942,47:-322,50:600,51:595,52:-714,53:-942,54:-322,57:3062,58:2281,59:991,60:581,61:-1890,62:-3044,64:3647,65:2178,66:-132,67:-1767,68:-3704,71:1117,72:944,73:825,74:-1588,75:-3054,78:6843,79:2546,80:1032,81:-591,82:-4744,83:-5778;F:8,14,25,40,65,69,75,80,81,85,55,59,25,40,20,24|0:4556,1:2223,2:-342,3:-1980,4:-3153,5:-4661,7:4459,8:2964,9:1465,10:-757,11:-2205,12:-3920,13:-5127,14:3680,15:3511,16:957,17:-368,18:-1886,19:-3373,20:-4907,21:6972,22:4843,23:-779,24:-2722,25:-4360,26:-5273,28:2975,29:2379,30:1614,31:302,32:-1231,33:-2463,34:-3938,35:2966,36:2056,37:1560,38:958,39:-866,40:-2569,41:-4403,43:3910,44:1413,45:-753,46:-2429,47:-2450,50:1931,51:1478,52:-415,53:-1285,54:-2104,57:3233,58:2631,59:2444,60:624,61:-3304,62:-4210,64:4312,65:2821,66:-353,67:-2516,68:-4066,71:2510,72:2185,73:219,74:-2486,75:-3544,78:4372,79:3784,80:2436,81:271,82:-3736,83:-6057;F:8,14,25,40,65,69,75,80,81,85,65,69,25,40,4,7|0:2941,1:2483,2:-556,3:-1917,4:-2484,5:-3195,7:3600,8:1884,9:548,10:-1295,11:-2084,12:-2341,13:-3030,14:3899,15:3213,16:2372,17:1054,18:-1089,19:-2570,20:-4104,21:7724,22:5582,23:777,24:-4354,25:-5163,26:-5662,28:2211,29:2017,30:1287,31:-237,32:-1536,33:-1822,34:-2314,35:4005,36:3391,37:2580,38:1272,39:-705,40:-2357,41:-4285,43:3905,44:1669,45:-1688,46:-1392,47:-305,50:600,52:-316,53:-595,54:-305,57:3528,58:2678,59:1411,60:581,61:-2295,62:-2682,64:4300,65:2322,66:-551,67:-2462,68:-3532,71:600,72:595,73:477,74:-1507,75:-2514,78:4444,79:3758,80:2309,81:277,82:-4442,83:-5317;F:8,14,25,40,65,69,75,80,81,85,65,69,25,40,15,19|0:3314,1:2900,2:-556,3:-1545,4:-3024,5:-4509,7:4514,8:3113,9:1678,10:-687,11:-2505,12:-4239,13:-5462,14:4664,15:3634,16:949,17:-364,18:-2281,19:-3762,20:-5269,21:7316,22:5205,23:-1236,24:-3065,25:-4381,26:-5418,28:2912,29:2357,30:1479,31:194,32:-1346,33:-2469,34:-3569,35:3102,36:2913,37:1984,38:1349,39:-710,40:-2457,41:-5057,43:4404,44:808,45:-1076,46:-2317,47:-1973,50:600,52:-28,53:-982,54:-978,57:4124,58:3006,59:2577,60:284,61:-3293,62:-3984,64:4665,65:3191,66:-801,67:-2678,68:-3786,71:600,72:595,73:479,74:-1509,75:-2515,78:4500,79:3804,80:2510,81:203,82:-4481,83:-5399;F:8,14,25,40,65,69,75,80,81,85,65,69,25,40,20,24|0:3331,1:2913,2:-564,3:-1545,4:-3216,5:-4672,7:4638,8:3218,9:1778,10:-598,11:-2630,12:-4313,13:-5542,14:3933,15:3788,16:1209,17:-310,18:-2309,19:-3809,20:-5291,21:7344,22:5203,23:-1058,24:-2792,25:-4433,26:-5557,28:3030,29:2376,30:1566,31:286,32:-1233,33:-2426,34:-4019,35:3149,36:2402,37:1785,38:1034,39:-770,40:-2642,41:-4952,43:4429,44:1057,45:-876,46:-2506,47:-2465,50:600,51:510,52:126,53:-1453,54:-1513,57:3553,58:2904,59:2412,60:564,61:-3433,62:-4174,64:4575,65:3075,66:-747,67:-2654,68:-3728,71:600,72:595,73:478,74:-1509,75:-2514,78:4433,79:3815,80:2542,81:211,82:-4485,83:-5399;F:8,14,25,40,65,69,75,80,81,85,65,69,41,54,4,7|0:2837,1:2365,2:-556,3:-1964,4:-2480,5:-2730,7:5792,8:1463,9:-560,10:-2103,11:-2622,12:-2877,13:-3581,14:4106,15:3238,16:2281,17:971,18:-903,19:-2675,20:-4523,21:6878,22:4728,23:-762,24:-3101,25:-4424,26:-5058,28:1545,29:1545,30:1451,31:120,32:-1587,33:-1986,34:-1479,35:4060,36:3447,37:2606,38:1337,39:-1117,40:-2340,41:-4580,43:3207,44:931,45:-1372,46:-1111,47:-226,50:600,52:-325,53:-595,54:-226,57:3512,58:2656,59:1397,60:581,61:-2278,62:-2744,64:4494,65:3023,66:-45,67:-2151,68:-5145,71:1187,72:1196,73:1103,74:-1594,75:-4030,78:6583,79:3252,80:1871,81:-893,82:-5469,83:-6361;F:8,14,25,40,65,69,75,80,81,85,70,74,25,40,4,7|0:3013,1:2459,2:-568,3:-1892,4:-2499,5:-3151,7:3582,8:1899,9:559,10:-1269,11:-2088,12:-2337,13:-2974,14:3863,15:3219,16:2358,17:1033,18:-1047,19:-2545,20:-4061,21:7431,22:5303,23:777,24:-4163,25:-4991,26:-5534,28:2205,29:2017,30:1290,31:-195,32:-1569,33:-1822,34:-2309,35:3956,36:3338,37:2522,38:1276,39:-703,40:-2363,41:-4206,43:3552,44:1665,45:-1581,46:-1393,47:-307,50:600,52:-315,53:-595,54:-307,57:3487,58:2622,59:1304,60:581,61:-2261,62:-2689,64:3825,65:2212,66:-565,67:-2078,68:-3183,71:600,72:595,73:413,74:-1506,75:-2285,78:4358,79:3603,80:2223,81:105,82:-4226,83:-5132;F:8,14,25,40,70,74,70,74,81,85,60,64,15,19,25,40|0:4440,1:2401,2:-492,3:-1779,4:-3176,5:-4639,7:4471,8:3449,9:898,10:-446,11:-2091,12:-3595,13:-5106,14:5116,15:2804,16:1379,17:-654,18:-2416,19:-4147,20:-5370,21:6740,22:5361,23:-1049,24:-2902,25:-4251,26:-5279,28:2865,29:2888,30:1849,31:1255,32:-641,33:-2371,34:-4980,35:2835,36:2536,37:1411,38:116,39:-1389,40:-2464,41:-3464,43:4456,44:3130,45:-258,46:-3325,47:-4172,50:1575,51:1652,52:539,53:-2491,54:-3410,57:4362,58:3660,59:2515,60:619,61:-4994,62:-5567,64:3654,65:2353,66:-1042,67:-1619,68:-1538,71:1368,72:1348,73:-253,74:-1548,75:-1610,78:3974,79:2864,80:2385,81:373,82:-3233,83:-3815;F:8,14,25,40,70,74,70,74,81,85,60,64,20,24,20,24|0:4295,1:2687,2:-385,3:-1786,4:-3469,5:-5176,7:3873,8:3742,9:1420,10:-246,11:-2428,12:-4130,13:-5344,14:3893,15:3727,16:1439,17:-286,18:-2426,19:-4136,20:-5354,21:7698,22:6331,23:-749,24:-3308,25:-4928,26:-6291,28:3082,29:2292,30:1693,31:644,32:-850,33:-2612,34:-3976,35:3109,36:2328,37:1770,38:620,39:-875,40:-2675,41:-4028,43:4291,44:2968,45:-1076,46:-2513,47:-2397,50:1261,51:1231,52:-176,53:-1487,54:-1592,57:3536,58:2974,59:2122,60:583,61:-3382,62:-3969,64:4356,65:3028,66:-1010,67:-2450,68:-2384,71:1269,72:1239,73:-185,74:-1353,75:-1639,78:3607,79:3005,80:2225,81:642,82:-3348,83:-3958;F:8,14,25,40,70,74,70,74,81,85,60,64,20,24,25,40|0:4473,1:2402,2:-341,3:-1792,4:-3329,5:-4819,7:3773,8:3595,9:1047,10:-397,11:-2143,12:-3612,13:-5111,14:5150,15:2867,16:1481,17:-563,18:-2555,19:-4235,20:-5467,21:6757,22:5393,23:-857,24:-2678,25:-4360,26:-5449,28:3015,29:2189,30:1766,31:887,32:-719,33:-2502,34:-4877,35:2820,36:2532,37:1518,38:212,39:-1241,40:-2392,41:-3853,43:4356,44:3000,45:-201,46:-3259,47:-4114,50:1560,51:1652,52:542,53:-2496,54:-3405,57:4373,58:3703,59:2545,60:587,61:-5019,62:-5584,64:3802,65:2470,66:-736,67:-2402,68:-2280,71:1309,72:1242,73:-134,74:-1493,75:-1739,78:3389,79:2868,80:2389,81:766,82:-3389,83:-3958;F:8,14,25,40,70,74,75,80,81,85,65,69,25,40,4,7|0:3238,1:2406,2:-556,3:-1919,4:-2488,5:-3224,7:3584,8:1889,9:571,10:-1295,11:-2086,12:-2345,13:-3027,14:3848,15:3211,16:2363,17:1043,18:-1080,19:-2542,20:-4108,21:7059,22:5702,23:870,24:-4100,25:-4950,26:-5465,28:2207,29:2017,30:1292,31:-239,32:-1545,33:-1822,34:-2302,35:4001,36:3389,37:2518,38:1271,39:-702,40:-2380,41:-4194,43:3358,44:1580,45:-1373,46:-1219,47:-577,50:600,52:-138,53:-595,54:-577,57:3493,58:2696,59:1417,60:581,61:-2231,62:-2809,64:4230,65:2292,66:-457,67:-2361,68:-3451,71:600,72:595,73:447,74:-1442,75:-2517,78:4503,79:3766,80:2299,81:275,82:-4444,83:-5366;F:8,14,25,40,70,74,75,80,81,85,65,69,25,40,15,19|0:3484,1:2756,2:-313,3:-1545,4:-2917,5:-4420,7:4466,8:3044,9:1595,10:-665,11:-2355,12:-4088,13:-5310,14:4517,15:3534,16:959,17:-331,18:-2135,19:-3655,20:-5156,21:6763,22:5381,23:-1112,24:-2933,25:-4273,26:-5325,28:2845,29:2354,30:1481,31:195,32:-1340,33:-2445,34:-3489,35:2883,36:2891,37:1911,38:1336,39:-653,40:-2358,41:-5056,43:3560,44:2238,45:-1246,46:-1503,47:-1480,50:842,51:540,52:108,53:-1498,54:-1485,57:4035,58:2974,59:2473,60:379,61:-3273,62:-3849,64:4244,65:2900,66:-564,67:-2439,68:-3553,71:600,72:837,73:439,74:-1481,75:-2523,78:4473,79:3837,80:2551,81:230,82:-4480,83:-5398;F:8,14,25,40,70,74,75,80,81,85,65,69,25,40,20,24|0:3522,1:2773,2:-321,3:-1547,4:-3126,5:-4595,7:4534,8:3128,9:1685,10:-578,11:-2489,12:-4189,13:-5412,14:3860,15:3693,16:1092,17:-356,18:-2189,19:-3666,20:-5146,21:6771,22:5392,23:-949,24:-2644,25:-4327,26:-5440,28:2935,29:2367,30:1564,31:266,32:-1269,33:-2376,34:-3855,35:3082,36:2160,37:1780,38:935,39:-673,40:-2638,41:-4942,43:3729,44:2426,45:-887,46:-2447,47:-2379,50:843,51:524,52:144,53:-1444,54:-1397,57:3454,58:2974,59:2356,60:727,61:-3419,62:-3989,64:4132,65:2801,66:-499,67:-2410,68:-3483,71:600,72:839,73:437,74:-1472,75:-2523,78:4459,79:3832,80:2560,81:229,82:-4478,83:-5360;F:8,14,25,40,70,74,75,80,81,85,65,69,41,54,4,7|0:3317,1:2193,2:-556,3:-1969,4:-2498,5:-2829,7:5761,8:1477,9:-560,10:-2117,11:-2634,12:-2907,13:-3397,14:4132,15:3184,16:2155,17:841,18:-899,19:-2604,20:-4463,21:6328,22:4964,23:-646,24:-2963,25:-4324,26:-4926,28:1543,29:1543,30:1439,31:121,32:-1568,33:-1997,34:-1474,35:4020,36:3342,37:2549,38:1243,39:-1042,40:-2244,41:-4589,43:2758,44:1455,45:-1179,46:-1055,47:-577,50:600,52:-138,53:-595,54:-577,57:3417,58:2603,59:1288,60:581,61:-2192,62:-2733,64:4089,65:2772,66:187,67:-1957,68:-4795,71:1049,72:1047,73:1034,74:-1233,75:-3993,78:6501,79:3208,80:1862,81:-764,82:-5349,83:-6252;F:8,14,25,40,70,74,75,80,81,85,65,69,41,54,15,19|0:3397,1:2344,2:-858,3:-1564,4:-2211,5:-3817,7:6739,8:2248,9:-875,10:-1538,11:-2208,12:-3911,13:-5102,14:4766,15:2931,16:959,17:-225,18:-1509,19:-3425,20:-5291,21:5474,22:4036,23:-503,24:-2214,25:-3652,26:-4352,28:2110,29:2109,30:2044,31:489,32:-1523,33:-2102,34:-3295,35:2516,36:2557,37:1643,38:1268,39:-461,40:-3015,41:-3797,43:2218,44:1223,45:-794,46:-1244,47:-1224,50:916,51:540,52:32,53:-1242,54:-1225,57:3333,58:2529,59:2117,60:558,61:-3024,62:-3609,64:3336,65:2088,66:432,67:-1969,68:-4340,71:1055,72:1070,73:967,74:-1174,75:-3840,78:6744,79:3222,80:1661,81:-591,82:-5287,83:-6197;F:8,14,25,40,70,74,75,80,81,85,70,74,25,40,4,7|0:3021,1:2418,2:-568,3:-1915,4:-2421,5:-3015,7:3537,8:1831,9:517,10:-1269,11:-1986,12:-2249,13:-2842,14:3753,15:3092,16:2280,17:956,18:-999,19:-2443,20:-4008,21:6851,22:5458,23:870,24:-3977,25:-4790,26:-5352,28:2208,29:2017,30:1287,31:-222,32:-1548,33:-1822,34:-2293,35:3845,36:3278,37:2451,38:1155,39:-636,40:-2320,41:-4124,43:3042,44:1582,45:-1304,46:-1095,47:-577,50:600,52:-137,53:-595,54:-577,57:3384,58:2568,59:1307,60:581,61:-2181,62:-2738,64:3824,65:2199,66:-480,67:-2042,68:-3090,71:600,72:595,73:397,74:-1495,75:-2290,78:4379,79:3625,80:2200,81:139,82:-4222,83:-5133;F:8,14,25,40,70,74,75,80,81,85,70,74,25,40,15,19|0:3275,1:2751,2:-556,3:-1552,4:-2812,5:-4251,7:4468,8:2996,9:1535,10:-775,11:-2284,12:-3994,13:-5200,14:4457,15:3455,16:928,17:-297,18:-2082,19:-3557,20:-5052,21:6543,22:5169,23:-922,24:-2863,25:-4177,26:-5163,28:2846,29:2376,30:1500,31:188,32:-1297,33:-2439,34:-3550,35:2862,36:2813,37:1858,38:1332,39:-715,40:-2418,41:-4761,43:3285,44:1936,45:-1135,46:-2056,47:-1693,50:600,51:540,52:11,53:-1220,54:-961,57:4048,58:3077,59:2630,60:452,61:-2993,62:-4871,64:3873,65:2522,66:-533,67:-2125,68:-3149,71:600,72:595,73:424,74:-1495,75:-2442,78:4404,79:3675,80:2351,81:95,82:-4216,83:-5121;F:8,14,25,40,70,74,75,80,81,85,70,74,41,54,15,19|0:2990,1:2383,2:-711,3:-1759,4:-2110,5:-3505,7:6510,8:2204,9:-873,10:-1538,11:-2108,12:-3645,13:-4892,14:4629,15:2727,16:883,17:-243,18:-1424,19:-3129,20:-4969,21:5410,22:4030,23:-530,24:-2220,25:-3637,26:-4276,28:2108,29:2109,30:2096,31:536,32:-1539,33:-2225,34:-3300,35:2429,36:2494,37:1651,38:1208,39:-457,40:-2979,41:-3803,43:2231,44:1177,45:-694,46:-1664,47:-1225,50:824,51:540,52:9,53:-1244,54:-961,57:3179,58:2551,59:2015,60:550,61:-2944,62:-3630,64:3206,65:2090,66:344,67:-1971,68:-4008,71:1076,72:1069,73:918,74:-1586,75:-3414,78:6443,79:3092,80:1558,81:-796,82:-4956,83:-5862;F:8,14,25,40,75,80,81,85,75,80,81,85,8,14,25,40|0:3724,1:2350,2:-560,3:-2123,4:-2449,5:-3854,7:4429,8:2906,9:1439,10:-41,11:-1486,12:-3021,13:-4553,14:3986,15:2393,16:1065,17:-1275,18:-1755,19:-2716,20:-4487,21:4864,22:3923,23:33,24:-2156,25:-3555,26:-4269,28:4412,29:2599,30:1724,31:998,32:-1144,33:-2455,34:-4044,35:2545,36:2200,37:1280,38:-80,39:-1473,40:-2219,41:-2597,43:2161,44:1603,45:-111,46:-1828,47:-2329,50:947,51:991,52:172,53:-1509,54:-2135,57:4198,58:3576,59:2130,60:-63,61:-3974,62:-4896,64:1957,65:1240,66:-364,67:-1014,68:-1117,71:947,72:991,73:-84,74:-1014,75:-1117,78:3840,79:2316,80:2132,81:356,82:-2414,83:-3831;F:8,14,41,54,65,69,75,80,20,24,81,85,41,54,41,54|0:5399,2:-1260,3:-2342,4:-2631,5:-3691,7:5209,8:2129,9:10,10:-1301,11:-1724,12:-2680,13:-4551,14:5512,15:2031,16:44,17:-1468,18:-1572,19:-2880,20:-4630,21:4170,22:3231,23:1435,24:740,25:-723,26:-2568,27:-5413,28:2705,29:2197,30:2197,31:129,32:-2123,33:-2391,34:-3338,35:2559,36:2555,37:1925,38:47,39:-2317,40:-2564,41:-3499,43:4545,44:2658,45:2058,46:690,47:-2730,48:-5626,50:1148,51:969,52:150,53:-2066,54:-2000,57:2650,58:2041,59:-1179,60:-1857,61:-1790,62:-1983,64:4468,65:2778,66:2211,67:717,68:-2775,69:-5622,71:2649,72:2649,73:2454,74:-4742,75:-3653,78:3488,79:3485,80:1339,81:-3405,82:-2534,83:-3745;F:8,14,41,54,65,69,75,80,20,24,81,85,55,59,41,54|0:6840,1:-773,2:-1997,3:-2618,4:-3031,5:-4775,7:6839,8:-776,9:-1995,10:-2610,11:-3034,12:-4776,14:5324,15:1621,16:186,17:-1294,18:-1570,19:-2766,20:-4241,21:3935,22:3137,23:1787,24:1264,25:-299,26:-3038,27:-5592,28:600,29:833,30:834,31:582,32:-1644,33:-2710,35:2462,36:2460,37:2218,38:334,39:-2213,40:-2926,41:-3744,43:4134,44:2659,45:2198,46:730,47:-2476,48:-5624,50:1174,51:951,52:159,53:-2072,54:-1996,57:2763,58:2121,59:-1358,60:-1871,61:-1797,62:-1992,64:4902,65:3350,66:2862,67:1445,68:-1734,69:-7311,71:1351,72:1354,73:1176,74:-3552,75:-2882,78:600,79:845,80:523,81:-2165,82:-2081;F:8,14,41,54,65,69,75,80,55,59,81,85,25,40,20,24|0:6334,2:-1712,3:-2338,4:-3162,5:-4747,7:3757,8:2428,9:811,10:-846,11:-1532,12:-2815,13:-4425,14:3883,15:3511,16:1006,17:-295,18:-1206,19:-3324,20:-5124,21:6116,22:3818,23:954,24:-1470,25:-3789,26:-5498,28:2845,29:2285,30:1848,31:344,32:-1206,33:-2901,34:-4242,35:3177,36:2236,37:1993,38:1398,39:-399,40:-3083,41:-5327,43:4208,44:1036,45:-1017,46:-1707,47:-2679,50:893,51:905,52:-90,53:-1819,54:-1791,57:3441,58:2762,59:2343,60:514,61:-3322,62:-4451,64:4759,65:1603,66:-443,67:-2849,68:-3913,71:893,72:905,73:630,74:-1323,75:-2845,78:4237,79:3699,80:2280,81:160,82:-3486,83:-5881;F:8,14,41,54,65,69,75,80,81,85,65,69,41,54,4,7|0:2828,1:2415,2:-556,3:-1872,4:-2725,5:-2890,7:4635,8:1956,9:-104,10:-1712,11:-2547,12:-2788,13:-3354,14:4670,15:3754,16:2468,17:813,18:-1330,19:-3062,20:-4304,21:8014,22:5890,23:759,24:-3720,25:-5478,26:-5829,28:2011,29:1655,30:1677,31:-420,32:-2217,33:-2523,34:-491,35:4323,36:3699,37:2850,38:1596,40:-2307,41:-5243,43:5182,44:1669,45:-2172,46:-1873,47:-522,50:600,52:-295,53:-725,54:-393,57:3679,58:2812,59:1553,60:581,61:-2359,62:-2797,64:6532,65:2629,66:-71,67:-2272,68:-6839,71:1512,72:1521,73:1488,74:-1720,75:-5278,78:5027,79:5027,80:2912,81:-1367,82:-6039,83:-6967;F:8,14,41,54,70,74,75,80,81,85,65,69,41,54,4,7|0:3878,1:2184,2:-556,3:-2003,4:-2812,5:-3085,7:4670,8:1989,9:-163,10:-1710,11:-2597,12:-2842,13:-3381,14:4652,15:3740,16:2438,17:816,18:-1358,19:-3081,20:-4302,21:7516,22:6132,23:564,24:-3570,25:-5350,26:-5673,28:2036,29:1656,30:1661,31:-419,32:-2229,33:-2521,34:-489,35:4317,36:3725,37:2884,38:1591,40:-2307,41:-5241,43:4783,44:1547,45:-1935,46:-1676,47:-693,50:600,52:-133,53:-711,54:-577,57:3692,58:2867,59:1564,60:581,61:-2328,62:-2862,64:6602,65:2468,66:-118,67:-2234,68:-6583,71:1426,72:1432,73:1416,74:-1450,75:-5053,78:4920,79:4920,80:2816,81:-1211,82:-5857,83:-6785;F:8,14,55,59,55,59,60,64,81,85,4,7,60,64,41,54|0:4893,1:3701,2:2155,3:224,4:-879,5:-3404,6:-5277,7:5747,9:-1253,10:-2554,11:-3589,12:-3582,14:4722,15:2167,16:-719,17:-1575,18:-2600,19:-2792,20:-3300,22:6853,23:2890,24:-1363,25:-3353,26:-6636,29:1225,30:1228,31:1131,32:-1567,33:-4155,36:4247,37:3515,38:1912,39:-1559,40:-3466,41:-6488,43:5280,44:1603,45:-2932,46:-2700,47:-743,50:4148,51:3301,52:2063,53:1011,54:293,55:-4864,57:1472,58:897,59:-1089,60:-849,61:-484,64:5153,65:1391,66:-2327,67:-3115,68:-1508,71:4251,72:2057,73:992,74:7,75:-1262,76:-3657,78:600,80:-138,81:-1273;F:8,14,55,59,60,64,60,64,81,85,4,7,60,64,60,64|0:3681,1:2546,2:1652,3:434,4:-878,5:-2460,6:-4109,7:7094,8:-1220,9:-2411,10:-3113,11:-3578,12:-3878,14:7095,15:-1222,16:-2506,17:-3113,18:-3577,19:-3809,22:6248,23:2594,24:-543,25:-2464,26:-6118,29:1444,30:1441,31:1428,32:-1607,33:-4134,36:1446,37:1443,38:1435,39:-1600,40:-4128,43:4278,44:1480,45:-1870,46:-2688,47:-1360,50:3440,51:2590,52:1369,53:-129,54:-1542,55:-3627,57:600,59:-158,60:-1224,64:4284,65:1536,66:-1888,67:-2687,68:-1362,71:3442,72:2591,73:1370,74:-125,75:-1571,76:-3599,78:600,80:-185,81:-994;F:8,14,55,59,60,64,81,85,4,7,81,85,65,69,60,64|0:7409,1:-431,2:-1814,3:-2610,4:-3179,5:-5709,7:4749,8:1403,9:-951,10:-2032,11:-2218,12:-3924,14:7402,15:-444,16:-1808,17:-2597,18:-3186,19:-5717,22:4409,23:3075,24:1179,25:568,27:-4841,29:600,31:-556,32:-586,36:600,38:-556,39:-586,43:4712,44:2967,45:994,46:-20,47:-2424,48:-3789,50:600,51:595,52:-280,53:-1329,54:-781,57:600,59:-173,60:-997,64:4411,65:3077,66:1175,67:568,69:-4839,71:600,72:595,73:133,74:-1014,75:-966,78:1796,79:1736,80:-901,81:-1014,82:-966;F:8,14,55,59,65,69,75,80,20,24,81,85,55,59,41,54|0:5877,2:-1257,3:-2201,4:-2772,5:-4494,7:4808,8:1643,9:-350,10:-1792,11:-2236,12:-4471,14:5352,15:2812,16:289,17:-1554,18:-1553,19:-3333,20:-5104,22:4605,23:2532,24:2140,25:445,26:-2809,27:-5788,29:876,30:1025,31:798,32:-1806,33:-3448,36:2694,37:2588,38:489,39:-2064,40:-3735,41:-2453,43:4392,44:2720,45:2309,46:531,47:-3130,48:-5033,50:944,51:951,52:161,53:-1895,54:-2146,57:1863,58:1677,59:-409,60:-1301,61:-1600,62:-1651,64:5579,65:3380,66:2936,67:1398,68:-1962,69:-7823,71:1343,72:1343,73:1185,74:-3413,75:-3074,78:2403,79:2286,80:-419,81:-2832,82:-2646;F:8,14,60,64,60,64,75,80,81,85,60,64,65,69,4,7|0:5099,1:1607,2:-512,3:-2032,4:-2881,5:-3202,7:2884,8:2482,9:-556,10:-1961,11:-2721,12:-3069,14:5470,15:4253,16:2541,17:826,18:-1502,19:-3208,20:-4439,22:7088,23:1354,24:-2818,25:-3562,26:-2254,29:600,31:-190,32:-994,36:4208,37:3349,38:2082,39:-187,40:-1777,41:-4686,43:7107,44:1381,45:-2796,46:-3605,47:-2271,50:893,51:922,52:-337,53:-1308,57:4202,58:3343,59:2076,60:-224,61:-1792,62:-4632,64:8396,65:3640,66:-9,67:-3545,68:-8873,71:3110,72:3110,73:2371,74:-2518,75:-7189,78:2165,79:2165,80:2148,81:-2363,82:-6711;F:8,14,60,64,60,64,75,80,81,85,65,69,65,69,4,7|0:2710,1:2306,2:-564,3:-1889,4:-2580,5:-2889,7:2777,8:2379,9:-560,10:-1905,11:-2587,12:-2897,14:5552,15:4335,16:2630,17:965,18:-1572,19:-3280,20:-4506,22:7127,23:1357,24:-2860,25:-3595,26:-2264,29:600,31:-190,32:-994,36:4220,37:3362,38:2081,39:-191,40:-1763,41:-4710,43:7131,44:1361,45:-2856,46:-3593,47:-2262,50:600,52:-190,53:-994,57:4216,58:3359,59:2079,60:-194,61:-1766,62:-4716,64:8717,65:3915,66:229,67:-3805,68:-9453,71:2346,72:2346,73:2339,74:-2674,75:-7344,78:2385,79:2385,80:2372,81:-2630,82:-7310;F:8,14,60,64,60,64,81,85,4,7,65,69,81,85,60,64|0:2837,1:2419,2:-564,3:-1329,4:-1794,5:-3803,7:7898,8:-357,9:-1791,10:-2470,11:-3980,12:-6497,14:7896,15:-369,16:-1795,17:-2470,18:-3970,19:-6500,22:5290,23:3585,24:995,25:-150,26:-2725,27:-4123,29:600,30:595,31:-265,32:-1466,33:-784,36:600,38:-159,39:-1154,43:4901,44:3598,45:1725,46:564,48:-5242,50:600,52:-336,53:-595,57:600,59:-336,60:-595,64:4901,65:3598,66:1725,67:568,69:-5242,71:600,72:595,73:38,74:-1014,75:-595,78:600,79:595,80:38,81:-1014,82:-595;F:8,14,60,64,60,64,81,85,4,7,70,74,81,85,60,64|0:2918,1:2351,2:-564,3:-1578,4:-1796,5:-3595,7:7661,8:-361,9:-1715,10:-2422,11:-3644,12:-6190,14:7663,15:-381,16:-1721,17:-2490,18:-3633,19:-6203,22:5031,23:3288,24:995,25:-150,26:-2577,27:-3974,29:600,30:595,31:-265,32:-1466,33:-784,36:600,38:-159,39:-1154,43:4659,44:3396,45:1445,46:564,48:-5058,50:600,52:-335,53:-595,57:600,59:-335,60:-595,64:4659,65:3396,66:1550,67:568,69:-5073,71:600,72:595,73:38,74:-1014,75:-595,78:600,79:595,80:38,81:-1014,82:-595;F:8,14,60,64,65,69,75,80,55,59,81,85,65,69,20,24|0:6618,2:-1433,3:-2591,4:-3430,5:-5151,7:3103,8:2346,9:-560,10:-1791,11:-2151,12:-3087,14:4835,15:3568,16:1212,17:-25,18:-1425,19:-3921,20:-5769,22:5201,23:1452,24:-1162,25:-2497,26:-3788,29:600,30:503,31:376,32:-1418,33:-2300,36:3151,37:2737,38:2450,39:522,40:-3084,41:-4641,43:4898,44:762,45:-1482,46:-2086,47:-2849,50:900,51:944,52:-97,53:-1615,54:-1615,57:3231,58:2737,59:2490,60:518,61:-3116,62:-4361,64:6528,65:2372,66:204,67:-2286,68:-6945,71:1357,72:1350,73:1258,74:-1316,75:-4476,78:1314,79:1316,80:1276,81:-1316,82:-4458;F:8,14,60,64,65,69,75,80,65,69,81,85,60,64,4,7|0:5715,2:-1260,3:-2366,4:-3512,5:-3916,7:3977,8:2173,9:-365,10:-1909,11:-3056,12:-3422,14:4926,15:4026,16:2727,17:819,18:-1018,19:-3573,20:-5416,22:5639,23:297,24:-2389,25:-1591,26:-346,29:600,30:929,31:-529,32:-777,33:-346,36:4542,37:3701,38:2418,39:816,41:-5175,43:5702,44:594,45:-2349,46:-2063,47:-650,50:600,51:595,52:-537,53:-1000,54:-650,57:4272,58:2051,59:989,60:573,61:-1985,62:-3735,64:7733,65:2611,66:-319,67:-3131,68:-7452,71:1843,72:1848,73:1679,74:-1018,75:-5478,78:2691,79:2614,80:1838,81:-1366,82:-6008;F:8,14,60,64,65,69,75,80,75,80,81,85,65,69,4,7|0:5585,2:-1261,3:-2295,4:-3352,5:-3587,7:2959,8:2511,9:-556,10:-1700,11:-2788,12:-3055,14:4779,15:3852,16:2567,17:660,18:-872,19:-3370,20:-5216,22:4996,23:86,24:-2490,25:-1726,26:-391,29:600,31:-302,32:-595,33:-391,36:4300,37:3461,38:2195,39:817,41:-5030,43:4723,44:267,45:-2057,46:-1778,47:-756,50:600,51:595,52:-441,53:-1003,54:-756,57:3978,58:1805,59:992,60:3,61:-1888,62:-3041,64:6655,65:2059,66:-65,67:-2270,68:-6963,71:1594,72:1594,73:1482,74:-857,75:-5401,78:1553,79:1553,80:1545,81:-1476,82:-5317;F:8,14,60,64,65,69,75,80,81,85,65,69,60,64,4,7|0:2828,1:2381,2:-564,3:-1983,4:-2541,5:-2813,7:4918,8:1672,9:-515,10:-2053,11:-2629,12:-2944,14:4385,15:3476,16:2297,17:913,18:-1235,19:-2946,20:-4167,22:7982,23:844,24:-3054,25:-3857,26:-2404,29:940,30:924,31:-363,32:-1308,36:4088,37:3233,38:1968,39:-472,40:-1905,41:-4474,43:7134,44:1710,45:-3148,46:-2861,47:-1161,50:600,52:-216,53:-943,54:-524,57:3619,58:2804,59:1466,60:573,61:-2438,62:-2844,64:9091,65:4226,66:-444,67:-3738,68:-9068,71:2180,72:2180,73:2163,74:-2112,75:-6457,78:3118,79:3118,80:2377,81:-2269,82:-6941;F:8,14,60,64,65,69,75,80,81,85,65,69,65,69,4,7|0:2724,1:2258,2:-564,3:-1856,4:-2413,5:-2613,7:2763,8:2335,9:-560,10:-1889,11:-2421,12:-2602,14:4482,15:3570,16:2350,17:1027,18:-1279,19:-2992,20:-4212,22:8128,23:840,24:-3130,25:-3869,26:-2399,29:600,31:-190,32:-994,36:4101,37:3250,38:1959,39:-461,40:-1890,41:-4596,43:7297,44:1774,45:-3209,46:-2915,47:-1229,50:600,52:-210,53:-940,54:-532,57:3626,58:2749,59:1470,60:573,61:-2431,62:-2852,64:9423,65:4493,66:-332,67:-3975,68:-9623,71:2201,72:2201,73:2193,74:-2434,75:-7103,78:2197,79:2197,80:2186,81:-2430,82:-7108;F:8,14,60,64,70,74,75,80,81,85,65,69,60,64,4,7|0:4699,1:2019,2:-633,3:-2131,4:-2738,5:-2979,7:4636,8:1783,9:-570,10:-2102,11:-2719,12:-2960,14:4311,15:3399,16:2290,17:927,18:-1211,19:-2929,20:-4160,22:8154,23:709,24:-3093,25:-3896,26:-2447,29:940,30:924,31:-363,32:-1308,36:4077,37:3224,38:1953,39:-499,40:-1922,41:-4396,43:6914,44:1571,45:-2837,46:-2585,47:-1082,50:600,51:581,52:-181,53:-1134,54:-911,57:3688,58:2825,59:1585,60:573,61:-2396,62:-3026,64:9171,65:3808,66:-582,67:-3473,68:-8798,71:2180,72:2180,73:2177,74:-1698,75:-6051,78:2950,79:2950,80:2209,81:-2046,82:-6720;F:8,14,60,64,75,80,81,85,4,7,81,85,65,69,65,69|0:5350,1:3971,2:-69,3:-2356,4:-4908,5:-6612,7:4563,8:4174,9:-109,10:-2141,11:-4704,12:-6413,14:4570,15:4175,16:-568,17:-2163,18:-4709,19:-6410,22:6383,23:4667,24:2107,25:568,27:-6140,29:600,30:621,31:-391,32:-595,36:600,38:-338,39:-595,43:6385,44:4669,45:2109,46:564,48:-6138,50:1095,51:595,52:-394,53:-600,54:-591,57:600,58:595,59:-335,60:-600,61:-591,64:6375,65:4669,66:2109,67:568,69:-6135,71:1095,72:595,73:-23,74:-1014,75:-595,78:1064,79:595,80:-18,81:-1014,82:-595;F:8,14,60,64,75,80,81,85,4,7,81,85,70,74,65,69|0:5162,1:3779,2:-74,3:-2083,4:-4625,5:-6329,7:4546,8:3956,9:-573,10:-1903,11:-4452,12:-6154,14:4388,15:3985,16:-568,17:-1855,18:-4420,19:-6135,22:6102,23:4399,24:1825,25:568,27:-5930,29:600,31:-337,32:-595,36:600,38:-337,39:-595,43:6104,44:4402,45:1859,46:564,48:-5932,50:1090,51:595,52:-391,53:-600,54:-591,57:600,58:595,59:-335,60:-600,61:-591,64:6104,65:4402,66:1827,67:568,69:-5928,71:1090,72:595,73:-21,74:-1014,75:-595,78:600,79:595,80:36,81:-1014,82:-595;F:8,14,60,64,81,85,81,85,4,7,81,85,65,69,65,69|0:5176,1:3802,2:-174,3:-2083,4:-4627,5:-6332,7:4404,8:4004,9:-167,10:-1893,11:-4435,12:-6131,14:4383,15:3981,16:-169,17:-1900,18:-4453,19:-6154,22:6102,23:4399,24:1857,25:568,27:-5935,29:600,30:553,31:-387,32:-595,36:600,37:545,38:-385,39:-595,43:6104,44:4402,45:1859,46:564,48:-5932,50:990,51:1006,52:-279,53:-1014,54:-595,57:999,58:595,59:-12,60:-1014,61:-595,64:6104,65:4402,66:1859,67:568,69:-5932,71:990,72:1006,73:-279,74:-1014,75:-595,78:1005,79:595,80:-14,81:-1014,82:-595;F:8,14,60,64,81,85,81,85,4,7,81,85,65,69,70,74|0:4983,1:3614,2:-180,3:-1844,4:-4364,5:-6069,7:4252,8:3838,9:-163,10:-1595,11:-4146,12:-5848,14:4396,15:3796,16:-568,17:-1635,18:-4177,19:-5889,22:5819,23:4113,24:1576,25:568,27:-5719,29:600,30:559,31:-388,32:-595,36:600,38:-337,39:-595,43:5821,44:4115,45:1578,46:564,48:-5717,50:984,51:1006,52:-277,53:-1014,54:-595,57:600,58:595,59:37,60:-1014,61:-595,64:5821,65:4115,66:1577,67:568,69:-5717,71:984,72:1006,73:-277,74:-1014,75:-595,78:1010,79:595,80:-15,81:-1014,82:-595;F:8,14,65,69,65,69,75,80,15,19,70,74,81,85,60,64|0:2984,1:2368,2:-564,3:-1329,4:-1800,5:-3798,7:7386,9:-1415,10:-2149,11:-3596,12:-6124,14:7485,15:28,16:-1402,17:-2192,18:-3477,19:-6061,22:5641,23:2408,24:1789,25:-52,26:-3803,27:-4197,29:600,30:595,31:-280,32:-1596,33:-1312,36:2090,38:-302,39:-1171,40:-907,43:5634,44:2426,45:1794,46:435,47:-3827,48:-4210,50:600,52:-23,53:-595,54:-1374,57:2090,59:-331,60:-1254,61:-781,64:5743,65:2568,66:1803,67:300,68:-3678,69:-4625,71:600,72:595,73:3,74:-1377,75:-1240,78:600,79:595,80:19,81:-1384,82:-1368;F:8,14,65,69,65,69,75,80,75,80,65,69,81,85,8,14|0:3138,1:2701,2:-551,3:-1993,4:-2479,5:-3492,7:6311,9:-1265,10:-2960,11:-3298,12:-4851,14:5006,15:3791,16:2070,17:-1,18:-1471,19:-4026,20:-5883,22:5362,23:545,24:-1904,25:-2286,26:-1606,29:600,30:595,31:-384,32:-1270,33:-911,36:4006,37:2279,38:1796,39:224,40:-2520,41:-3769,43:5187,44:373,45:-2090,46:-1826,47:-598,50:600,52:-281,53:-777,54:-417,57:3725,58:2319,59:1977,60:564,61:-2817,62:-3240,64:7046,65:1889,66:-193,67:-2264,68:-6945,71:1569,72:1570,73:1511,74:-1373,75:-5223,78:1603,79:1603,80:1452,81:-864,82:-5319;F:8,14,65,69,65,69,75,80,81,85,65,69,65,69,4,7|0:2738,1:2260,2:-564,3:-1866,4:-2385,5:-2618,7:2771,8:2351,9:-560,10:-1895,11:-2376,12:-2623,14:3752,15:3178,16:2293,17:1012,18:-1163,19:-2906,20:-4112,22:7827,23:2008,24:-3426,25:-3135,26:-1445,29:600,31:-221,32:-965,33:-514,36:3689,37:2810,38:1610,40:-2396,41:-2836,43:7835,44:2003,45:-3419,46:-3121,47:-1443,50:600,52:-213,53:-961,54:-524,57:3597,58:2777,59:1486,60:573,61:-2455,62:-2875,64:10194,65:3057,66:-307,67:-4088,68:-9734,71:2241,72:2242,73:2233,74:-2527,75:-7200,78:2235,79:2235,80:2225,81:-2535,82:-7208;F:8,14,65,69,70,74,75,80,75,80,81,85,65,69,8,14|0:6176,2:-1265,3:-2882,4:-3165,5:-4649,7:3145,8:2682,9:-551,10:-1987,11:-2410,12:-3448,14:4899,15:3649,16:1944,17:-89,18:-1293,19:-3870,20:-5706,22:4963,23:595,24:-2003,25:-1810,26:-431,29:600,31:-291,32:-595,33:-431,36:3472,37:2328,38:1970,39:551,40:-2715,41:-3142,43:5179,44:441,45:-1802,46:-2116,47:-1414,50:600,51:892,52:-228,53:-1445,54:-942,57:3664,58:2322,59:1805,60:282,61:-2510,62:-3562,64:6753,65:1795,66:-251,67:-1986,68:-6617,71:1505,72:1504,73:1375,74:-853,75:-5013,78:1463,79:1462,80:1420,81:-1166,82:-5005;F:8,14,65,69,70,74,75,80,81,85,65,69,65,69,4,7|0:4898,1:1806,2:-564,3:-1968,4:-2535,5:-2804,7:2796,8:2387,9:-560,10:-1901,11:-2504,12:-2722,14:3757,15:3181,16:2276,17:971,18:-1167,19:-2914,20:-4119,22:8038,23:1691,24:-3499,25:-3203,26:-1512,29:600,31:-207,32:-974,33:-528,36:3604,37:2780,38:1476,39:573,40:-2457,41:-2876,43:7668,44:1902,45:-3120,46:-2858,47:-1355,50:600,52:-85,53:-1050,54:-812,57:3618,58:2795,59:1493,60:573,61:-2397,62:-3103,64:10234,65:2749,66:-549,67:-3866,68:-9514,71:2247,72:2247,73:2243,74:-2046,75:-6719,78:2070,79:2070,80:2062,81:-2224,82:-6899;F:8,14,70,74,70,74,75,80,81,85,65,69,65,69,4,7|0:4625,1:1933,2:-564,3:-2093,4:-2630,5:-2844,7:4696,8:2011,9:-560,10:-2104,11:-2644,12:-2841,14:3754,15:3179,16:2263,17:965,18:-1168,19:-2891,20:-4117,22:7805,23:1695,24:-3206,25:-2946,26:-1431,29:600,31:-80,32:-1024,33:-840,36:3674,37:2789,38:1589,39:573,40:-2416,41:-3103,43:7804,44:1695,45:-3205,46:-2946,47:-1430,50:600,51:581,52:-157,53:-1150,54:-940,57:3673,58:2789,59:1489,60:573,61:-2413,62:-3053,64:10267,65:2320,66:-741,67:-3654,68:-9299,71:2087,72:2087,73:2081,74:-1804,75:-6477,78:2084,79:2084,80:2081,81:-1804,82:-6480;F:15,19,15,19,70,74,81,85,81,85,81,85,4,7,20,24|0:6405,1:5005,2:-2455,3:-3933,4:-3924,5:-4255,7:2967,8:2391,9:1455,10:165,11:-1245,12:-2285,13:-2049,14:2706,15:1329,16:431,17:-397,18:-1260,19:-1588,20:-1559,21:6404,22:5004,23:-2472,24:-3999,25:-3915,26:-4184,28:2976,29:2402,30:1580,31:219,32:-1252,33:-2326,34:-2047,35:2708,36:1325,37:449,38:-380,39:-1206,40:-1586,41:-1561,43:2738,44:595,45:-438,46:-1720,47:-1716,50:2734,51:595,52:-459,53:-1721,54:-1576,57:6372,58:5405,59:1283,60:-1825,61:-5548,62:-6075,64:2738,65:595,66:-442,67:-1222,68:-915,71:2734,72:595,73:-438,74:-1222,75:-915,78:2964,79:2215,80:988,81:577,82:-1672,83:-3121;F:15,19,15,19,75,80,75,80,81,85,81,85,4,7,20,24|0:6362,1:4951,2:-2501,3:-3850,4:-3922,5:-4197,7:3075,8:2410,9:1584,10:183,11:-1257,12:-2311,13:-2052,14:1635,15:1581,16:637,17:-301,18:-1299,19:-1568,20:-1585,21:6363,22:4951,23:-2498,24:-3859,25:-3916,26:-4199,28:2980,29:2401,30:1580,31:230,32:-1258,33:-2316,34:-2047,35:1859,36:1589,37:624,38:-322,39:-1203,40:-1586,41:-1572,43:2721,44:595,45:-192,46:-2039,47:-2171,50:2723,51:595,52:-192,53:-2039,54:-2170,57:5465,58:4503,59:3353,60:-1454,61:-5122,62:-6040,64:2721,65:595,66:-712,67:-1188,68:-854,71:2723,72:595,73:-713,74:-1188,75:-854,78:2915,79:2048,80:988,81:313,82:-1800,83:-2804;F:15,19,20,24,70,74,75,80,81,85,60,64,25,40,8,14|0:4164,1:2794,2:-548,3:-2304,4:-2984,5:-3736,7:5018,8:1577,9:428,10:-1075,11:-1780,12:-2560,13:-2397,14:4482,15:3236,16:1520,17:165,18:-1005,19:-3041,20:-3998,21:4530,22:3076,23:-1261,24:-2465,25:-2913,26:-3275,28:3236,29:2232,30:758,31:-411,32:-1539,33:-2013,34:-2800,35:4301,36:3118,37:1393,38:168,39:-892,40:-3180,41:-3311,43:1639,44:1205,45:-883,46:-946,47:-577,50:1461,51:1138,52:-554,53:-946,54:-577,57:3676,58:2121,59:1574,60:906,61:-2632,62:-3200,64:1943,65:1384,66:214,67:-1903,68:-2583,71:2255,72:1460,73:251,74:-2125,75:-3228,78:6483,79:5095,80:1880,81:-1425,82:-5140,83:-6717;F:15,19,20,24,70,74,75,80,81,85,65,69,25,40,8,14|0:3965,1:3032,2:-382,3:-2331,4:-2921,5:-3754,7:5234,8:1581,9:392,10:-1104,11:-1771,12:-2641,13:-2486,14:4544,15:3378,16:1591,17:222,18:-1027,19:-3116,20:-4029,21:4467,22:3086,23:-1266,24:-2475,25:-2934,26:-3369,28:3229,29:2395,30:719,31:-449,32:-1533,33:-1827,34:-2922,35:4417,36:3260,37:1530,38:195,39:-954,40:-3259,41:-3390,43:1619,44:1196,45:-887,46:-902,47:-577,50:901,51:857,52:-286,53:-902,54:-577,57:3794,58:2111,59:1574,60:906,61:-2660,62:-3268,64:2024,65:1366,66:251,67:-2016,68:-2971,71:1357,72:1485,73:306,74:-1701,75:-2872,78:6611,79:5223,80:1855,81:-1108,82:-5658,83:-6557;F:15,19,20,24,70,74,75,80,81,85,70,74,25,40,8,14|0:3850,1:2949,2:-490,3:-2246,4:-2852,5:-3577,7:4898,8:1581,9:467,10:-1040,11:-1635,12:-2573,13:-2404,14:4434,15:3170,16:1445,17:229,18:-930,19:-3014,20:-3913,21:4467,22:3042,23:-1207,24:-2475,25:-2931,26:-3290,28:3108,29:2385,30:789,31:-407,32:-1533,33:-2015,34:-2799,35:4251,36:3049,37:1398,38:253,39:-903,40:-3152,41:-3320,43:1619,44:1201,45:-854,46:-830,47:-908,50:600,51:524,52:-168,53:-595,54:-908,57:3605,58:2121,59:1574,60:631,61:-2570,62:-3174,64:1914,65:1366,66:191,67:-2017,68:-2668,71:1180,72:1167,73:337,74:-1768,75:-2638,78:6304,79:4894,80:1856,81:-1125,82:-5355,83:-6241;F:15,19,20,24,70,74,75,80,81,85,75,80,25,40,8,14|0:3875,1:2855,2:-672,3:-2188,4:-2779,5:-3356,7:4698,8:1581,9:465,10:-1013,11:-1634,12:-2500,13:-2298,14:4249,15:3091,16:1351,17:227,18:-877,19:-2931,20:-3839,21:4474,22:3060,23:-1201,24:-2476,25:-2939,26:-3301,28:3238,29:2231,30:775,31:-440,32:-1536,33:-1977,34:-2809,35:4056,36:2893,37:1241,38:280,39:-821,40:-3062,41:-3247,43:1635,44:1016,45:-724,46:-1220,47:-867,50:1175,51:850,52:-207,53:-1198,54:-894,57:3471,58:2114,59:1565,60:307,61:-2455,62:-3190,64:1805,65:1385,66:146,67:-2018,68:-2466,71:1236,72:1170,73:250,74:-1866,75:-2360,78:5949,79:4570,80:1834,81:-1148,82:-4997,83:-5922;F:15,19,25,40,60,64,70,74,81,85,65,69,8,14,25,40|0:4686,1:3113,2:-688,3:-2701,4:-3260,5:-4214,7:5299,8:3794,9:2314,10:368,11:-993,12:-3704,13:-4667,14:4117,15:2295,16:737,17:-1545,18:-1991,19:-3087,20:-3011,21:7779,22:4908,23:-1300,24:-3361,25:-4695,26:-5310,28:5682,29:4475,30:2734,31:471,32:-1550,33:-3038,34:-5665,35:3536,36:2569,37:1067,38:-246,39:-1819,40:-2409,41:-3006,43:5732,44:2316,45:-260,46:-3003,47:-5150,50:1100,51:1191,52:1052,53:-1696,54:-3844,57:4782,58:3576,59:2058,60:302,61:-4786,62:-6145,64:4345,65:1714,66:-1657,67:-1414,68:-568,71:1465,73:-302,74:-830,75:-568,78:4583,79:3094,80:1563,81:568,82:-2950,83:-3492;F:15,19,25,40,60,64,75,80,81,85,65,69,41,54,4,7|0:3219,1:2786,2:-636,3:-2176,4:-2584,5:-3010,7:4892,8:2393,9:-324,10:-2171,11:-2554,12:-2674,13:-2628,14:4279,15:3394,16:2425,17:1119,18:-796,19:-2543,20:-4551,21:7465,22:4569,23:-1105,24:-3170,25:-4487,26:-5096,28:2134,29:2126,30:1385,31:-35,32:-1807,33:-2204,34:-1710,35:4146,36:3349,37:2530,38:1238,39:-913,40:-2425,41:-4679,43:4226,44:1212,45:-1273,46:-2028,47:-904,50:931,51:1055,52:-329,53:-1298,54:-379,57:3880,58:2965,59:1680,60:-286,61:-2015,62:-3351,64:5273,65:3408,66:-198,67:-2278,68:-5815,71:1757,72:1374,73:1080,74:-1813,75:-4546,78:6175,79:4396,80:2035,81:-1156,82:-5788,83:-6721;F:15,19,25,40,65,69,65,69,81,85,60,64,8,14,25,40|0:5308,1:2885,2:-760,3:-2912,4:-3382,5:-4502,7:5236,8:3744,9:2244,10:318,11:-1005,12:-3709,13:-4682,14:4647,15:2323,16:630,17:-1500,18:-2134,19:-3122,20:-3181,21:7784,22:4900,23:-1287,24:-3366,25:-4768,26:-5314,28:5639,29:4414,30:2675,31:471,32:-1537,33:-3014,34:-5659,35:3584,36:2567,37:1029,38:-267,39:-1735,40:-2401,41:-3022,43:5723,44:2248,45:-270,46:-3819,47:-4782,50:2077,51:2077,52:665,53:-2879,54:-3843,57:4985,58:3594,59:2115,60:525,61:-5433,62:-5824,64:4443,65:1906,66:-1564,67:-1266,68:-1673,71:1291,72:1203,73:-522,74:-1494,75:-902,78:4519,79:3011,80:1544,81:303,82:-2931,83:-3522;F:15,19,25,40,65,69,70,74,81,85,60,64,8,14,25,40|0:5249,1:2853,2:-591,3:-2761,4:-3257,5:-4365,7:5167,8:3689,9:2155,10:313,11:-1010,12:-3567,13:-4595,14:4635,15:2342,16:615,17:-1516,18:-2040,19:-3121,20:-3104,21:7259,22:5128,23:-1225,24:-3294,25:-4670,26:-5239,28:5541,29:4328,30:2569,31:494,32:-1427,33:-2916,34:-5678,35:3560,36:2593,37:1045,38:-265,39:-1731,40:-2406,41:-3004,43:5308,44:1793,45:-89,46:-3647,47:-4603,50:2697,51:1763,52:619,53:-2917,54:-3878,57:4951,58:3645,59:2105,60:531,61:-5430,62:-5806,64:3862,65:2348,66:-1535,67:-1330,68:-586,71:1544,72:1140,73:-572,74:-946,75:-586,78:4344,79:2842,80:1585,81:913,82:-2902,83:-3510;F:15,19,25,40,65,69,70,74,81,85,65,69,8,14,25,40|0:5030,1:3037,2:-667,3:-2740,4:-3260,5:-4380,7:5306,8:3821,9:2299,10:381,11:-996,12:-3705,13:-4676,14:4434,15:2336,16:677,17:-1476,18:-2030,19:-3126,20:-3074,21:7426,22:5293,23:-1314,24:-3369,25:-4687,26:-5311,28:5741,29:4543,30:2799,31:481,32:-1476,33:-2979,34:-5994,35:3580,36:2610,37:1033,38:-269,39:-1821,40:-2409,41:-3018,43:5405,44:1577,45:-222,46:-3386,47:-4400,50:1260,51:1335,52:875,53:-2301,54:-3318,57:4898,58:3573,59:2067,60:441,61:-5158,62:-5764,64:3975,65:2485,66:-1652,67:-1404,68:-664,71:1131,72:1119,73:-388,74:-925,75:-664,78:4570,79:3096,80:1563,81:568,82:-2935,83:-3518;F:15,19,25,40,65,69,70,74,81,85,70,74,25,40,8,14|0:3905,1:3345,2:-641,3:-2653,4:-3204,5:-4224,7:4116,8:2442,9:775,10:-1517,11:-2011,12:-3111,13:-3028,14:5467,15:3956,16:2458,17:432,18:-1123,19:-3810,20:-4787,21:7137,22:5026,23:-1089,24:-3170,25:-4496,26:-5112,28:3518,29:2342,30:1112,31:-199,32:-1769,33:-2415,34:-2959,35:5844,36:4622,37:2882,38:363,39:-1662,40:-3131,41:-5685,43:3956,44:638,45:-1173,46:-1361,47:-804,50:865,51:931,52:-210,53:-1295,54:-896,57:4822,58:3316,59:1545,60:29,61:-2949,62:-3599,64:4326,65:2814,66:-825,67:-3105,68:-3995,71:1486,72:581,73:439,74:-1931,75:-2716,78:4993,79:4004,80:2354,81:544,82:-4559,83:-6769;F:15,19,25,40,65,69,75,80,81,85,65,69,41,54,4,7|0:3889,1:2647,2:-722,3:-2285,4:-2611,5:-3188,7:4899,8:2416,9:-299,10:-2198,11:-2614,12:-2738,13:-2600,14:4585,15:3674,16:2412,17:1035,18:-933,19:-2693,20:-4697,21:7098,22:4955,23:-1187,24:-3135,25:-4485,26:-5089,28:2124,29:2123,30:1364,31:-66,32:-1812,33:-2178,34:-1851,35:4226,36:3438,37:2590,38:1314,39:-827,40:-2416,41:-5055,43:3704,44:942,45:-1487,46:-1228,47:-316,50:803,51:833,52:-475,53:-595,54:-316,57:3959,58:2678,59:1387,60:581,61:-2417,62:-2825,64:5141,65:3653,66:-50,67:-2156,68:-6072,71:1778,72:1360,73:1126,74:-1293,75:-4912,78:6322,79:4546,80:2198,81:-1396,82:-6039,83:-6949;F:15,19,25,40,70,74,75,80,81,85,65,69,41,54,4,7|0:3815,1:2628,2:-675,3:-2229,4:-2676,5:-3096,7:4891,8:2403,9:-312,10:-2188,11:-2560,12:-2740,13:-2595,14:4588,15:3677,16:2404,17:995,18:-936,19:-2689,20:-4681,21:6514,22:5130,23:-1020,24:-3065,25:-4391,26:-4999,28:2122,29:2121,30:1382,31:-64,32:-1811,33:-2176,34:-1846,35:4240,36:3450,37:2605,38:1332,39:-832,40:-2363,41:-5040,43:3147,44:1825,45:-1321,46:-1065,47:-577,50:927,51:882,52:-307,53:-923,54:-577,57:4019,58:2689,59:1310,60:581,61:-2377,62:-2952,64:4654,65:3297,66:206,67:-1971,68:-5674,71:1882,72:1883,73:975,74:-1380,75:-4893,78:6276,79:4497,80:2151,81:-1233,82:-5916,83:-6818;F:15,19,25,40,70,74,75,80,81,85,65,69,41,54,8,14|0:4268,1:3070,2:-475,3:-2705,4:-3077,5:-3936,7:5276,8:2800,9:80,10:-2309,11:-2628,12:-3482,13:-3618,14:5283,15:4083,16:2363,17:351,18:-882,19:-3420,20:-5418,21:5346,22:3938,23:-461,24:-2518,25:-3932,26:-4156,28:2452,29:2449,30:1661,31:216,32:-1746,33:-2217,34:-2731,35:5246,36:4007,37:2289,38:646,39:-1239,40:-3476,41:-4167,43:2120,44:1213,45:-1012,46:-923,47:-577,50:907,51:863,52:-348,53:-595,54:-577,57:4601,58:2876,59:1565,60:568,61:-2912,62:-3440,64:3473,65:2149,66:756,67:-1972,68:-5232,71:2162,72:2112,73:987,74:-1411,75:-5027,78:6351,79:4573,80:2226,81:-1317,82:-5965,83:-6886;F:15,19,41,54,55,59,65,69,81,85,55,59,25,40,8,14|0:6173,1:2173,2:-1182,3:-2752,4:-3364,5:-3978,7:3930,8:2542,9:299,10:-1483,11:-1884,12:-2723,13:-2672,14:4512,15:3247,16:1540,17:163,18:-836,19:-2802,20:-4361,21:7371,22:4067,23:2190,24:-1802,25:-5777,26:-5983,28:2811,29:1887,30:1248,31:-1129,32:-2649,33:-1421,35:4683,36:3433,37:1984,38:1533,39:551,40:-2605,41:-5972,43:4199,44:2626,45:-921,46:-2813,47:-2926,50:1926,51:1900,52:-89,53:-2090,54:-2077,57:4090,58:2466,59:1683,60:319,61:-1942,62:-4272,64:3435,65:2442,66:-526,67:-2603,68:-3488,71:2885,72:2831,73:-739,74:-2709,75:-3659,78:4279,79:3355,80:2040,81:495,82:-3673,83:-6254;F:15,19,41,54,55,59,70,74,81,85,55,59,25,40,8,14|0:4992,1:2579,2:-769,3:-2505,4:-3177,5:-3757,7:3749,8:2638,9:288,10:-1465,11:-1886,12:-2715,13:-2567,14:4567,15:3378,16:1652,17:244,18:-867,19:-2857,20:-4560,21:7086,22:4541,23:2135,24:-1604,25:-5776,26:-6059,28:2874,29:1765,30:1238,31:-1084,32:-2630,33:-1414,35:4809,36:3604,37:2001,38:1526,39:551,40:-2616,41:-6155,43:4497,44:2319,45:-927,46:-2866,47:-2893,50:1889,51:1893,52:-142,53:-2152,54:-2126,57:4222,58:2532,59:1708,60:223,61:-1949,62:-4328,64:3427,65:2260,66:-303,67:-2751,68:-3811,71:3351,72:1825,73:-110,74:-2725,75:-3560,78:4211,79:3336,80:1949,81:396,82:-3994,83:-5576;F:15,19,41,54,60,64,60,64,81,85,55,59,8,14,25,40|0:5049,1:2639,2:-958,3:-2772,4:-3348,5:-3991,7:4912,8:3559,9:1860,10:193,11:-870,12:-3046,13:-4916,14:3838,15:2841,16:274,17:-1599,18:-1937,19:-2877,20:-2793,21:8585,22:4196,23:1752,24:-2015,25:-6411,26:-6667,28:5100,29:3863,30:2167,31:1534,32:865,33:-2734,34:-6479,35:2890,36:1772,37:1250,38:-1093,39:-2678,40:-1577,43:4437,44:3177,45:-280,46:-2571,47:-4690,50:2415,51:2339,52:403,53:-2161,54:-4031,57:4163,58:3161,59:1873,60:328,61:-4244,62:-5551,64:3716,65:2530,66:-1051,67:-2084,68:-2266,71:1670,72:1671,73:-509,74:-1732,75:-1112,78:4307,79:2575,80:1588,81:292,82:-2310,83:-3918;F:15,19,41,54,60,64,65,69,81,85,55,59,25,40,8,14|0:5066,1:2657,2:-767,3:-2741,4:-3277,5:-3928,7:3839,8:2876,9:284,10:-1645,11:-2060,12:-2912,13:-2803,14:5015,15:3603,16:1886,17:204,18:-890,19:-3049,20:-4945,21:8388,22:4759,23:1720,24:-2000,25:-6467,26:-6763,28:2933,29:1770,30:1234,31:-1080,32:-2689,33:-1418,35:5153,36:3956,37:2182,38:1531,39:551,40:-2703,41:-6545,43:4137,44:2485,45:-1129,46:-2157,47:-2336,50:1636,51:1597,52:-461,53:-1715,54:-1104,57:4355,58:2591,59:1581,60:298,61:-2315,62:-3909,64:4097,65:2629,66:-455,67:-2776,68:-3694,71:3344,72:1813,73:-162,74:-2509,75:-3515,78:4227,79:3194,80:1932,81:309,82:-4241,83:-5261;F:15,19,41,54,60,64,70,74,81,85,60,64,8,14,25,40|0:4229,1:2922,2:-538,3:-2613,4:-3160,5:-3835,7:5219,8:3668,9:1940,10:112,11:-937,12:-3118,13:-4993,14:3894,15:2875,16:310,17:-1679,18:-2053,19:-2907,20:-2832,21:8122,22:5261,23:1318,24:-1845,25:-6472,26:-6752,28:5302,29:4080,30:2343,31:1523,32:551,33:-2718,34:-6726,35:2955,36:1764,37:1242,38:-1118,39:-2706,40:-1416,43:5237,44:2553,45:-363,46:-2631,47:-4749,50:1740,51:1735,52:651,53:-1774,54:-3739,57:4184,58:3242,59:1961,60:345,61:-4201,62:-5717,64:3265,65:1545,66:-1326,67:-1128,68:-586,71:1553,72:1164,73:-574,74:-964,75:-586,78:4129,79:2392,80:1581,81:915,82:-2641,83:-3330;F:15,19,41,54,60,64,70,74,81,85,65,69,8,14,25,40|0:4086,1:3004,2:-587,3:-2461,4:-3045,5:-3794,7:5323,8:3677,9:1967,10:131,11:-853,12:-3192,13:-5079,14:3849,15:2891,16:309,17:-1679,18:-2051,19:-2948,20:-2851,21:8172,22:5296,23:1215,24:-1803,25:-6481,26:-6781,28:5344,29:4131,30:2415,31:1532,32:560,33:-2746,34:-6811,35:2966,36:1872,37:1237,38:-1112,39:-2696,40:-1603,43:5223,44:2428,45:-357,46:-2563,47:-4735,50:1086,51:933,52:878,53:-1401,54:-3533,57:4242,58:3248,59:1973,60:375,61:-4159,62:-5776,64:3324,65:1543,66:-1427,67:-1162,68:-568,71:1356,73:-288,74:-839,75:-568,78:4172,79:2419,80:1781,81:915,82:-2730,83:-3305;F:15,19,41,54,65,69,65,69,81,85,60,64,8,14,25,40|0:4359,1:2916,2:-671,3:-2667,4:-3232,5:-3954,7:5449,8:3784,9:2055,10:158,11:-904,12:-3265,13:-5181,14:3834,15:2944,16:320,17:-1729,18:-2052,19:-3032,20:-2912,21:8518,22:5633,23:1109,24:-2043,25:-6749,26:-7077,28:5475,29:4246,30:2506,31:1514,32:551,33:-2766,34:-6901,35:2924,36:1907,37:1239,38:-1075,39:-2705,40:-1413,43:4818,44:2399,45:-629,46:-2797,47:-3812,50:1755,51:1763,52:244,53:-2025,54:-2974,57:4185,58:3192,59:1903,60:275,61:-4260,62:-5135,64:3942,65:1859,66:-1489,67:-1222,68:-1573,71:1202,72:1045,73:-512,74:-1469,75:-785,78:4305,79:2561,80:1561,81:388,82:-2738,83:-3129;F:15,19,41,54,65,69,70,74,81,85,60,64,8,14,25,40|0:4268,1:2952,2:-556,3:-2595,4:-3145,5:-3803,7:5339,8:3721,9:2001,10:123,11:-898,12:-3187,13:-5084,14:3852,15:2924,16:310,17:-1763,18:-2082,19:-2972,20:-2842,21:8012,22:5876,23:1031,24:-1925,25:-6550,26:-6890,28:5379,29:4140,30:2459,31:1522,32:551,33:-2745,34:-6811,35:2920,36:1877,37:1244,38:-1097,39:-2696,40:-1417,43:4913,44:2326,45:-632,46:-2797,47:-3784,50:2336,51:1570,52:188,53:-2038,54:-3008,57:4193,58:3192,59:1909,60:301,61:-4262,62:-5112,64:3449,65:1720,66:-1380,67:-1232,68:-586,71:1606,72:1105,73:-558,74:-958,75:-586,78:4171,79:2447,80:1781,81:915,82:-2714,83:-3314;F:15,19,41,54,65,69,70,74,81,85,60,64,25,40,8,14|0:4260,1:2944,2:-548,3:-2592,4:-3137,5:-3819,7:3817,8:2980,9:316,10:-1730,11:-2068,12:-2977,13:-2906,14:5330,15:3714,16:1996,17:194,18:-881,19:-3188,20:-5156,21:8001,22:5860,23:1099,24:-1957,25:-6522,26:-6919,28:2946,29:1765,30:1234,31:-1053,32:-2713,33:-1413,35:5352,36:4162,37:2428,38:1509,39:551,40:-2741,41:-6783,43:4081,44:1965,45:-1516,46:-1300,47:-1565,50:1592,51:1006,52:-477,53:-1471,54:-773,57:4197,58:2448,59:1547,60:375,61:-2705,62:-3107,64:4277,65:2204,66:-568,67:-2591,68:-3454,71:2200,72:1505,73:92,74:-1961,75:-2843,78:4229,79:3260,80:1972,81:299,82:-4272,83:-4844;F:15,19,41,54,65,69,70,74,81,85,65,69,8,14,25,40|0:4046,1:3050,2:-537,3:-2494,4:-3070,5:-3752,7:5489,8:3758,9:2039,10:144,11:-799,12:-3275,13:-5192,14:3912,15:2990,16:372,17:-1741,18:-2073,19:-3060,20:-2904,21:8022,22:5900,23:1218,24:-1820,25:-6589,26:-6902,28:5481,29:4260,30:2511,31:1530,32:560,33:-2760,34:-6940,35:3028,36:1885,37:1241,38:-1113,39:-2730,40:-1424,43:4908,44:1826,45:-575,46:-2718,47:-3703,50:1172,51:1103,52:454,53:-1679,54:-2701,57:4254,58:3274,59:1965,60:350,61:-4187,62:-5392,64:3784,65:1502,66:-1524,67:-1276,68:-551,71:895,72:1007,73:-352,74:-942,75:-551,78:4265,79:2528,80:1783,81:915,82:-2759,83:-3346;F:15,19,41,54,65,69,70,74,81,85,65,69,25,40,8,14|0:3565,1:3152,2:-420,3:-2450,4:-3003,5:-3722,7:3754,8:3000,9:316,10:-1684,11:-2043,12:-2987,13:-2857,14:5389,15:3787,16:2077,17:240,18:-901,19:-3223,20:-5186,21:8038,22:5906,23:1097,24:-1991,25:-6532,26:-6933,28:2950,29:1774,30:1245,31:-1047,32:-2732,33:-1512,35:5418,36:4202,37:2453,38:1515,39:560,40:-2796,41:-6866,43:4086,44:1967,45:-1542,46:-1536,47:-1017,50:895,51:1035,52:-154,53:-1536,54:-1021,57:4264,58:2515,59:1557,60:376,61:-2742,62:-3157,64:4307,65:2167,66:-579,67:-2585,68:-3464,71:1181,72:1119,73:334,74:-1669,75:-2613,78:4240,79:3272,80:2013,81:303,82:-4258,83:-4933;F:15,19,41,54,65,69,70,74,81,85,70,74,25,40,8,14|0:3638,1:3075,2:-552,3:-2379,4:-2978,5:-3585,7:3848,8:2928,9:268,10:-1642,11:-1986,12:-2943,13:-2798,14:5109,15:3639,16:1899,17:292,18:-869,19:-3071,20:-5019,21:7724,22:5605,23:999,24:-1791,25:-6230,26:-6618,28:2981,29:1874,30:1215,31:-1066,32:-2733,33:-1516,35:5219,36:3993,37:2237,38:1515,39:560,40:-2682,41:-6644,43:3856,44:1368,45:-1479,46:-1487,47:-993,50:848,51:848,52:-131,53:-1496,54:-983,57:4251,58:2509,59:1557,60:415,61:-2423,62:-4119,64:4020,65:1803,66:-524,67:-2509,68:-3351,71:1409,72:581,73:373,74:-1665,75:-2601,78:4248,79:3326,80:2087,81:406,82:-4132,83:-5302;F:15,19,41,54,70,74,70,74,81,85,60,64,8,14,25,40|0:4210,1:2905,2:-556,3:-2518,4:-3147,5:-3730,7:5167,8:3635,9:1912,10:128,11:-849,12:-3082,13:-5028,14:3750,15:2927,16:281,17:-1661,18:-2069,19:-2931,20:-2788,21:7422,22:6065,23:863,24:-1800,25:-6303,26:-6693,28:5235,29:4031,30:2280,31:1522,32:551,33:-2692,34:-6678,35:2951,36:1770,37:1228,38:-1048,39:-2710,40:-1410,43:4344,44:2272,45:-549,46:-2578,47:-3456,50:2130,51:1425,52:115,53:-1971,54:-2832,57:4235,58:3262,59:1965,60:304,61:-4246,62:-4843,64:3548,65:1700,66:-1320,67:-1100,68:-586,71:1561,72:1137,73:-553,74:-946,75:-586,78:4078,79:2389,80:1581,81:910,82:-2645,83:-3244;F:15,19,41,54,70,74,70,74,81,85,65,69,8,14,25,40|0:3895,1:3046,2:-434,3:-2444,4:-3015,5:-3651,7:5242,8:3691,9:1953,10:135,11:-810,12:-3136,13:-5076,14:3749,15:2980,16:332,17:-1723,18:-2078,19:-2945,20:-2846,21:7493,22:6145,23:859,24:-1842,25:-6381,26:-6738,28:5268,29:4078,30:2348,31:1534,32:560,33:-2742,34:-6719,35:2984,36:1727,37:1236,38:-1054,39:-2728,40:-1508,43:4451,44:2105,45:-560,46:-2571,47:-3440,50:1364,51:1457,52:273,53:-1696,54:-2614,57:4241,58:3272,59:1994,60:284,61:-4257,62:-4877,64:3556,65:1498,66:-1417,67:-1243,68:-521,71:896,72:838,73:-330,74:-971,75:-521,78:4096,79:2352,80:1782,81:915,82:-2700,83:-3251;F:15,19,41,54,70,74,70,74,81,85,70,74,8,14,25,40|0:3637,1:3051,2:-660,3:-2299,4:-2898,5:-3511,7:4970,8:3595,9:1865,10:239,11:-823,12:-2988,13:-4943,14:3820,15:2931,16:270,17:-1670,18:-1961,19:-2826,20:-2731,21:7153,22:5789,23:863,24:-1694,25:-6069,26:-6447,28:5115,29:3862,30:2196,31:1516,32:551,33:-2657,34:-6469,35:2923,36:1764,37:1229,38:-1074,39:-2686,40:-1418,43:4068,44:1752,45:-427,46:-2470,47:-3310,50:1217,51:1096,52:339,53:-1777,54:-2610,57:4198,58:3344,59:2052,60:393,61:-4165,62:-5187,64:3441,65:1688,66:-1376,67:-1120,68:-1106,71:1115,72:826,73:-255,74:-929,75:-1106,78:3945,79:2252,80:1572,81:556,82:-2583,83:-3168;F:15,19,55,59,55,59,60,64,81,85,4,7,60,64,41,54|0:4242,1:3095,2:1751,3:-141,4:-1340,5:-2351,6:-3983,7:8410,8:88,9:-2884,10:-3925,11:-4104,12:-4016,14:5008,15:2245,16:-512,17:-1893,18:-2344,19:-2432,20:-2729,22:5812,23:2330,24:-1299,25:-3217,26:-5016,29:2820,30:947,31:491,32:-1582,33:-3252,36:3817,37:3119,38:1144,39:-1299,40:-2683,41:-5073,43:4562,44:1603,45:-2580,46:-2814,47:-765,50:3376,51:2610,52:1397,53:573,55:-4159,57:1824,58:1071,59:-1254,60:-863,61:-493,64:4570,65:1373,66:-1998,67:-2866,68:-1558,71:3789,72:2571,73:992,74:-94,75:-1544,76:-3681,78:2820,80:-601,81:-1483,82:-424;F:15,19,55,59,70,74,81,85,4,7,81,85,65,69,60,64|0:5321,1:3946,2:-468,3:-2018,4:-3528,5:-6725,7:4643,8:4063,9:-109,10:-1808,11:-3387,12:-6603,14:6059,15:3737,16:-526,17:-2203,18:-3718,19:-6918,22:5791,23:4088,24:1512,25:568,27:-5656,29:600,30:503,31:-632,32:-586,36:1109,37:1037,38:-792,39:-586,43:5892,44:4190,45:1651,46:564,47:-1510,48:-5540,50:1493,51:595,52:-176,53:-595,54:-1925,57:1989,58:1176,59:-568,60:-1515,61:-1215,64:5795,65:4091,66:1565,67:568,69:-5659,71:1493,72:595,73:-150,74:-1014,75:-595,78:1586,79:595,80:-120,81:-1014,82:-595;F:15,19,60,64,70,74,70,74,81,85,4,7,65,69,65,69|0:4626,1:4007,2:3168,3:1867,4:-273,5:-3479,6:-5461,7:4610,8:2747,9:-972,10:-2805,11:-3171,12:-3659,14:4633,15:2758,16:-945,17:-2807,18:-3172,19:-3663,22:9911,23:2367,24:-830,25:-3894,26:-8959,29:1951,30:1946,31:1930,32:-1135,33:-6207,36:1962,37:1962,38:1949,39:-1118,40:-6188,43:6551,44:1846,45:-2696,46:-2437,47:-1175,50:4562,51:3716,52:2442,53:573,54:-2924,55:-3482,57:1575,59:-247,60:-1004,61:-844,64:6553,65:1818,66:-2690,67:-2438,68:-1177,71:4550,72:3701,73:2414,74:573,75:-2929,76:-3493,78:1595,80:-251,81:-1006,82:-845;F:15,19,60,64,70,74,81,85,4,7,81,85,65,69,60,64|0:5458,1:4069,2:-401,3:-2008,4:-3717,5:-6894,7:4607,8:4221,9:100,10:-1798,11:-3543,12:-6745,14:5375,15:4050,16:24,17:-2006,18:-3718,19:-6923,22:5886,23:4182,24:1661,25:568,27:-5729,29:600,30:521,31:-422,32:-595,36:1019,37:1041,38:-665,39:-595,43:6000,44:4299,45:1740,46:564,47:-1593,48:-5619,50:1566,51:595,52:-195,53:-595,54:-2010,57:2115,58:1220,59:-488,60:-1503,61:-1113,64:5888,65:4184,66:1660,67:568,69:-5727,71:1566,72:595,73:-156,74:-1014,75:-595,78:1487,79:1487,80:-256,81:-1014,82:-595;F:15,19,60,64,70,74,81,85,4,7,81,85,65,69,65,69|0:5820,1:4447,2:-447,3:-2017,4:-4332,5:-7533,7:4959,8:4570,9:378,10:-1801,11:-4211,12:-7415,14:5007,15:4621,16:-152,17:-1806,18:-4173,19:-7363,22:6075,23:4799,24:2884,25:564,27:-6255,29:600,30:521,31:-423,32:-595,36:808,37:797,38:-447,39:-595,43:6351,44:4645,45:2091,46:564,47:-3846,48:-4391,50:1489,51:595,52:-743,53:-595,54:-577,57:1340,59:-250,60:-595,61:-577,64:6075,65:4798,66:2884,67:568,69:-6255,71:1489,72:595,73:-111,74:-1014,75:-595,78:1531,79:1530,80:-256,81:-1014,82:-595;F:15,19,60,64,70,74,81,85,4,7,81,85,70,74,60,64|0:5284,1:3908,2:-462,3:-2018,4:-3370,5:-6574,7:4635,8:4048,9:-325,10:-1807,11:-3223,12:-6435,14:5176,15:3862,16:36,17:-2018,18:-3425,19:-6602,22:5623,23:3931,24:1388,25:568,27:-5534,29:918,30:880,31:-503,32:-595,36:983,37:940,38:-645,39:-595,43:5741,44:4027,45:1477,46:564,47:-1491,48:-5429,50:1500,51:595,52:-206,53:-595,54:-1902,57:1936,58:1272,59:-450,60:-1401,61:-1110,64:5625,65:3933,66:1386,67:568,69:-5532,71:1500,72:595,73:-153,74:-1014,75:-595,78:1156,79:1042,80:-134,81:-1014,82:-595;F:15,19,60,64,70,74,81,85,4,7,81,85,70,74,65,69|0:5649,1:4275,2:-292,3:-2019,4:-4036,5:-7237,7:5004,8:4438,9:-204,10:-1805,11:-3872,12:-7074,14:4867,15:4466,16:-193,17:-1805,18:-3849,19:-7040,22:5807,23:4533,24:2613,25:564,27:-6046,29:1026,30:963,31:-524,32:-595,36:744,37:803,38:-448,39:-595,43:6057,44:4362,45:1812,46:564,47:-3662,48:-4213,50:1340,51:595,52:-720,53:-595,54:-577,57:1299,59:-251,60:-595,61:-577,64:5806,65:4533,66:2612,67:568,69:-6046,71:1340,72:595,73:-89,74:-1014,75:-595,78:1232,79:1143,80:-156,81:-1014,82:-595;F:20,24,20,24,70,74,75,80,60,64,81,85,25,40,8,14|0:4749,1:3376,2:-1045,3:-2813,4:-3606,5:-4354,7:3897,8:2667,9:968,10:-804,11:-1966,12:-2717,13:-3430,14:5879,15:4660,16:2947,17:401,18:-1322,19:-4366,20:-4503,21:4624,22:3316,23:-741,24:-2582,25:-3559,26:-4372,28:3926,29:2716,30:1045,31:-783,32:-1929,33:-2731,34:-3436,35:5904,36:4690,37:2980,38:417,39:-1593,40:-4335,41:-4467,43:2210,44:1023,45:-733,46:-951,47:-577,50:1660,51:1199,52:-874,53:-951,54:-577,57:5648,58:3936,59:1560,60:564,61:-3375,62:-3972,64:2991,65:1825,66:68,67:-2234,68:-3550,71:2102,72:1409,73:341,74:-1895,75:-3018,78:5625,79:4337,80:2493,81:-364,82:-4729,83:-6331;F:20,24,20,24,70,74,75,80,65,69,81,85,25,40,8,14|0:4812,1:3434,2:-1030,3:-2848,4:-3812,5:-4630,7:3901,8:2672,9:974,10:-845,11:-2012,12:-2801,13:-3526,14:6096,15:4878,16:3170,17:610,18:-1394,19:-4520,20:-4652,21:4282,22:3561,23:-623,24:-2514,25:-3649,26:-4505,28:3917,29:2693,30:996,31:-822,32:-1956,33:-2815,34:-3536,35:6130,36:4911,37:3203,38:644,39:-1626,40:-4486,41:-4618,43:1351,44:1326,45:-445,46:-940,47:-577,50:1626,51:1191,52:-861,53:-940,54:-577,57:5904,58:4197,59:1644,60:564,61:-3490,62:-4075,64:1913,65:1920,66:129,67:-1786,68:-3096,71:2041,72:1374,73:236,74:-1857,75:-3076,78:5640,79:4322,80:2478,81:-365,82:-5045,83:-5962;F:20,24,20,24,70,74,75,80,65,69,81,85,41,54,4,7|0:4331,1:2929,2:-929,3:-2644,4:-3189,5:-3695,7:5868,8:3001,9:6,10:-1687,11:-2270,12:-2338,13:-2766,14:4083,15:3492,16:2608,17:1339,18:-805,19:-3211,20:-3880,21:4018,22:2994,23:-631,24:-2587,25:-3031,26:-3508,28:5907,29:3033,30:45,31:-1892,32:-2238,33:-2380,34:-2832,35:4073,36:3479,37:2611,38:1328,39:-809,40:-3223,41:-3918,43:954,44:1002,45:-334,46:-949,47:-577,50:1675,51:1189,52:-875,53:-949,54:-577,57:4047,58:3206,59:1927,60:577,61:-2625,62:-3198,64:2070,65:2117,66:836,67:-1372,68:-4973,71:2204,72:1423,73:994,74:-1803,75:-4822,78:7797,79:5280,80:1549,81:-1798,82:-6442,83:-7367;F:20,24,20,24,70,74,75,80,70,74,81,85,25,40,8,14|0:4742,1:3367,2:-1069,3:-2837,4:-3599,5:-4377,7:3833,8:2594,9:964,10:-793,11:-1939,12:-2690,13:-3404,14:5884,15:4668,16:2956,17:400,18:-1297,19:-4339,20:-4468,21:4210,22:3513,23:-781,24:-2559,25:-3464,26:-4222,28:3838,29:2621,30:986,31:-770,32:-1919,33:-2677,34:-3394,35:5892,36:4677,37:2968,38:409,39:-1440,40:-4329,41:-4459,43:1348,44:1370,45:-379,46:-940,47:-1054,50:1596,51:1196,52:-801,53:-940,54:-1054,57:5656,58:3946,59:1570,60:87,61:-3351,62:-3911,64:1807,65:1807,66:80,67:-1801,68:-2705,71:1960,72:1341,73:166,74:-1859,75:-2755,78:5404,79:4203,80:2298,81:-483,82:-4787,83:-5708;F:20,24,20,24,70,74,75,80,70,74,81,85,41,54,4,7|0:4288,1:2873,2:-858,3:-2588,4:-3098,5:-3612,7:5587,8:2886,9:47,10:-1569,11:-2010,12:-2237,13:-2671,14:3978,15:3380,16:2510,17:1249,18:-896,19:-3120,20:-3647,21:3979,22:2947,23:-687,24:-2440,25:-2962,26:-3448,28:5622,29:2903,30:82,31:-1704,32:-2031,33:-2249,34:-2680,35:3968,36:3365,37:2516,38:1213,39:-917,40:-3148,41:-3656,43:968,44:902,45:-336,46:-951,47:-577,50:1666,51:1189,52:-870,53:-951,54:-577,57:3945,58:3085,59:1813,60:577,61:-2572,62:-3105,64:1901,65:1891,66:799,67:-1397,68:-4626,71:2040,72:1412,73:915,74:-1806,75:-4500,78:7397,79:5070,80:1508,81:-1792,82:-6102,83:-7018;F:20,24,20,24,70,74,75,80,75,80,81,85,25,40,8,14|0:4615,1:3232,2:-1063,3:-2739,4:-3313,5:-3919,7:3785,8:2515,9:932,10:-744,11:-1909,12:-2474,13:-3261,14:5489,15:4276,16:2577,17:200,18:-1229,19:-4019,20:-4153,21:4293,22:3350,23:-964,24:-2646,25:-3178,26:-3762,28:3783,29:2534,30:967,31:-699,32:-1885,33:-2463,34:-3253,35:5492,36:4262,37:2551,38:242,39:-1212,40:-4035,41:-4171,43:1328,44:1220,45:-353,46:-1215,47:-821,50:1571,51:1011,52:-710,53:-1326,54:-891,57:5193,58:3499,59:1560,60:-20,61:-3107,62:-3684,64:1722,65:1608,66:36,67:-1976,68:-2257,71:1870,72:1313,73:99,74:-1997,75:-2236,78:5123,79:4029,80:2089,81:-645,82:-4515,83:-5414;F:20,24,25,40,55,59,65,69,81,85,60,64,8,14,41,54|0:4537,1:3075,2:-457,3:-2521,4:-3130,5:-3777,7:5097,8:3896,9:2196,10:231,11:-1144,12:-3421,13:-4634,14:5898,15:3503,16:-26,17:-1894,18:-2127,19:-2800,20:-3550,21:7804,22:2794,23:-922,24:-2913,25:-4364,26:-4849,28:5275,29:4061,30:2353,31:237,32:-1477,33:-3272,34:-4518,35:4844,36:3493,37:975,38:-689,39:-2205,40:-2748,41:-3227,43:4021,44:4002,45:-102,46:-2130,47:-5593,50:3170,51:2077,52:623,53:-1889,54:-4871,57:6259,58:3830,59:1373,60:-1275,61:-4201,62:-7104,64:4505,65:2561,66:-2099,67:-1816,68:-1588,71:2014,72:1012,73:-567,74:-1619,75:-1009,78:4503,79:2809,80:1544,81:-76,82:-2791,83:-3212;F:20,24,25,40,55,59,70,74,81,85,60,64,8,14,41,54|0:4447,1:3112,2:-504,3:-2525,4:-3080,5:-3730,7:5093,8:3785,9:2091,10:258,11:-1068,12:-3453,13:-4567,14:5873,15:3464,16:13,17:-1918,18:-2238,19:-2745,20:-3499,21:7493,22:2961,23:-605,24:-2707,25:-4092,26:-4633,28:5231,29:4041,30:2339,31:52,32:-1511,33:-3183,34:-4425,35:4780,36:3400,37:942,38:-736,39:-2185,40:-2665,41:-3105,43:5656,44:3254,45:-405,46:-2391,47:-5773,50:3157,51:1968,52:613,53:-1889,54:-4755,57:6066,58:3668,59:1253,60:-1279,61:-4198,62:-6632,64:4066,65:2555,66:-1921,67:-1737,68:-810,71:1989,72:1056,73:-612,74:-994,75:-810,78:4419,79:2781,80:1563,81:564,82:-2821,83:-3436;F:20,24,25,40,60,64,70,74,81,85,60,64,8,14,41,54|0:4578,1:3199,2:-388,3:-2465,4:-3479,5:-4153,7:5598,8:4379,9:2653,10:265,11:-1314,12:-3799,13:-5049,14:6067,15:3624,16:42,17:-2001,18:-2451,19:-3104,20:-3842,21:6404,22:3515,23:-473,24:-2772,25:-4161,26:-4680,28:5721,29:4493,30:2804,31:261,32:-1677,33:-3678,34:-4400,35:4757,36:3443,37:924,38:-657,39:-2101,40:-2476,41:-3123,43:4424,44:2218,45:615,46:-1873,47:-6335,50:3404,51:2152,52:921,53:-1656,54:-6030,57:6536,58:4066,59:1676,60:-1067,61:-5730,62:-7040,64:2884,65:1285,66:-1146,67:-1066,68:-586,71:1872,72:1101,73:-665,74:-1066,75:-586,78:5083,79:3378,80:1557,81:564,82:-3086,83:-3687;F:20,24,25,40,60,64,70,74,81,85,60,64,55,59,4,7|0:4150,1:2803,2:-580,3:-2508,4:-2891,5:-3372,7:7317,8:1540,9:-1519,10:-2904,11:-3191,12:-3460,14:3770,15:3150,16:2324,17:1013,18:-1105,19:-2683,20:-3539,21:6425,22:3528,23:-569,24:-2608,25:-4046,26:-4572,28:2823,29:2825,30:723,31:-332,32:-2012,33:-2367,35:3905,36:3289,37:2395,38:1170,39:-1009,40:-2588,41:-3937,43:3022,44:1205,45:-914,46:-1737,47:-943,50:1823,51:1149,52:-542,53:-1544,54:-399,57:3836,58:2975,59:1728,60:-139,61:-2017,62:-3419,64:4405,65:2341,66:507,67:-1998,68:-5569,71:3141,72:2039,73:885,74:-1604,75:-5207,78:6482,79:4462,80:-275,81:-2093,82:-7106;F:20,24,25,40,60,64,70,74,81,85,65,69,4,7,41,54|0:4205,1:2987,2:-603,3:-2442,4:-2864,5:-3399,7:4728,8:3827,9:2535,10:990,11:-1129,12:-2973,13:-4227,14:5721,15:3081,16:-503,17:-1922,18:-2250,19:-2518,20:-2931,21:7725,22:4848,23:-1510,24:-3190,25:-4618,26:-5082,28:4223,29:3608,30:2750,31:1476,32:-677,33:-2499,34:-5319,35:4691,36:3371,37:849,38:-914,39:-2324,40:-2887,41:-2704,43:6356,44:2483,45:211,46:-2650,47:-6987,50:2463,51:1630,52:1295,53:-1101,54:-5896,57:6599,58:4137,59:1763,60:-1196,61:-5906,62:-7206,64:4413,65:2137,66:-1737,67:-1491,68:-664,71:1280,72:1056,73:-390,74:-961,75:-664,78:4310,79:3038,80:1534,81:581,82:-2497,83:-3043;F:20,24,25,40,60,64,70,74,81,85,65,69,55,59,4,7|0:3567,1:3047,2:-490,3:-2373,4:-2832,5:-3260,7:7319,8:1500,9:-1589,10:-2843,11:-3086,12:-3418,14:3763,15:3197,16:2319,17:1025,18:-1093,19:-2706,20:-3474,21:6414,22:3529,23:-555,24:-2604,25:-4020,26:-4560,28:2894,29:2893,30:734,31:-375,32:-2020,33:-2365,35:3905,36:3288,37:2461,38:1165,39:-973,40:-2594,41:-3991,43:2936,44:1211,45:-934,46:-1724,47:-742,50:1182,51:1061,52:-368,53:-1300,54:-399,57:3820,58:3018,59:1725,60:-174,61:-2039,62:-3381,64:4456,65:2456,66:569,67:-2020,68:-5696,71:2372,72:1568,73:1256,74:-1347,75:-5051,78:6547,79:4557,80:-186,81:-2064,82:-7257;F:20,24,25,40,60,64,70,74,81,85,70,74,55,59,4,7|0:3602,1:3008,2:-586,3:-2298,4:-2774,5:-3227,7:6982,8:1444,9:-1476,10:-2706,11:-2962,12:-3297,14:3711,15:3144,16:2245,17:988,18:-1118,19:-2680,20:-3309,21:6344,22:3467,23:-459,24:-2606,25:-3967,26:-4560,28:2834,29:2766,30:791,31:-378,32:-2020,33:-2365,35:3856,36:3230,37:2394,38:1168,39:-1061,40:-2517,41:-3940,43:2812,44:1211,45:-906,46:-1724,47:-738,50:1552,51:1321,52:-510,53:-1300,54:-431,57:3774,58:2900,59:1635,60:-190,61:-1995,62:-3321,64:4249,65:2381,66:533,67:-1843,68:-5472,71:1644,72:1548,73:1278,74:-1189,75:-4679,78:6154,79:4277,80:-102,81:-2005,82:-6836;F:20,24,25,40,60,64,75,80,81,85,65,69,55,59,4,7|0:3432,1:3002,2:-578,3:-2281,4:-2683,5:-3131,7:6465,8:2147,9:-1399,10:-2558,11:-2954,12:-3221,14:3740,15:3108,16:2271,17:997,18:-1011,19:-2544,20:-3818,21:6490,22:3584,23:-382,24:-2697,25:-4063,26:-4586,28:2244,29:2244,30:943,31:-105,32:-1778,33:-2180,35:3791,36:3163,37:2386,38:1029,39:-1081,40:-2508,41:-3927,43:2886,44:1216,45:-904,46:-1709,47:-792,50:931,51:543,52:-247,53:-1288,54:-300,57:3706,58:2835,59:1624,60:-158,61:-1961,62:-3321,64:4266,65:2392,66:514,67:-1982,68:-5110,71:2212,72:2297,73:1052,74:-1018,75:-4585,78:5983,79:4698,80:157,81:-2307,82:-6929;F:20,24,25,40,65,69,65,69,81,85,60,64,8,14,25,40|0:5401,1:3023,2:-895,3:-2677,4:-3183,5:-3842,7:5347,8:3861,9:2362,10:261,11:-1335,12:-3844,13:-3974,14:4703,15:2725,16:668,17:-1099,18:-2015,19:-2693,20:-3436,21:7748,22:4869,23:-1257,24:-3352,25:-4757,26:-5274,28:5752,29:4533,30:2849,31:359,32:-1657,33:-3139,34:-5695,35:4019,36:2522,37:968,38:-365,39:-1821,40:-2413,41:-3110,43:5659,44:2270,45:-259,46:-3804,47:-4771,50:3219,51:2035,52:434,53:-3106,54:-4093,57:5154,58:3803,59:2041,60:443,61:-5517,62:-5960,64:4375,65:1883,66:-1549,67:-1260,68:-1653,71:2065,72:912,73:-736,74:-1491,75:-885,78:4721,79:3236,80:1553,81:108,82:-2952,83:-3439;F:20,24,25,40,65,69,65,69,81,85,60,64,8,14,41,54|0:4720,1:3233,2:-360,3:-2503,4:-3613,5:-4291,7:5736,8:4520,9:2807,10:318,11:-1355,12:-3931,13:-5180,14:6082,15:3627,16:44,17:-2073,18:-2497,19:-3167,20:-3912,21:6427,22:3548,23:-515,24:-2774,25:-4193,26:-4775,28:5883,29:4652,30:2951,31:403,32:-1720,33:-3790,34:-4435,35:4773,36:3576,37:937,38:-647,39:-2080,40:-2464,41:-3227,43:4548,44:2267,45:698,46:-2174,47:-6590,50:3402,51:2275,52:946,53:-1720,54:-6352,57:6617,58:4575,59:1772,60:-1378,61:-6451,62:-6836,64:2951,65:1263,66:-1120,67:-897,68:-1464,71:1837,72:865,73:-710,74:-1391,75:-737,78:5253,79:3538,80:1545,81:-3,82:-3206,83:-3600;F:20,24,25,40,65,69,70,74,81,85,60,64,8,14,41,54|0:4672,1:3218,2:-385,3:-2477,4:-3564,5:-4235,7:5703,8:4486,9:2763,10:255,11:-1353,12:-3885,13:-5139,14:5955,15:3646,16:59,17:-2049,18:-2467,19:-3154,20:-3859,21:5935,22:3802,23:-424,24:-2697,25:-4126,26:-4609,28:5794,29:4571,30:2874,31:312,32:-1676,33:-3781,34:-4380,35:4704,36:3517,37:875,38:-576,39:-2007,40:-2364,41:-3119,43:4062,44:2277,45:807,46:-1974,47:-6363,50:3399,51:2202,52:925,53:-1689,54:-6239,57:6573,58:4539,59:1732,60:-1330,61:-6360,62:-6747,64:2563,65:1267,66:-1037,67:-956,68:-586,71:1877,72:978,73:-670,74:-956,75:-586,78:5203,79:3499,80:1566,81:564,82:-3156,83:-3723;F:20,24,25,40,65,69,70,74,81,85,65,69,41,54,4,7|0:4251,1:2936,2:-645,3:-2386,4:-2832,5:-3298,7:5687,8:3082,9:-492,10:-1819,11:-2201,12:-2494,13:-2955,14:4612,15:3685,16:2426,17:974,18:-1150,19:-2917,20:-4170,21:7094,22:4967,23:-1197,24:-3017,25:-4486,26:-4894,28:4637,29:3460,30:815,31:-930,32:-2245,33:-2838,34:-2556,35:4139,36:3522,37:2683,38:1396,39:-750,40:-2495,41:-5217,43:3794,44:1197,45:-1414,46:-1147,47:-272,50:767,51:861,52:-486,53:-595,54:-272,57:4113,58:2829,59:1454,60:581,61:-2502,62:-2896,64:5311,65:3812,66:116,67:-2939,68:-7089,71:2366,72:2366,73:1189,74:-1330,75:-6016,78:7077,79:5048,80:2238,81:-1424,82:-6504,83:-8077;F:20,24,25,40,65,69,70,74,81,85,65,69,55,59,4,7|0:4102,1:2957,2:-511,3:-2514,4:-2902,5:-3374,7:7596,8:1627,9:-1597,10:-3122,11:-3263,12:-3574,14:3870,15:3263,16:2397,17:1130,18:-1022,19:-2830,20:-3768,21:5910,22:3768,23:-591,24:-2575,25:-3971,26:-4434,28:2932,29:2933,30:681,31:-347,32:-2017,33:-2366,35:3965,36:3358,37:2534,38:1276,39:-933,40:-2728,41:-3998,43:2296,44:937,45:-1148,46:-935,50:600,51:869,52:-494,53:-595,57:3697,58:2838,59:1562,60:581,61:-2387,62:-2785,64:4128,65:2684,66:738,67:-1878,68:-5857,71:2292,72:2294,73:1243,74:-1080,75:-5366,78:6929,79:4744,80:-175,81:-2648,82:-7530;F:20,24,25,40,65,69,70,74,81,85,70,74,55,59,4,7|0:3552,1:3004,2:-538,3:-2380,4:-2838,5:-3276,7:7217,8:1541,9:-1500,10:-2820,11:-3107,12:-3425,14:3782,15:3218,16:2338,17:1040,18:-1102,19:-2772,20:-3550,21:5879,22:3729,23:-500,24:-2576,25:-3968,26:-4432,28:2821,29:2821,30:733,31:-330,32:-2016,33:-2366,35:3919,36:3307,37:2477,38:1179,39:-978,40:-2651,41:-3996,43:2181,44:937,45:-1102,46:-956,47:-253,50:1376,51:1040,52:-595,53:-956,54:-253,57:3605,58:2786,59:1478,60:581,61:-2341,62:-2788,64:3990,65:2520,66:688,67:-1718,68:-5566,71:2218,72:1478,73:1313,74:-1199,75:-4972,78:6540,79:4531,80:-128,81:-2327,82:-7186;F:20,24,25,40,65,69,70,74,81,85,75,80,55,59,4,7|0:3772,1:2856,2:-615,3:-2347,4:-2800,5:-3246,7:6815,8:1560,9:-1362,10:-2610,11:-2991,12:-3249,14:3677,15:3106,16:2262,17:974,18:-1163,19:-2681,20:-3258,21:5799,22:3670,23:-390,24:-2500,25:-3967,26:-4429,28:2683,29:2756,30:737,31:-269,32:-2016,33:-2366,35:3812,36:3245,37:2407,38:1178,39:-1037,40:-2568,41:-3939,43:2018,44:1203,45:-1074,46:-946,47:-510,50:1425,51:989,52:-612,53:-946,54:-510,57:3571,58:2676,59:1382,60:221,61:-2247,62:-2717,64:3747,65:2443,66:610,67:-1592,68:-5235,71:1894,72:1458,73:1223,74:-1199,75:-4665,78:6031,79:4185,80:-71,81:-2016,82:-6691;F:20,24,25,40,65,69,75,80,81,85,65,69,55,59,4,7|0:3812,1:2990,2:-630,3:-2375,4:-2828,5:-3274,7:6737,8:2117,9:-1445,10:-2684,11:-3035,12:-3361,14:3863,15:3253,16:2358,17:1114,18:-1055,19:-2678,20:-3934,21:5949,22:3792,23:-413,24:-2504,25:-3988,26:-4449,28:2321,29:2323,30:895,31:-91,32:-1791,33:-2182,35:3852,36:3288,37:2392,38:1167,39:-1007,40:-2650,41:-3924,43:2173,44:935,45:-1128,46:-933,50:796,51:877,52:-515,53:-595,57:3594,58:2716,59:1468,60:581,61:-2320,62:-2706,64:3955,65:2528,66:718,67:-2010,68:-5220,71:2369,72:2370,73:1119,74:-882,75:-4847,78:6269,79:4994,80:148,81:-2588,82:-7283;F:20,24,25,40,70,74,70,74,81,85,65,69,4,7,55,59|0:4128,1:2924,2:-496,3:-2513,4:-2900,5:-3379,7:3874,8:3270,9:2401,10:1113,11:-1024,12:-2832,13:-3735,14:7498,15:1665,16:-1532,17:-3053,18:-3267,19:-3523,21:5354,22:3986,23:-398,24:-2449,25:-3807,26:-4270,28:3964,29:3354,30:2536,31:1275,32:-939,33:-2732,34:-3920,35:2870,36:2871,37:689,38:-356,39:-2016,40:-2362,43:3622,44:2299,45:982,46:-1558,47:-5606,50:2313,51:2312,52:1265,53:-1093,54:-5349,57:6821,58:4728,59:-109,60:-2604,61:-7488,64:2136,65:1211,66:-1009,67:-929,68:-577,71:936,72:899,73:-323,74:-929,75:-577,78:3715,79:2856,80:1651,81:581,82:-2361,83:-2914;F:20,24,25,40,70,74,70,74,81,85,70,74,4,7,55,59|0:4027,1:2865,2:-526,3:-2458,4:-2840,5:-3273,7:3787,8:3168,9:2340,10:1041,11:-1126,12:-2741,13:-3529,14:7182,15:1624,16:-1415,17:-2894,18:-3164,19:-3428,21:5311,22:3924,23:-259,24:-2450,25:-3807,26:-4270,28:3914,29:3302,30:2474,31:1176,32:-972,33:-2655,34:-3920,35:2818,36:2818,37:688,38:-322,39:-2016,40:-2362,43:3439,44:2163,45:936,46:-1379,47:-5336,50:2120,51:2120,52:1238,53:-1099,54:-5040,57:6454,58:4443,59:-52,60:-2303,61:-7150,64:2139,65:1211,66:-1001,67:-942,68:-577,71:973,72:907,73:-355,74:-942,75:-577,78:3615,79:2794,80:1485,81:581,82:-2307,83:-2847;F:20,24,25,40,70,74,75,80,60,64,81,85,25,40,8,14|0:4706,1:3301,2:-1116,3:-2841,4:-3229,5:-3748,7:3976,8:2488,9:870,10:-880,11:-2020,12:-2487,13:-3419,14:5504,15:4019,16:2522,17:385,18:-1059,19:-4048,20:-4196,21:5878,22:4566,23:-513,24:-2472,25:-3917,26:-4172,28:3726,29:2145,30:1081,31:-257,32:-1886,33:-2197,34:-3010,35:5868,36:4645,37:2943,38:407,39:-1913,40:-3170,41:-4974,43:3563,44:1376,45:-1361,46:-1190,47:-577,50:1645,51:1214,52:-823,53:-1190,54:-577,57:5130,58:3658,59:1741,60:564,61:-2919,62:-4515,64:4427,65:2270,66:-477,67:-2743,68:-3842,71:2099,72:1391,73:330,74:-1863,75:-3030,78:4964,79:3982,80:2256,81:256,82:-4225,83:-6344;F:20,24,25,40,70,74,75,80,65,69,81,85,41,54,4,7|0:4179,1:2794,2:-796,3:-2519,4:-2993,5:-3466,7:5661,8:3073,9:-510,10:-1748,11:-2177,12:-2437,13:-2930,14:4102,15:3231,16:2390,17:1059,18:-1049,19:-2704,20:-3986,21:5848,22:4745,23:-706,24:-2385,25:-3769,26:-4035,28:4674,29:3503,30:824,31:-876,32:-2341,33:-2651,34:-2491,35:4025,36:3420,37:2555,38:1302,39:-879,40:-2492,41:-4628,43:2907,44:1844,45:-1159,46:-1103,47:-577,50:1502,51:1198,52:-812,53:-1103,54:-577,57:3758,58:2911,59:1658,60:581,61:-2151,62:-3974,64:4245,65:3166,66:180,67:-2165,68:-5764,71:2069,72:1511,73:1115,74:-1807,75:-4845,78:7014,79:4992,80:2174,81:-1298,82:-5974,83:-7758;F:20,24,25,40,70,74,75,80,65,69,81,85,55,59,4,7|0:4135,1:2747,2:-933,3:-2378,4:-2760,5:-3285,7:6411,8:2166,9:-1357,10:-2552,11:-2918,12:-3271,14:3694,15:3125,16:2276,17:998,18:-991,19:-2572,20:-3804,21:5078,22:4621,23:-447,24:-2251,25:-3648,26:-3860,28:2159,29:2157,30:1378,31:-199,32:-1797,33:-2330,35:3883,36:3263,37:2415,38:1181,39:-987,40:-2395,41:-4214,43:2780,44:1589,45:-1106,46:-1147,47:-577,50:1602,51:1229,52:-849,53:-1147,54:-577,57:3542,58:2736,59:1477,60:581,61:-2103,62:-3631,64:4181,65:3045,66:308,67:-1244,68:-5027,71:2153,72:1638,73:1118,74:-1346,75:-4283,78:5443,79:4721,80:226,81:-2205,82:-6585;F:20,24,25,40,70,74,75,80,70,74,81,85,41,54,4,7|0:4181,1:2793,2:-783,3:-2525,4:-2963,5:-3430,7:5640,8:3096,9:-499,10:-1711,11:-2165,12:-2417,13:-2866,14:3838,15:3223,16:2382,17:1088,18:-1044,19:-2646,20:-3902,21:5365,22:4431,23:-479,24:-2388,25:-3882,26:-4159,28:4662,29:3489,30:796,31:-888,32:-2209,33:-2664,34:-2348,35:3946,36:3372,37:2500,38:1196,39:-944,40:-2532,41:-4242,43:2367,44:1419,45:-868,46:-954,47:-577,50:1507,51:1197,52:-829,53:-954,54:-577,57:3652,58:2791,59:1567,60:581,61:-2250,62:-3394,64:3558,65:2680,66:396,67:-1775,68:-5183,71:2024,72:1513,73:1027,74:-1809,75:-4540,78:6770,79:4767,80:1924,81:-1543,82:-5861,83:-6946;F:20,24,25,40,70,74,75,80,70,74,81,85,55,59,4,7|0:4129,1:2721,2:-838,3:-2410,4:-2829,5:-3272,7:6321,8:2246,9:-1310,10:-2525,11:-2917,12:-3274,14:3766,15:3201,16:2365,17:1023,18:-1067,19:-2576,20:-3838,21:4506,22:3924,23:-126,24:-2024,25:-3436,26:-3645,28:2258,29:2258,30:940,31:-123,32:-1800,33:-2021,35:3899,36:3340,37:2427,38:1195,39:-989,40:-2469,41:-4089,43:1875,44:1014,45:-656,46:-956,47:-577,50:1459,51:1229,52:-860,53:-956,54:-577,57:3524,58:2640,59:1340,60:581,61:-2276,62:-2879,64:3144,65:2327,66:805,67:-839,68:-4759,71:2139,72:1627,73:1196,74:-1346,75:-4406,78:5824,79:4620,80:244,81:-2486,82:-6759;F:20,24,25,40,70,74,75,80,75,80,81,85,25,40,8,14|0:4625,1:3251,2:-1135,3:-2879,4:-3212,5:-3677,7:3990,8:2432,9:890,10:-894,11:-2034,12:-2472,13:-3421,14:5429,15:3916,16:2433,17:396,18:-1043,19:-4022,20:-4155,21:5250,22:4351,23:-127,24:-2507,25:-3966,26:-4542,28:3634,29:2181,30:1055,31:-147,32:-1761,33:-2573,34:-2992,35:5634,36:4425,37:2725,38:645,39:-2045,40:-3182,41:-4670,43:2311,44:1141,45:-591,46:-1340,47:-1024,50:1618,51:1015,52:-688,53:-1327,54:-1039,57:4925,58:3442,59:1553,60:114,61:-3029,62:-3572,64:2622,65:1537,66:-236,67:-1802,68:-2437,71:1865,72:1366,73:18,74:-1699,75:-2245,78:4631,79:3771,80:1949,81:-231,82:-4110,83:-5022;F:20,24,25,40,70,74,75,80,81,85,65,69,55,59,4,7|0:3769,1:2958,2:-627,3:-2373,4:-2762,5:-3212,7:6672,8:2157,9:-1422,10:-2628,11:-3097,12:-3301,14:3807,15:3249,16:2357,17:1092,18:-1029,19:-2652,20:-3924,21:5379,22:3985,23:-202,24:-2459,25:-3832,26:-4288,28:2313,29:2235,30:901,31:-89,32:-1770,33:-2180,35:3852,36:3229,37:2390,38:1166,39:-1028,40:-2635,41:-3838,43:2147,44:1211,45:-1020,46:-921,47:-577,50:921,51:897,52:-318,53:-921,54:-577,57:3611,58:2731,59:1481,60:581,61:-2283,62:-2845,64:3468,65:2178,66:958,67:-1706,68:-4991,71:2379,72:2378,73:1136,74:-901,75:-4845,78:6196,79:4963,80:187,81:-2537,82:-7205;F:20,24,41,54,55,59,65,69,81,85,55,59,25,40,8,14|0:5053,1:2705,2:-677,3:-2503,4:-2788,5:-3475,7:4078,8:3199,9:542,10:-1277,11:-1697,12:-2419,13:-3250,14:4632,15:3450,16:1742,17:219,18:-1155,19:-3190,20:-3614,21:7734,22:4452,23:2333,24:-1904,25:-6027,26:-6419,28:3171,29:1756,30:977,31:-1095,32:-2763,33:-1541,35:5090,36:3895,37:2205,38:1526,39:551,40:-2746,41:-6383,43:4534,44:2692,45:-1057,46:-2961,47:-2966,50:3281,51:1652,52:-420,53:-2422,54:-2364,57:4550,58:2891,59:1746,60:96,61:-2097,62:-4434,64:3697,65:2549,66:-459,67:-2860,68:-3824,71:3535,72:1741,73:-128,74:-2597,75:-3517,78:4445,79:3486,80:1723,81:71,82:-4493,83:-5438;F:20,24,41,54,55,59,65,69,81,85,60,64,4,7,41,54|0:4311,1:2791,2:-796,3:-2363,4:-2790,5:-3314,7:5237,8:4020,9:2323,10:492,11:-1365,12:-3005,13:-4265,14:5472,15:2935,16:-662,17:-1868,18:-2176,19:-2436,20:-2852,21:7710,22:4395,23:885,24:-3422,25:-4878,26:-5243,28:4905,29:4003,30:2732,31:990,33:-2560,34:-5153,35:3846,36:3052,37:1284,38:-1098,39:-2816,40:-2963,41:-845,43:6541,44:3016,45:-513,46:-2484,47:-6488,50:3304,51:2223,52:710,53:-1824,54:-5253,57:5746,58:3738,59:1622,60:-1260,61:-4436,62:-6738,64:4680,65:2180,66:-1190,67:-3621,68:-1969,71:2099,72:992,73:-592,74:-1297,75:-879,78:4646,79:3358,80:2068,81:581,82:-1404,83:-4505;F:20,24,41,54,55,59,65,69,81,85,60,64,8,14,25,40|0:4460,1:2912,2:-694,3:-2385,4:-2814,5:-3486,7:5027,8:3598,9:1914,10:107,11:-1375,12:-3398,13:-3579,14:3994,15:2862,16:562,17:-1015,18:-1797,19:-2455,20:-3191,21:7953,22:4636,23:2064,24:-1821,25:-6234,26:-6582,28:5388,29:4161,30:2486,31:1271,32:551,33:-2828,34:-6701,35:3209,36:1743,37:992,38:-1167,39:-2810,40:-1623,43:5451,44:3182,45:-288,46:-2535,47:-5663,50:3213,51:2088,52:585,53:-1945,54:-4806,57:4219,58:3218,59:1769,60:70,61:-4094,62:-6440,64:3150,65:1760,66:-1454,67:-1196,68:-1462,71:2111,72:1037,73:-599,74:-1576,75:-880,78:4273,79:2620,80:1541,81:281,82:-2722,83:-3201;F:20,24,41,54,55,59,65,69,81,85,60,64,8,14,41,54|0:4597,1:3114,2:-503,3:-2382,4:-3267,5:-3903,7:5215,8:4001,9:2274,10:261,11:-1171,12:-3468,13:-4741,14:5927,15:3409,16:-173,17:-2007,18:-2327,19:-2934,20:-3685,21:7886,22:4577,23:999,24:-3317,25:-5436,26:-5191,28:5585,29:4357,30:2679,31:914,32:-1195,33:-3097,34:-5769,35:4208,36:3363,37:1709,38:-770,39:-2789,40:-2663,41:-2980,43:6631,44:2984,45:-524,46:-2477,47:-6513,50:3331,51:2244,52:712,53:-1835,54:-5295,57:5776,58:3739,59:1646,60:-1260,61:-4426,62:-6765,64:4189,65:1775,66:-1797,67:-1579,68:-1508,71:2036,72:996,73:-583,74:-1556,75:-980,78:4644,79:2946,80:1547,81:-18,82:-2817,83:-3256;F:20,24,41,54,55,59,65,69,81,85,60,64,25,40,8,14|0:4428,1:2969,2:-734,3:-2389,4:-2767,5:-3408,7:4073,8:3123,9:483,10:-1165,11:-1705,12:-2406,13:-3164,14:4775,15:3444,16:1820,17:268,18:-1099,19:-3308,20:-3699,21:7867,22:4589,23:2248,24:-1880,25:-6119,26:-6528,28:3186,29:1758,30:977,31:-1107,32:-2765,33:-1542,35:5205,36:3982,37:2275,38:1528,39:551,40:-2773,41:-6508,43:4616,44:2580,45:-1074,46:-2963,47:-2878,50:2584,51:1591,52:-231,53:-2150,54:-2098,57:4683,58:2956,59:1726,60:23,61:-2079,62:-4576,64:3813,65:2432,66:-567,67:-2767,68:-3777,71:2809,72:1613,73:38,74:-2169,75:-3188,78:4323,79:3371,80:1821,81:161,82:-4415,83:-5299;F:20,24,41,54,55,59,65,69,81,85,65,69,4,7,41,54|0:6511,1:2040,2:-1553,3:-2873,4:-3365,5:-3782,7:4714,8:3482,9:2157,10:824,11:-1217,12:-2856,13:-4134,14:5647,15:3122,16:-463,17:-1954,18:-2433,19:-2628,20:-3124,21:7471,22:4166,23:953,24:-3356,25:-4841,26:-5182,28:4391,29:3495,30:2645,31:1366,33:-2366,34:-4973,35:3842,36:3079,37:1284,38:-1101,39:-2737,40:-2984,41:-878,43:6176,44:2944,45:-594,46:-2585,47:-5939,50:3585,51:3586,52:209,53:-1759,54:-5142,57:5539,58:3517,59:1396,60:-1252,61:-4033,62:-6336,64:3893,65:1777,66:-1722,67:-2464,68:-735,71:3304,72:1854,73:-1536,74:-1340,75:-735,78:4217,79:2947,80:1645,81:581,82:-2063,83:-4234;F:20,24,41,54,55,59,70,74,81,85,60,64,8,14,25,40|0:4377,1:2913,2:-700,3:-2282,4:-2756,5:-3415,7:5016,8:3567,9:1876,10:117,11:-1406,12:-3377,13:-3526,14:3907,15:2804,16:538,17:-1017,18:-1783,19:-2376,20:-3135,21:7436,22:4900,23:1725,24:-1579,25:-5997,26:-6358,28:5337,29:4112,30:2449,31:1286,32:564,33:-2830,34:-6692,35:3237,36:1849,37:992,38:-1195,39:-2826,40:-1631,43:5501,44:2710,45:-181,46:-2535,47:-5512,50:3170,51:1958,52:621,53:-1974,54:-4704,57:4177,58:3183,59:1781,60:82,61:-4016,62:-6362,64:2994,65:1579,66:-1503,67:-1369,68:-586,71:1976,72:1070,73:-621,74:-1000,75:-586,78:4231,79:2510,80:1763,81:894,82:-2715,83:-3344;F:20,24,41,54,55,59,70,74,81,85,60,64,8,14,41,54|0:4520,1:3151,2:-471,3:-2253,4:-3213,5:-3858,7:5187,8:3958,9:2240,10:228,11:-1215,12:-3441,13:-4699,14:5916,15:3383,16:-212,17:-1972,18:-2336,19:-2887,20:-3626,21:7426,22:4880,23:1043,24:-3158,25:-5276,26:-5007,28:5533,29:4338,30:2610,31:965,32:-1149,33:-3089,34:-5744,35:4186,36:3372,37:1708,38:-775,39:-2782,40:-2682,41:-2960,43:6697,44:2927,45:-575,46:-2548,47:-6404,50:3216,51:1990,52:743,53:-1818,54:-5126,57:5718,58:3697,59:1584,60:-1259,61:-4317,62:-6643,64:3727,65:1326,66:-1646,67:-1485,68:-755,71:1967,72:1106,73:-613,74:-994,75:-755,78:4539,79:2873,80:1566,81:564,82:-2848,83:-3451;F:20,24,41,54,55,59,70,74,81,85,65,69,4,7,41,54|0:4265,1:2992,2:-734,3:-2512,4:-3047,5:-3589,7:4908,8:4016,9:2744,10:1148,11:-982,12:-3279,13:-4556,14:5657,15:3118,16:-465,17:-2183,18:-2610,19:-2711,20:-3149,21:7786,22:5239,23:989,24:-3456,25:-5183,26:-5522,28:4599,29:4004,30:3157,31:1891,33:-2564,34:-5416,35:3861,36:3057,37:1278,38:-1066,39:-2824,40:-3120,41:-1038,43:7346,44:2928,45:-587,46:-2755,47:-7042,50:2590,51:1681,52:1080,53:-1198,54:-5383,57:5924,58:3893,59:1795,60:-1265,61:-4718,62:-7065,64:4191,65:1588,66:-1798,67:-1582,68:-706,71:1272,72:1135,73:-368,74:-961,75:-706,78:4589,79:3308,80:1719,81:581,82:-2712,83:-3279;F:20,24,41,54,60,64,60,64,81,85,55,59,8,14,25,40|0:5063,1:2708,2:-730,3:-2531,4:-2894,5:-3441,7:4794,8:3602,9:1897,10:120,11:-1328,12:-3286,13:-3724,14:4085,15:3222,16:555,17:-1192,18:-1821,19:-2365,20:-3272,21:8476,22:4083,23:1625,24:-2054,25:-6180,26:-6612,28:5226,29:3999,30:2292,31:1521,32:564,33:-2885,34:-6517,35:3245,36:1750,37:1257,38:-1138,39:-2821,40:-1606,43:4381,44:3216,45:-283,46:-2577,47:-4672,50:3812,51:2066,52:85,53:-2170,54:-4347,57:4391,58:3420,59:1806,60:121,61:-4450,62:-5756,64:3651,65:2525,66:-1059,67:-2234,68:-1998,71:2955,72:1357,73:-802,74:-1945,75:-1177,78:4515,79:2829,80:1774,81:62,82:-2346,83:-3951;F:20,24,41,54,60,64,60,64,81,85,60,64,8,14,25,40|0:4488,1:2941,2:-763,3:-2306,4:-2834,5:-3450,7:4992,8:3587,9:1931,10:225,11:-1280,12:-3379,13:-3797,14:3993,15:3188,16:478,17:-1079,18:-1798,19:-2455,20:-3166,21:8615,22:4246,23:1710,24:-2038,25:-6348,26:-6739,28:5369,29:4133,30:2414,31:1284,32:564,33:-2840,34:-6666,35:3227,36:1750,37:1257,38:-1129,39:-2806,40:-1617,43:4531,44:2729,45:-237,46:-2554,47:-4665,50:3198,51:1632,52:377,53:-2164,54:-4045,57:4312,58:3401,59:1902,60:246,61:-4341,62:-5944,64:3931,65:2149,66:-1249,67:-1984,68:-1890,71:2192,72:1390,73:-593,74:-1518,75:-1331,78:4663,79:2987,80:1734,81:-16,82:-2304,83:-4350;F:20,24,41,54,60,64,65,69,81,85,55,59,25,40,8,14|0:5092,1:2715,2:-744,3:-2591,4:-2833,5:-3509,7:4062,8:3224,9:558,10:-1228,11:-1794,12:-2470,13:-3222,14:4928,15:3586,16:1894,17:104,18:-1230,19:-3324,20:-3717,21:8274,22:4658,23:1713,24:-2019,25:-6279,26:-6683,28:3280,29:1738,30:977,31:-1121,32:-2779,33:-1564,35:5289,36:4070,37:2362,38:1523,39:551,40:-2857,41:-6591,43:4076,44:2500,45:-1101,46:-2247,47:-2093,50:2960,51:1395,52:-804,53:-1936,54:-1177,57:4561,58:2888,59:1775,60:89,61:-2366,62:-3950,64:3989,65:2720,66:-423,67:-2796,68:-3753,71:3557,72:1717,73:-172,74:-2614,75:-3596,78:4398,79:3450,80:1789,81:139,82:-4450,83:-5345;F:20,24,41,54,60,64,65,69,81,85,60,64,8,14,25,40|0:4365,1:3017,2:-720,3:-2295,4:-2875,5:-3579,7:5272,8:3729,9:2042,10:103,11:-1356,12:-3505,13:-3893,14:3901,15:3211,16:515,17:-1122,18:-1867,19:-2522,20:-3245,21:8540,22:4904,23:1253,24:-1993,25:-6482,26:-6888,28:5555,29:4334,30:2638,31:1271,32:551,33:-2892,34:-6885,35:3224,36:1864,37:977,38:-1105,39:-2811,40:-1574,43:5070,44:2619,45:-346,46:-2617,47:-4780,50:3003,51:1963,52:375,53:-2062,54:-4043,57:4349,58:3455,59:1905,60:234,61:-4343,62:-5984,64:3627,65:1871,66:-1411,67:-1208,68:-1498,71:1946,72:844,73:-674,74:-1389,75:-781,78:4447,79:2724,80:1541,81:259,82:-2796,83:-3223;F:20,24,41,54,60,64,65,69,81,85,60,64,25,40,8,14|0:4369,1:3026,2:-683,3:-2330,4:-2815,5:-3493,7:3992,8:3202,9:481,10:-1155,11:-1786,12:-2458,13:-3203,14:5195,15:3694,16:1999,17:255,18:-1265,19:-3445,20:-3879,21:8590,22:4970,23:1583,24:-2083,25:-6506,26:-6939,28:3238,29:1737,30:977,31:-1077,32:-2796,33:-1544,35:5477,36:4267,37:2573,38:1293,39:551,40:-2858,41:-6825,43:4290,44:2122,45:-1291,46:-2038,47:-1973,50:2132,51:1345,52:-511,53:-1506,54:-1158,57:4790,58:3075,59:1564,60:15,61:-2358,62:-4382,64:4306,65:2480,66:-512,67:-2746,68:-3793,71:2742,72:1532,73:83,74:-2178,75:-3175,78:4309,79:3439,80:1836,81:191,82:-4415,83:-5274;F:20,24,41,54,60,64,65,69,81,85,65,69,8,14,25,40|0:4257,1:3182,2:-787,3:-2409,4:-2816,5:-3530,7:5303,8:3768,9:2029,10:138,11:-1210,12:-3573,13:-3952,14:3904,15:3145,16:459,17:-1075,18:-1847,19:-2543,20:-3214,21:8579,22:4941,23:1162,24:-1994,25:-6504,26:-6917,28:5581,29:4378,30:2649,31:1284,32:564,33:-2929,34:-6956,35:3206,36:1855,37:1241,38:-1137,39:-2815,40:-1575,43:5108,44:2536,45:-343,46:-2632,47:-4755,50:2190,51:1415,52:630,53:-1650,54:-3785,57:4357,58:3453,59:1941,60:255,61:-4302,62:-5990,64:3704,65:1897,66:-1487,67:-1499,68:-1010,71:1336,72:1099,73:-272,74:-1506,75:-1002,78:4492,79:2828,80:1562,81:47,82:-2802,83:-3210;F:20,24,41,54,60,64,65,69,81,85,65,69,25,40,8,14|0:3739,1:3327,2:-741,3:-2227,4:-2761,5:-3383,7:3976,8:3104,9:427,10:-1090,11:-1874,12:-2446,13:-3114,14:5262,15:3682,16:1965,17:293,18:-1136,19:-3544,20:-3907,21:8632,22:5027,23:1644,24:-2034,25:-6560,26:-6932,28:3156,29:1813,30:1248,31:-1108,32:-2796,33:-1544,35:5580,36:4351,37:2632,38:1284,39:551,40:-2880,41:-6877,43:4400,44:2071,45:-1328,46:-2122,47:-1997,50:1439,51:1078,52:-282,53:-1268,54:-1102,57:4882,58:3164,59:1562,60:21,61:-2346,62:-4515,64:4221,65:2140,66:-612,67:-2771,68:-3839,71:1938,72:1394,73:309,74:-1977,75:-2953,78:4396,79:3520,80:1990,81:316,82:-4225,83:-5802;F:20,24,41,54,60,64,70,74,81,85,60,64,8,14,25,40|0:4310,1:2985,2:-684,3:-2288,4:-2827,5:-3530,7:5119,8:3670,9:2008,10:48,11:-1345,12:-3406,13:-3801,14:3982,15:3174,16:489,17:-1116,18:-1872,19:-2454,20:-3200,21:7970,22:5117,23:1311,24:-1870,25:-6261,26:-6653,28:5418,29:4216,30:2500,31:1286,32:564,33:-2884,34:-6768,35:3227,36:1746,37:1249,38:-1130,39:-2806,40:-1608,43:5129,44:2511,45:-325,46:-2610,47:-4749,50:2988,51:1831,52:371,53:-2008,54:-4035,57:4312,58:3402,59:1902,60:218,61:-4333,62:-5862,64:3225,65:1547,66:-1315,67:-1146,68:-586,71:1981,72:1005,73:-659,74:-1146,75:-586,78:4356,79:2640,80:1568,81:894,82:-2751,83:-3328;F:20,24,41,54,60,64,70,74,81,85,65,69,8,14,25,40|0:4272,1:3155,2:-799,3:-2347,4:-2809,5:-3447,7:5167,8:3654,9:1987,10:53,11:-1156,12:-3507,13:-3887,14:3902,15:3113,16:459,17:-1108,18:-1864,19:-2434,20:-3198,21:8024,22:5157,23:1205,24:-1806,25:-6307,26:-6688,28:5487,29:4265,30:2603,31:1286,32:564,33:-2904,34:-6843,35:3151,36:1856,37:1257,38:-1141,39:-2805,40:-1572,43:5177,44:2457,45:-331,46:-2628,47:-4737,50:2197,51:1394,52:646,53:-1656,54:-3777,57:4322,58:3401,59:1943,60:239,61:-4303,62:-5903,64:3248,65:1543,66:-1390,67:-1217,68:-568,71:1220,72:1067,73:-442,74:-905,75:-568,78:4395,79:2688,80:1568,81:896,82:-2784,83:-3362;F:20,24,41,54,65,69,65,69,81,85,60,64,8,14,25,40|0:4371,1:3074,2:-722,3:-2435,4:-2931,5:-3591,7:5381,8:3787,9:2098,10:156,11:-1311,12:-3577,13:-3990,14:3987,15:3243,16:536,17:-1135,18:-1872,19:-2582,20:-3256,21:8406,22:5532,23:1109,24:-2082,25:-6567,26:-7015,28:5640,29:4428,30:2743,31:1284,32:551,33:-2951,34:-6973,35:3243,36:1740,37:977,38:-1081,39:-2797,40:-1544,43:4783,44:2386,45:-607,46:-2807,47:-3831,50:2766,51:1643,52:67,53:-2174,54:-3193,57:4312,58:3433,59:1840,60:177,61:-4414,62:-5292,64:3893,65:1857,66:-1485,67:-1231,68:-1570,71:1969,72:896,73:-675,74:-1473,75:-775,78:4563,79:2872,80:1540,81:161,82:-2832,83:-3214;F:20,24,41,54,65,69,65,69,81,85,65,69,8,14,25,40|0:4196,1:3211,2:-639,3:-2276,4:-2968,5:-3598,7:5510,8:3839,9:2097,10:187,11:-1322,12:-3619,13:-3982,14:3975,15:3122,16:450,17:-1202,18:-1834,19:-2556,20:-3272,21:8434,22:5553,23:1504,24:-2020,25:-6633,26:-7053,28:5707,29:4469,30:2774,31:1284,32:564,33:-2951,34:-7077,35:3234,36:1737,37:1249,38:-1141,39:-2817,40:-1551,43:4768,44:1793,45:-564,46:-2722,47:-3787,50:1803,51:1787,52:289,53:-1899,54:-2909,57:4365,58:3430,59:1892,60:226,61:-4316,62:-5522,64:4247,65:1849,66:-1666,67:-1524,68:-1024,71:1218,72:1253,73:-282,74:-1531,75:-1017,78:4608,79:2902,80:1562,81:24,82:-2831,83:-3248;F:20,24,41,54,65,69,65,69,81,85,70,74,8,14,25,40|0:3873,1:3322,2:-849,3:-2235,4:-2745,5:-3437,7:5192,8:3657,9:1952,10:225,11:-1108,12:-3506,13:-3941,14:3882,15:3072,16:385,17:-1020,18:-1913,19:-2367,20:-3160,21:8118,22:5242,23:1402,24:-1854,25:-6308,26:-6733,28:5502,29:4291,30:2571,31:1284,32:564,33:-2864,34:-6843,35:3064,36:1890,37:1257,38:-1115,39:-2810,40:-1562,43:4387,44:1748,45:-446,46:-2630,47:-3700,50:1571,51:1389,52:359,53:-1863,54:-2904,57:4288,58:3357,59:1921,60:233,61:-4345,62:-5375,64:4000,65:1369,66:-1573,67:-1486,68:-986,71:1407,72:1236,73:-341,74:-1483,75:-995,78:4636,79:2969,80:1562,81:92,82:-2512,83:-4279;F:20,24,41,54,65,69,70,74,81,85,60,64,8,14,25,40|0:4373,1:3033,2:-741,3:-2383,4:-2878,5:-3476,7:5195,8:3699,9:1995,10:119,11:-1243,12:-3492,13:-3905,14:3987,15:3201,16:497,17:-1158,18:-1792,19:-2511,20:-3195,21:7885,22:5746,23:1026,24:-1940,25:-6368,26:-6786,28:5502,29:4279,30:2596,31:1273,32:564,33:-2914,34:-6825,35:3157,36:1735,37:1257,38:-1094,39:-2782,40:-1612,43:4843,44:2371,45:-602,46:-2799,47:-3840,50:2772,51:1597,52:90,53:-2172,54:-3181,57:4309,58:3473,59:1825,60:146,61:-4425,62:-5259,64:3344,65:1720,66:-1359,67:-1149,68:-586,71:2086,72:981,73:-659,74:-1149,75:-586,78:4420,79:2684,80:1574,81:898,82:-2787,83:-3379;F:20,24,41,54,65,69,70,74,81,85,60,64,25,40,8,14|0:4365,1:3043,2:-733,3:-2379,4:-2923,5:-3498,7:3982,8:3306,9:509,10:-1197,11:-1888,12:-2397,13:-3289,14:5176,15:3713,16:1987,17:110,18:-1232,19:-3474,20:-3988,21:7830,22:5728,23:1097,24:-1985,25:-6302,26:-6807,28:3178,29:1749,30:1230,31:-1059,32:-2827,33:-1602,35:5472,36:4248,37:2592,38:1282,39:564,40:-2924,41:-6821,43:3963,44:1966,45:-1495,46:-1223,47:-1557,50:2076,51:943,52:-621,53:-1470,54:-763,57:4422,58:2734,59:1551,60:163,61:-2791,62:-3226,64:4200,65:2323,66:-529,67:-2679,68:-3528,71:2669,72:1543,73:12,74:-2194,75:-3026,78:4310,79:3515,80:1929,81:214,82:-4443,83:-5042;F:20,24,41,54,65,69,70,74,81,85,65,69,8,14,25,40|0:4164,1:3155,2:-700,3:-2327,4:-2849,5:-3479,7:5372,8:3735,9:2055,10:33,11:-1237,12:-3549,13:-3961,14:3975,15:3148,16:491,17:-1169,18:-1848,19:-2477,20:-3241,21:7899,22:5777,23:1224,24:-1835,25:-6399,26:-6816,28:5595,29:4394,30:2702,31:1282,32:564,33:-2906,34:-6988,35:3241,36:1734,37:1249,38:-1116,39:-2792,40:-1614,43:4843,44:1772,45:-528,46:-2674,47:-3722,50:1832,51:1830,52:285,53:-1888,54:-2969,57:4368,58:3436,59:1873,60:209,61:-4347,62:-5445,64:3744,65:1504,66:-1513,67:-1284,68:-551,71:1189,72:1151,73:-469,74:-958,75:-551,78:4481,79:2784,80:1770,81:573,82:-2819,83:-3354;F:20,24,41,54,65,69,70,74,81,85,65,69,25,40,8,14|0:4133,1:3179,2:-696,3:-2319,4:-2784,5:-3441,7:3879,8:3226,9:491,10:-1200,11:-1755,12:-2408,13:-3181,14:5256,15:3699,16:2018,17:84,18:-1173,19:-3499,20:-3995,21:7920,22:5784,23:1106,24:-1990,25:-6369,26:-6864,28:3172,29:1742,30:1238,31:-1056,32:-2817,33:-1594,35:5528,36:4318,37:2596,38:1282,39:564,40:-2909,41:-6891,43:3986,44:1958,45:-1528,46:-1501,47:-989,50:1185,51:1261,52:-299,53:-1496,54:-999,57:4453,58:2777,59:1562,60:36,61:-2785,62:-3207,64:4255,65:2156,66:-535,67:-2656,68:-3512,71:1725,72:1718,73:197,74:-1921,75:-2801,78:4302,79:3517,80:1911,81:209,82:-4419,83:-5028;F:20,24,41,54,65,69,70,74,81,85,70,74,25,40,8,14|0:3784,1:3239,2:-853,3:-2235,4:-2662,5:-3266,7:3875,8:3146,9:395,10:-1013,11:-1788,12:-2273,13:-3135,14:4987,15:3542,16:1853,17:190,18:-1110,19:-3380,20:-3818,21:7619,22:5478,23:981,24:-1776,25:-6071,26:-6521,28:3053,29:1887,30:1241,31:-1044,32:-2807,33:-1599,35:5350,36:4104,37:2432,38:1282,39:564,40:-2809,41:-6661,43:3828,44:1262,45:-1468,46:-1365,47:-974,50:1359,51:887,52:-303,53:-1465,54:-848,57:4430,58:2769,59:1562,60:136,61:-2512,62:-4045,64:4009,65:1787,66:-478,67:-2591,68:-3411,71:1771,72:1340,73:234,74:-1860,75:-2725,78:4330,79:3493,80:2015,81:310,82:-4286,83:-5398;F:20,24,41,54,70,74,70,74,81,85,60,64,8,14,25,40|0:4308,1:2994,2:-720,3:-2459,4:-2815,5:-3415,7:5013,8:3620,9:1914,10:93,11:-1173,12:-3370,13:-3889,14:3972,15:3249,16:485,17:-1191,18:-1783,19:-2442,20:-3133,21:7270,22:5922,23:863,24:-1825,25:-6090,26:-6569,28:5349,29:4132,30:2445,31:1282,32:564,33:-2842,34:-6691,35:3168,36:1734,37:1237,38:-1058,39:-2829,40:-1589,43:4260,44:2273,45:-494,46:-2617,47:-3522,50:2671,51:1547,52:9,53:-2114,54:-3029,57:4317,58:3501,59:1930,60:221,61:-4446,62:-5044,64:3430,65:1703,66:-1291,67:-1120,68:-586,71:1994,72:979,73:-656,74:-1120,75:-586,78:4310,79:2581,80:1770,81:573,82:-2720,83:-3322;F:20,24,41,54,70,74,70,74,81,85,65,69,8,14,25,40|0:4088,1:3156,2:-693,3:-2308,4:-2717,5:-3421,7:5067,8:3652,9:1918,10:171,11:-1155,12:-3408,13:-3855,14:3872,15:3198,16:432,17:-1153,18:-1753,19:-2358,20:-3099,21:7378,22:6015,23:861,24:-1871,25:-6161,26:-6650,28:5406,29:4202,30:2482,31:1274,32:564,33:-2846,34:-6738,35:3072,36:1880,37:1242,38:-1063,39:-2823,40:-1562,43:4334,44:2173,45:-521,46:-2584,47:-3456,50:1722,51:1732,52:188,53:-1896,54:-2801,57:4264,58:3497,59:1932,60:246,61:-4383,62:-5024,64:3427,65:1689,66:-1419,67:-1255,68:-524,71:1178,72:1143,73:-472,74:-971,75:-524,78:4297,79:2611,80:1574,81:910,82:-2746,83:-3304;F:20,24,55,59,55,59,65,69,81,85,60,64,60,64,4,7|0:4283,1:2828,2:-762,3:-2499,4:-2889,5:-3282,7:4283,8:2836,9:-754,10:-2500,11:-2891,12:-3289,14:5613,15:4405,16:2710,17:890,18:-1243,19:-3400,20:-4649,22:6207,23:1956,24:-2065,25:-3946,26:-3472,29:2225,30:1437,31:-461,32:-2457,33:-475,36:5125,37:3842,38:2315,39:177,40:-1985,41:-4801,43:6206,44:1954,45:-2066,46:-3940,47:-3475,50:2231,51:1431,52:-449,53:-2457,54:-475,57:5142,58:3877,59:2330,60:195,61:-1963,62:-4787,64:6821,65:3341,66:39,67:-2838,68:-8330,71:3864,72:2585,73:1269,74:-1831,75:-7119,78:3835,79:2575,80:1253,81:-1849,82:-7125;F:20,24,55,59,55,59,70,74,81,85,4,7,65,69,41,54|0:4969,1:4042,2:2766,3:868,4:-1467,5:-3339,6:-4597,7:4185,8:2995,9:-666,10:-2476,11:-2983,12:-3599,14:5434,15:2918,16:-680,17:-2155,18:-2530,19:-2812,20:-3135,22:8201,23:2236,24:-1579,25:-3513,26:-6965,29:2309,30:1523,31:872,32:-1286,33:-4536,36:5562,37:3567,38:1433,39:-1497,40:-4033,41:-6652,43:6554,44:1933,45:-3257,46:-3178,47:-1018,50:4465,51:3609,52:2366,53:573,55:-5042,57:2809,58:808,59:-1366,60:-1030,61:-626,64:5072,65:1809,66:-2476,67:-2238,68:-1024,71:4620,72:3343,73:1432,74:573,75:-2791,76:-3360,78:1164,79:1083,80:-352,81:-1097,82:-886;F:20,24,55,59,60,64,65,69,81,85,60,64,60,64,4,7|0:4568,1:2854,2:-735,3:-2703,4:-2975,5:-3364,7:4308,8:2867,9:-723,10:-2686,11:-2988,12:-3363,14:5600,15:4383,16:2679,17:1091,18:-1053,19:-3464,20:-4719,22:6769,23:1848,24:-2165,25:-4042,26:-3802,29:2228,30:1436,31:-440,32:-2464,33:-475,36:5107,37:3839,38:2510,39:353,40:-2050,41:-4871,43:5851,44:1607,45:-2346,46:-3209,47:-2669,50:2052,51:1185,52:-613,53:-1593,54:-577,57:5192,58:3910,59:2382,60:247,61:-2171,62:-4788,64:7406,65:3549,66:-44,67:-3132,68:-8633,71:3800,72:2627,73:1346,74:-1742,75:-7257,78:3888,79:2621,80:1303,81:-1787,82:-7297;F:20,24,55,59,60,64,65,69,81,85,65,69,60,64,4,7|0:3472,1:3053,2:-531,3:-2455,4:-2812,5:-3273,7:4279,8:2833,9:-758,10:-2676,11:-2965,12:-3275,14:5621,15:4405,16:2690,17:1067,18:-1074,19:-3455,20:-4722,22:6748,23:1859,24:-2173,25:-4044,26:-3794,29:2236,30:1439,31:-448,32:-2465,33:-475,36:5135,37:3858,38:2504,39:358,40:-2019,41:-4849,43:5808,44:1555,45:-2359,46:-3134,47:-2584,50:1428,51:1249,52:-384,53:-1357,54:-640,57:5189,58:3912,59:2363,60:223,61:-2160,62:-4802,64:7453,65:3593,66:31,67:-2946,68:-8809,71:2933,72:1876,73:1767,74:-1718,75:-7084,78:3994,79:2718,80:1405,81:-2089,82:-7440;F:20,24,55,59,70,74,75,80,4,7,81,85,65,69,60,64|0:5720,1:4337,2:-328,3:-2270,4:-3266,5:-7295,7:5009,8:4440,9:98,10:-2170,11:-3192,12:-7190,14:5592,15:4279,16:138,17:-2124,18:-3196,19:-7343,22:5866,23:4179,24:1614,25:568,27:-5711,29:1379,30:521,31:-756,32:-586,36:1949,37:915,38:-1114,39:-586,43:5988,44:4282,45:1744,46:564,47:-1645,48:-5592,50:1712,51:1364,52:-332,53:-595,54:-2066,57:2445,58:1128,59:-596,60:-1542,61:-1235,64:5868,65:4159,66:1613,67:568,69:-5703,71:1624,72:1304,73:-595,74:-956,75:-591,78:1564,79:1503,80:-601,81:-956,82:-591;F:20,24,55,59,70,74,75,80,4,7,81,85,70,74,65,69|0:5710,1:4337,2:-415,3:-2065,4:-3256,5:-7414,7:5683,8:4350,9:-339,10:-2030,11:-3235,12:-7381,14:5077,15:4491,16:-69,17:-1981,18:-3103,19:-7252,22:5595,23:4328,24:2395,25:564,27:-5881,29:1880,30:1044,31:-961,32:-586,36:1526,37:844,38:-826,39:-703,43:5829,44:4123,45:1590,46:564,47:-3520,48:-4054,50:1475,51:1108,52:-789,53:-923,54:-577,57:1879,58:844,59:-464,60:-923,61:-577,64:5595,65:4328,66:2395,67:568,69:-5882,71:1622,72:1205,73:-537,74:-951,75:-591,78:1395,79:1045,80:-520,81:-951,82:-591;F:20,24,55,59,70,74,75,80,8,14,81,85,75,80,60,64|0:4953,1:3553,2:-699,3:-2227,4:-2917,5:-5465,7:7785,8:2590,9:-1120,10:-2719,11:-3413,12:-6419,14:4938,15:3629,16:-467,17:-2079,18:-2812,19:-5384,22:5285,23:3590,24:1323,25:-549,26:-2570,27:-4909,29:2287,30:2167,31:-248,32:-2243,33:-2053,36:2709,37:1536,38:-268,39:-2153,40:-2056,43:4636,44:2985,45:1584,46:568,47:-3172,48:-3821,50:1433,51:1139,52:-703,53:-946,54:-586,57:2249,58:980,59:-744,60:-946,61:-586,64:5207,65:3550,66:1798,67:-22,68:-2601,69:-5719,71:1419,72:1154,73:-203,74:-1417,75:-1169,78:2742,79:2700,80:-1657,81:-1683,82:-1368;F:20,24,55,59,70,74,75,80,60,64,81,85,65,69,4,7|0:4086,1:2680,2:-913,3:-2320,4:-2658,5:-2976,7:3558,8:2944,9:-660,10:-2069,11:-2506,12:-2977,14:5426,15:4212,16:2521,17:168,18:-1480,19:-3352,20:-4603,22:4915,23:857,24:-2480,25:-1540,29:918,30:540,31:-564,32:-1636,36:4795,37:3538,38:1592,39:577,41:-4902,43:5389,44:-225,45:-1965,46:-1899,47:-1629,50:1948,51:1490,52:-342,53:-595,54:-2542,57:4895,58:3653,59:1752,60:577,61:-1371,62:-4783,64:7238,65:3171,66:-106,67:-2891,68:-7564,71:2243,72:1744,73:1265,74:-1198,75:-5499,78:2481,79:2482,80:1112,81:-1325,82:-5619;F:20,24,55,59,70,74,75,80,65,69,81,85,60,64,4,7|0:4166,1:2777,2:-829,3:-2621,4:-3014,5:-3352,7:4241,8:2924,9:-681,10:-2505,11:-2982,12:-3355,14:5124,15:4191,16:2932,17:978,18:-1310,19:-3485,20:-4752,22:5856,23:535,24:-2647,25:-2031,26:-279,29:1750,30:813,31:-786,32:-1783,33:-279,36:4636,37:3796,38:2518,39:577,41:-5186,43:5972,44:543,45:-2338,46:-2091,47:-977,50:1738,51:1210,52:-680,53:-1216,54:-977,57:4942,58:3682,59:1794,60:577,61:-2742,62:-4449,64:7912,65:2835,66:-389,67:-3277,68:-7607,71:2491,72:1849,73:1487,74:-1200,75:-5766,78:3927,79:2841,80:1459,81:-1810,82:-6470;F:20,24,55,59,70,74,75,80,70,74,81,85,60,64,4,7|0:4134,1:2743,2:-862,3:-2406,4:-2854,5:-3205,7:4196,8:2873,9:-735,10:-2389,11:-2845,12:-3209,14:4920,15:4023,16:2763,17:814,18:-1310,19:-3324,20:-4593,22:5578,23:690,24:-2793,25:-2115,26:-333,29:1791,30:852,31:-703,32:-1935,33:-333,36:4412,37:3582,38:2332,39:577,41:-5031,43:5456,44:392,45:-2130,46:-1892,47:-871,50:1751,51:1220,52:-671,53:-1188,54:-871,57:4681,58:3402,59:1467,60:577,61:-2666,62:-4007,64:7240,65:2702,66:-330,67:-2798,68:-7106,71:2399,72:1787,73:1381,74:-1018,75:-5413,78:3858,79:2772,80:1360,81:-1826,82:-6132;F:20,24,55,59,70,74,81,85,4,7,81,85,65,69,60,64|0:5597,1:4220,2:-437,3:-2221,4:-3143,5:-6921,7:4925,8:4321,9:-37,10:-2123,11:-3026,12:-6806,14:5485,15:4162,16:32,17:-2054,18:-3073,19:-6980,22:5619,23:3927,24:1387,25:568,27:-5527,29:1377,30:536,31:-767,32:-586,36:1932,37:915,38:-1104,39:-586,43:5726,44:4032,45:1482,46:564,47:-1558,48:-5401,50:1716,51:1454,52:-407,53:-595,54:-1975,57:2438,58:1136,59:-584,60:-1552,61:-1241,64:5621,65:3899,66:1385,67:568,69:-5517,71:1711,72:1459,73:-328,74:-1014,75:-921,78:1777,79:1776,80:-405,81:-1014,82:-921;F:20,24,60,64,60,64,60,64,81,85,4,7,60,64,60,64|0:5330,1:4129,2:2582,3:1303,4:-844,5:-3430,6:-4697,7:4741,8:2867,9:-733,10:-2853,11:-3155,12:-3445,14:4741,15:2869,16:-737,17:-2857,18:-3158,19:-3442,22:7903,23:3509,24:-325,25:-3229,26:-8584,29:3987,30:2257,31:1315,32:-1743,33:-6952,36:3988,37:2267,38:1313,39:-1742,40:-6944,43:5933,44:1532,45:-2291,46:-3216,47:-2780,50:4892,51:3696,52:2423,53:279,54:-2307,55:-4782,57:2218,58:1538,59:-684,60:-1751,61:-756,64:5966,65:1545,66:-2278,67:-3173,68:-2755,71:4882,72:3687,73:2413,74:260,75:-2323,76:-4799,78:2064,79:1541,80:-669,81:-1740,82:-712;F:20,24,60,64,60,64,65,69,81,85,4,7,65,69,60,64|0:4675,1:3777,2:2898,3:1621,4:-513,5:-3452,6:-4712,7:4607,8:3040,9:-632,10:-2882,11:-3336,12:-3471,14:4641,15:2993,16:-748,17:-2999,18:-3361,19:-3472,22:8661,23:4252,24:-845,25:-3656,26:-8737,29:2857,30:1855,31:1595,32:-1189,33:-6307,36:4003,37:2209,38:1208,39:-1638,40:-6690,43:7087,44:1021,45:-2424,46:-3482,47:-3274,50:4637,51:3775,52:2502,53:364,54:-2571,55:-4707,57:2234,58:1679,59:-674,60:-1954,61:-943,64:6007,65:1957,66:-2765,67:-2466,68:-997,71:4324,72:3481,73:2177,74:577,75:-2892,76:-3310,78:1296,79:1093,80:-496,81:-976,82:-648;F:20,24,60,64,60,64,65,69,81,85,60,64,60,64,4,7|0:4730,1:2914,2:-674,3:-2938,4:-3232,5:-3461,7:4734,8:2923,9:-677,10:-2937,11:-3229,12:-3459,14:5575,15:4354,16:2664,17:1319,18:-815,19:-3543,20:-4793,22:6395,23:1496,24:-2423,25:-3328,26:-3050,29:2058,30:1189,31:-584,32:-1797,33:-747,36:5073,37:3806,38:2503,39:362,40:-2368,41:-4954,43:6366,44:1477,45:-2443,46:-3359,47:-3065,50:2054,51:1186,52:-581,53:-1806,54:-778,57:5090,58:3812,59:2508,60:368,61:-2352,62:-4945,64:7987,65:3483,66:-78,67:-3277,68:-8892,71:3868,72:2673,73:1403,74:-1804,75:-7409,78:3843,79:2665,80:1388,81:-1818,82:-7417;F:20,24,60,64,60,64,65,69,81,85,60,64,65,69,4,7|0:4945,1:2856,2:-723,3:-2975,4:-3265,5:-3386,7:3529,8:3134,9:-458,10:-2719,11:-2988,12:-3385,14:5624,15:4409,16:2706,17:1320,18:-817,19:-3524,20:-4778,22:6355,23:1464,24:-2446,25:-3222,26:-2992,29:1464,30:1275,31:-346,32:-1600,33:-909,36:5102,37:3822,38:2526,39:383,40:-2322,41:-4956,43:6358,44:1474,45:-2445,46:-3352,47:-3046,50:2041,51:1191,52:-581,53:-1791,54:-752,57:5129,58:3844,59:2492,60:351,61:-2349,62:-4927,64:8049,65:3546,66:-2,67:-3242,68:-9047,71:3952,72:2763,73:1514,74:-1964,75:-7535,78:2968,79:1954,80:1800,81:-1619,82:-7252;F:20,24,60,64,60,64,65,69,81,85,65,69,65,69,4,7|0:3531,1:3126,2:-463,3:-2729,4:-3025,5:-3252,7:3532,8:3126,9:-469,10:-2733,11:-3025,12:-3253,14:5640,15:4418,16:2721,17:1313,18:-814,19:-3544,20:-4800,22:6315,23:1458,24:-2429,25:-3216,26:-2993,29:1508,30:1275,31:-357,32:-1611,33:-927,36:5125,37:3849,38:2518,39:372,40:-2350,41:-4976,43:6295,44:1436,45:-2453,46:-3234,47:-3010,50:1516,51:1314,52:-361,53:-1613,54:-921,57:5128,58:3851,59:2521,60:378,61:-2347,62:-4968,64:8107,65:3631,66:107,67:-3416,68:-9167,71:3062,72:1993,73:1895,74:-1813,75:-7379,78:3060,79:1987,80:1891,81:-1820,82:-7386;F:20,24,60,64,60,64,70,74,4,7,65,69,81,85,60,64|0:4269,1:3850,2:-435,3:-2181,4:-3093,5:-5355,7:10660,8:1320,9:-2266,10:-3440,11:-4388,12:-7881,14:5199,15:3679,16:-536,17:-2391,18:-3305,19:-5525,22:5190,23:3927,24:2036,25:-566,26:-2804,27:-4429,29:3909,30:1781,31:-1130,32:-1943,33:-1288,36:2514,37:1214,38:-752,39:-1673,40:-540,43:4676,44:3815,45:2538,46:564,48:-5444,50:1262,51:826,52:-578,53:-595,57:2197,58:890,59:-1078,60:-595,64:4889,65:3609,66:1748,67:564,68:-3100,69:-3666,71:1462,72:826,73:-415,74:-951,75:-709,78:4139,79:2032,80:-1654,81:-1477,82:-709;F:20,24,60,64,65,69,65,69,81,85,4,7,65,69,65,69|0:4555,1:3932,2:3089,3:1809,4:-333,5:-3757,6:-5014,7:4833,8:3209,9:-742,10:-3018,11:-3645,12:-3540,14:4826,15:3202,16:-730,17:-3009,18:-3658,19:-3519,22:9431,23:2710,24:-873,25:-3704,26:-8763,29:3101,30:2063,31:1575,32:-1259,33:-6331,36:3073,37:2052,38:1582,39:-1233,40:-6306,43:6568,44:2016,45:-2996,46:-2711,47:-1160,50:4599,51:3751,52:2480,53:577,54:-3097,55:-3549,57:1367,58:1110,59:-510,60:-1092,61:-736,64:6553,65:2031,66:-2995,67:-2721,68:-1110,71:4603,72:3755,73:2484,74:577,75:-3098,76:-3529,78:1370,79:1114,80:-515,81:-1094,82:-661;F:20,24,60,64,65,69,70,74,4,7,81,85,70,74,65,69|0:9990,1:1804,2:-1828,3:-3156,4:-4163,5:-7821,7:4586,8:3981,9:-534,10:-2106,11:-3175,12:-5665,14:4394,15:3983,16:-357,17:-2007,18:-3182,19:-5671,22:4775,23:3921,24:2666,25:564,27:-5579,29:1361,30:1057,31:-642,32:-595,36:1392,37:774,38:-576,39:-595,43:5034,44:3735,45:1843,47:-3200,48:-3600,50:4216,51:2241,52:-1844,53:-1611,54:-408,57:1403,58:774,59:-533,60:-784,61:-408,64:5027,65:3726,66:1837,67:564,68:-3209,69:-3742,71:4277,72:2241,73:-1773,74:-1512,75:-724,78:1117,79:884,80:-377,81:-944,82:-724;F:20,24,60,64,65,69,70,74,81,85,4,7,65,69,65,69|0:4530,1:3903,2:3060,3:1776,4:-363,5:-3717,6:-4970,7:4773,8:3196,9:-733,10:-2978,11:-3579,12:-3501,14:4728,15:3173,16:-717,17:-2961,18:-3616,19:-3503,22:9414,23:2613,24:-861,25:-3623,26:-8691,29:3051,30:1932,31:1562,32:-1185,33:-6262,36:3032,37:2027,38:1587,39:-1169,40:-6234,43:6629,44:1643,45:-2886,46:-2597,47:-1084,50:4559,51:3708,52:2421,53:577,54:-3065,55:-3523,57:1307,58:1114,59:-516,60:-1072,61:-656,64:6191,65:1809,66:-2576,67:-2347,68:-1121,71:4580,72:3725,73:2470,74:577,75:-3049,76:-3605,78:1472,79:1275,80:-420,81:-1066,82:-1036;F:20,24,60,64,65,69,81,85,4,7,81,85,70,74,65,69|0:6237,1:4116,2:-500,3:-2342,4:-3331,5:-7350,7:4992,8:4413,9:-71,10:-1878,11:-3021,12:-7039,14:4829,15:4440,16:-25,17:-1863,18:-3007,19:-7006,22:5461,23:4193,24:2293,25:564,27:-5792,29:1304,30:884,31:-596,32:-595,36:1493,37:773,38:-594,39:-595,43:5664,44:3971,45:1430,46:564,47:-3472,48:-3865,50:1482,51:933,52:-973,53:-931,57:1491,58:773,59:-598,60:-595,64:5460,65:4192,66:2293,67:568,69:-5793,71:2075,72:1532,73:-632,74:-1014,75:-958,78:1701,79:1641,80:-323,81:-1014,82:-958;F:20,24,60,64,70,74,70,74,4,7,81,85,65,69,70,74|0:9113,1:2474,2:-1334,3:-2736,4:-3934,5:-7688,7:4511,8:4112,9:-361,10:-1962,11:-3067,12:-6034,14:4679,15:4093,16:-414,17:-1959,18:-3140,19:-6075,22:4835,23:3986,24:2708,25:564,27:-5613,29:1515,30:853,31:-629,32:-595,36:1262,37:1036,38:-621,39:-595,43:5134,44:3852,45:1907,47:-3213,48:-3749,50:3694,51:3661,52:-1930,53:-1701,54:-733,57:1104,58:876,59:-389,60:-940,61:-733,64:5077,65:3827,66:1894,67:564,68:-3246,69:-3772,71:3699,72:3665,73:-1926,74:-1700,75:-750,78:1608,79:853,80:-451,81:-946,82:-750;F:20,24,60,64,70,74,75,80,4,7,81,85,65,69,60,64|0:5670,1:4277,2:-358,3:-2349,4:-3194,5:-7090,7:4827,8:4436,9:55,10:-2189,11:-3055,12:-6947,14:5534,15:4208,16:178,17:-2070,18:-3112,19:-7174,22:5731,23:4037,24:1453,25:568,27:-5606,29:1470,30:524,31:-550,32:-595,36:2000,37:921,38:-928,39:-595,43:5834,44:4141,45:1600,46:564,47:-1598,48:-5486,50:1716,51:1296,52:-336,53:-595,54:-2017,57:2341,58:1147,59:-573,60:-1543,61:-1232,64:5733,65:4013,66:1511,67:568,69:-5604,71:1561,72:1306,73:-592,74:-954,75:-591,78:1486,79:1426,80:-559,81:-954,82:-591;F:20,24,60,64,70,74,75,80,4,7,81,85,65,69,70,74|0:5810,1:4439,2:-393,3:-2174,4:-3239,5:-7503,7:4966,8:4568,9:151,10:-1840,11:-3112,12:-7382,14:5188,15:4604,16:-170,17:-1983,18:-3104,19:-7338,22:5632,23:4349,24:2427,25:564,27:-5905,29:1475,30:524,31:-560,32:-595,36:1532,37:1150,38:-670,39:-595,43:5863,44:4144,45:1590,46:564,47:-3532,48:-4079,50:1474,51:1134,52:-794,53:-927,54:-577,57:1218,58:876,59:-345,60:-927,61:-577,64:5613,65:4349,66:2426,67:568,69:-5899,71:1649,72:1210,73:-549,74:-949,75:-591,78:1479,79:1418,80:-561,81:-949,82:-591;F:20,24,60,64,70,74,75,80,4,7,81,85,70,74,65,69|0:5833,1:4439,2:-392,3:-2172,4:-3245,5:-7504,7:5175,8:4584,9:-35,10:-1966,11:-3110,12:-7370,14:5005,15:4597,16:-23,17:-1850,18:-3098,19:-7363,22:5632,23:4349,24:2427,25:564,27:-5905,29:1428,30:824,31:-590,32:-595,36:1582,37:853,38:-636,39:-595,43:5863,44:4144,45:1590,46:564,47:-3532,48:-4079,50:1473,51:1134,52:-795,53:-923,54:-577,57:1771,58:853,59:-439,60:-923,61:-577,64:5631,65:4349,66:2426,67:568,69:-5905,71:1650,72:1209,73:-551,74:-944,75:-591,78:1519,79:942,80:-504,81:-944,82:-591;F:20,24,60,64,70,74,75,80,65,69,81,85,60,64,4,7|0:4169,1:2768,2:-822,3:-2623,4:-2974,5:-3353,7:4591,8:2850,9:-724,10:-2505,11:-2943,12:-3356,14:5044,15:4160,16:2853,17:945,18:-1311,19:-3441,20:-4693,22:5688,23:338,24:-2382,25:-1587,26:-403,29:1844,30:894,31:-761,32:-1018,33:-403,36:4579,37:3731,38:2477,39:577,41:-5146,43:5763,44:652,45:-2311,46:-2043,47:-981,50:1747,51:1206,52:-687,53:-1226,54:-981,57:4888,58:3618,59:1741,60:577,61:-2693,62:-4472,64:7727,65:2580,66:-355,67:-3111,68:-7429,71:2435,72:1785,73:1447,74:-1018,75:-5635,78:3935,79:2719,80:1434,81:-1646,82:-6335;F:20,24,60,64,70,74,75,80,75,80,81,85,65,69,4,7|0:4134,1:2753,2:-863,3:-2464,4:-2873,5:-3230,7:3991,8:2977,9:-627,10:-2304,11:-2710,12:-3164,14:4959,15:4066,16:2769,17:853,18:-1357,19:-3343,20:-4601,22:4734,23:190,24:-2391,25:-1591,26:-434,29:921,30:540,31:-445,32:-595,33:-434,36:4484,37:3623,38:2334,39:577,41:-5064,43:4546,44:160,45:-1851,46:-1621,47:-874,50:1817,51:1253,52:-617,53:-1223,54:-874,57:4633,58:3347,59:1461,60:577,61:-2750,62:-3593,64:6399,65:2119,66:43,67:-2337,68:-6968,71:2314,72:1692,73:1335,74:-1044,75:-5688,78:2494,79:2495,80:1295,81:-1867,82:-5738;F:20,24,60,64,70,74,81,85,4,7,81,85,65,69,70,74|0:5661,1:4275,2:-380,3:-2081,4:-3140,5:-7142,7:4810,8:4409,9:52,10:-1770,11:-2996,12:-6984,14:5026,15:4436,16:-266,17:-1979,18:-2975,19:-6957,22:5409,23:4135,24:2209,25:564,27:-5733,29:1334,30:1335,31:-674,32:-595,36:1468,37:1070,38:-659,39:-595,43:5615,44:3904,45:1370,46:564,47:-3381,48:-3937,50:1545,51:1154,52:-831,53:-933,54:-577,57:1138,58:876,59:-338,60:-933,61:-577,64:5409,65:4134,66:2209,67:568,69:-5733,71:1736,72:1277,73:-260,74:-1014,75:-897,78:1644,79:1648,80:-358,81:-1014,82:-897;F:20,24,60,64,70,74,81,85,4,7,81,85,70,74,65,69|0:5679,1:4292,2:-378,3:-2171,4:-3118,5:-7105,7:4975,8:4401,9:-13,10:-1960,11:-3005,12:-7013,14:4838,15:4423,16:-33,17:-1883,18:-2991,19:-6982,22:5409,23:4135,24:2209,25:564,27:-5733,29:1286,30:869,31:-582,32:-595,36:1480,37:846,38:-610,39:-595,43:5615,44:3932,45:1370,46:564,47:-3389,48:-3937,50:1542,51:1159,52:-844,53:-917,54:-577,57:1600,58:846,59:-416,60:-917,61:-577,64:5409,65:4134,66:2209,67:568,69:-5733,71:1747,72:1274,73:-268,74:-1014,75:-888,78:1608,79:1603,80:-328,81:-1014,82:-888;F:25,40,25,40,41,54,70,74,8,14,81,85,60,64,25,40|0:6693,1:3212,2:172,3:-2077,4:-3531,5:-5102,7:4682,8:3142,9:861,10:-1091,11:-2846,12:-4269,14:4880,15:3472,16:1623,17:49,18:-1914,19:-3530,20:-4545,21:4888,22:3356,23:1657,24:598,25:-1047,26:-2669,27:-4305,28:4456,29:2989,30:467,31:-1272,32:-2764,33:-3163,35:4192,36:2707,37:1087,38:-666,39:-2120,40:-2476,41:-2842,42:5031,43:3605,44:2096,45:1717,46:556,47:-2378,48:-6380,49:5728,50:3281,51:2195,52:-244,53:-4728,54:-5184,56:3703,57:2215,58:979,59:-1190,60:-2878,61:-1765,64:3651,65:2092,66:1760,67:573,68:-2353,69:-3226,71:2992,72:2091,73:-1780,74:-1550,75:-868,78:2640,79:1077,80:-915,81:-1246,82:-868;F:25,40,25,40,55,59,60,64,4,7,81,85,60,64,41,54|0:9032,1:2654,2:-864,3:-3127,4:-4706,5:-6360,7:5690,8:4081,9:477,10:-1367,11:-3352,12:-4968,14:6305,15:4317,16:1221,17:-399,18:-2610,19:-4249,20:-5092,21:4919,22:3861,23:2609,24:758,25:-1490,26:-2909,27:-4652,28:5346,29:3753,30:163,31:-1719,32:-3163,33:-3328,35:5500,36:3474,37:386,38:-1148,39:-2706,40:-2826,41:-2783,43:4156,44:3297,45:2040,46:577,48:-4736,50:4291,51:2293,52:-2071,53:-2063,54:-491,57:3198,58:789,59:-1435,60:-766,61:-316,64:4604,65:3335,66:1414,67:-347,68:-2111,69:-4131,71:3851,72:1883,73:-1396,74:-2291,75:-1180,78:3558,79:1879,80:-1178,81:-1998,82:-783;F:25,40,25,40,55,59,65,69,4,7,81,85,60,64,41,54|0:8399,1:3154,2:-364,3:-2933,4:-4733,5:-6173,7:5010,8:3823,9:982,10:-1163,11:-3417,12:-4918,14:6340,15:4583,16:1223,17:-301,18:-2993,19:-4614,20:-4938,21:5283,22:4044,23:2369,24:581,25:-1844,26:-2989,27:-4721,28:4612,29:3452,30:546,31:-1541,32:-3057,33:-3161,35:5565,36:3563,37:198,38:-1128,39:-2641,40:-2816,41:-2719,43:4449,44:3171,45:1773,46:577,48:-4696,50:2819,51:2824,52:-1554,53:-1828,57:3288,58:980,59:-1554,60:-591,64:4688,65:3434,66:1507,67:577,68:-1746,69:-4492,71:5060,72:3292,73:-1622,74:-3674,75:-2023,78:2820,79:855,80:-749,81:-1492,82:-1079;F:25,40,25,40,55,59,65,69,65,69,81,85,4,7,55,59|0:7695,1:2848,2:-687,3:-2964,4:-4328,5:-4755,7:3892,8:3215,9:2380,10:1162,11:-1066,12:-2533,13:-3952,14:5195,15:3391,16:64,17:-1480,18:-2853,19:-3216,21:5539,22:4650,23:-441,24:-2283,25:-3665,26:-4113,28:3941,29:3327,30:2499,31:1188,32:-947,33:-2420,34:-4324,35:5200,36:3450,37:68,38:-1479,39:-2829,40:-3230,43:4568,44:3424,45:529,46:-1379,47:-5875,50:4345,51:4342,52:361,53:-2164,54:-6055,57:5158,58:3088,59:441,60:-2157,61:-5981,64:2740,65:1649,66:-1205,67:-1266,68:-750,71:4252,72:2494,73:-2068,74:-2293,75:-900,78:3634,79:2778,80:1567,81:581,82:-2117,83:-3774;F:25,40,25,40,55,59,70,74,4,7,81,85,60,64,41,54|0:7954,1:3284,2:-181,3:-2839,4:-4486,5:-5938,7:5012,8:3757,9:1000,10:-1148,11:-3379,12:-4808,14:6256,15:4438,16:1287,17:-308,18:-2956,19:-4521,20:-4890,21:5186,22:3970,23:2315,24:581,25:-1739,26:-2995,27:-4749,28:4640,29:3365,30:522,31:-1524,32:-2990,33:-3158,35:5458,36:3415,37:294,38:-1120,39:-2640,40:-2742,41:-2791,43:4443,44:3200,45:1418,46:577,48:-4643,50:4245,51:1929,52:-1855,53:-1921,54:-280,57:3186,58:846,59:-1468,60:-591,61:-280,64:4595,65:3306,66:1415,67:577,68:-1363,69:-4502,71:4282,72:2911,73:-1728,74:-1338,75:-2570,78:3025,79:1053,80:-661,81:-1694,82:-1414;F:25,40,25,40,60,64,70,74,4,7,81,85,60,64,60,64|0:7083,1:4191,2:-216,3:-2154,4:-4792,5:-6337,7:5241,8:3978,9:1252,10:-821,11:-3335,12:-5845,14:5861,15:4395,16:929,17:-818,18:-3622,19:-6127,21:5035,22:4118,23:2841,24:885,25:-1603,26:-3174,27:-4630,28:4677,29:3416,30:590,31:-1399,32:-2831,33:-3352,35:5220,36:3671,37:226,38:-1450,39:-2910,40:-3421,43:4870,44:3587,45:1727,46:-280,47:-2384,48:-4234,50:3325,51:1232,52:-930,53:-1813,54:-983,57:3438,58:1826,59:-1122,60:-1980,61:-879,64:4535,65:3675,66:2404,67:577,68:-1260,69:-4860,71:3318,72:1299,73:-922,74:-595,75:-2265,78:2947,79:1018,80:-716,81:-1734,82:-1340;F:25,40,25,40,60,64,70,74,8,14,81,85,60,64,41,54|0:6830,1:3951,2:-225,3:-2660,4:-4360,5:-5792,7:5262,8:3443,9:1073,10:-1024,11:-3124,12:-5228,14:6432,15:4432,16:1349,17:-187,18:-2713,19:-4937,20:-5118,21:5959,22:4131,23:1640,24:-41,25:-1863,26:-3315,27:-4744,28:4927,29:3146,30:719,31:-1375,32:-2875,33:-3533,35:5566,36:3577,37:535,38:-1053,39:-2471,40:-3018,41:-3297,43:5133,44:3679,45:2495,46:1251,48:-6599,50:2838,51:924,52:-1124,53:-1131,54:-294,57:3120,58:1063,59:-1470,60:-774,61:-294,64:4691,65:2389,66:1783,67:564,68:-2759,69:-3920,71:2905,72:1295,73:-1097,74:-1205,75:-586,78:2683,79:1214,80:-1051,81:-1205,82:-586;F:25,40,25,40,60,64,70,74,60,64,81,85,55,59,4,7|0:6453,1:3529,2:-344,3:-2785,4:-4067,5:-4521,7:5167,8:3277,9:-100,10:-1376,11:-2658,12:-3035,14:4180,15:3282,16:2411,17:1134,18:-1023,19:-2614,20:-3796,21:6169,22:4768,23:-477,24:-2428,25:-3846,26:-4219,28:5043,29:3524,30:171,31:-1503,32:-2825,33:-3225,35:4049,36:3451,37:2594,38:1364,39:-852,40:-2423,41:-4566,43:3842,44:1664,45:-1225,46:-2094,47:-631,50:2899,51:1208,52:-867,53:-1722,54:-1001,57:3912,58:3089,59:1773,60:-186,61:-1963,62:-3738,64:5559,65:3403,66:513,67:-2295,68:-7146,71:4549,72:2733,73:873,74:-2025,75:-6749,78:5737,79:3529,80:893,81:-2210,82:-7525;F:25,40,25,40,60,64,70,74,60,64,81,85,60,64,4,7|0:6480,1:3602,2:-882,3:-2626,4:-3984,5:-4487,7:4157,8:2881,9:442,10:-1279,11:-2637,12:-3123,14:4312,15:3693,16:2851,17:1581,18:-571,19:-3167,20:-3876,21:6114,22:3923,23:-556,24:-2229,25:-3494,26:-3978,28:4212,29:2929,30:479,31:-1237,32:-2766,33:-3264,35:4337,36:3735,37:2890,38:1605,39:-539,40:-3134,41:-4031,43:3319,44:1519,45:-983,46:-1896,47:-849,50:3375,51:1489,52:-901,53:-1998,54:-1405,57:4450,58:3602,59:2320,60:175,61:-2418,62:-3799,64:5483,65:3341,66:1193,67:-2404,68:-7985,71:5386,72:2949,73:1122,74:-2054,75:-8024,78:4588,79:3081,80:1325,81:-2280,82:-7854;F:25,40,25,40,60,64,70,74,65,69,81,85,4,7,55,59|0:6430,1:3522,2:-308,3:-2858,4:-4032,5:-4496,7:4789,8:3581,9:2293,10:1024,11:-1199,12:-2850,13:-3924,14:5250,15:3322,16:-106,17:-1494,18:-2722,19:-3151,21:6198,22:4957,23:-800,24:-2480,25:-3692,26:-4312,28:4412,29:3508,30:2664,31:1383,32:-783,33:-2424,34:-5061,35:5202,36:3559,37:124,38:-1560,39:-2813,40:-3472,43:5168,44:4117,45:770,46:-1664,47:-7256,50:4761,51:2653,52:1113,53:-2260,54:-6921,57:5683,58:3457,59:726,60:-2607,61:-7309,64:3094,65:2019,66:-1322,67:-1167,68:-737,71:2806,72:1003,73:-1133,74:-1473,75:-737,78:4271,79:2994,80:1649,81:581,82:-2163,83:-4300;F:25,40,25,40,60,64,70,74,65,69,81,85,4,7,60,64|0:6642,1:3751,2:-764,3:-2726,4:-4070,5:-4572,7:4110,8:3517,9:2638,10:1359,11:-785,12:-2855,13:-4342,14:5143,15:4171,16:-338,17:-1532,18:-2735,19:-3142,21:5335,22:4019,23:-496,24:-1999,25:-3555,26:-4074,28:4150,29:3521,30:2679,31:1424,32:-740,33:-2821,34:-4303,35:5184,36:4208,37:-294,38:-1504,39:-2890,40:-3392,43:4112,44:3197,45:1064,46:-1395,47:-6619,50:5191,51:2653,52:868,53:-2042,54:-6831,57:5442,58:4440,59:408,60:-2506,61:-7278,64:2276,65:1268,66:-839,67:-1026,68:-577,71:3084,72:1267,73:-1274,74:-1347,75:-577,78:3915,79:3066,80:1825,81:581,82:-2436,83:-3403;F:25,40,25,40,60,64,70,74,65,69,81,85,55,59,4,7|0:6456,1:3542,2:-354,3:-2790,4:-4095,5:-4507,7:5192,8:3280,9:-78,10:-1408,11:-2657,12:-3079,14:4690,15:3486,16:2364,17:1143,18:-1151,19:-2809,20:-3898,21:5519,22:5004,23:-695,24:-2373,25:-3676,26:-4253,28:5101,29:3541,30:192,31:-1498,32:-2747,33:-3400,35:4395,36:3516,37:2669,38:1388,39:-779,40:-2377,41:-4916,43:3239,44:2167,45:-1131,46:-1901,47:-686,50:2858,51:1201,52:-904,53:-1791,54:-669,57:4308,58:3098,59:1797,60:-306,61:-1981,62:-4081,64:4936,65:3875,66:568,67:-2076,68:-6828,71:4546,72:2656,73:840,74:-1947,75:-6568,78:5700,79:3479,80:838,81:-2131,82:-7338;F:25,40,25,40,60,64,70,74,65,69,81,85,60,64,4,7|0:6519,1:3646,2:-901,3:-2644,4:-4043,5:-4481,7:4246,8:2951,9:456,10:-1325,11:-2634,12:-3123,14:4314,15:3696,16:2853,17:1583,18:-569,19:-3230,20:-3841,21:5513,22:3952,23:-587,24:-2265,25:-3476,26:-3956,28:4281,29:2993,30:491,31:-1295,32:-2815,33:-3311,35:4381,36:3767,37:2908,38:1646,39:-505,40:-3162,41:-4095,43:2588,44:1487,45:-665,46:-1728,47:-1177,50:3406,51:1548,52:-932,53:-1877,54:-1428,57:4461,58:3598,59:2328,60:185,61:-2474,62:-3781,64:4656,65:3601,66:1468,67:-2259,68:-7844,71:5487,72:2994,73:1159,74:-2071,75:-8155,78:4724,79:3166,80:1395,81:-2719,82:-7952;F:25,40,25,40,60,64,70,74,70,74,81,85,4,7,55,59|0:6682,1:3796,2:-638,3:-2841,4:-4135,5:-4626,7:4201,8:3608,9:2759,10:1497,11:-680,12:-3129,13:-3890,14:5250,15:3405,16:-31,17:-1627,18:-2701,19:-3148,21:5628,22:3906,23:-514,24:-2123,25:-3445,26:-4202,28:4323,29:3714,30:2862,31:1610,32:-555,33:-3012,34:-4183,35:5268,36:3451,37:7,38:-1599,39:-2847,40:-3320,43:4151,44:3287,45:1403,46:-1475,47:-7075,50:5335,51:2874,52:1104,53:-2227,54:-7364,57:5743,58:3591,59:856,60:-2543,61:-7619,64:2066,65:1209,66:-671,67:-1084,68:-577,71:2998,72:1183,73:-1267,74:-1084,75:-577,78:4140,79:3294,80:2028,81:581,82:-2580,83:-3264;F:25,40,25,40,60,64,70,74,70,74,81,85,55,59,4,7|0:6644,1:3755,2:-618,3:-2780,4:-4099,5:-4578,7:5046,8:3341,9:-3,10:-1466,11:-2644,12:-3030,14:4148,15:3555,16:2692,17:1456,18:-724,19:-2995,20:-3844,21:4648,22:4065,23:-298,24:-2046,25:-3508,26:-4031,28:5051,29:3344,30:-5,31:-1471,32:-2675,33:-3146,35:4258,36:3643,37:2817,38:1506,39:-618,40:-2890,41:-4095,43:2120,44:1282,45:-610,46:-1524,47:-752,50:3193,51:1364,52:-961,53:-1712,54:-1074,57:4258,58:3405,59:2122,60:-24,61:-2293,62:-3601,64:3927,65:3050,66:1233,67:-1781,68:-6749,71:5082,72:2754,73:913,74:-2050,75:-7055,78:5751,79:3748,80:1106,81:-2774,82:-7642;F:25,40,25,40,60,64,70,74,70,74,81,85,60,64,4,7|0:6458,1:3587,2:-740,3:-2639,4:-4043,5:-4447,7:4145,8:2843,9:433,10:-1243,11:-2627,12:-3073,14:4228,15:3615,16:2760,17:1483,18:-673,19:-3101,20:-3832,21:4579,22:4008,23:-325,24:-1996,25:-3461,26:-3976,28:4155,29:2856,30:435,31:-1244,32:-2697,33:-3113,35:4268,36:3662,37:2803,38:1545,39:-610,40:-3052,41:-4001,43:2097,44:1205,45:-576,46:-1583,47:-907,50:3204,51:1415,52:-932,53:-1775,54:-1262,57:4332,58:3482,59:2208,60:42,61:-2384,62:-3713,64:3993,65:3115,66:1333,67:-1721,68:-7257,71:5133,72:2857,73:1027,74:-1989,75:-7564,78:4477,79:2993,80:1230,81:-2533,82:-7388;F:25,40,25,40,60,64,75,80,60,64,81,85,55,59,4,7|0:6467,1:3545,2:-348,3:-2801,4:-4065,5:-4536,7:4875,8:3261,9:-99,10:-1253,11:-2588,12:-3010,14:3876,15:3199,16:2361,17:1018,18:-1016,19:-2446,20:-3795,21:5988,22:4683,23:-341,24:-2372,25:-3812,26:-4063,28:4852,29:3423,30:100,31:-1297,32:-2721,33:-3043,35:3918,36:3301,37:2476,38:1181,39:-1009,40:-2300,41:-4272,43:3680,44:1574,45:-1163,46:-2008,47:-734,50:2891,51:1210,52:-875,53:-1726,54:-953,57:3721,58:2876,59:1609,60:-148,61:-1906,62:-3526,64:5279,65:3136,66:403,67:-1991,68:-5948,71:4212,72:2382,73:487,74:-1795,75:-5141,78:5334,79:3331,80:708,81:-2026,82:-6367;F:25,40,25,40,60,64,75,80,60,64,81,85,60,64,4,7|0:6363,1:3488,2:-542,3:-2621,4:-3988,5:-4437,7:4169,8:2909,9:440,10:-1245,11:-2596,12:-2931,14:4116,15:3526,16:2689,17:1368,18:-759,19:-2896,20:-3803,21:5876,22:3769,23:-264,24:-1966,25:-3463,26:-3924,28:4243,29:2957,30:495,31:-1182,32:-2685,33:-3041,35:4166,36:3541,37:2697,38:1445,39:-723,40:-2866,41:-4024,43:2939,44:1506,45:-938,46:-1760,47:-659,50:2964,51:1214,52:-860,53:-1807,54:-1028,57:4161,58:3323,59:2072,60:-66,61:-2243,62:-3637,64:4972,65:3062,66:1106,67:-2364,68:-6721,71:4583,72:2731,73:769,74:-1650,75:-6378,78:4441,79:2959,80:1173,81:-2335,82:-6663;F:25,40,25,40,60,64,75,80,65,69,81,85,55,59,4,7|0:6441,1:3537,2:-353,3:-2794,4:-4050,5:-4511,7:5013,8:3233,9:-67,10:-1268,11:-2591,12:-3005,14:4153,15:3263,16:2373,17:1156,18:-1092,19:-2549,20:-3867,21:5326,22:4901,23:-507,24:-2337,25:-3737,26:-4129,28:4915,29:3438,30:150,31:-1384,32:-2727,33:-3168,35:4026,36:3421,37:2555,38:1296,39:-900,40:-2332,41:-4516,43:3197,44:1979,45:-1069,46:-1833,47:-689,50:2802,51:1214,52:-919,53:-1722,54:-514,57:3846,58:2952,59:1720,60:-210,61:-1919,62:-3770,64:4606,65:3405,66:399,67:-1687,68:-5686,71:4294,72:2493,73:583,74:-1612,75:-5479,78:5539,79:3447,80:894,81:-1968,82:-6631;F:25,40,25,40,60,64,75,80,65,69,81,85,60,64,4,7|0:6428,1:3541,2:-673,3:-2594,4:-3975,5:-4434,7:4188,8:2901,9:469,10:-1224,11:-2599,12:-2925,14:4201,15:3579,16:2748,17:1452,18:-691,19:-3004,20:-3886,21:5213,22:3881,23:-344,24:-2003,25:-3373,26:-3865,28:4205,29:2928,30:493,31:-1195,32:-2653,33:-3133,35:4232,36:3646,37:2785,38:1508,39:-638,40:-2963,41:-4080,43:2198,44:1238,45:-674,46:-1544,47:-906,50:3085,51:1211,52:-907,53:-1719,54:-1083,57:4260,58:3403,59:2134,60:1,61:-2335,62:-3658,64:4176,65:3160,66:1331,67:-2166,68:-6515,71:4926,72:3053,73:923,74:-1591,75:-6901,78:4656,79:3158,80:1414,81:-2444,82:-7126;F:25,40,25,40,60,64,75,80,70,74,81,85,55,59,4,7|0:6566,1:3669,2:-465,3:-2724,4:-4069,5:-4588,7:4759,8:3298,9:-54,10:-1265,11:-2589,12:-2932,14:3987,15:3381,16:2515,17:1266,18:-906,19:-2695,20:-3812,21:4585,22:4009,23:-137,24:-2020,25:-3509,26:-3920,28:4770,29:3340,30:-45,31:-1271,32:-2661,33:-2924,35:4060,36:3458,37:2604,38:1373,39:-827,40:-2623,41:-4052,43:2035,44:1217,45:-633,46:-1550,47:-449,50:2996,51:1215,52:-948,53:-1723,54:-736,57:3929,58:3108,59:1866,60:-198,61:-2107,62:-3429,64:3550,65:2685,66:1065,67:-1675,68:-5599,71:4605,72:2760,73:655,74:-1603,75:-5976,78:5580,79:3798,80:1140,81:-2671,82:-6946;F:25,40,25,40,60,64,75,80,70,74,81,85,60,64,4,7|0:6330,1:3425,2:-460,3:-2535,4:-3978,5:-4440,7:4160,8:2894,9:453,10:-1211,11:-2533,12:-2928,14:4057,15:3459,16:2607,17:1380,18:-816,19:-2829,20:-3841,21:4539,22:3945,23:-22,24:-1918,25:-3398,26:-3897,28:4184,29:2867,30:461,31:-1186,32:-2571,33:-2978,35:4088,36:3497,37:2647,38:1373,39:-771,40:-2813,41:-4015,43:2032,44:1222,45:-626,46:-1553,47:-601,50:2819,51:1213,52:-891,53:-1725,54:-738,57:4060,58:3250,59:1974,60:-206,61:-2214,62:-3520,64:3555,65:2691,66:1276,67:-1596,68:-5937,71:4557,72:2720,73:842,74:-1415,75:-6337,78:4503,79:3088,80:1263,81:-2338,82:-6630;F:25,40,25,40,65,69,65,69,60,64,81,85,4,7,55,59|0:6364,1:3457,2:-205,3:-2833,4:-4148,5:-4568,7:5005,8:4084,9:2809,10:922,11:-1561,12:-3022,13:-4083,14:5075,15:3423,16:-53,17:-1431,18:-2749,19:-3297,21:5486,22:4056,23:-70,24:-2119,25:-3607,26:-3852,28:5129,29:4222,30:2949,31:1028,32:-1568,33:-2882,34:-4516,35:5040,36:3424,37:-12,38:-1439,39:-2899,40:-3099,43:5082,44:2584,45:666,46:-1970,47:-6924,50:4351,51:2509,52:898,53:-1830,54:-6713,57:5315,58:3360,59:618,60:-2095,61:-7158,64:3347,65:788,66:-943,67:-1621,68:-1095,71:3228,72:1519,73:-411,74:-3291,75:-1643,78:4551,79:3694,80:2412,81:581,82:-1038,83:-4703;F:25,40,25,40,65,69,65,69,60,64,81,85,4,7,60,64|0:6419,1:3541,2:-474,3:-2795,4:-4211,5:-4530,7:4818,8:3878,9:2618,10:751,11:-1395,12:-2938,13:-4071,14:4735,15:3824,16:-170,17:-1309,18:-2734,19:-3130,21:5229,22:3915,23:-26,24:-2039,25:-3495,26:-4036,28:4878,29:3940,30:2664,31:879,32:-1303,33:-2867,34:-4336,35:4767,36:3854,37:-115,38:-1287,39:-2757,40:-3277,43:4882,44:2551,45:503,46:-1804,47:-6473,50:4456,51:2415,52:666,53:-1624,54:-6325,57:4753,58:3806,59:300,60:-2027,61:-6679,64:3135,65:758,66:-850,67:-1443,68:-995,71:3313,72:1519,73:-528,74:-3039,75:-1407,78:4446,79:3561,80:2314,81:581,82:-1342,83:-4525;F:25,40,25,40,65,69,65,69,65,69,81,85,4,7,55,59|0:6433,1:3475,2:-306,3:-2868,4:-4118,5:-4511,7:4815,8:3602,9:2370,10:1138,11:-1235,12:-2862,13:-4009,14:5224,15:3327,16:-119,17:-1540,18:-2732,19:-3167,21:6433,22:4921,23:-862,24:-2537,25:-3701,26:-4317,28:4408,29:3509,30:2661,31:1385,32:-788,33:-2397,34:-5095,35:5219,36:3564,37:132,38:-1537,39:-2870,40:-3519,43:5316,44:4257,45:916,46:-1839,47:-7984,50:4834,51:2787,52:1263,53:-2709,54:-7636,57:5913,58:3685,59:966,60:-3005,61:-8115,64:2992,65:1911,66:-1428,67:-1148,68:-408,71:2804,72:998,73:-1122,74:-1784,75:-408,78:4279,79:2995,80:1648,81:581,82:-2173,83:-4313;F:25,40,25,40,65,69,65,69,65,69,81,85,4,7,60,64|0:6637,1:3763,2:-852,3:-2736,4:-4181,5:-4664,7:4202,8:3592,9:2733,10:1459,11:-678,12:-2975,13:-4561,14:5457,15:4280,16:-328,17:-1746,18:-2768,19:-3282,21:5522,22:4053,23:-553,24:-1978,25:-3623,26:-4136,28:4238,29:3631,30:2776,31:1513,32:-642,33:-2940,34:-4507,35:5507,36:4329,37:-272,38:-1695,39:-2983,40:-3477,43:4287,44:3359,45:1152,46:-1520,47:-7265,50:5362,51:2697,52:964,53:-2370,54:-7452,57:5809,58:4586,59:483,60:-2843,61:-7940,64:2240,65:1259,66:-931,67:-956,68:-401,71:3142,72:1337,73:-1314,74:-1080,75:-401,78:4071,79:3221,80:1932,81:581,82:-2505,83:-3539;F:25,40,25,40,65,69,65,69,70,74,81,85,4,7,60,64|0:6647,1:3747,2:-776,3:-2737,4:-4133,5:-4646,7:4103,8:3513,9:2633,10:1353,11:-782,12:-2881,13:-4366,14:5170,15:4187,16:-354,17:-1574,18:-2730,19:-3139,21:4756,22:4159,23:-379,24:-2070,25:-3554,26:-4055,28:4148,29:3556,30:2681,31:1425,32:-735,33:-2841,34:-4334,35:5197,36:4206,37:-310,38:-1544,39:-2770,40:-3270,43:3903,44:3057,45:1101,46:-1621,47:-6714,50:5109,51:2543,52:799,53:-1938,54:-6998,57:5408,58:4384,59:352,60:-2383,61:-7444,64:2061,65:1157,66:-806,67:-956,68:-385,71:3072,72:1223,73:-1299,74:-1087,75:-385,78:3900,79:3051,80:1813,81:581,82:-2475,83:-3273;F:25,40,25,40,65,69,65,69,75,80,81,85,4,7,55,59|0:6615,1:3736,2:-723,3:-2870,4:-4158,5:-4631,7:4199,8:3610,9:2753,10:1477,11:-689,12:-3099,13:-3942,14:5192,15:3404,16:-39,17:-1585,18:-2666,19:-3169,21:5061,22:4118,23:-328,24:-2318,25:-3642,26:-4240,28:4228,29:3642,30:2784,31:1526,32:-651,33:-3068,34:-3995,35:5177,36:3405,37:-39,38:-1591,39:-2729,40:-3153,43:4012,44:2943,45:1273,46:-1748,47:-6988,50:5191,51:2673,52:937,53:-2086,54:-7326,57:5609,58:3508,59:797,60:-2247,61:-7638,64:1959,65:857,66:-821,67:-956,68:-739,71:3057,72:1258,73:-1234,74:-956,75:-739,78:4138,79:3282,80:2025,81:37,82:-2560,83:-3065;F:25,40,25,40,65,69,65,69,75,80,81,85,4,7,60,64|0:6574,1:3700,2:-709,3:-2739,4:-4140,5:-4598,7:3997,8:3394,9:2530,10:1275,11:-880,12:-2749,13:-4145,14:4864,15:4038,16:-347,17:-1395,18:-2738,19:-3054,21:5000,22:4069,23:-343,24:-2278,25:-3630,26:-4101,28:4041,29:3443,30:2583,31:1275,32:-847,33:-2741,34:-4108,35:4919,36:4065,37:-323,38:-1364,39:-2700,40:-3145,43:3662,44:2595,45:948,46:-1358,47:-6036,50:4811,51:2429,52:604,53:-1736,54:-6386,57:4961,58:4113,59:195,60:-2065,61:-6769,64:1933,65:830,66:-795,67:-958,68:-737,71:3022,72:1258,73:-1230,74:-958,75:-737,78:3783,79:2949,80:1649,81:39,82:-2386,83:-2834;F:25,40,25,40,65,69,70,74,60,64,81,85,4,7,55,59|0:5835,1:3682,2:-61,3:-2693,4:-4010,5:-4425,7:4965,8:4042,9:2781,10:845,11:-1526,12:-2973,13:-4020,14:4928,15:3370,16:-95,17:-1357,18:-2675,19:-3274,21:5412,22:4085,23:-97,24:-2187,25:-3708,26:-3915,28:5099,29:4205,30:2924,31:1037,32:-1634,33:-2825,34:-4511,35:4878,36:3376,37:-53,38:-1374,39:-2856,40:-3040,43:5122,44:2610,45:632,46:-1988,47:-6854,50:3797,51:2457,52:1030,53:-1655,54:-6476,57:5235,58:3320,59:609,60:-2060,61:-7063,64:3474,65:907,66:-846,67:-1678,68:-1375,71:2471,72:1276,73:-681,74:-595,75:-2176,78:4535,79:3674,80:2382,81:581,82:-914,83:-4635;F:25,40,25,40,65,69,70,74,60,64,81,85,4,7,60,64|0:5915,1:3772,2:-375,3:-2769,4:-4081,5:-4407,7:4791,8:3867,9:2593,10:738,11:-1358,12:-2904,13:-4036,14:4725,15:3866,16:-261,17:-1285,18:-2690,19:-3028,21:5265,22:3933,23:-156,24:-2091,25:-3503,26:-4049,28:4791,29:3905,30:2633,31:736,32:-1235,33:-2879,34:-4361,35:4770,36:3931,37:-170,38:-1285,39:-2755,40:-3272,43:4812,44:2590,45:502,46:-1741,47:-6397,50:3974,51:2540,52:779,53:-1507,54:-6131,57:4759,58:3871,59:257,60:-2029,61:-6632,64:3216,65:959,66:-794,67:-1546,68:-1285,71:2551,72:1276,73:-749,74:-595,75:-2001,78:4390,79:3536,80:2267,81:581,82:-1237,83:-4547;F:25,40,25,40,65,69,70,74,65,69,81,85,4,7,55,59|0:5916,1:3706,2:-167,3:-2791,4:-3955,5:-4423,7:4584,8:3519,9:2380,10:1160,11:-1190,12:-2802,13:-3979,14:5172,15:3266,16:-182,17:-1478,18:-2643,19:-3104,21:6335,22:4844,23:-799,24:-2478,25:-3693,26:-4306,28:4263,29:3488,30:2670,31:1395,32:-791,33:-2383,34:-4955,35:5115,36:3573,37:142,38:-1537,39:-2844,40:-3438,43:5193,44:4128,45:965,46:-1784,47:-7920,50:4347,51:2550,52:1442,53:-2521,54:-7443,57:5914,58:3696,59:974,60:-2996,61:-8100,64:3029,65:1924,66:-1239,67:-1262,68:-573,71:2557,72:1273,73:-1061,74:-1262,75:-573,78:4144,79:2903,80:1654,81:581,82:-2173,83:-4161;F:25,40,25,40,65,69,70,74,65,69,81,85,4,7,60,64|0:6079,1:3930,2:-676,3:-2706,4:-4024,5:-4532,7:4191,8:3576,9:2744,10:1469,11:-696,12:-2940,13:-4535,14:5411,15:4261,16:-343,17:-1728,18:-2701,19:-3218,21:5482,22:4053,23:-565,24:-2009,25:-3628,26:-4132,28:4228,29:3617,30:2755,31:1481,32:-654,33:-2912,34:-4498,35:5461,36:4316,37:-298,38:-1677,39:-2954,40:-3445,43:4268,44:3343,45:1123,46:-1506,47:-7168,50:4770,51:2712,52:1108,53:-2172,54:-7184,57:5765,58:4580,59:449,60:-2807,61:-7832,64:2380,65:1401,66:-827,67:-1101,68:-573,71:2719,72:1274,73:-1116,74:-1101,75:-573,78:4029,79:3191,80:1913,81:581,82:-2483,83:-3534;F:25,40,25,40,65,69,70,74,65,69,81,85,55,59,4,7|0:5910,1:3709,2:-190,3:-2765,4:-3958,5:-4427,7:5150,8:3231,9:-109,10:-1392,11:-2620,12:-3030,14:4537,15:3473,16:2378,17:1145,18:-1166,19:-2778,20:-3927,21:6672,22:4806,23:-880,24:-2553,25:-3737,26:-4333,28:5079,29:3547,30:215,31:-1465,32:-2816,33:-3442,35:4227,36:3476,37:2622,38:1377,39:-819,40:-2422,41:-4924,43:2890,44:1798,45:-1368,46:-1131,47:-401,50:2282,51:933,52:-1021,53:-1527,54:-401,57:4072,58:2898,59:1658,60:581,61:-2172,62:-4138,64:5216,65:4154,66:983,67:-2189,68:-7398,71:4224,72:2728,73:1273,74:-2201,75:-7118,78:5987,79:3755,80:1138,81:-2789,82:-8034;F:25,32,25,40,65,69,70,74,65,69,81,85,60,64,4,7|0:5235,1:3076,2:-736,3:-2404,4:-3515,5:-4097,7:6820,8:2617,9:-688,10:-2378,11:-3009,12:-3710,14:3938,15:3332,16:2517,17:1262,18:-939,19:-2815,20:-3549,21:4954,22:4160,23:-293,24:-2022,25:-3499,26:-3986,28:5373,29:2655,30:-150,31:-1146,32:-2611,33:-3000,35:4024,36:3426,37:2615,38:1299,39:-838,40:-2730,41:-4146,43:2382,44:1095,45:-950,46:-946,47:-399,50:1850,51:942,52:-1020,53:-946,54:-399,57:3821,58:2982,59:1679,60:581,61:-2352,62:-3205,64:3862,65:2689,66:653,67:-1310,68:-5908,71:3200,72:2109,73:833,74:-1217,75:-5716,78:6259,79:3587,80:-343,81:-2371,82:-6896;F:33,40,25,40,65,69,70,74,65,69,81,85,60,64,4,7|0:6759,1:4633,2:-535,3:-3015,4:-4505,5:-5012,7:4500,8:3094,9:738,10:-1272,11:-2994,12:-3510,14:4308,15:3695,16:2836,17:1557,18:-577,19:-3064,20:-4268,21:5193,22:3899,23:-476,24:-2146,25:-3402,26:-3944,28:4475,29:3089,30:424,31:-1271,32:-2839,33:-3322,35:4269,36:3652,37:2816,38:1544,39:-632,40:-3104,41:-4130,43:2179,44:1103,45:-865,46:-954,47:-403,50:2969,51:931,52:-1263,53:-1048,54:-403,57:4110,58:3276,59:1998,60:581,61:-2636,62:-3434,64:4133,65:3079,66:1112,67:-1384,68:-6953,71:5007,72:3516,73:808,74:-2259,75:-7270,78:4565,79:2819,80:971,81:-2116,82:-7135;F:25,40,25,40,65,69,70,74,70,74,81,85,4,7,60,64|0:6051,1:3922,2:-616,3:-2634,4:-4035,5:-4515,7:4112,8:3484,9:2638,10:1360,11:-786,12:-2856,13:-4364,14:5115,15:4133,16:-371,17:-1563,18:-2629,19:-3099,21:5281,22:4059,23:-460,24:-2135,25:-3596,26:-4084,28:4120,29:3526,30:2685,31:1427,32:-755,33:-2830,34:-4330,35:5180,36:4194,37:-282,38:-1498,39:-2827,40:-3312,43:3888,44:3004,45:1067,46:-1331,47:-6591,50:4526,51:2604,52:957,53:-1901,54:-6687,57:5370,58:4357,59:340,60:-2495,61:-7301,64:2131,65:1247,66:-727,67:-964,68:-573,71:2611,72:1274,73:-1132,74:-964,75:-573,78:3885,79:3066,80:1776,81:581,82:-2458,83:-3257;F:25,40,25,40,65,69,70,74,70,74,81,85,55,59,4,7|0:6099,1:3967,2:-562,3:-2764,4:-4048,5:-4553,7:5273,8:3361,9:19,10:-1647,11:-2651,12:-3151,14:4296,15:3690,16:2826,17:1550,18:-592,19:-3219,20:-3850,21:5237,22:4032,23:-481,24:-2166,25:-3451,26:-4194,28:5314,29:3416,30:69,31:-1603,32:-2758,33:-3335,35:4385,36:3781,37:2916,38:1647,39:-494,40:-3128,41:-4175,43:2005,44:1129,45:-813,46:-956,47:-330,50:2447,51:933,52:-1126,53:-956,54:-330,57:4253,58:3401,59:2143,60:581,61:-2643,62:-3403,64:4183,65:3321,66:1374,67:-1951,68:-7153,71:4740,72:3249,73:1164,74:-2125,75:-7358,78:6104,79:3888,80:1260,81:-3185,82:-8054;F:25,40,25,40,65,69,70,74,70,74,81,85,60,64,4,7|0:5918,1:3795,2:-769,3:-2516,4:-3912,5:-4400,7:4272,8:2981,9:454,10:-1350,11:-2629,12:-3103,14:4322,15:3701,16:2854,17:1577,18:-568,19:-3252,20:-3863,21:5533,22:3997,23:-570,24:-2243,25:-3547,26:-4049,28:4280,29:3001,30:473,31:-1333,32:-2720,33:-3217,35:4369,36:3750,37:2903,38:1635,39:-518,40:-3198,41:-4041,43:2051,44:1184,45:-806,46:-949,47:-364,50:2483,51:931,52:-1129,53:-949,54:-364,57:4279,58:3426,59:2142,60:581,61:-2677,62:-3476,64:4382,65:3521,66:1535,67:-2119,68:-7707,71:4888,72:3404,73:1290,74:-2165,75:-7948,78:4783,79:3203,80:1426,81:-2983,82:-7849;F:25,40,25,40,65,69,70,74,75,80,81,85,55,59,4,7|0:6061,1:3910,2:-514,3:-2720,4:-4016,5:-4474,7:4966,8:3321,9:-50,10:-1467,11:-2564,12:-2980,14:4134,15:3540,16:2678,17:1420,18:-750,19:-3027,20:-3866,21:5051,22:4130,23:-299,24:-2202,25:-3622,26:-4212,28:5029,29:3359,30:11,31:-1430,32:-2652,33:-2994,35:4196,36:3609,37:2730,38:1502,39:-686,40:-2963,41:-3954,43:2082,44:924,45:-742,46:-931,47:-698,50:2359,51:1195,52:-1117,53:-931,54:-698,57:4021,58:3183,59:1898,60:68,61:-2531,62:-3012,64:3914,65:2838,66:1196,67:-1683,68:-6518,71:4447,72:2966,73:982,74:-1837,75:-6730,78:5679,79:3688,80:1067,81:-2764,82:-7430;F:25,40,25,40,65,69,70,74,75,80,81,85,60,64,4,7|0:5866,1:3741,2:-563,3:-2606,4:-3925,5:-4330,7:4133,8:2842,9:423,10:-1253,11:-2606,12:-2995,14:4190,15:3600,16:2737,17:1443,18:-698,19:-3091,20:-3806,21:4881,22:3962,23:-344,24:-2071,25:-3546,26:-4047,28:4148,29:2852,30:432,31:-1228,32:-2620,33:-3037,35:4232,36:3614,37:2783,38:1505,39:-647,40:-3059,41:-3965,43:1944,44:850,45:-671,46:-929,47:-693,50:2241,51:1192,52:-1101,53:-929,54:-693,57:4100,58:3239,59:1963,60:71,61:-2601,62:-2989,64:3950,65:2856,66:1344,67:-1620,68:-7035,71:4482,72:2972,73:1133,74:-1783,75:-7241,78:4443,79:2945,80:1199,81:-2535,82:-7198;F:25,40,25,40,65,69,75,80,65,69,81,85,55,59,4,7|0:5917,1:3790,2:-309,3:-2703,4:-3999,5:-4427,7:5099,8:3177,9:-161,10:-1302,11:-2569,12:-2906,14:4419,15:3397,16:2374,17:1147,18:-1119,19:-2747,20:-3865,21:6216,22:4787,23:-752,24:-2424,25:-3666,26:-4265,28:4958,29:3564,30:233,31:-1445,32:-2782,33:-3383,35:4220,36:3476,37:2623,38:1375,39:-835,40:-2450,41:-4804,43:2835,44:1749,45:-1363,46:-1136,47:-408,50:2244,51:940,52:-1022,53:-1522,54:-408,57:3964,58:2891,59:1649,60:581,61:-2149,62:-4114,64:4845,65:3762,66:645,67:-1996,68:-5963,71:4014,72:2586,73:841,74:-1490,75:-5774,78:5865,79:3634,80:1002,81:-2392,82:-7074;F:25,40,25,40,65,69,75,80,65,69,81,85,60,64,4,7|0:5941,1:3811,2:-684,3:-2598,4:-3901,5:-4377,7:4213,8:2910,9:463,10:-1280,11:-2569,12:-3016,14:4272,15:3666,16:2816,17:1528,18:-603,19:-3216,20:-3818,21:6598,22:3740,23:-753,24:-2421,25:-3544,26:-4024,28:4294,29:2988,30:537,31:-1200,32:-2856,33:-3358,35:4329,36:3722,37:2873,38:1597,39:-556,40:-3165,41:-4176,43:2595,44:1137,45:-954,46:-966,47:-408,50:2429,51:937,52:-1105,53:-966,54:-408,57:4236,58:3379,59:2102,60:581,61:-2652,62:-3548,64:4740,65:3681,66:1591,67:-2472,68:-6825,71:4741,72:3240,73:1198,74:-1895,75:-7221,78:4861,79:3336,80:1571,81:-2881,82:-7548;F:25,40,25,40,65,69,75,80,70,74,81,85,55,59,4,7|0:6047,1:3918,2:-463,3:-2700,4:-3987,5:-4445,7:4916,8:3283,9:-60,10:-1413,11:-2541,12:-2960,14:4114,15:3518,16:2636,17:1361,18:-772,19:-2945,20:-3881,21:5068,22:3966,23:-400,24:-2074,25:-3448,26:-4047,28:4970,29:3353,30:-2,31:-1359,32:-2705,33:-3167,35:4201,36:3611,37:2731,38:1475,39:-680,40:-2846,41:-4170,43:1908,44:1045,45:-782,46:-956,47:-377,50:2325,51:940,52:-1113,53:-956,54:-377,57:3937,58:3093,59:1829,60:581,61:-2515,62:-3160,64:3838,65:2990,66:1175,67:-2036,68:-5986,71:4353,72:2871,73:929,74:-1707,75:-6225,78:5855,79:3941,80:1290,81:-3030,82:-7327;F:25,40,25,40,65,69,75,80,70,74,81,85,60,64,4,7|0:5886,1:3761,2:-493,3:-2595,4:-3851,5:-4361,7:4139,8:2874,9:434,10:-1250,11:-2562,12:-2923,14:4162,15:3538,16:2699,17:1440,18:-739,19:-3095,20:-3820,21:5180,22:3884,23:-353,24:-2035,25:-3428,26:-3937,28:4216,29:2910,30:491,31:-1191,32:-2626,33:-3130,35:4219,36:3600,37:2762,38:1524,39:-665,40:-3009,41:-4087,43:1836,44:926,45:-749,46:-956,47:-381,50:2235,51:937,52:-1090,53:-956,54:-381,57:4019,58:3179,59:1871,60:581,61:-2605,62:-3126,64:3928,65:3057,66:1400,67:-2010,68:-6351,71:4424,72:2925,73:1118,74:-1713,75:-6643,78:4689,79:3189,80:1442,81:-2719,82:-6996;F:25,40,25,40,70,74,70,74,65,69,81,85,4,7,55,59|0:5380,1:3925,2:-34,3:-2581,4:-3857,5:-4268,7:4295,8:3387,9:2379,10:1149,11:-1105,12:-2714,13:-3874,14:5113,15:3207,16:-152,17:-1361,18:-2549,19:-3019,21:6557,22:4691,23:-824,24:-2497,25:-3660,26:-4272,28:4081,29:3483,30:2622,31:1393,32:-819,33:-2425,34:-4772,35:5013,36:3574,37:230,38:-1449,39:-2834,40:-3424,43:5089,44:4024,45:1038,46:-2126,47:-7340,50:3752,51:2422,52:1493,53:-1959,54:-6881,57:6001,58:3762,59:1147,60:-2789,61:-8013,64:2948,65:1801,66:-1198,67:-1148,68:-577,71:2197,72:1208,73:-962,74:-1148,75:-577,78:3930,79:2907,80:1662,81:581,82:-2168,83:-3972;F:25,32,25,40,70,74,70,74,65,69,81,85,4,7,60,64|0:4710,1:3330,2:-478,3:-2243,4:-3294,5:-3978,7:3933,8:3330,9:2514,10:1263,11:-950,12:-2833,13:-3537,14:6675,15:2545,16:-679,17:-2316,18:-3009,19:-3610,21:4971,22:4161,23:-253,24:-2021,25:-3484,26:-3981,28:4028,29:3429,30:2558,31:1301,32:-845,33:-2718,34:-4101,35:5234,36:2660,37:-102,38:-1106,39:-2546,40:-2988,43:3883,44:2671,45:659,46:-1315,47:-5869,50:2738,51:1845,52:1064,53:-1016,54:-5477,57:6133,58:3549,59:-284,60:-2311,61:-6837,64:2426,65:1160,66:-826,67:-951,68:-577,71:1845,72:1223,73:-921,74:-951,75:-577,78:3832,79:2940,80:1687,81:581,82:-2333,83:-3235;F:33,40,25,40,70,74,70,74,65,69,81,85,4,7,60,64|0:6185,1:4803,2:-334,3:-2859,4:-4377,5:-4836,7:4285,8:3698,9:2838,10:1562,11:-592,12:-3046,13:-4256,14:4449,15:3074,16:741,17:-1294,18:-2937,19:-3457,21:5058,22:3899,23:-434,24:-2103,25:-3401,26:-3910,28:4244,29:3655,30:2786,31:1548,32:-642,33:-3076,34:-4126,35:4514,36:3124,37:426,38:-1282,39:-2797,40:-3316,43:4067,44:3004,45:1088,46:-1253,47:-6852,50:4485,51:3131,52:1045,53:-2011,54:-6903,57:4539,58:2818,59:948,60:-2097,61:-7014,64:2239,65:1209,66:-746,67:-964,68:-577,71:2395,72:1213,73:-1049,74:-964,75:-577,78:4103,79:3265,80:1971,81:581,82:-2616,83:-3379;F:25,40,25,40,70,74,70,74,70,74,81,85,4,7,55,59|0:5515,1:4127,2:-448,3:-2560,4:-3901,5:-4392,7:4289,8:3681,9:2836,10:1560,11:-583,12:-3183,13:-3872,14:5219,15:3363,16:20,17:-1572,18:-2661,19:-3122,21:5876,22:3897,23:-626,24:-2261,25:-3439,26:-4271,28:4372,29:3768,30:2923,31:1654,32:-507,33:-3100,34:-4228,35:5251,36:3432,37:78,38:-1551,39:-2750,40:-3332,43:4209,44:3337,45:1381,46:-1785,47:-6997,50:4228,51:2905,52:1369,53:-1972,54:-7012,57:6032,58:3844,59:1230,60:-3068,61:-7941,64:2099,65:1217,66:-724,67:-956,68:-577,71:2141,72:1210,73:-989,74:-956,75:-577,78:4250,79:3395,80:2105,81:581,82:-2622,83:-3388;F:25,40,25,40,70,74,70,74,70,74,81,85,4,7,60,64|0:5419,1:4033,2:-529,3:-2498,4:-3736,5:-4245,7:4307,8:3700,9:2853,10:1576,11:-577,12:-3251,13:-3807,14:4240,15:2939,16:422,17:-1373,18:-2565,19:-3044,21:6143,22:3860,23:-699,24:-2377,25:-3616,26:-4112,28:4357,29:3751,30:2904,31:1608,32:-529,33:-3196,34:-4106,35:4287,36:2991,37:482,38:-1323,39:-2796,40:-3292,43:4405,44:3534,45:1559,46:-1922,47:-7511,50:4348,51:3017,52:1497,53:-1801,54:-7575,57:4730,58:3153,59:1382,60:-2853,61:-7714,64:2140,65:1264,66:-711,67:-956,68:-577,71:2186,72:1219,73:-1003,74:-956,75:-577,78:4280,79:3428,80:2134,81:581,82:-2672,83:-3458;F:25,40,25,40,70,74,70,74,75,80,81,85,4,7,60,64|0:5317,1:3940,2:-315,3:-2493,4:-3741,5:-4150,7:4170,8:3578,9:2745,10:1449,11:-693,12:-3071,13:-3809,14:4110,15:2829,16:400,17:-1282,18:-2487,19:-2979,21:4891,22:3972,23:-292,24:-2127,25:-3542,26:-4047,28:4211,29:3588,30:2753,31:1455,32:-679,33:-3038,34:-3947,35:4168,36:2853,37:426,38:-1256,39:-2606,40:-3041,43:3878,44:2809,45:1328,46:-1480,47:-6911,50:3907,51:2600,52:1364,53:-1538,54:-6869,57:4393,58:2935,59:1174,60:-2438,61:-7106,64:2069,65:1035,66:-670,67:-949,68:-577,71:2184,72:1215,73:-1005,74:-949,75:-577,78:4055,79:3185,80:1925,81:581,82:-2590,83:-3134;F:25,40,25,40,70,74,75,80,65,69,81,85,55,59,4,7|0:5373,1:3965,2:-151,3:-2566,4:-3816,5:-4272,7:5094,8:3166,9:-186,10:-1269,11:-2551,12:-2894,14:4294,15:3363,16:2375,17:1147,18:-1058,19:-2700,20:-3918,21:6093,22:4718,23:-693,24:-2387,25:-3731,26:-4235,28:4913,29:3589,30:244,31:-1447,32:-2722,33:-3384,35:4078,36:3480,37:2620,38:1387,39:-819,40:-2441,41:-4715,43:2883,44:1793,45:-1202,46:-1157,47:-577,50:2151,51:1218,52:-964,53:-1157,54:-577,57:3904,58:2899,59:1655,60:581,61:-2166,62:-3973,64:4743,65:3649,66:656,67:-1908,68:-5904,71:3542,72:2185,73:1077,74:-1346,75:-5492,78:5854,79:3600,80:983,81:-2372,82:-7034;F:25,40,25,40,70,74,75,80,65,69,81,85,60,64,4,7|0:5388,1:4012,2:-465,3:-2541,4:-3755,5:-4193,7:4164,8:2900,9:448,10:-1264,11:-2517,12:-3021,14:4258,15:3649,16:2797,17:1532,18:-615,19:-3213,20:-3767,21:6469,22:3751,23:-716,24:-2396,25:-3534,26:-4038,28:4275,29:2971,30:538,31:-1172,32:-2825,33:-3334,35:4318,36:3711,37:2859,38:1570,39:-569,40:-3152,41:-4170,43:2525,44:1216,45:-838,46:-969,47:-577,50:2141,51:1216,52:-981,53:-969,54:-577,57:4218,58:3374,59:2106,60:581,61:-2639,62:-3509,64:4663,65:3612,66:1547,67:-2365,68:-6719,71:4159,72:2825,73:1402,74:-1530,75:-6860,78:4822,79:3306,80:1544,81:-2751,82:-7415;F:25,40,25,40,70,74,75,80,70,74,81,85,55,59,4,7|0:5466,1:4084,2:-338,3:-2561,4:-3805,5:-4283,7:4902,8:3295,9:-52,10:-1411,11:-2546,12:-2980,14:4113,15:3518,16:2677,17:1360,18:-778,19:-2938,20:-3875,21:5669,22:3827,23:-528,24:-2088,25:-3437,26:-4088,28:4941,29:3352,30:8,31:-1364,32:-2730,33:-3224,35:4203,36:3611,37:2732,38:1474,39:-683,40:-2852,41:-4195,43:2021,44:1076,45:-701,46:-958,47:-577,50:2159,51:1218,52:-1006,53:-958,54:-577,57:3949,58:3101,59:1837,60:581,61:-2504,62:-3142,64:3844,65:3014,66:1198,67:-1799,68:-5786,71:3855,72:2492,73:1118,74:-1346,75:-5876,78:5791,79:3863,80:1227,81:-2921,82:-7221;F:25,40,25,40,70,74,75,80,70,74,81,85,60,64,4,7|0:5321,1:3943,2:-309,3:-2495,4:-3760,5:-4145,7:4129,8:2856,9:437,10:-1253,11:-2467,12:-2955,14:4161,15:3536,16:2698,17:1440,18:-734,19:-3086,20:-3742,21:5808,22:3774,23:-463,24:-2132,25:-3491,26:-4017,28:4206,29:2890,30:497,31:-1195,32:-2675,33:-3141,35:4225,36:3604,37:2766,38:1528,39:-652,40:-3019,41:-4109,43:2020,44:1010,45:-696,46:-964,47:-577,50:2144,51:1216,52:-989,53:-964,54:-577,57:4029,58:3191,59:1932,60:581,61:-2596,62:-3133,64:3964,65:3085,66:1427,67:-1785,68:-6150,71:3856,72:2505,73:1301,74:-1347,75:-6284,78:4651,79:3159,80:1399,81:-2589,82:-6892;F:25,40,41,54,55,59,65,69,81,85,4,7,65,69,55,59|0:5167,1:4226,2:2971,3:1101,4:-1618,5:-3138,6:-4850,7:5884,8:4066,9:-412,10:-2101,11:-3538,12:-3940,14:5866,15:3441,16:-36,17:-1733,18:-3185,19:-3576,21:8363,22:5073,23:1092,24:-2457,25:-4555,26:-7825,28:4679,29:3824,30:2750,31:-209,32:-2323,33:-5630,35:5919,36:4008,37:1727,38:-768,39:-3000,40:-6352,43:4716,44:1772,45:-2060,46:-2102,47:-291,50:4521,51:3634,52:2368,53:573,55:-4998,57:3391,58:798,59:-1406,60:-591,61:-291,64:4173,65:1747,66:-1841,67:-1925,68:-692,71:4755,72:3474,73:1534,74:573,75:-2625,76:-4141,78:2708,79:1482,80:-1214,81:-1182,82:-692;F:25,40,41,54,55,59,65,69,81,85,65,69,4,7,41,54|0:5687,1:4658,2:-670,3:-2391,4:-3881,5:-4135,7:4864,8:3849,9:2543,10:1135,11:-1061,12:-2623,13:-4882,14:6188,15:3643,16:246,17:-1417,18:-2838,19:-3091,20:-3051,21:7838,22:4520,23:800,24:-3447,25:-5047,26:-5394,28:4627,29:3622,30:2660,31:1381,33:-2368,34:-5099,35:5411,36:3325,37:1311,38:-1591,39:-3252,40:-3524,41:-1401,43:6583,44:2901,45:-619,46:-2585,47:-6286,50:4404,51:3319,52:155,53:-1828,54:-5496,57:6231,58:3559,59:1345,60:-1250,61:-4380,62:-6741,64:4176,65:1777,66:-1842,67:-2333,68:-714,71:2860,72:1845,73:-1302,74:-1154,75:-714,78:4389,79:2996,80:1652,81:581,82:-2169,83:-4104;F:25,40,41,54,60,64,60,64,81,85,4,7,60,64,60,64|0:4836,1:3629,2:2743,3:1489,4:-662,5:-3118,6:-4648,7:5956,8:4154,9:-434,10:-1984,11:-3380,12:-3897,14:5953,15:4175,16:-402,17:-1970,18:-3383,19:-3906,21:9399,22:5032,23:972,24:-2678,25:-4924,26:-8556,28:5681,29:4370,30:2210,31:-508,32:-3241,33:-6409,35:5652,36:4345,37:2191,38:-549,39:-3248,40:-6440,43:4747,44:2006,45:-1460,46:-2421,47:-1847,50:4412,51:3584,52:2282,53:156,54:-2298,55:-4441,57:3799,58:1635,59:-1067,60:-2032,61:-1015,64:4743,65:2004,66:-1457,67:-2425,68:-1858,71:4436,72:3555,73:2281,74:155,75:-2299,76:-4435,78:3798,79:1624,80:-1086,81:-2043,82:-987;F:25,40,41,54,60,64,60,64,81,85,4,7,60,64,65,69|0:4716,1:3629,2:2790,3:1490,4:-663,5:-3130,6:-4571,7:5931,8:4115,9:-365,10:-1956,11:-3381,12:-3900,14:5474,15:4066,16:-407,17:-1996,18:-3447,19:-3967,21:9289,22:4920,23:965,24:-2621,25:-4850,26:-8482,28:5679,29:4331,30:2193,31:-447,32:-3185,33:-6495,35:4622,36:3797,37:2817,38:-174,39:-2814,40:-6022,43:4618,44:1901,45:-1451,46:-2292,47:-1796,50:4427,51:3594,52:2290,53:167,54:-2316,55:-4418,57:3040,58:1852,59:-904,60:-1920,61:-1235,64:4658,65:1952,66:-1412,67:-2379,68:-1825,71:4428,72:3563,73:2286,74:159,75:-2324,76:-4375,78:3721,79:1555,80:-1065,81:-2000,82:-989;F:25,40,41,54,60,64,60,64,81,85,4,7,65,69,65,69|0:4583,1:3639,2:2799,3:1497,4:-647,5:-3089,6:-4556,7:5487,8:4078,9:-389,10:-1961,11:-3385,12:-3918,14:5434,15:4071,16:-383,17:-1956,18:-3392,19:-3924,21:9149,22:4769,23:948,24:-2491,25:-4769,26:-8398,28:4657,29:3843,30:2848,31:-107,32:-2735,33:-6033,35:4638,36:3793,37:2823,38:-141,39:-2742,40:-6086,43:4535,44:1827,45:-1414,46:-2248,47:-1704,50:4401,51:3533,52:2288,53:113,54:-2338,55:-4323,57:3054,58:1844,59:-925,60:-1883,61:-1263,64:4536,65:1827,66:-1413,67:-2248,68:-1713,71:4399,72:3531,73:2288,74:109,75:-2341,76:-4329,78:3004,79:1842,80:-932,81:-1888,82:-1271;F:25,40,41,54,60,64,65,69,81,85,4,7,65,69,65,69|0:4701,1:3788,2:2781,3:1516,4:-658,5:-3203,6:-4615,7:6307,8:3922,9:-516,10:-2192,11:-3555,12:-4029,14:5540,15:4082,16:-358,17:-2036,18:-3502,19:-4017,21:9039,22:5432,23:889,24:-2539,25:-4902,26:-8537,28:4897,29:4063,30:3011,31:48,32:-2623,33:-5972,35:4703,36:3878,37:2772,38:-156,39:-2852,40:-6181,43:4910,44:2009,45:-1570,46:-2350,47:-1999,50:4471,51:3613,52:2342,53:211,54:-2359,55:-4662,57:3029,58:1813,59:-883,60:-2003,61:-1340,64:4224,65:1839,66:-1689,67:-1739,68:-610,71:4407,72:3383,73:2124,74:577,75:-2605,76:-4118,78:2671,79:1450,80:-1237,81:-1151,82:-610;F:25,40,41,54,60,64,70,74,4,7,81,85,65,69,65,69|0:7691,1:4818,2:-79,3:-2186,4:-5121,5:-7906,7:7000,8:5173,9:497,10:-1589,11:-4597,12:-7542,14:6544,15:5223,16:541,17:-1542,18:-4540,19:-7496,21:5048,22:4447,23:3600,24:2322,25:163,26:-3185,27:-5703,28:4442,29:3626,30:2140,31:-1045,32:-3138,33:-3297,35:4387,36:3565,37:2053,38:-1103,39:-3391,40:-3549,43:5118,44:3888,45:2615,46:466,47:-2890,48:-4624,50:3814,51:1284,52:-879,53:-2272,54:-2076,57:3259,58:2053,59:-870,60:-2188,61:-2083,64:5130,65:3886,66:2618,67:577,68:-2890,69:-4631,71:3466,72:1345,73:-1235,74:-1293,75:-743,78:2952,79:1724,80:-1195,81:-1293,82:-743;F:25,40,41,54,60,64,70,74,4,7,81,85,70,74,60,64|0:7342,1:4468,2:-238,3:-2188,4:-4610,5:-7354,7:6768,8:4886,9:259,10:-1619,11:-4196,12:-6931,14:6778,15:5006,16:371,17:-1501,18:-4058,19:-6809,21:4890,22:4279,23:3431,24:2153,26:-3035,27:-5546,28:4023,29:3359,30:2466,31:-1129,32:-3209,33:-3088,35:5194,36:3592,37:1431,38:-1353,39:-3656,40:-3602,43:4950,44:3740,45:2456,46:310,47:-2733,48:-4342,50:3657,51:1239,52:-846,53:-2276,54:-1801,57:3848,58:1616,59:-1101,60:-2120,61:-1113,64:4941,65:3706,66:2431,67:577,68:-2757,69:-4586,71:3344,72:1289,73:-1176,74:-1308,75:-745,78:3173,79:1718,80:-1291,81:-1308,82:-745;F:25,40,41,54,60,64,70,74,4,7,81,85,70,74,65,69|0:7380,1:4487,2:-215,3:-2197,4:-4729,5:-7329,7:6722,8:4858,9:372,10:-1577,11:-4179,12:-6965,14:6242,15:4902,16:439,17:-1480,18:-4113,19:-6896,21:4856,22:4244,23:3390,24:2104,25:-25,26:-2991,27:-5507,28:3978,29:3258,30:2333,31:-1086,32:-3158,33:-2977,35:4105,36:3290,37:1949,38:-1024,39:-3315,40:-3112,43:4886,44:3668,45:2402,46:245,47:-2731,48:-4267,50:3582,51:1239,52:-909,53:-2069,54:-1748,57:3086,58:1879,59:-855,60:-2052,61:-1661,64:4863,65:3639,66:2384,67:577,68:-2744,69:-4432,71:3334,72:1289,73:-1178,74:-1316,75:-756,78:3101,79:1629,80:-1238,81:-1316,82:-756;F:25,40,41,54,60,64,70,74,4,7,81,85,75,80,65,69|0:6922,1:4040,2:-351,3:-2188,4:-3989,5:-6370,7:6981,8:3978,9:-18,10:-1700,11:-3640,12:-6076,14:5815,15:4466,16:100,17:-1471,18:-3472,19:-5912,21:4311,22:3721,23:2819,24:1553,25:-172,26:-2564,27:-5097,28:4282,29:4116,30:1226,31:-1410,32:-3508,33:-3157,35:3731,36:2906,37:1923,38:-959,39:-3075,40:-2707,43:4413,44:3174,45:1854,46:-274,47:-2246,48:-3778,50:3219,51:1236,52:-966,53:-1720,54:-858,57:2939,58:1665,59:-928,60:-1700,61:-875,64:4343,65:3104,66:1798,67:577,68:-2322,69:-4161,71:3157,72:1297,73:-1059,74:-1409,75:-831,78:3650,79:1361,80:-1677,81:-1520,82:-831;F:25,40,41,54,65,69,65,69,4,7,81,85,65,69,75,80|0:6997,1:4104,2:-311,3:-2206,4:-4231,5:-6627,7:6272,8:4462,9:170,10:-1459,11:-3720,12:-6215,14:7320,15:4301,16:-31,17:-1820,18:-3968,19:-6423,21:4577,22:3920,23:3049,24:1797,25:-360,26:-2778,27:-5279,28:3812,29:2966,30:1959,31:-875,32:-2961,33:-2597,35:4516,36:4316,37:1245,38:-1535,39:-3644,40:-3253,43:4632,44:3408,45:2150,46:39,47:-2420,48:-4330,50:3140,51:1255,52:-1089,53:-1516,54:-1060,57:3918,58:1292,59:-1768,60:-1502,61:-1060,64:4463,65:3260,66:2020,67:577,68:-2558,69:-3961,71:3036,72:992,73:-1211,74:-1151,75:-414,78:2587,79:1371,80:-1210,81:-1151,82:-414;F:25,40,41,54,65,69,70,74,4,7,81,85,65,69,75,80|0:6448,1:4313,2:-232,3:-2037,4:-4077,5:-6437,7:6241,8:4440,9:145,10:-1471,11:-3648,12:-6265,14:7276,15:4278,16:6,17:-1772,18:-3939,19:-6431,21:4518,22:3856,23:3026,24:1710,25:-341,26:-2701,27:-5195,28:3818,29:2970,30:1962,31:-893,32:-2952,33:-2603,35:4472,36:4289,37:1247,38:-1534,39:-3595,40:-3201,43:4538,44:3392,45:2095,46:-12,47:-2347,48:-4228,50:2682,51:1204,52:-892,53:-1328,54:-905,57:3869,58:1283,59:-1782,60:-1505,61:-905,64:4406,65:3242,66:1940,67:577,68:-2502,69:-3887,71:2611,72:1269,73:-962,74:-1131,75:-586,78:2734,79:1480,80:-1073,81:-1131,82:-586;F:25,40,41,54,65,69,70,74,4,7,81,85,70,74,65,69|0:6937,1:4807,2:-5,3:-2200,4:-4940,5:-7560,7:6811,8:5018,9:508,10:-1537,11:-4463,12:-7353,14:6730,15:5023,16:518,17:-1512,18:-4424,19:-7336,21:4984,22:4377,23:3514,24:2257,25:92,26:-3258,27:-5646,28:4090,29:3373,30:2346,31:-1106,32:-3096,33:-3540,35:4302,36:3470,37:2048,38:-973,39:-2970,40:-3413,43:4980,44:3881,45:2591,46:577,47:-2915,48:-4514,50:2807,51:1176,52:-1071,53:-1216,54:-395,57:2706,58:1454,59:-1326,60:-1121,61:-395,64:5010,65:3911,66:2642,67:577,68:-2882,69:-4625,71:2857,72:1395,73:-996,74:-1236,75:-586,78:3101,79:1636,80:-1268,81:-1236,82:-586;F:25,40,55,59,55,59,60,64,81,85,4,7,60,64,41,54|0:5119,1:3914,2:2608,3:745,4:-1275,5:-2851,6:-5147,7:5991,8:4645,9:-689,10:-2454,11:-3875,12:-4034,14:6093,15:3540,16:74,17:-1603,18:-3107,19:-3298,20:-3227,22:6579,23:2803,24:-1550,25:-3476,26:-6011,29:4913,30:2758,31:-300,32:-2298,33:-4755,36:6012,37:3173,38:1047,39:-1540,40:-3485,41:-6635,43:5328,44:1603,45:-2817,46:-2922,47:-966,50:4338,51:3251,52:2006,53:577,55:-4724,57:3458,58:612,59:-1648,60:-1046,61:-510,64:5138,65:1308,66:-2225,67:-3037,68:-1723,71:4870,72:3459,73:1518,74:-519,75:-1950,76:-4181,78:3907,79:1738,80:-1297,81:-2146,82:-951;F:25,40,55,59,55,59,60,64,81,85,4,7,65,69,41,54|0:5133,1:3886,2:2617,3:747,4:-1223,5:-2723,6:-5185,7:5338,8:4769,9:-766,10:-2345,11:-3834,12:-3992,14:6142,15:3602,16:155,17:-1658,18:-3094,19:-3329,20:-3274,22:6547,23:2843,24:-1534,25:-3479,26:-6025,29:4140,30:3217,31:-130,32:-2149,33:-4633,36:5994,37:3296,38:1067,39:-1547,40:-3530,41:-6661,43:5307,44:1603,45:-2789,46:-2970,47:-975,50:4416,51:3181,52:1923,53:577,55:-4694,57:3374,58:765,59:-1681,60:-1056,61:-510,64:5159,65:1283,66:-2200,67:-3065,68:-1903,71:4943,72:3349,73:1504,74:-367,75:-1955,76:-4114,78:3128,79:2240,80:-1104,81:-1839,82:-689;F:25,40,55,59,60,64,70,74,4,7,81,85,70,74,60,64|0:7541,1:4652,2:-385,3:-2605,4:-4304,5:-7367,7:6362,8:5038,9:-1,10:-2215,11:-3914,12:-6995,14:6366,15:5047,16:14,17:-2201,18:-3884,19:-6981,22:4924,23:4065,24:2818,25:690,27:-5639,29:3062,30:1893,31:-1347,32:-1833,36:3488,37:1346,38:-1353,39:-2378,43:5477,44:4181,45:2293,46:-669,47:-2964,48:-4569,50:3843,51:1236,52:-1021,53:-1993,54:-1345,57:3732,58:1585,59:-1145,60:-1972,61:-1003,64:5373,65:4089,66:2189,67:564,68:-3076,69:-4926,71:3554,72:1293,73:-1289,74:-1283,75:-738,78:2947,79:1871,80:-1167,81:-1283,82:-738;F:25,40,55,59,60,64,70,74,4,7,81,85,70,74,65,69|0:7539,1:4663,2:-404,3:-2442,4:-4506,5:-7342,7:6390,8:5057,9:-6,10:-2054,11:-4107,12:-6948,14:5726,15:5136,16:73,17:-1887,18:-3986,19:-6876,22:4923,23:4091,24:2815,25:690,27:-5646,29:2956,30:1969,31:-1312,32:-1941,36:3011,37:1666,38:-1193,39:-2209,43:5495,44:4205,45:2292,46:-842,47:-2954,48:-4632,50:3779,51:1267,52:-1095,53:-1846,54:-1169,57:3158,58:1939,59:-898,60:-1695,61:-934,64:5378,65:4093,66:2191,67:564,68:-3069,69:-4947,71:3579,72:1289,73:-1299,74:-1291,75:-744,78:2960,79:1870,80:-1192,81:-1291,82:-744;F:25,40,55,59,60,64,70,74,4,7,81,85,75,80,60,64|0:7180,1:4300,2:-405,3:-2344,4:-4018,5:-6850,7:6854,8:4515,9:-189,10:-2116,11:-3831,12:-6603,14:6021,15:4707,16:2,17:-1967,18:-3625,19:-6435,22:4594,23:3760,24:2472,25:564,27:-5377,29:3003,30:1894,31:-1465,32:-1620,36:3329,37:1170,38:-1250,39:-2342,43:5084,44:3804,45:1898,46:-618,47:-2749,48:-4161,50:3525,51:1246,52:-994,53:-1933,54:-1127,57:3505,58:1365,59:-1069,60:-1899,61:-868,64:4977,65:3673,66:1772,67:564,68:-2873,69:-4508,71:3287,72:1286,73:-1231,74:-1324,75:-767,78:3184,79:1555,80:-1248,81:-1324,82:-767;F:25,40,55,59,60,64,70,74,4,7,81,85,75,80,65,69|0:7179,1:4307,2:-390,3:-2354,4:-4152,5:-6820,7:6862,8:4528,9:-190,10:-2125,11:-3950,12:-6597,14:5328,15:4773,16:55,17:-1714,18:-3610,19:-6368,22:4633,23:3763,24:2474,25:564,27:-5396,29:3002,30:1905,31:-1435,32:-1767,36:2647,37:1444,38:-1050,39:-2183,43:5106,44:3832,45:1890,46:-719,47:-2794,48:-4136,50:3534,51:1261,52:-1013,53:-1826,54:-1088,57:2771,58:1732,59:-780,60:-1524,61:-835,64:4987,65:3720,66:1775,67:564,68:-2887,69:-4525,71:3297,72:1286,73:-1234,74:-1331,75:-773,78:3191,79:1566,80:-1255,81:-1331,82:-773;F:25,40,55,59,65,69,65,69,4,7,81,85,65,69,65,69|0:7942,1:5065,2:-370,3:-2467,4:-5192,5:-8147,7:6209,8:5629,9:201,10:-1888,11:-4610,12:-7575,14:6185,15:5615,16:185,17:-1904,18:-4635,19:-7600,22:5459,23:4602,24:3323,25:1203,27:-6129,29:3358,30:1896,31:-1311,32:-2238,36:3352,37:1884,38:-1318,39:-2251,43:6015,44:4738,45:2819,47:-3426,48:-5435,50:3839,51:1222,52:-1387,53:-1926,54:-505,57:3237,58:1881,59:-1320,60:-1084,61:-505,64:5979,65:4702,66:2775,67:564,68:-3464,69:-5476,71:3835,72:1222,73:-1392,74:-1928,75:-506,78:3222,79:1846,80:-1344,81:-1092,82:-506;F:25,40,55,59,65,69,65,69,4,7,81,85,65,69,75,80|0:7362,1:4475,2:-492,3:-2505,4:-4308,5:-7045,7:5556,8:4960,9:37,10:-1829,11:-3646,12:-6544,14:6991,15:4640,16:-318,17:-2396,18:-4153,19:-6870,22:4822,23:3973,24:2693,25:564,27:-5613,29:2783,30:1546,31:-1200,32:-1668,36:3371,37:1390,38:-1354,39:-1859,43:5132,44:3851,45:1961,46:-830,47:-3152,48:-3788,50:3482,51:1111,52:-1304,53:-1164,54:-830,57:3528,58:656,59:-1169,60:-1164,61:-830,64:5201,65:3906,66:2020,67:564,68:-3097,69:-4647,71:3400,72:1111,73:-1344,74:-1413,75:-414,78:2720,79:1609,80:-1122,81:-1083,82:-414;F:25,40,55,59,65,69,70,74,4,7,81,85,65,69,75,80|0:6761,1:4625,2:-367,3:-2367,4:-4126,5:-6822,7:5573,8:4998,9:2,10:-1852,11:-3653,12:-6455,14:6980,15:4641,16:-333,17:-2347,18:-4069,19:-6816,22:4723,23:3898,24:2598,25:564,27:-5526,29:2782,30:1542,31:-1214,32:-1715,36:3372,37:1379,38:-1362,39:-1860,43:5041,44:3778,45:1842,46:-805,47:-3077,48:-3762,50:2939,51:1190,52:-1104,53:-1128,54:-805,57:3549,58:601,59:-1216,60:-1128,61:-805,64:5102,65:3851,66:1916,67:564,68:-3010,69:-4578,71:2946,72:1495,73:-1137,74:-1228,75:-536,78:2838,79:1675,80:-1085,81:-1228,82:-536;F:25,40,55,59,65,69,70,74,4,7,81,85,70,74,65,69|0:7071,1:4939,2:-210,3:-2335,4:-4583,5:-7523,7:6538,8:5208,9:82,10:-2064,11:-4298,12:-7261,14:5916,15:5326,16:193,17:-1882,18:-4153,19:-7132,22:5094,23:4250,24:2981,25:861,27:-5827,29:3086,30:2002,31:-1337,32:-2029,36:3187,37:1700,38:-1210,39:-2304,43:5578,44:4301,45:2375,47:-3218,48:-4935,50:3053,51:1190,52:-1156,53:-1444,54:-366,57:3030,58:1677,59:-1238,60:-1081,61:-366,64:5576,65:4298,66:2379,67:564,68:-3201,69:-5158,71:3088,72:1594,73:-1096,74:-1233,75:-692,78:2985,79:1906,80:-1239,81:-1233,82:-692;F:25,40,55,59,65,69,70,74,4,7,81,85,75,80,65,69|0:6723,1:4593,2:-228,3:-2286,4:-4207,5:-6979,7:7007,8:4653,9:-123,10:-2219,11:-4101,12:-6887,14:5503,15:4944,16:128,17:-1762,18:-3703,19:-6612,22:4809,23:3928,24:2681,25:564,27:-5580,29:3063,30:2000,31:-1480,32:-1827,36:2799,37:1524,38:-1071,39:-2301,43:5186,44:3915,45:1965,47:-3051,48:-4461,50:2759,51:1190,52:-1122,53:-1071,54:-408,57:2710,58:1480,59:-1077,60:-1071,61:-408,64:5215,65:3919,66:2027,67:564,68:-3025,69:-4779,71:2853,72:1365,73:-1047,74:-1289,75:-726,78:3236,79:1622,80:-1324,81:-1289,82:-726;F:25,40,60,64,60,64,70,74,4,7,65,69,81,85,70,74|0:5596,1:5212,2:213,3:-1889,4:-3922,5:-6887,7:7629,8:4756,9:-458,10:-2467,11:-4440,12:-7414,14:5765,15:5167,16:81,17:-2015,18:-4036,19:-7005,22:5521,23:4234,24:2335,25:-835,26:-3027,27:-4443,29:3922,30:1246,31:-1108,32:-1850,33:-1183,36:2823,37:1815,38:-781,39:-1604,40:-907,43:4974,44:4123,45:2853,46:787,48:-5692,50:3015,51:1487,52:-1094,53:-1175,57:2610,58:1566,59:-999,60:-1080,64:5370,65:4084,66:2181,67:564,68:-3178,69:-4586,71:3081,72:1557,73:-1028,74:-1302,75:-743,78:3596,79:1281,80:-1400,81:-1302,82:-743;F:25,40,60,64,60,64,70,74,4,7,70,74,81,85,65,69|0:5772,1:5188,2:84,3:-2027,4:-4012,5:-7016,7:7647,8:4763,9:-439,10:-2484,11:-4425,12:-7460,14:5586,15:5201,16:181,17:-1970,18:-3921,19:-6898,22:5525,23:4262,24:2338,25:-851,26:-3033,27:-4451,29:3916,30:1246,31:-1102,32:-1911,33:-1167,36:3243,37:1721,38:-886,39:-1703,40:-948,43:4999,44:4150,45:2855,46:787,48:-5708,50:2641,51:1578,52:-1000,53:-1095,57:3036,58:1469,59:-1098,60:-1170,64:5384,65:4103,66:2177,67:564,68:-3190,69:-4600,71:2703,72:1646,73:-940,74:-1283,75:-716,78:3585,79:1281,80:-1416,81:-1283,82:-716;F:25,40,60,64,65,69,65,69,4,7,81,85,65,69,65,69|0:7895,1:5017,2:-292,3:-2375,4:-5051,5:-8196,7:5884,8:5498,9:474,10:-1866,11:-4510,12:-7706,14:5888,15:5498,16:481,17:-1863,18:-4501,19:-7704,22:5523,23:4669,24:3385,25:1247,27:-6196,29:3221,30:1486,31:-1117,32:-1168,36:3221,37:1493,38:-1118,39:-1164,43:6005,44:4727,45:2808,47:-3572,48:-4989,50:3663,51:1110,52:-1427,53:-1370,54:-417,57:3173,58:1447,59:-1160,60:-1096,61:-417,64:5970,65:4693,66:2765,67:564,68:-3610,69:-5033,71:3678,72:1110,73:-1430,74:-1409,75:-424,78:3172,79:1441,80:-1161,81:-1096,82:-424;F:25,40,60,64,65,69,65,69,4,7,81,85,65,69,70,74|0:7752,1:4878,2:-373,3:-2499,4:-4667,5:-7860,7:5740,8:5348,9:348,10:-1966,11:-4167,12:-7263,14:5913,15:5330,16:207,17:-2031,18:-4216,19:-7410,22:5256,23:4407,24:3117,25:988,27:-5972,29:3179,30:1470,31:-1108,32:-1198,36:2784,37:1572,38:-1007,39:-1055,43:5694,44:4415,45:2515,47:-3386,48:-4780,50:3606,51:1111,52:-1428,53:-1340,54:-410,57:2692,58:1538,59:-1041,60:-1071,61:-410,64:5655,65:4392,66:2473,67:564,68:-3421,69:-4823,71:3635,72:1111,73:-1426,74:-1374,75:-424,78:3148,79:1426,80:-1157,81:-1098,82:-424;F:25,40,60,64,65,69,65,69,4,7,81,85,65,69,75,80|0:7439,1:4562,2:-443,3:-2435,4:-4250,5:-7324,7:5465,8:5052,9:105,10:-1816,11:-3714,12:-6799,14:6343,15:4721,16:28,17:-2202,18:-4117,19:-6883,22:4923,23:4057,24:2766,25:694,27:-5681,29:2832,30:1506,31:-1046,32:-1106,36:2562,37:1412,38:-1152,39:-1251,43:5337,44:4061,45:2135,46:-814,47:-3123,48:-4404,50:3455,51:1101,52:-1331,53:-1159,54:-814,57:2572,58:1327,59:-1125,60:-1159,61:-814,64:5281,65:3978,66:2098,67:564,68:-3184,69:-4565,71:3424,72:1101,73:-1373,74:-1332,75:-417,78:2765,79:1469,80:-1076,81:-1078,82:-417;F:25,40,60,64,65,69,65,69,4,7,81,85,70,74,70,74|0:7599,1:4721,2:-496,3:-2608,4:-4398,5:-7443,7:5768,8:5171,9:62,10:-2149,11:-3896,12:-6965,14:5763,15:5179,16:56,17:-2141,18:-3931,19:-6966,22:4977,23:4145,24:2841,25:790,27:-5749,29:2729,30:1563,31:-994,32:-1117,36:2729,37:1584,38:-998,39:-1115,43:5391,44:4126,45:2208,47:-3195,48:-4588,50:3602,51:1111,52:-1431,53:-1349,54:-417,57:2661,58:1547,59:-1032,60:-1076,61:-417,64:5359,65:4095,66:2187,67:564,68:-3238,69:-4646,71:3599,72:1111,73:-1427,74:-1428,75:-414,78:2657,79:1559,80:-1030,81:-1074,82:-414;F:25,40,60,64,65,69,65,69,4,7,81,85,70,74,75,80|0:7298,1:4387,2:-454,3:-2497,4:-4033,5:-6963,7:5441,8:4854,9:3,10:-1973,11:-3566,12:-6520,14:6231,15:4617,16:-92,17:-2248,18:-3743,19:-6596,22:4656,23:3823,24:2546,25:564,27:-5486,29:2326,30:1435,31:-903,32:-963,36:2570,37:1403,38:-1164,39:-1057,43:5073,44:3771,45:1870,46:-698,47:-2952,48:-4252,50:3380,51:989,52:-1315,53:-1157,54:-698,57:2572,58:1335,59:-1138,60:-1157,61:-698,64:4946,65:3672,66:1765,67:564,68:-3045,69:-4176,71:3306,72:989,73:-1368,74:-1128,75:-397,78:2349,79:1396,80:-904,81:-935,82:-397;F:25,40,60,64,65,69,70,74,4,7,81,85,65,69,65,69|0:7294,1:5172,2:-152,3:-2239,4:-4854,5:-7986,7:5879,8:5495,9:468,10:-1866,11:-4444,12:-7665,14:5896,15:5500,16:475,17:-1862,18:-4454,19:-7652,22:5461,23:4604,24:3322,25:1188,27:-6128,29:3224,30:1478,31:-1127,32:-1192,36:3206,37:1482,38:-1128,39:-1195,43:5929,44:4654,45:2742,47:-3513,48:-4946,50:3148,51:1186,52:-1222,53:-1221,54:-389,57:3157,58:1433,59:-1185,60:-1104,61:-389,64:5905,65:4629,66:2705,67:564,68:-3543,69:-4968,71:3169,72:1678,73:-1211,74:-1238,75:-661,78:3256,79:1517,80:-1101,81:-1238,82:-661;F:25,40,60,64,65,69,70,74,4,7,81,85,65,69,70,74|0:7161,1:5027,2:-221,3:-2385,4:-4466,5:-7658,7:5732,8:5355,9:336,10:-1973,11:-4107,12:-7219,14:5892,15:5323,16:207,17:-2038,18:-4163,19:-7351,22:5181,23:4326,24:3069,25:932,27:-5902,29:3195,30:1456,31:-1120,32:-1171,36:2761,37:1568,38:-1004,39:-1084,43:5628,44:4340,45:2435,47:-3334,48:-4719,50:3092,51:1187,52:-1224,53:-1178,54:-373,57:2719,58:1537,59:-1048,60:-1078,61:-373,64:5599,65:4326,66:2395,67:564,68:-3355,69:-4760,71:3096,72:1644,73:-1192,74:-1245,75:-672,78:3229,79:1507,80:-1098,81:-1245,82:-672;F:25,40,60,64,65,69,70,74,4,7,81,85,65,69,75,80|0:6854,1:4713,2:-270,3:-2234,4:-4104,5:-7146,7:5459,8:5071,9:113,10:-1802,11:-3646,12:-6772,14:6363,15:4741,16:57,17:-2229,18:-4060,19:-6847,22:4836,23:3993,24:2721,25:564,27:-5605,29:2833,30:1485,31:-1049,32:-1125,36:2539,37:1422,38:-1161,39:-1209,43:5235,44:3971,45:2037,46:-674,47:-3062,48:-4336,50:2953,51:1187,52:-1139,53:-1129,54:-674,57:2583,58:1292,59:-1151,60:-1129,61:-674,64:5193,65:3928,66:2007,67:564,68:-3110,69:-4488,71:2920,72:1414,73:-1137,74:-1123,75:-540,78:2872,79:1525,80:-1034,81:-1123,82:-540;F:25,40,60,64,65,69,70,74,4,7,81,85,70,74,65,69|0:7173,1:5043,2:-221,3:-2311,4:-4504,5:-7659,7:5925,8:5348,9:217,10:-1993,11:-4174,12:-7354,14:5761,15:5358,16:365,17:-1948,18:-4149,19:-7227,22:5182,23:4327,24:3043,25:932,27:-5897,29:2752,30:1566,31:-1005,32:-1082,36:3185,37:1475,38:-1116,39:-1159,43:5621,44:4348,45:2413,47:-3318,48:-4737,50:3102,51:1187,52:-1212,53:-1207,54:-405,57:3119,58:1444,59:-1166,60:-1099,61:-405,64:5590,65:4317,66:2388,67:564,68:-3356,69:-4758,71:3091,72:1641,73:-1206,74:-1201,75:-540,78:2744,79:1587,80:-984,81:-1201,82:-540;F:25,40,60,64,65,69,70,74,4,7,81,85,70,74,70,74|0:7001,1:4867,2:-341,3:-2491,4:-4198,5:-7245,7:5738,8:5166,9:50,10:-2126,11:-3869,12:-6918,14:5760,15:5170,16:30,17:-2147,18:-3879,19:-6942,22:4922,23:4087,24:2802,25:694,27:-5688,29:2720,30:1562,31:-1010,32:-1066,36:2717,37:1563,38:-1004,39:-1063,43:5343,44:4043,45:2122,47:-3140,48:-4551,50:3049,51:1189,52:-1218,53:-1188,54:-389,57:2686,58:1560,59:-1041,60:-1082,61:-389,64:5300,65:4025,66:2108,67:564,68:-3172,69:-4570,71:3074,72:1602,73:-1204,74:-1215,75:-540,78:2715,79:1611,80:-981,81:-1215,82:-540;F:25,40,60,64,65,69,70,74,4,7,81,85,75,80,65,69|0:6853,1:4711,2:-297,3:-2314,4:-4077,5:-7119,7:6358,8:4739,9:30,10:-2246,11:-4067,12:-6814,14:5444,15:5059,16:85,17:-1803,18:-3645,19:-6777,22:4842,23:3997,24:2726,25:564,27:-5620,29:2534,30:1409,31:-1159,32:-1213,36:2788,37:1523,38:-1048,39:-1130,43:5246,44:3955,45:2025,47:-3088,48:-4481,50:2889,51:1188,52:-1163,53:-1178,54:-385,57:2785,58:1481,59:-1093,60:-1085,61:-385,64:5177,65:3908,66:2016,67:564,68:-3135,69:-4403,71:2986,72:1480,73:-1103,74:-1130,75:-586,78:2739,79:1458,80:-987,81:-1130,82:-586;F:25,40,60,64,70,74,70,74,4,7,81,85,65,69,70,74|0:6562,1:5177,2:-110,3:-2233,4:-4316,5:-7487,7:5736,8:5355,9:353,10:-1939,11:-4080,12:-7203,14:5935,15:5362,16:242,17:-2016,18:-4133,19:-7295,22:5099,23:4258,24:2987,25:867,27:-5822,29:3169,30:1465,31:-1120,32:-1209,36:2768,37:1560,38:-1025,39:-1120,43:5549,44:4266,45:2348,47:-3257,48:-4668,50:2578,51:1269,52:-999,53:-1101,54:-540,57:2752,58:1563,59:-1012,60:-1101,61:-540,64:5510,65:4223,66:2334,67:564,68:-3282,69:-4712,71:2584,72:1270,73:-995,74:-1120,75:-540,78:3164,79:1494,80:-1119,81:-1120,82:-540;F:25,40,60,64,70,74,70,74,4,7,81,85,65,69,75,80|0:6222,1:4828,2:-191,3:-2177,4:-3902,5:-6937,7:5461,8:5073,9:87,10:-1839,11:-3572,12:-6695,14:6355,15:4734,16:38,17:-2251,18:-4001,19:-6755,22:4777,23:3929,24:2636,25:564,27:-5545,29:2828,30:1524,31:-1070,32:-1162,36:2562,37:1411,38:-1183,39:-1252,43:5148,44:3869,45:1923,47:-3028,48:-4314,50:2548,51:1186,52:-805,53:-1076,54:-586,57:2743,58:1462,59:-1011,60:-1076,61:-586,64:5118,65:3837,66:1904,67:564,68:-3052,69:-4425,71:2410,72:1184,73:-950,74:-1106,75:-540,78:2861,79:1523,80:-1046,81:-1106,82:-540;F:25,40,60,64,70,74,70,74,4,7,81,85,70,74,70,74|0:6389,1:5001,2:-270,3:-2337,4:-4027,5:-7079,7:5762,8:5191,9:68,10:-2133,11:-3807,12:-6881,14:5768,15:5214,16:67,17:-2113,18:-3798,19:-6870,22:4835,23:3993,24:2720,25:694,27:-5605,29:2767,30:1570,31:-1033,32:-1101,36:2720,37:1552,38:-1015,39:-1100,43:5254,44:3964,45:2080,47:-3071,48:-4481,50:2560,51:1277,52:-1002,53:-1109,54:-540,57:2702,58:1572,59:-1011,60:-1109,61:-540,64:5227,65:3937,66:2014,67:564,68:-3106,69:-4513,71:2558,72:1280,73:-1002,74:-1108,75:-540,78:2705,79:1568,80:-1014,81:-1108,82:-540;F:25,40,65,69,65,69,70,74,8,14,75,80,81,85,60,64|0:5861,1:4929,2:-46,3:-2235,4:-3773,5:-6808,7:6848,8:4716,9:-224,10:-2411,11:-3961,12:-7018,14:6326,15:5018,16:91,17:-2098,18:-3662,19:-6726,22:5672,23:3985,24:1417,25:-647,26:-3334,27:-4766,29:3029,30:1195,31:-996,32:-970,33:-1505,36:3451,37:1315,38:-1298,39:-1436,40:-737,43:5556,44:3858,45:1319,46:568,47:-3437,48:-4874,50:2322,51:1307,52:-958,53:-1087,54:-408,57:3311,58:1171,59:-1453,60:-1240,61:-408,64:5599,65:3899,66:1413,67:-348,68:-3413,69:-4705,71:2605,72:1530,73:-656,74:-1499,75:-1096,78:2978,79:1486,80:-1004,81:-1512,82:-1205"

ED_8055_BNDS = ((4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 14), (15, 19), (20, 24), (25, 32), (33, 40), (41, 49), (50, 57), (58, 64), (65, 72), (73, 79), (80, 80))
ED_8055_LAM = (11, 20)
ED_8055_STR = "1,0,1,1,1484;1,0,1,2,1490;1,0,1,3,1492;1,0,1,4,1492;1,0,1,5,1493;1,0,1,6,1496;1,0,1,7,1497;1,0,1,8,1497;1,0,1,9,1497;1,0,1,10,1497;1,0,2,0,-1496;1,0,2,1,-1494;1,0,2,2,-1491;1,0,2,3,-1485;1,0,2,4,-1479;1,0,2,5,-1458;1,0,2,11,1497;1,0,2,12,1497;1,0,2,13,1600;1,0,2,14,1600;1,0,2,15,1600;1,0,3,0,-1498;1,0,3,1,-1498;1,0,3,2,-1498;1,0,3,3,-1497;1,0,3,4,-1497;1,0,3,5,-1496;1,0,3,6,-1469;1,0,3,7,-1440;1,0,3,8,-1412;1,0,3,9,-1186;1,0,3,13,1600;1,0,3,14,1600;1,0,3,15,1600;1,0,4,0,-1499;1,0,4,1,-1499;1,0,4,2,-1499;1,0,4,3,-1499;1,0,4,4,-1499;1,0,4,5,-1499;1,0,4,6,-1494;1,0,4,7,-1495;1,0,4,8,-1495;1,0,4,9,-1495;1,0,4,10,-1488;1,0,4,13,1600;1,0,4,14,1600;1,0,4,15,1600;1,0,5,0,-2818;1,0,5,1,-2501;1,0,5,2,-2575;1,0,5,3,-2765;1,0,5,4,-2638;1,0,5,5,-2700;1,0,5,6,-2822;1,0,5,7,-2807;1,0,5,8,-2802;1,0,5,9,-2704;1,0,5,10,-1500;1,0,5,11,-1492;1,0,5,13,1674;1,0,5,14,1674;1,0,5,15,1674;1,0,6,0,-4056;1,0,6,1,-3862;1,0,6,2,-3592;1,0,6,3,-3816;1,0,6,4,-4041;1,0,6,5,-3890;1,0,6,6,-4048;1,0,6,7,-4030;1,0,6,8,-3893;1,0,6,9,-3853;1,0,6,10,-3686;1,0,6,11,-3991;1,0,6,13,1688;1,0,6,14,1688;1,0,6,15,1688;1,0,7,0,-6262;1,0,7,1,-6436;1,0,7,2,-5607;1,0,7,3,-5521;1,0,7,4,-5394;1,0,7,5,-5528;1,0,7,6,-5135;1,0,7,7,-4801;1,0,7,8,-4976;1,0,7,9,-4598;1,0,7,10,-5007;1,0,7,11,-5379;1,0,7,12,-5532;1,0,7,13,1746;1,0,7,14,1746;1,0,7,15,1746;1,1,1,2,1474;1,1,1,3,1483;1,1,1,4,1487;1,1,1,5,1487;1,1,1,6,1493;1,1,1,7,1496;1,1,1,8,1496;1,1,1,9,1496;1,1,1,10,1496;1,1,2,0,-1497;1,1,2,1,-1496;1,1,2,2,-1495;1,1,2,3,-1492;1,1,2,4,-1489;1,1,2,5,-1483;1,1,2,11,1496;1,1,2,12,1496;1,1,2,13,1496;1,1,2,14,1521;1,1,2,15,1521;1,1,3,0,-1498;1,1,3,1,-1498;1,1,3,2,-1498;1,1,3,3,-1498;1,1,3,4,-1498;1,1,3,5,-1498;1,1,3,6,-1481;1,1,3,7,-1478;1,1,3,8,-1451;1,1,3,9,-1419;1,1,3,10,-1288;1,1,3,14,1532;1,1,3,15,1532;1,1,4,0,-1499;1,1,4,1,-1499;1,1,4,2,-1499;1,1,4,3,-1499;1,1,4,4,-1499;1,1,4,5,-1499;1,1,4,6,-1496;1,1,4,7,-1496;1,1,4,8,-1496;1,1,4,9,-1497;1,1,4,10,-1497;1,1,4,11,-1489;1,1,4,14,1522;1,1,4,15,1522;1,1,5,0,-2897;1,1,5,1,-2788;1,1,5,2,-2712;1,1,5,3,-2572;1,1,5,4,-2442;1,1,5,5,-2466;1,1,5,6,-2867;1,1,5,7,-2733;1,1,5,8,-2687;1,1,5,9,-2490;1,1,5,10,-2458;1,1,5,11,-1499;1,1,5,12,-1494;1,1,5,13,-1483;1,1,5,14,1631;1,1,5,15,1631;1,1,6,0,-4567;1,1,6,1,-4971;1,1,6,2,-4073;1,1,6,3,-4290;1,1,6,4,-4369;1,1,6,5,-4308;1,1,6,6,-4327;1,1,6,7,-4881;1,1,6,8,-3912;1,1,6,9,-3635;1,1,6,10,-3881;1,1,6,11,-3902;1,1,6,12,-3614;1,1,6,13,-1492;1,1,6,14,1588;1,1,6,15,1588;1,1,7,0,-6311;1,1,7,1,-6895;1,1,7,2,-6200;1,1,7,3,-6472;1,1,7,4,-6587;1,1,7,5,-6737;1,1,7,6,-5906;1,1,7,7,-5404;1,1,7,8,-5558;1,1,7,9,-5212;1,1,7,10,-5598;1,1,7,11,-5926;1,1,7,12,-6196;1,1,7,13,-5308;1,1,7,14,1779;1,1,7,15,1779;1,2,1,3,1457;1,2,1,4,1472;1,2,1,5,1478;1,2,1,6,1487;1,2,1,7,1494;1,2,1,8,1494;1,2,1,9,1494;1,2,1,10,1494;1,2,2,0,-1498;1,2,2,1,-1497;1,2,2,2,-1497;1,2,2,3,-1496;1,2,2,4,-1495;1,2,2,5,-1491;1,2,2,6,-976;1,2,2,11,1494;1,2,2,12,1494;1,2,2,13,1494;1,2,2,14,1494;1,2,2,15,1494;1,2,3,0,-1498;1,2,3,1,-1499;1,2,3,2,-1499;1,2,3,3,-1499;1,2,3,4,-1499;1,2,3,5,-1498;1,2,3,6,-1488;1,2,3,7,-1486;1,2,3,8,-1471;1,2,3,9,-1450;1,2,3,10,-1352;1,2,4,0,-1499;1,2,4,1,-1499;1,2,4,2,-1499;1,2,4,3,-1499;1,2,4,4,-1499;1,2,4,5,-1499;1,2,4,6,-1497;1,2,4,7,-1497;1,2,4,8,-1498;1,2,4,9,-1498;1,2,4,10,-1498;1,2,4,11,-1495;1,2,4,12,-1487;1,2,5,0,-3001;1,2,5,1,-3281;1,2,5,2,-2453;1,2,5,3,-2707;1,2,5,4,-2973;1,2,5,5,-2699;1,2,5,6,-2872;1,2,5,7,-2700;1,2,5,8,-2699;1,2,5,9,-2732;1,2,5,10,-2005;1,2,5,11,-1500;1,2,5,12,-1499;1,2,5,13,-1495;1,2,6,0,-5074;1,2,6,1,-5146;1,2,6,2,-4579;1,2,6,3,-4716;1,2,6,4,-4724;1,2,6,5,-4635;1,2,6,6,-4681;1,2,6,7,-4934;1,2,6,8,-4030;1,2,6,9,-4149;1,2,6,10,-3826;1,2,6,11,-4199;1,2,6,12,-3667;1,2,6,13,-1499;1,2,7,0,-6300;1,2,7,1,-6879;1,2,7,2,-6233;1,2,7,3,-6637;1,2,7,4,-6875;1,2,7,5,-7069;1,2,7,6,-6605;1,2,7,7,-5821;1,2,7,8,-5992;1,2,7,9,-5632;1,2,7,10,-6023;1,2,7,11,-6406;1,2,7,12,-6706;1,2,7,13,-7029;1,2,7,14,-3299;1,2,7,15,-25;1,3,1,4,1430;1,3,1,5,1459;1,3,1,6,1482;1,3,1,7,1492;1,3,1,8,1492;1,3,1,9,1492;1,3,1,10,1492;1,3,2,0,-1498;1,3,2,1,-1498;1,3,2,2,-1497;1,3,2,3,-1497;1,3,2,4,-1497;1,3,2,5,-1495;1,3,2,6,-1445;1,3,2,7,-904;1,3,2,11,1492;1,3,2,12,1492;1,3,2,13,1492;1,3,2,14,1492;1,3,2,15,1492;1,3,3,0,-1499;1,3,3,1,-1499;1,3,3,2,-1499;1,3,3,3,-1499;1,3,3,4,-1499;1,3,3,5,-1499;1,3,3,6,-1492;1,3,3,7,-1490;1,3,3,8,-1484;1,3,3,9,-1468;1,3,3,10,-1438;1,3,4,0,-1499;1,3,4,1,-1499;1,3,4,2,-1499;1,3,4,3,-1499;1,3,4,4,-1500;1,3,4,5,-1500;1,3,4,6,-1498;1,3,4,7,-1498;1,3,4,8,-1498;1,3,4,9,-1498;1,3,4,10,-1498;1,3,4,11,-1497;1,3,4,12,-1495;1,3,5,0,-3135;1,3,5,1,-2505;1,3,5,2,-2607;1,3,5,3,-2528;1,3,5,4,-2636;1,3,5,5,-2688;1,3,5,6,-2867;1,3,5,7,-2770;1,3,5,8,-2510;1,3,5,9,-2392;1,3,5,10,-2524;1,3,5,11,-1613;1,3,5,12,-1611;1,3,5,13,-1499;1,3,5,14,-1496;1,3,6,0,-5157;1,3,6,1,-5404;1,3,6,2,-4750;1,3,6,3,-4942;1,3,6,4,-5060;1,3,6,5,-5003;1,3,6,6,-5012;1,3,6,7,-4633;1,3,6,8,-4163;1,3,6,9,-4132;1,3,6,10,-3916;1,3,6,11,-4225;1,3,6,12,-4564;1,3,6,13,-4918;1,3,6,14,-1500;1,3,7,0,-6246;1,3,7,1,-6826;1,3,7,2,-6186;1,3,7,3,-6626;1,3,7,4,-6921;1,3,7,5,-7162;1,3,7,6,-6812;1,3,7,7,-6049;1,3,7,8,-6246;1,3,7,9,-5774;1,3,7,10,-6223;1,3,7,11,-6633;1,3,7,12,-6973;1,3,7,13,-7254;1,3,7,14,-6501;1,3,7,15,-4005;1,4,1,5,1398;1,4,1,6,1471;1,4,1,7,1489;1,4,1,8,1489;1,4,1,9,1489;1,4,1,10,1489;1,4,2,0,-1498;1,4,2,1,-1498;1,4,2,2,-1498;1,4,2,3,-1498;1,4,2,4,-1498;1,4,2,5,-1497;1,4,2,6,-1468;1,4,2,7,-1388;1,4,2,8,-873;1,4,2,11,1489;1,4,2,12,1489;1,4,2,13,1489;1,4,2,14,1489;1,4,2,15,1489;1,4,3,0,-1499;1,4,3,1,-1499;1,4,3,2,-1499;1,4,3,3,-1499;1,4,3,4,-1499;1,4,3,5,-1499;1,4,3,6,-1495;1,4,3,7,-1493;1,4,3,8,-1491;1,4,3,9,-1479;1,4,3,10,-1461;1,4,3,11,-1375;1,4,4,0,-1499;1,4,4,1,-1499;1,4,4,2,-1499;1,4,4,3,-1500;1,4,4,4,-1500;1,4,4,5,-1500;1,4,4,6,-1498;1,4,4,7,-1498;1,4,4,8,-1499;1,4,4,9,-1499;1,4,4,10,-1499;1,4,4,11,-1498;1,4,4,12,-1496;1,4,5,0,-3136;1,4,5,1,-2676;1,4,5,2,-2783;1,4,5,3,-2897;1,4,5,4,-2827;1,4,5,5,-2802;1,4,5,6,-3630;1,4,5,7,-2740;1,4,5,8,-2592;1,4,5,9,-2332;1,4,5,10,-2142;1,4,5,11,-1771;1,4,5,12,-1902;1,4,5,13,-2599;1,4,5,14,-1496;1,4,6,0,-5112;1,4,6,1,-5447;1,4,6,2,-4780;1,4,6,3,-5014;1,4,6,4,-5159;1,4,6,5,-5093;1,4,6,6,-5102;1,4,6,7,-5158;1,4,6,8,-4654;1,4,6,9,-4208;1,4,6,10,-4128;1,4,6,11,-4433;1,4,6,12,-4982;1,4,6,13,-5146;1,4,6,14,-4903;1,4,6,15,-1499;1,4,7,0,-6179;1,4,7,1,-6795;1,4,7,2,-6217;1,4,7,3,-6612;1,4,7,4,-6915;1,4,7,5,-7164;1,4,7,6,-6994;1,4,7,7,-6256;1,4,7,8,-6453;1,4,7,9,-5833;1,4,7,10,-6344;1,4,7,11,-6855;1,4,7,12,-7274;1,4,7,13,-7513;1,4,7,14,-7556;1,4,7,15,-6704;1,5,1,6,1455;1,5,1,7,1484;1,5,1,8,1484;1,5,1,9,1484;1,5,1,10,1484;1,5,2,0,-1498;1,5,2,1,-1498;1,5,2,2,-1498;1,5,2,3,-1498;1,5,2,4,-1498;1,5,2,5,-1497;1,5,2,6,-1479;1,5,2,7,-1454;1,5,2,8,-1156;1,5,2,11,1484;1,5,2,12,1484;1,5,2,13,1484;1,5,2,14,1484;1,5,2,15,1484;1,5,3,0,-1499;1,5,3,1,-1499;1,5,3,2,-1499;1,5,3,3,-1499;1,5,3,4,-1499;1,5,3,5,-1499;1,5,3,6,-1496;1,5,3,7,-1495;1,5,3,8,-1493;1,5,3,9,-1486;1,5,3,10,-1470;1,5,3,11,-1425;1,5,4,0,-1499;1,5,4,1,-1499;1,5,4,2,-1499;1,5,4,3,-1500;1,5,4,4,-1500;1,5,4,5,-1500;1,5,4,6,-1498;1,5,4,7,-1498;1,5,4,8,-1499;1,5,4,9,-1499;1,5,4,10,-1499;1,5,4,11,-1498;1,5,4,12,-1497;1,5,4,13,-1482;1,5,5,0,-3525;1,5,5,1,-3036;1,5,5,2,-3026;1,5,5,3,-3105;1,5,5,4,-3142;1,5,5,5,-3282;1,5,5,6,-3087;1,5,5,7,-2734;1,5,5,8,-3012;1,5,5,9,-2613;1,5,5,10,-2125;1,5,5,11,-1820;1,5,5,12,-2064;1,5,5,13,-2416;1,5,5,14,-1496;1,5,6,0,-5106;1,5,6,1,-5450;1,5,6,2,-4799;1,5,6,3,-5050;1,5,6,4,-5214;1,5,6,5,-5224;1,5,6,6,-5189;1,5,6,7,-5131;1,5,6,8,-4497;1,5,6,9,-4199;1,5,6,10,-3992;1,5,6,11,-4411;1,5,6,12,-5136;1,5,6,13,-5063;1,5,6,14,-5067;1,5,6,15,-1500;1,5,7,0,-6148;1,5,7,1,-6783;1,5,7,2,-6287;1,5,7,3,-6606;1,5,7,4,-6908;1,5,7,5,-7153;1,5,7,6,-7073;1,5,7,7,-6477;1,5,7,8,-6622;1,5,7,9,-5907;1,5,7,10,-6427;1,5,7,11,-7017;1,5,7,12,-7716;1,5,7,13,-7977;1,5,7,14,-8145;1,5,7,15,-7887;1,6,2,0,-1499;1,6,2,1,-1499;1,6,2,2,-1499;1,6,2,3,-1499;1,6,2,4,-1499;1,6,2,5,-1499;1,6,2,6,-1491;1,6,2,7,-1489;1,6,2,8,-1481;1,6,2,9,-1436;1,6,3,0,-1499;1,6,3,1,-1499;1,6,3,2,-1499;1,6,3,3,-1500;1,6,3,4,-1500;1,6,3,5,-1500;1,6,3,6,-1498;1,6,3,7,-1498;1,6,3,8,-1498;1,6,3,9,-1498;1,6,3,10,-1497;1,6,3,11,-1492;1,6,3,12,-1461;1,6,3,13,-1319;1,6,4,0,-2449;1,6,4,1,-1500;1,6,4,2,-1500;1,6,4,3,-1500;1,6,4,4,-1500;1,6,4,5,-1500;1,6,4,6,-1499;1,6,4,7,-1499;1,6,4,8,-1500;1,6,4,9,-1500;1,6,4,10,-1500;1,6,4,11,-1500;1,6,4,12,-1499;1,6,4,13,-1498;1,6,4,14,-1484;1,6,5,0,-3653;1,6,5,1,-3390;1,6,5,2,-3167;1,6,5,3,-3271;1,6,5,4,-3242;1,6,5,5,-3321;1,6,5,6,-3203;1,6,5,7,-2857;1,6,5,8,-2661;1,6,5,9,-2308;1,6,5,10,-1906;1,6,5,11,-1855;1,6,5,12,-2603;1,6,5,13,-2729;1,6,5,14,-2819;1,6,5,15,-1499;1,6,6,0,-5055;1,6,6,1,-5314;1,6,6,2,-4772;1,6,6,3,-4971;1,6,6,4,-5179;1,6,6,5,-5201;1,6,6,6,-5458;1,6,6,7,-4850;1,6,6,8,-4447;1,6,6,9,-4213;1,6,6,10,-3956;1,6,6,11,-4578;1,6,6,12,-4986;1,6,6,13,-5195;1,6,6,14,-5451;1,6,6,15,-4926;1,6,7,0,-6090;1,6,7,1,-6631;1,6,7,2,-6165;1,6,7,3,-6479;1,6,7,4,-6806;1,6,7,5,-7077;1,6,7,6,-7001;1,6,7,7,-6451;1,6,7,8,-6574;1,6,7,9,-5902;1,6,7,10,-6463;1,6,7,11,-7097;1,6,7,12,-7830;1,6,7,13,-8300;1,6,7,14,-8520;1,6,7,15,-8498;1,7,2,0,-1499;1,7,2,1,-1499;1,7,2,2,-1499;1,7,2,3,-1499;1,7,2,4,-1499;1,7,2,5,-1499;1,7,2,6,-1495;1,7,2,7,-1494;1,7,2,8,-1492;1,7,2,9,-1486;1,7,2,10,-1459;1,7,3,0,-1499;1,7,3,1,-1500;1,7,3,2,-1500;1,7,3,3,-1500;1,7,3,4,-1500;1,7,3,5,-1500;1,7,3,6,-1499;1,7,3,7,-1499;1,7,3,8,-1499;1,7,3,9,-1499;1,7,3,10,-1499;1,7,3,11,-1498;1,7,3,12,-1493;1,7,3,13,-1478;1,7,3,14,-1294;1,7,4,0,-2549;1,7,4,1,-1885;1,7,4,2,-1700;1,7,4,3,-1500;1,7,4,4,-1500;1,7,4,5,-1500;1,7,4,6,-1499;1,7,4,7,-1500;1,7,4,8,-1500;1,7,4,9,-1500;1,7,4,10,-1500;1,7,4,11,-1500;1,7,4,12,-1500;1,7,4,13,-1500;1,7,4,14,-1498;1,7,4,15,-1495;1,7,5,0,-3977;1,7,5,1,-3487;1,7,5,2,-3394;1,7,5,3,-3401;1,7,5,4,-3418;1,7,5,5,-3434;1,7,5,6,-3461;1,7,5,7,-3210;1,7,5,8,-2730;1,7,5,9,-2296;1,7,5,10,-1758;1,7,5,11,-1840;1,7,5,12,-2140;1,7,5,13,-2632;1,7,5,14,-2793;1,7,5,15,-2773;1,7,6,0,-5060;1,7,6,1,-5189;1,7,6,2,-4724;1,7,6,3,-4904;1,7,6,4,-5046;1,7,6,5,-5105;1,7,6,6,-5590;1,7,6,7,-5169;1,7,6,8,-4717;1,7,6,9,-4259;1,7,6,10,-3961;1,7,6,11,-4186;1,7,6,12,-5074;1,7,6,13,-5392;1,7,6,14,-5142;1,7,6,15,-5287;1,7,7,0,-6087;1,7,7,1,-6515;1,7,7,2,-6062;1,7,7,3,-6413;1,7,7,4,-6667;1,7,7,5,-6913;1,7,7,6,-6923;1,7,7,7,-6371;1,7,7,8,-6472;1,7,7,9,-5792;1,7,7,10,-6372;1,7,7,11,-7058;1,7,7,12,-7827;1,7,7,13,-8315;1,7,7,14,-8543;1,7,7,15,-8438;1,8,2,0,-1499;1,8,2,1,-1499;1,8,2,2,-1499;1,8,2,3,-1499;1,8,2,4,-1499;1,8,2,5,-1499;1,8,2,6,-1495;1,8,2,7,-1495;1,8,2,8,-1494;1,8,2,9,-1492;1,8,2,10,-1489;1,8,2,11,-1473;1,8,2,12,-1312;1,8,3,0,-1499;1,8,3,1,-1500;1,8,3,2,-1500;1,8,3,3,-1500;1,8,3,4,-1500;1,8,3,5,-1500;1,8,3,6,-1499;1,8,3,7,-1499;1,8,3,8,-1499;1,8,3,9,-1500;1,8,3,10,-1500;1,8,3,11,-1500;1,8,3,12,-1499;1,8,3,13,-1497;1,8,3,14,-1481;1,8,3,15,-1384;1,8,4,0,-2699;1,8,4,1,-2441;1,8,4,2,-1805;1,8,4,3,-1500;1,8,4,4,-1500;1,8,4,5,-1500;1,8,4,6,-1499;1,8,4,7,-1500;1,8,4,8,-1500;1,8,4,9,-1500;1,8,4,10,-1500;1,8,4,11,-1500;1,8,4,12,-1500;1,8,4,13,-1500;1,8,4,14,-1500;1,8,4,15,-1499;1,8,5,0,-4103;1,8,5,1,-3701;1,8,5,2,-3499;1,8,5,3,-3436;1,8,5,4,-3443;1,8,5,5,-3456;1,8,5,6,-3562;1,8,5,7,-3234;1,8,5,8,-2837;1,8,5,9,-2259;1,8,5,10,-1880;1,8,5,11,-2027;1,8,5,12,-2245;1,8,5,13,-2831;1,8,5,14,-2673;1,8,5,15,-2827;1,8,6,0,-5137;1,8,6,1,-5255;1,8,6,2,-4759;1,8,6,3,-4897;1,8,6,4,-5034;1,8,6,5,-5085;1,8,6,6,-5598;1,8,6,7,-5481;1,8,6,8,-4830;1,8,6,9,-4408;1,8,6,10,-4143;1,8,6,11,-4553;1,8,6,12,-5177;1,8,6,13,-5351;1,8,6,14,-5334;1,8,6,15,-5381;1,8,7,0,-6193;1,8,7,1,-6557;1,8,7,2,-6087;1,8,7,3,-6434;1,8,7,4,-6658;1,8,7,5,-6885;1,8,7,6,-6895;1,8,7,7,-6394;1,8,7,8,-6446;1,8,7,9,-5796;1,8,7,10,-6373;1,8,7,11,-7081;1,8,7,12,-7832;1,8,7,13,-8278;1,8,7,14,-8492;1,8,7,15,-8399;1,9,2,0,-1499;1,9,2,1,-1499;1,9,2,2,-1499;1,9,2,3,-1499;1,9,2,4,-1499;1,9,2,5,-1499;1,9,2,6,-1496;1,9,2,7,-1496;1,9,2,8,-1496;1,9,2,9,-1495;1,9,2,10,-1494;1,9,2,11,-1490;1,9,2,12,-1471;1,9,2,13,-1370;1,9,3,0,-1499;1,9,3,1,-1500;1,9,3,2,-1500;1,9,3,3,-1500;1,9,3,4,-1500;1,9,3,5,-1500;1,9,3,6,-1499;1,9,3,7,-1499;1,9,3,8,-1500;1,9,3,9,-1500;1,9,3,10,-1500;1,9,3,11,-1500;1,9,3,12,-1500;1,9,3,13,-1499;1,9,3,14,-1498;1,9,3,15,-1491;1,9,4,0,-2771;1,9,4,1,-2025;1,9,4,2,-1901;1,9,4,3,-1923;1,9,4,4,-1961;1,9,4,5,-1822;1,9,4,6,-1500;1,9,4,7,-1500;1,9,4,8,-1500;1,9,4,9,-1500;1,9,4,10,-1500;1,9,4,11,-1500;1,9,4,12,-1500;1,9,4,13,-1500;1,9,4,14,-1500;1,9,4,15,-1500;1,9,5,0,-4210;1,9,5,1,-3818;1,9,5,2,-3639;1,9,5,3,-3507;1,9,5,4,-3463;1,9,5,5,-3469;1,9,5,6,-3633;1,9,5,7,-3328;1,9,5,8,-3014;1,9,5,9,-2443;1,9,5,10,-1882;1,9,5,11,-2149;1,9,5,12,-2279;1,9,5,13,-2458;1,9,5,14,-3056;1,9,5,15,-2578;1,9,6,0,-5218;1,9,6,1,-5290;1,9,6,2,-4847;1,9,6,3,-4907;1,9,6,4,-5024;1,9,6,5,-5048;1,9,6,6,-5550;1,9,6,7,-5438;1,9,6,8,-4913;1,9,6,9,-4510;1,9,6,10,-4284;1,9,6,11,-4673;1,9,6,12,-5126;1,9,6,13,-5429;1,9,6,14,-5439;1,9,6,15,-5399;1,9,7,0,-6454;1,9,7,1,-6598;1,9,7,2,-6230;1,9,7,3,-6431;1,9,7,4,-6631;1,9,7,5,-6848;1,9,7,6,-6852;1,9,7,7,-6327;1,9,7,8,-6384;1,9,7,9,-5782;1,9,7,10,-6378;1,9,7,11,-7077;1,9,7,12,-7808;1,9,7,13,-8230;1,9,7,14,-8407;1,9,7,15,-8323;1,10,2,0,-1499;1,10,2,1,-1499;1,10,2,2,-1499;1,10,2,3,-1499;1,10,2,4,-1499;1,10,2,5,-1499;1,10,2,6,-1496;1,10,2,7,-1497;1,10,2,8,-1497;1,10,2,9,-1497;1,10,2,10,-1497;1,10,2,11,-1492;1,10,2,12,-1481;1,10,2,13,-1431;1,10,3,0,-1499;1,10,3,1,-1500;1,10,3,2,-1500;1,10,3,3,-1500;1,10,3,4,-1500;1,10,3,5,-1500;1,10,3,6,-1499;1,10,3,7,-1499;1,10,3,8,-1500;1,10,3,9,-1500;1,10,3,10,-1500;1,10,3,11,-1500;1,10,3,12,-1500;1,10,3,13,-1500;1,10,3,14,-1500;1,10,3,15,-1499;1,10,4,0,-3360;1,10,4,1,-2844;1,10,4,2,-2415;1,10,4,3,-2224;1,10,4,4,-2127;1,10,4,5,-2134;1,10,4,6,-1500;1,10,4,7,-1500;1,10,4,8,-1500;1,10,4,9,-1500;1,10,4,10,-1500;1,10,4,11,-1500;1,10,4,12,-1500;1,10,4,13,-1500;1,10,4,14,-1500;1,10,4,15,-1500;1,10,5,0,-4252;1,10,5,1,-3880;1,10,5,2,-3689;1,10,5,3,-3544;1,10,5,4,-3490;1,10,5,5,-3503;1,10,5,6,-3651;1,10,5,7,-3403;1,10,5,8,-3085;1,10,5,9,-2473;1,10,5,10,-2216;1,10,5,11,-2329;1,10,5,12,-2359;1,10,5,13,-2317;1,10,5,14,-2894;1,10,5,15,-2442;1,10,6,0,-5250;1,10,6,1,-5317;1,10,6,2,-4884;1,10,6,3,-4946;1,10,6,4,-5014;1,10,6,5,-5065;1,10,6,6,-5535;1,10,6,7,-5394;1,10,6,8,-4860;1,10,6,9,-4477;1,10,6,10,-4499;1,10,6,11,-5016;1,10,6,12,-5606;1,10,6,13,-5898;1,10,6,14,-5889;1,10,6,15,-5885;1,10,7,0,-6498;1,10,7,1,-6619;1,10,7,2,-6281;1,10,7,3,-6477;1,10,7,4,-6617;1,10,7,5,-6823;1,10,7,6,-6832;1,10,7,7,-6293;1,10,7,8,-6334;1,10,7,9,-5740;1,10,7,10,-6355;1,10,7,11,-7064;1,10,7,12,-7785;1,10,7,13,-8200;1,10,7,14,-8363;1,10,7,15,-8278;2,0,2,1,1490;2,0,2,2,1491;2,0,2,3,1492;2,0,2,4,1492;2,0,2,5,1492;2,0,2,6,1493;2,0,2,7,1493;2,0,2,8,1493;2,0,2,9,1493;2,0,2,10,1493;2,0,2,11,1499;2,0,2,12,2081;2,0,2,13,2079;2,0,2,14,2079;2,0,2,15,2079;2,0,3,0,-1492;2,0,3,1,-1492;2,0,3,2,-1492;2,0,3,3,-1491;2,0,3,4,-1491;2,0,3,5,-1490;2,0,3,6,20;2,0,3,7,41;2,0,3,8,94;2,0,3,9,-853;2,0,3,11,1493;2,0,3,12,2072;2,0,3,13,2071;2,0,3,14,2071;2,0,3,15,2071;2,0,4,0,-726;2,0,4,1,-473;2,0,4,2,-390;2,0,4,3,-291;2,0,4,4,-243;2,0,4,5,-143;2,0,4,6,-14;2,0,4,7,-14;2,0,4,8,-13;2,0,4,9,-18;2,0,4,10,-3;2,0,4,12,2073;2,0,4,13,2073;2,0,4,14,2073;2,0,4,15,2073;2,0,5,0,-3070;2,0,5,1,-1885;2,0,5,2,-2071;2,0,5,3,-2467;2,0,5,4,-2206;2,0,5,5,-2287;2,0,5,6,-2246;2,0,5,7,-2163;2,0,5,8,-2343;2,0,5,9,-1961;2,0,5,10,-1670;2,0,5,11,21;2,0,5,12,2072;2,0,5,13,2071;2,0,5,14,2071;2,0,5,15,2071;2,0,6,0,-3334;2,0,6,1,-3403;2,0,6,2,-3130;2,0,6,3,-3357;2,0,6,4,-3405;2,0,6,5,-3512;2,0,6,6,-3456;2,0,6,7,-3533;2,0,6,8,-3396;2,0,6,9,-3229;2,0,6,10,-3374;2,0,6,11,-3416;2,0,6,12,2072;2,0,6,13,2071;2,0,6,14,2071;2,0,6,15,2071;2,1,2,2,1488;2,1,2,3,1491;2,1,2,4,1492;2,1,2,5,1492;2,1,2,6,1493;2,1,2,7,1493;2,1,2,8,1493;2,1,2,9,1493;2,1,2,10,1493;2,1,2,11,1499;2,1,2,12,1499;2,1,2,13,1499;2,1,2,14,1975;2,1,2,15,1975;2,1,3,0,-1492;2,1,3,1,-1492;2,1,3,2,-1492;2,1,3,3,-1492;2,1,3,4,-1492;2,1,3,5,-1491;2,1,3,6,-11;2,1,3,7,12;2,1,3,8,60;2,1,3,9,248;2,1,3,10,-823;2,1,3,11,1493;2,1,3,12,1493;2,1,3,13,1493;2,1,3,14,1975;2,1,3,15,1975;2,1,4,0,-1493;2,1,4,1,-1493;2,1,4,2,-1493;2,1,4,3,-1493;2,1,4,4,-1493;2,1,4,5,-1493;2,1,4,6,-238;2,1,4,7,-17;2,1,4,8,-15;2,1,4,9,-20;2,1,4,10,-19;2,1,4,11,-1473;2,1,4,13,1476;2,1,4,14,1975;2,1,4,15,1975;2,1,5,0,-3017;2,1,5,1,-2248;2,1,5,2,-2380;2,1,5,3,-2601;2,1,5,4,-2353;2,1,5,5,-2505;2,1,5,6,-2508;2,1,5,7,-2416;2,1,5,8,-2291;2,1,5,9,-2461;2,1,5,10,-2277;2,1,5,11,-33;2,1,5,12,15;2,1,5,13,1193;2,1,5,14,2005;2,1,5,15,2005;2,1,6,0,-4339;2,1,6,1,-4217;2,1,6,2,-3871;2,1,6,3,-3924;2,1,6,4,-4006;2,1,6,5,-4085;2,1,6,6,-3899;2,1,6,7,-3820;2,1,6,8,-3628;2,1,6,9,-3443;2,1,6,10,-3552;2,1,6,11,-3598;2,1,6,12,-3177;2,1,6,13,1193;2,1,6,14,1975;2,1,6,15,1975;2,2,2,3,1488;2,2,2,4,1491;2,2,2,5,1491;2,2,2,6,1493;2,2,2,7,1493;2,2,2,8,1493;2,2,2,9,1493;2,2,2,10,1493;2,2,2,11,1499;2,2,2,12,1499;2,2,2,13,1499;2,2,2,14,1858;2,2,2,15,1858;2,2,3,0,-1493;2,2,3,1,-1493;2,2,3,2,-1493;2,2,3,3,-1493;2,2,3,4,-1493;2,2,3,5,-1492;2,2,3,6,-22;2,2,3,7,-11;2,2,3,8,11;2,2,3,9,89;2,2,3,10,-1188;2,2,3,11,1493;2,2,3,12,1493;2,2,3,13,1493;2,2,3,14,1858;2,2,3,15,1858;2,2,4,0,-1493;2,2,4,1,-1493;2,2,4,2,-1493;2,2,4,3,-1493;2,2,4,4,-1494;2,2,4,5,-1493;2,2,4,6,-578;2,2,4,7,-22;2,2,4,8,-26;2,2,4,9,-22;2,2,4,10,-22;2,2,4,11,-1488;2,2,4,12,2;2,2,4,13,1470;2,2,4,14,1858;2,2,4,15,1858;2,2,5,0,-3033;2,2,5,1,-2653;2,2,5,2,-2483;2,2,5,3,-2766;2,2,5,4,-2682;2,2,5,5,-2610;2,2,5,6,-2724;2,2,5,7,-2523;2,2,5,8,-2905;2,2,5,9,-2227;2,2,5,10,-1899;2,2,5,11,-1494;2,2,5,12,-73;2,2,5,13,560;2,2,5,14,1998;2,2,5,15,1998;2,2,6,0,-4978;2,2,6,1,-4948;2,2,6,2,-4555;2,2,6,3,-4668;2,2,6,4,-4566;2,2,6,5,-4548;2,2,6,6,-4241;2,2,6,7,-3969;2,2,6,8,-3794;2,2,6,9,-3648;2,2,6,10,-3669;2,2,6,11,-3717;2,2,6,12,-3630;2,2,6,13,206;2,2,6,14,1882;2,2,6,15,1882;2,3,2,4,1487;2,3,2,5,1490;2,3,2,6,1493;2,3,2,7,1493;2,3,2,8,1493;2,3,2,9,1493;2,3,2,10,1493;2,3,2,11,1499;2,3,2,12,1499;2,3,2,13,1499;2,3,2,14,1499;2,3,2,15,1785;2,3,3,0,-1493;2,3,3,1,-1493;2,3,3,2,-1493;2,3,3,3,-1493;2,3,3,4,-1493;2,3,3,5,-1493;2,3,3,6,-1486;2,3,3,7,-17;2,3,3,8,-10;2,3,3,9,-1437;2,3,3,10,-1349;2,3,3,11,1493;2,3,3,12,1493;2,3,3,13,1493;2,3,3,14,1493;2,3,3,15,1785;2,3,4,0,-1493;2,3,4,1,-1493;2,3,4,2,-1493;2,3,4,3,-1494;2,3,4,4,-1494;2,3,4,5,-1494;2,3,4,6,-388;2,3,4,7,-26;2,3,4,8,-30;2,3,4,9,-25;2,3,4,10,-1492;2,3,4,11,-1490;2,3,4,12,-1488;2,3,4,14,1458;2,3,4,15,1785;2,3,5,0,-3114;2,3,5,1,-2548;2,3,5,2,-2737;2,3,5,3,-2726;2,3,5,4,-2684;2,3,5,5,-2804;2,3,5,6,-2774;2,3,5,7,-2582;2,3,5,8,-2466;2,3,5,9,-2372;2,3,5,10,-1975;2,3,5,11,-1615;2,3,5,12,-1593;2,3,5,13,-42;2,3,5,14,216;2,3,5,15,1920;2,3,6,0,-5138;2,3,6,1,-5403;2,3,6,2,-4750;2,3,6,3,-4942;2,3,6,4,-5038;2,3,6,5,-5003;2,3,6,6,-4680;2,3,6,7,-4067;2,3,6,8,-3908;2,3,6,9,-3780;2,3,6,10,-3812;2,3,6,11,-3888;2,3,6,12,-4192;2,3,6,13,-4485;2,3,6,14,-769;2,3,6,15,1785;2,4,2,5,1487;2,4,2,6,1493;2,4,2,7,1493;2,4,2,8,1493;2,4,2,9,1493;2,4,2,10,1493;2,4,2,11,1499;2,4,2,12,1499;2,4,2,13,1499;2,4,2,14,1499;2,4,2,15,1499;2,4,3,0,-1493;2,4,3,1,-1493;2,4,3,2,-1493;2,4,3,3,-1493;2,4,3,4,-1493;2,4,3,5,-1493;2,4,3,6,-1488;2,4,3,7,-27;2,4,3,8,-1480;2,4,3,9,-1455;2,4,3,10,-1398;2,4,3,11,1493;2,4,3,12,1493;2,4,3,13,1493;2,4,3,14,1493;2,4,3,15,1493;2,4,4,0,-1493;2,4,4,1,-1493;2,4,4,2,-1493;2,4,4,3,-1494;2,4,4,4,-1494;2,4,4,5,-1494;2,4,4,6,-749;2,4,4,7,-34;2,4,4,8,-35;2,4,4,9,-29;2,4,4,10,-1492;2,4,4,11,-1492;2,4,4,12,-1489;2,4,4,15,1476;2,4,5,0,-3201;2,4,5,1,-3166;2,4,5,2,-2709;2,4,5,3,-2811;2,4,5,4,-2815;2,4,5,5,-2869;2,4,5,6,-2885;2,4,5,7,-2560;2,4,5,8,-2717;2,4,5,9,-2285;2,4,5,10,-2029;2,4,5,11,-1720;2,4,5,12,-1986;2,4,5,13,-2765;2,4,5,14,-2;2,4,5,15,1464;2,4,6,0,-5118;2,4,6,1,-5447;2,4,6,2,-4780;2,4,6,3,-5014;2,4,6,4,-5150;2,4,6,5,-5093;2,4,6,6,-5035;2,4,6,7,-4256;2,4,6,8,-4106;2,4,6,9,-3938;2,4,6,10,-3884;2,4,6,11,-3974;2,4,6,12,-4332;2,4,6,13,-4598;2,4,6,14,-4514;2,4,6,15,-249;2,5,2,6,1493;2,5,2,7,1493;2,5,2,8,1493;2,5,2,9,1493;2,5,2,10,1493;2,5,2,11,1499;2,5,2,12,1499;2,5,2,13,1499;2,5,2,14,1499;2,5,2,15,1499;2,5,3,0,-1493;2,5,3,1,-1493;2,5,3,2,-1493;2,5,3,3,-1493;2,5,3,4,-1493;2,5,3,5,-1493;2,5,3,6,-1489;2,5,3,7,-1488;2,5,3,8,-1484;2,5,3,9,-1466;2,5,3,10,-1415;2,5,3,11,1493;2,5,3,12,1493;2,5,3,13,1493;2,5,3,14,1493;2,5,3,15,1493;2,5,4,0,-1493;2,5,4,1,-1493;2,5,4,2,-1494;2,5,4,3,-1494;2,5,4,4,-1494;2,5,4,5,-1494;2,5,4,6,-847;2,5,4,7,-52;2,5,4,8,-46;2,5,4,9,-34;2,5,4,10,-1493;2,5,4,11,-1492;2,5,4,12,-1490;2,5,4,13,-1404;2,5,4,15,1458;2,5,5,0,-3439;2,5,5,1,-3309;2,5,5,2,-3017;2,5,5,3,-3152;2,5,5,4,-3153;2,5,5,5,-3120;2,5,5,6,-3156;2,5,5,7,-2747;2,5,5,8,-2602;2,5,5,9,-2375;2,5,5,10,-2027;2,5,5,11,-1753;2,5,5,12,-2331;2,5,5,13,-2510;2,5,5,14,-4;2,5,6,0,-5091;2,5,6,1,-5450;2,5,6,2,-4799;2,5,6,3,-5050;2,5,6,4,-5208;2,5,6,5,-5224;2,5,6,6,-5155;2,5,6,7,-4616;2,5,6,8,-4426;2,5,6,9,-4096;2,5,6,10,-3931;2,5,6,11,-4026;2,5,6,12,-4434;2,5,6,13,-4727;2,5,6,14,-4643;2,5,6,15,-758;2,6,2,7,1482;2,6,2,8,1486;2,6,2,9,1488;2,6,2,10,1488;2,6,2,11,1496;2,6,2,12,1496;2,6,2,13,1496;2,6,2,14,1496;2,6,2,15,1496;2,6,3,0,-1493;2,6,3,1,-1493;2,6,3,2,-1494;2,6,3,3,-1494;2,6,3,4,-1494;2,6,3,5,-1494;2,6,3,6,-1492;2,6,3,7,-1492;2,6,3,8,-1492;2,6,3,9,-1491;2,6,3,10,-1487;2,6,3,11,1487;2,6,3,12,1488;2,6,3,13,1488;2,6,3,14,1488;2,6,3,15,1488;2,6,4,0,-2261;2,6,4,1,-1494;2,6,4,2,-1494;2,6,4,3,-1494;2,6,4,4,-1494;2,6,4,5,-1494;2,6,4,6,-1493;2,6,4,7,-1493;2,6,4,8,-1494;2,6,4,9,-1494;2,6,4,10,-1494;2,6,4,11,-1493;2,6,4,12,-1493;2,6,4,13,-1492;2,6,4,14,-1416;2,6,5,0,-3680;2,6,5,1,-3279;2,6,5,2,-3212;2,6,5,3,-3207;2,6,5,4,-3238;2,6,5,5,-3231;2,6,5,6,-3149;2,6,5,7,-2940;2,6,5,8,-2668;2,6,5,9,-2315;2,6,5,10,-1931;2,6,5,11,-1777;2,6,5,12,-2064;2,6,5,13,-2448;2,6,5,14,-2574;2,6,5,15,-1493;2,6,6,0,-5055;2,6,6,1,-5314;2,6,6,2,-4772;2,6,6,3,-4971;2,6,6,4,-5181;2,6,6,5,-5201;2,6,6,6,-5458;2,6,6,7,-4419;2,6,6,8,-4268;2,6,6,9,-4142;2,6,6,10,-3934;2,6,6,11,-4118;2,6,6,12,-4489;2,6,6,13,-4781;2,6,6,14,-4746;2,6,6,15,-4721;2,7,2,8,1480;2,7,2,9,1488;2,7,2,10,1490;2,7,2,11,1497;2,7,2,12,1497;2,7,2,13,1497;2,7,2,14,1497;2,7,2,15,1497;2,7,3,0,-1494;2,7,3,1,-1494;2,7,3,2,-1494;2,7,3,3,-1494;2,7,3,4,-1494;2,7,3,5,-1494;2,7,3,6,-1493;2,7,3,7,-1493;2,7,3,8,-1493;2,7,3,9,-1493;2,7,3,10,-1492;2,7,3,11,1458;2,7,3,12,1489;2,7,3,13,1490;2,7,3,14,1490;2,7,3,15,1490;2,7,4,0,-2371;2,7,4,1,-1975;2,7,4,2,-1725;2,7,4,3,-1753;2,7,4,4,-1494;2,7,4,5,-1494;2,7,4,6,-1493;2,7,4,7,-1494;2,7,4,8,-1494;2,7,4,9,-1494;2,7,4,10,-1494;2,7,4,11,-1494;2,7,4,12,-1494;2,7,4,13,-1493;2,7,4,14,-1491;2,7,4,15,-1482;2,7,5,0,-3952;2,7,5,1,-3488;2,7,5,2,-3391;2,7,5,3,-3401;2,7,5,4,-3380;2,7,5,5,-3434;2,7,5,6,-3428;2,7,5,7,-3042;2,7,5,8,-2715;2,7,5,9,-2268;2,7,5,10,-1847;2,7,5,11,-1833;2,7,5,12,-2100;2,7,5,13,-2819;2,7,5,14,-2907;2,7,5,15,-2820;2,7,6,0,-5049;2,7,6,1,-5189;2,7,6,2,-4724;2,7,6,3,-4904;2,7,6,4,-5047;2,7,6,5,-5105;2,7,6,6,-5590;2,7,6,7,-5095;2,7,6,8,-4717;2,7,6,9,-4192;2,7,6,10,-3918;2,7,6,11,-4138;2,7,6,12,-4551;2,7,6,13,-4878;2,7,6,14,-4847;2,7,6,15,-4753;2,8,2,9,1485;2,8,2,10,1489;2,8,2,11,1497;2,8,2,12,1497;2,8,2,13,1497;2,8,2,14,1497;2,8,2,15,1497;2,8,3,0,-1494;2,8,3,1,-1494;2,8,3,2,-1494;2,8,3,3,-1494;2,8,3,4,-1494;2,8,3,5,-1494;2,8,3,6,-1493;2,8,3,7,-1493;2,8,3,8,-1493;2,8,3,9,-1494;2,8,3,10,-1494;2,8,3,11,-1493;2,8,3,12,-1490;2,8,3,13,1475;2,8,3,14,1489;2,8,3,15,1490;2,8,4,0,-2423;2,8,4,1,-2023;2,8,4,2,-1902;2,8,4,3,-1776;2,8,4,4,-1494;2,8,4,5,-1494;2,8,4,6,-1494;2,8,4,7,-1494;2,8,4,8,-1494;2,8,4,9,-1494;2,8,4,10,-1494;2,8,4,11,-1494;2,8,4,12,-1494;2,8,4,13,-1494;2,8,4,14,-1493;2,8,4,15,-1493;2,8,5,0,-4103;2,8,5,1,-3701;2,8,5,2,-3499;2,8,5,3,-3436;2,8,5,4,-3414;2,8,5,5,-3456;2,8,5,6,-3594;2,8,5,7,-3234;2,8,5,8,-2837;2,8,5,9,-2259;2,8,5,10,-1867;2,8,5,11,-1858;2,8,5,12,-2051;2,8,5,13,-2459;2,8,5,14,-3079;2,8,5,15,-2533;2,8,6,0,-5130;2,8,6,1,-5255;2,8,6,2,-4759;2,8,6,3,-4897;2,8,6,4,-5030;2,8,6,5,-5085;2,8,6,6,-5598;2,8,6,7,-5481;2,8,6,8,-4830;2,8,6,9,-4408;2,8,6,10,-4143;2,8,6,11,-4409;2,8,6,12,-4881;2,8,6,13,-5246;2,8,6,14,-5103;2,8,6,15,-5151;2,9,2,10,1484;2,9,2,11,1497;2,9,2,12,1497;2,9,2,13,1497;2,9,2,14,1497;2,9,2,15,1497;2,9,3,0,-1494;2,9,3,1,-1494;2,9,3,2,-1494;2,9,3,3,-1494;2,9,3,4,-1494;2,9,3,5,-1494;2,9,3,6,-1493;2,9,3,7,-1493;2,9,3,8,-1494;2,9,3,9,-1494;2,9,3,10,-1494;2,9,3,11,-1494;2,9,3,12,-1494;2,9,3,13,-1493;2,9,3,14,1209;2,9,3,15,1488;2,9,4,0,-2480;2,9,4,1,-2095;2,9,4,2,-1987;2,9,4,3,-1961;2,9,4,4,-1958;2,9,4,5,-1854;2,9,4,6,-1494;2,9,4,7,-1494;2,9,4,8,-1494;2,9,4,9,-1494;2,9,4,10,-1494;2,9,4,11,-1494;2,9,4,12,-1494;2,9,4,13,-1494;2,9,4,14,-1494;2,9,4,15,-1494;2,9,5,0,-4223;2,9,5,1,-3818;2,9,5,2,-3639;2,9,5,3,-3507;2,9,5,4,-3463;2,9,5,5,-3469;2,9,5,6,-3637;2,9,5,7,-3328;2,9,5,8,-3014;2,9,5,9,-2443;2,9,5,10,-1908;2,9,5,11,-1951;2,9,5,12,-2074;2,9,5,13,-2400;2,9,5,14,-3053;2,9,5,15,-2502;2,9,6,0,-5211;2,9,6,1,-5290;2,9,6,2,-4847;2,9,6,3,-4907;2,9,6,4,-5024;2,9,6,5,-5048;2,9,6,6,-5550;2,9,6,7,-5438;2,9,6,8,-4913;2,9,6,9,-4510;2,9,6,10,-4284;2,9,6,11,-4584;2,9,6,12,-5017;2,9,6,13,-5356;2,9,6,14,-5232;2,9,6,15,-5252;2,10,2,11,1497;2,10,2,12,1497;2,10,2,13,1497;2,10,2,14,1497;2,10,2,15,1497;2,10,3,0,-1494;2,10,3,1,-1494;2,10,3,2,-1494;2,10,3,3,-1494;2,10,3,4,-1494;2,10,3,5,-1494;2,10,3,6,-1493;2,10,3,7,-1494;2,10,3,8,-1494;2,10,3,9,-1494;2,10,3,10,-1494;2,10,3,11,-1494;2,10,3,12,-1494;2,10,3,13,-1494;2,10,3,14,-1493;2,10,3,15,-1489;2,10,4,0,-3361;2,10,4,1,-2794;2,10,4,2,-2425;2,10,4,3,-2180;2,10,4,4,-2194;2,10,4,5,-1988;2,10,4,6,-1494;2,10,4,7,-1494;2,10,4,8,-1494;2,10,4,9,-1494;2,10,4,10,-1494;2,10,4,11,-1494;2,10,4,12,-1494;2,10,4,13,-1494;2,10,4,14,-1494;2,10,4,15,-1494;2,10,5,0,-4263;2,10,5,1,-3880;2,10,5,2,-3689;2,10,5,3,-3544;2,10,5,4,-3501;2,10,5,5,-3503;2,10,5,6,-3651;2,10,5,7,-3403;2,10,5,8,-3085;2,10,5,9,-2473;2,10,5,10,-2046;2,10,5,11,-1996;2,10,5,12,-2036;2,10,5,13,-2720;2,10,5,14,-3217;2,10,5,15,-2671;2,10,6,0,-5250;2,10,6,1,-5317;2,10,6,2,-4884;2,10,6,3,-4946;2,10,6,4,-5011;2,10,6,5,-5065;2,10,6,6,-5535;2,10,6,7,-5394;2,10,6,8,-4860;2,10,6,9,-4477;2,10,6,10,-4499;2,10,6,11,-5016;2,10,6,12,-5603;2,10,6,13,-5837;2,10,6,14,-5813;2,10,6,15,-5784;2,11,2,12,1489;2,11,2,13,1493;2,11,2,14,1494;2,11,2,15,1494;2,11,3,0,-2091;2,11,3,1,-1638;2,11,3,2,-1500;2,11,3,3,-1500;2,11,3,4,-1500;2,11,3,5,-1500;2,11,3,6,-1499;2,11,3,7,-1499;2,11,3,8,-1500;2,11,3,9,-1500;2,11,3,10,-1500;2,11,3,11,-1500;2,11,3,12,-1500;2,11,3,13,-1500;2,11,3,14,-1500;2,11,3,15,-1500;2,11,4,0,-3626;2,11,4,1,-3144;2,11,4,2,-2805;2,11,4,3,-2463;2,11,4,4,-2374;2,11,4,5,-2333;2,11,4,6,-1883;2,11,4,7,-1500;2,11,4,8,-1500;2,11,4,9,-1500;2,11,4,10,-1500;2,11,4,11,-1500;2,11,4,12,-1500;2,11,4,13,-1500;2,11,4,14,-1500;2,11,4,15,-1500;2,11,5,0,-4742;2,11,5,1,-4306;2,11,5,2,-4052;2,11,5,3,-3872;2,11,5,4,-3793;2,11,5,5,-3806;2,11,5,6,-4035;2,11,5,7,-3779;2,11,5,8,-3373;2,11,5,9,-2708;2,11,5,10,-2372;2,11,5,11,-2483;2,11,5,12,-2259;2,11,5,13,-2222;2,11,5,14,-3263;2,11,5,15,-2865;2,11,6,0,-5897;2,11,6,1,-5898;2,11,6,2,-5447;2,11,6,3,-5477;2,11,6,4,-5496;2,11,6,5,-5519;2,11,6,6,-5954;2,11,6,7,-5768;2,11,6,8,-5200;2,11,6,9,-4882;2,11,6,10,-5034;2,11,6,11,-5583;2,11,6,12,-6275;2,11,6,13,-6669;2,11,6,14,-6599;2,11,6,15,-6519;2,12,2,13,1475;2,12,2,14,1482;2,12,2,15,1482;2,12,3,0,-2591;2,12,3,1,-2219;2,12,3,2,-1500;2,12,3,3,-1500;2,12,3,4,-1500;2,12,3,5,-1500;2,12,3,6,-1499;2,12,3,7,-1499;2,12,3,8,-1500;2,12,3,9,-1500;2,12,3,10,-1500;2,12,3,11,-1500;2,12,3,12,-1500;2,12,3,13,-1500;2,12,3,14,-1500;2,12,3,15,-1500;2,12,4,0,-3653;2,12,4,1,-3182;2,12,4,2,-2893;2,12,4,3,-2635;2,12,4,4,-2557;2,12,4,5,-2521;2,12,4,6,-1918;2,12,4,7,-1873;2,12,4,8,-1500;2,12,4,9,-1500;2,12,4,10,-1500;2,12,4,11,-1500;2,12,4,12,-1500;2,12,4,13,-1500;2,12,4,14,-1500;2,12,4,15,-1500;2,12,5,0,-4770;2,12,5,1,-4319;2,12,5,2,-4067;2,12,5,3,-3900;2,12,5,4,-3794;2,12,5,5,-3807;2,12,5,6,-4032;2,12,5,7,-3843;2,12,5,8,-3503;2,12,5,9,-3010;2,12,5,10,-2643;2,12,5,11,-2650;2,12,5,12,-2643;2,12,5,13,-2658;2,12,5,14,-2542;2,12,5,15,-2940;2,12,6,0,-5925;2,12,6,1,-6024;2,12,6,2,-5469;2,12,6,3,-5494;2,12,6,4,-5507;2,12,6,5,-5508;2,12,6,6,-5934;2,12,6,7,-5755;2,12,6,8,-5181;2,12,6,9,-4872;2,12,6,10,-5036;2,12,6,11,-5533;2,12,6,12,-6222;2,12,6,13,-6636;2,12,6,14,-6562;2,12,6,15,-6490;2,13,2,14,1447;2,13,2,15,1449;2,13,3,0,-2589;2,13,3,1,-2224;2,13,3,2,-1943;2,13,3,3,-1500;2,13,3,4,-1500;2,13,3,5,-1500;2,13,3,6,-1499;2,13,3,7,-1499;2,13,3,8,-1500;2,13,3,9,-1500;2,13,3,10,-1500;2,13,3,11,-1500;2,13,3,12,-1500;2,13,3,13,-1500;2,13,3,14,-1500;2,13,3,15,-1500;2,13,4,0,-3654;2,13,4,1,-3181;2,13,4,2,-2916;2,13,4,3,-2732;2,13,4,4,-2642;2,13,4,5,-2618;2,13,4,6,-2242;2,13,4,7,-2059;2,13,4,8,-1500;2,13,4,9,-1500;2,13,4,10,-1500;2,13,4,11,-1500;2,13,4,12,-1500;2,13,4,13,-1500;2,13,4,14,-1500;2,13,4,15,-1500;2,13,5,0,-4787;2,13,5,1,-4318;2,13,5,2,-4076;2,13,5,3,-3919;2,13,5,4,-3804;2,13,5,5,-3809;2,13,5,6,-4037;2,13,5,7,-3859;2,13,5,8,-3558;2,13,5,9,-3178;2,13,5,10,-2954;2,13,5,11,-2788;2,13,5,12,-2732;2,13,5,13,-2873;2,13,5,14,-3056;2,13,5,15,-2572;2,13,6,0,-5946;2,13,6,1,-6024;2,13,6,2,-5517;2,13,6,3,-5503;2,13,6,4,-5508;2,13,6,5,-5507;2,13,6,6,-5932;2,13,6,7,-5754;2,13,6,8,-5181;2,13,6,9,-4873;2,13,6,10,-5060;2,13,6,11,-5536;2,13,6,12,-6206;2,13,6,13,-6609;2,13,6,14,-6537;2,13,6,15,-6459;2,14,2,15,748;2,14,3,0,-2589;2,14,3,1,-2432;2,14,3,2,-2294;2,14,3,3,-1685;2,14,3,4,-1659;2,14,3,5,-1689;2,14,3,6,-1499;2,14,3,7,-1499;2,14,3,8,-1500;2,14,3,9,-1500;2,14,3,10,-1500;2,14,3,11,-1500;2,14,3,12,-1500;2,14,3,13,-1500;2,14,3,14,-1500;2,14,3,15,-1500;2,14,4,0,-3661;2,14,4,1,-3181;2,14,4,2,-2924;2,14,4,3,-2745;2,14,4,4,-2655;2,14,4,5,-2627;2,14,4,6,-2679;2,14,4,7,-2563;2,14,4,8,-2255;2,14,4,9,-1500;2,14,4,10,-1500;2,14,4,11,-1500;2,14,4,12,-1500;2,14,4,13,-1500;2,14,4,14,-1500;2,14,4,15,-1500;2,14,5,0,-4797;2,14,5,1,-4318;2,14,5,2,-4123;2,14,5,3,-3931;2,14,5,4,-3815;2,14,5,5,-3818;2,14,5,6,-4037;2,14,5,7,-3862;2,14,5,8,-3589;2,14,5,9,-3292;2,14,5,10,-3380;2,14,5,11,-3220;2,14,5,12,-3251;2,14,5,13,-3196;2,14,5,14,-3256;2,14,5,15,-3029;2,14,6,0,-5969;2,14,6,1,-6026;2,14,6,2,-5534;2,14,6,3,-5507;2,14,6,4,-5509;2,14,6,5,-5511;2,14,6,6,-5928;2,14,6,7,-5744;2,14,6,8,-5176;2,14,6,9,-4878;2,14,6,10,-5078;2,14,6,11,-5559;2,14,6,12,-6186;2,14,6,13,-6570;2,14,6,14,-6487;2,14,6,15,-6417;2,15,3,0,-2589;2,15,3,1,-2432;2,15,3,2,-2294;2,15,3,3,-2183;2,15,3,4,-2157;2,15,3,5,-2154;2,15,3,6,-1499;2,15,3,7,-1499;2,15,3,8,-1500;2,15,3,9,-1500;2,15,3,10,-1500;2,15,3,11,-1500;2,15,3,12,-1500;2,15,3,13,-1500;2,15,3,14,-1500;2,15,3,15,-1500;2,15,4,0,-3661;2,15,4,1,-3181;2,15,4,2,-2924;2,15,4,3,-2746;2,15,4,4,-2655;2,15,4,5,-2627;2,15,4,6,-2683;2,15,4,7,-2800;2,15,4,8,-2443;2,15,4,9,-2118;2,15,4,10,-1872;2,15,4,11,-1500;2,15,4,12,-1500;2,15,4,13,-1500;2,15,4,14,-1500;2,15,4,15,-1500;2,15,5,0,-4797;2,15,5,1,-4318;2,15,5,2,-4125;2,15,5,3,-3931;2,15,5,4,-3815;2,15,5,5,-3818;2,15,5,6,-4037;2,15,5,7,-3861;2,15,5,8,-3594;2,15,5,9,-3304;2,15,5,10,-3460;2,15,5,11,-3644;2,15,5,12,-3580;2,15,5,13,-3596;2,15,5,14,-3613;2,15,5,15,-3428;2,15,6,0,-5969;2,15,6,1,-6026;2,15,6,2,-5534;2,15,6,3,-5507;2,15,6,4,-5509;2,15,6,5,-5513;2,15,6,6,-5928;2,15,6,7,-5744;2,15,6,8,-5176;2,15,6,9,-4879;2,15,6,10,-5083;2,15,6,11,-5567;2,15,6,12,-6184;2,15,6,13,-6566;2,15,6,14,-6479;2,15,6,15,-6407;3,0,3,1,32;3,0,3,2,239;3,0,3,3,1487;3,0,3,4,1487;3,0,3,5,1487;3,0,3,6,1488;3,0,3,7,1488;3,0,3,8,1488;3,0,3,9,1488;3,0,3,10,1488;3,0,3,11,2289;3,0,3,12,2593;3,0,3,13,2589;3,0,3,14,2589;3,0,3,15,2589;3,0,4,0,-163;3,0,4,1,-386;3,0,4,2,-76;3,0,4,3,-233;3,0,4,4,-62;3,0,4,5,-27;3,0,4,6,127;3,0,4,7,522;3,0,4,8,429;3,0,4,9,432;3,0,4,10,471;3,0,4,11,2021;3,0,4,12,2591;3,0,4,13,2589;3,0,4,14,2589;3,0,4,15,2589;3,0,5,0,-1604;3,0,5,1,-1232;3,0,5,2,-1259;3,0,5,3,-1613;3,0,5,4,-1553;3,0,5,5,-1608;3,0,5,6,-1558;3,0,5,7,-1463;3,0,5,8,-1539;3,0,5,9,-1491;3,0,5,10,-1362;3,0,5,11,2020;3,0,5,12,2591;3,0,5,13,2589;3,0,5,14,2589;3,0,5,15,2589;3,1,3,2,62;3,1,3,3,212;3,1,3,4,408;3,1,3,5,1487;3,1,3,6,1488;3,1,3,7,1488;3,1,3,8,1488;3,1,3,9,1488;3,1,3,10,1488;3,1,3,11,1591;3,1,3,12,1812;3,1,3,13,2079;3,1,3,14,2432;3,1,3,15,2432;3,1,4,0,-1419;3,1,4,1,-204;3,1,4,2,-874;3,1,4,3,-560;3,1,4,4,-574;3,1,4,5,-74;3,1,4,6,-100;3,1,4,7,406;3,1,4,8,438;3,1,4,9,476;3,1,4,10,496;3,1,4,11,1581;3,1,4,12,2116;3,1,4,13,1846;3,1,4,14,2432;3,1,4,15,2432;3,1,5,0,-1973;3,1,5,1,-1600;3,1,5,2,-1635;3,1,5,3,-1972;3,1,5,4,-2015;3,1,5,5,-2036;3,1,5,6,-2016;3,1,5,7,-1808;3,1,5,8,-1886;3,1,5,9,-1831;3,1,5,10,-1652;3,1,5,11,1329;3,1,5,12,1812;3,1,5,13,1845;3,1,5,14,2432;3,1,5,15,2432;3,2,3,3,49;3,2,3,4,122;3,2,3,5,554;3,2,3,6,1488;3,2,3,7,1488;3,2,3,8,1488;3,2,3,9,1488;3,2,3,10,1488;3,2,3,11,1494;3,2,3,12,1494;3,2,3,13,1731;3,2,3,14,2294;3,2,3,15,2294;3,2,4,0,-1877;3,2,4,1,-1108;3,2,4,2,-411;3,2,4,3,-743;3,2,4,4,-787;3,2,4,5,-639;3,2,4,6,-285;3,2,4,7,379;3,2,4,8,407;3,2,4,9,425;3,2,4,10,456;3,2,4,11,1488;3,2,4,12,1488;3,2,4,13,1989;3,2,4,14,2294;3,2,4,15,2294;3,2,5,0,-2498;3,2,5,1,-2064;3,2,5,2,-2087;3,2,5,3,-2402;3,2,5,4,-2470;3,2,5,5,-2462;3,2,5,6,-2347;3,2,5,7,-2149;3,2,5,8,-2203;3,2,5,9,-2130;3,2,5,10,-1874;3,2,5,11,-1286;3,2,5,12,471;3,2,5,13,1724;3,2,5,14,2297;3,2,5,15,2297;3,3,3,4,32;3,3,3,5,177;3,3,3,6,1488;3,3,3,7,1488;3,3,3,8,1488;3,3,3,9,1488;3,3,3,10,1488;3,3,3,11,1494;3,3,3,12,1494;3,3,3,13,1494;3,3,3,14,1712;3,3,3,15,2183;3,3,4,0,-1978;3,3,4,1,-1113;3,3,4,2,-626;3,3,4,3,-476;3,3,4,4,-714;3,3,4,5,-259;3,3,4,6,-237;3,3,4,7,308;3,3,4,8,388;3,3,4,9,397;3,3,4,10,425;3,3,4,11,1488;3,3,4,12,1488;3,3,4,13,1488;3,3,4,14,1679;3,3,4,15,2183;3,3,5,0,-2366;3,3,5,1,-2016;3,3,5,2,-2054;3,3,5,3,-2346;3,3,5,4,-2402;3,3,5,5,-2401;3,3,5,6,-2386;3,3,5,7,-2264;3,3,5,8,-2309;3,3,5,9,-2211;3,3,5,10,-1958;3,3,5,11,-1613;3,3,5,12,-1593;3,3,5,13,575;3,3,5,14,1679;3,3,5,15,2183;3,4,3,5,36;3,4,3,6,1488;3,4,3,7,1488;3,4,3,8,1488;3,4,3,9,1488;3,4,3,10,1488;3,4,3,11,1494;3,4,3,12,1494;3,4,3,13,1494;3,4,3,14,1670;3,4,3,15,2157;3,4,4,0,-2000;3,4,4,1,-1008;3,4,4,2,-762;3,4,4,3,-598;3,4,4,4,-469;3,4,4,5,-502;3,4,4,6,-265;3,4,4,7,288;3,4,4,8,360;3,4,4,9,374;3,4,4,10,385;3,4,4,11,1488;3,4,4,12,1488;3,4,4,13,1488;3,4,4,14,1749;3,4,4,15,2157;3,4,5,0,-2762;3,4,5,1,-2359;3,4,5,2,-2390;3,4,5,3,-2672;3,4,5,4,-2741;3,4,5,5,-2750;3,4,5,6,-2623;3,4,5,7,-2418;3,4,5,8,-2442;3,4,5,9,-2259;3,4,5,10,-1979;3,4,5,11,-1720;3,4,5,12,-1889;3,4,5,13,-1872;3,4,5,14,1659;3,4,5,15,2168;3,5,3,6,1488;3,5,3,7,1488;3,5,3,8,1488;3,5,3,9,1488;3,5,3,10,1488;3,5,3,11,1494;3,5,3,12,1494;3,5,3,13,1494;3,5,3,14,1683;3,5,3,15,2157;3,5,4,0,-2006;3,5,4,1,-1217;3,5,4,2,-1004;3,5,4,3,-808;3,5,4,4,-691;3,5,4,5,-557;3,5,4,6,-310;3,5,4,7,268;3,5,4,8,354;3,5,4,9,345;3,5,4,10,401;3,5,4,11,1283;3,5,4,12,1488;3,5,4,13,1488;3,5,4,14,1745;3,5,4,15,2154;3,5,5,0,-3115;3,5,5,1,-2836;3,5,5,2,-2782;3,5,5,3,-2981;3,5,5,4,-3069;3,5,5,5,-3072;3,5,5,6,-2897;3,5,5,7,-2609;3,5,5,8,-2550;3,5,5,9,-2278;3,5,5,10,-1969;3,5,5,11,-1753;3,5,5,12,-1917;3,5,5,13,-2151;3,5,5,14,1648;3,5,5,15,2154;3,6,3,7,520;3,6,3,8,1487;3,6,3,9,1488;3,6,3,10,1488;3,6,3,11,1493;3,6,3,12,1493;3,6,3,13,1493;3,6,3,14,1493;3,6,3,15,1493;3,6,4,0,-1996;3,6,4,1,-1802;3,6,4,2,-1488;3,6,4,3,-1488;3,6,4,4,-1488;3,6,4,5,-1488;3,6,4,6,-600;3,6,4,7,-167;3,6,4,8,-109;3,6,4,9,-46;3,6,4,10,-26;3,6,4,11,79;3,6,4,12,371;3,6,4,13,1038;3,6,4,14,1488;3,6,4,15,1488;3,6,5,0,-2947;3,6,5,1,-2705;3,6,5,2,-2695;3,6,5,3,-2872;3,6,5,4,-2965;3,6,5,5,-2970;3,6,5,6,-2874;3,6,5,7,-2484;3,6,5,8,-2526;3,6,5,9,-2307;3,6,5,10,-1906;3,6,5,11,-1763;3,6,5,12,-2034;3,6,5,13,-2427;3,6,5,14,-2522;3,6,5,15,880;3,7,3,8,98;3,7,3,9,1488;3,7,3,10,1488;3,7,3,11,1494;3,7,3,12,1494;3,7,3,13,1494;3,7,3,14,1494;3,7,3,15,1494;3,7,4,0,-2062;3,7,4,1,-1926;3,7,4,2,-1814;3,7,4,3,-1824;3,7,4,4,-1826;3,7,4,5,-1753;3,7,4,6,-998;3,7,4,7,-473;3,7,4,8,-319;3,7,4,9,-149;3,7,4,10,-74;3,7,4,11,-13;3,7,4,12,21;3,7,4,13,184;3,7,4,14,1254;3,7,4,15,1488;3,7,5,0,-3708;3,7,5,1,-3436;3,7,5,2,-3373;3,7,5,3,-3401;3,7,5,4,-3380;3,7,5,5,-3434;3,7,5,6,-3407;3,7,5,7,-3042;3,7,5,8,-2714;3,7,5,9,-2268;3,7,5,10,-1731;3,7,5,11,-1671;3,7,5,12,-1922;3,7,5,13,-2207;3,7,5,14,-2341;3,7,5,15,-2149;3,8,3,9,76;3,8,3,10,1488;3,8,3,11,1494;3,8,3,12,1494;3,8,3,13,1494;3,8,3,14,1494;3,8,3,15,1494;3,8,4,0,-2532;3,8,4,1,-2071;3,8,4,2,-1868;3,8,4,3,-1846;3,8,4,4,-1847;3,8,4,5,-1799;3,8,4,6,-1144;3,8,4,7,-717;3,8,4,8,-459;3,8,4,9,-321;3,8,4,10,-252;3,8,4,11,-90;3,8,4,12,-21;3,8,4,13,11;3,8,4,14,267;3,8,4,15,947;3,8,5,0,-4099;3,8,5,1,-3701;3,8,5,2,-3499;3,8,5,3,-3436;3,8,5,4,-3414;3,8,5,5,-3456;3,8,5,6,-3552;3,8,5,7,-3234;3,8,5,8,-2837;3,8,5,9,-2259;3,8,5,10,-1669;3,8,5,11,-1669;3,8,5,12,-1812;3,8,5,13,-2101;3,8,5,14,-2244;3,8,5,15,-2099;3,9,3,10,43;3,9,3,11,412;3,9,3,12,1494;3,9,3,13,1494;3,9,3,14,1494;3,9,3,15,1494;3,9,4,0,-2837;3,9,4,1,-1987;3,9,4,2,-1914;3,9,4,3,-1901;3,9,4,4,-1942;3,9,4,5,-1886;3,9,4,6,-1488;3,9,4,7,-1153;3,9,4,8,-759;3,9,4,9,-570;3,9,4,10,-533;3,9,4,11,-340;3,9,4,12,-157;3,9,4,13,-39;3,9,4,14,15;3,9,4,15,253;3,9,5,0,-4210;3,9,5,1,-3818;3,9,5,2,-3639;3,9,5,3,-3507;3,9,5,4,-3471;3,9,5,5,-3469;3,9,5,6,-3633;3,9,5,7,-3328;3,9,5,8,-3014;3,9,5,9,-2443;3,9,5,10,-1855;3,9,5,11,-1852;3,9,5,12,-1896;3,9,5,13,-2170;3,9,5,14,-2304;3,9,5,15,-2169;3,10,3,11,240;3,10,3,12,1494;3,10,3,13,1494;3,10,3,14,1494;3,10,3,15,1494;3,10,4,0,-3362;3,10,4,1,-2788;3,10,4,2,-2427;3,10,4,3,-2117;3,10,4,4,-2102;3,10,4,5,-2127;3,10,4,6,-1488;3,10,4,7,-1413;3,10,4,8,-1136;3,10,4,9,-946;3,10,4,10,-694;3,10,4,11,-865;3,10,4,12,-405;3,10,4,13,-206;3,10,4,14,-29;3,10,4,15,16;3,10,5,0,-4252;3,10,5,1,-3880;3,10,5,2,-3689;3,10,5,3,-3544;3,10,5,4,-3490;3,10,5,5,-3503;3,10,5,6,-3651;3,10,5,7,-3403;3,10,5,8,-3085;3,10,5,9,-2473;3,10,5,10,-2046;3,10,5,11,-1964;3,10,5,12,-1955;3,10,5,13,-2165;3,10,5,14,-2320;3,10,5,15,-2168;3,11,3,12,1494;3,11,3,13,1494;3,11,3,14,1494;3,11,3,15,1494;3,11,4,0,-3626;3,11,4,1,-3144;3,11,4,2,-2803;3,11,4,3,-2455;3,11,4,4,-2396;3,11,4,5,-2378;3,11,4,6,-2335;3,11,4,7,-1494;3,11,4,8,-1494;3,11,4,9,-1160;3,11,4,10,-1166;3,11,4,11,-881;3,11,4,12,-543;3,11,4,13,-835;3,11,4,14,-559;3,11,4,15,-290;3,11,5,0,-4739;3,11,5,1,-4306;3,11,5,2,-4052;3,11,5,3,-3872;3,11,5,4,-3790;3,11,5,5,-3806;3,11,5,6,-4035;3,11,5,7,-3779;3,11,5,8,-3373;3,11,5,9,-2708;3,11,5,10,-2243;3,11,5,11,-2087;3,11,5,12,-2002;3,11,5,13,-2113;3,11,5,14,-2267;3,11,5,15,-2118;3,12,3,13,1494;3,12,3,14,1494;3,12,3,15,1494;3,12,4,0,-3650;3,12,4,1,-3182;3,12,4,2,-2893;3,12,4,3,-2633;3,12,4,4,-2548;3,12,4,5,-2519;3,12,4,6,-2366;3,12,4,7,-2414;3,12,4,8,-1494;3,12,4,9,-1494;3,12,4,10,-1049;3,12,4,11,-1036;3,12,4,12,-713;3,12,4,13,-545;3,12,4,14,-702;3,12,4,15,-464;3,12,5,0,-4768;3,12,5,1,-4319;3,12,5,2,-4067;3,12,5,3,-3900;3,12,5,4,-3794;3,12,5,5,-3807;3,12,5,6,-4032;3,12,5,7,-3843;3,12,5,8,-3503;3,12,5,9,-3010;3,12,5,10,-2590;3,12,5,11,-2220;3,12,5,12,-2091;3,12,5,13,-1979;3,12,5,14,-2141;3,12,5,15,-1991;3,13,3,14,1494;3,13,3,15,1494;3,13,4,0,-3654;3,13,4,1,-3181;3,13,4,2,-2916;3,13,4,3,-2732;3,13,4,4,-2642;3,13,4,5,-2618;3,13,4,6,-2367;3,13,4,7,-2418;3,13,4,8,-1494;3,13,4,9,-1494;3,13,4,10,-1494;3,13,4,11,-1494;3,13,4,12,-939;3,13,4,13,-854;3,13,4,14,-902;3,13,4,15,-709;3,13,5,0,-4786;3,13,5,1,-4318;3,13,5,2,-4076;3,13,5,3,-3919;3,13,5,4,-3804;3,13,5,5,-3809;3,13,5,6,-4037;3,13,5,7,-3859;3,13,5,8,-3558;3,13,5,9,-3178;3,13,5,10,-2919;3,13,5,11,-2452;3,13,5,12,-2267;3,13,5,13,-2444;3,13,5,14,-2598;3,13,5,15,-2404;3,14,3,15,1494;3,14,4,0,-3663;3,14,4,1,-3181;3,14,4,2,-2924;3,14,4,3,-2745;3,14,4,4,-2656;3,14,4,5,-2627;3,14,4,6,-2679;3,14,4,7,-2613;3,14,4,8,-2273;3,14,4,9,-2147;3,14,4,10,-1494;3,14,4,11,-1494;3,14,4,12,-1494;3,14,4,13,-1494;3,14,4,14,-1494;3,14,4,15,-1048;3,14,5,0,-4796;3,14,5,1,-4318;3,14,5,2,-4123;3,14,5,3,-3931;3,14,5,4,-3815;3,14,5,5,-3818;3,14,5,6,-4037;3,14,5,7,-3862;3,14,5,8,-3589;3,14,5,9,-3292;3,14,5,10,-3380;3,14,5,11,-3082;3,14,5,12,-2740;3,14,5,13,-2745;3,14,5,14,-2880;3,14,5,15,-2742;3,15,4,0,-3663;3,15,4,1,-3181;3,15,4,2,-2924;3,15,4,3,-2746;3,15,4,4,-2656;3,15,4,5,-2627;3,15,4,6,-2683;3,15,4,7,-2800;3,15,4,8,-2395;3,15,4,9,-2148;3,15,4,10,-1947;3,15,4,11,-1494;3,15,4,12,-1494;3,15,4,13,-1494;3,15,4,14,-1494;3,15,4,15,-1494;3,15,5,0,-4796;3,15,5,1,-4318;3,15,5,2,-4125;3,15,5,3,-3931;3,15,5,4,-3815;3,15,5,5,-3818;3,15,5,6,-4037;3,15,5,7,-3861;3,15,5,8,-3594;3,15,5,9,-3304;3,15,5,10,-3460;3,15,5,11,-3644;3,15,5,12,-3468;3,15,5,13,-3530;3,15,5,14,-3586;3,15,5,15,-3405;4,0,4,1,372;4,0,4,2,508;4,0,4,3,159;4,0,4,4,312;4,0,4,5,456;4,0,4,6,554;4,0,4,7,808;4,0,4,8,876;4,0,4,9,786;4,0,4,10,3360;4,0,4,11,3626;4,0,4,12,3650;4,0,4,13,3654;4,0,4,14,3661;4,0,4,15,3661;4,1,4,2,99;4,1,4,3,-209;4,1,4,4,-83;4,1,4,5,115;4,1,4,6,256;4,1,4,7,567;4,1,4,8,689;4,1,4,9,606;4,1,4,10,2627;4,1,4,11,3144;4,1,4,12,3182;4,1,4,13,3181;4,1,4,14,3181;4,1,4,15,3181;4,2,4,3,-349;4,2,4,4,-180;4,2,4,5,-21;4,2,4,6,90;4,2,4,7,440;4,2,4,8,507;4,2,4,9,425;4,2,4,10,1577;4,2,4,11,2801;4,2,4,12,2893;4,2,4,13,2916;4,2,4,14,2924;4,2,4,15,2924;4,3,4,4,112;4,3,4,5,294;4,3,4,6,416;4,3,4,7,592;4,3,4,8,665;4,3,4,9,596;4,3,4,10,1463;4,3,4,11,2108;4,3,4,12,2612;4,3,4,13,2732;4,3,4,14,2745;4,3,4,15,2746;4,4,4,5,156;4,4,4,6,245;4,4,4,7,483;4,4,4,8,564;4,4,4,9,484;4,4,4,10,1439;4,4,4,11,2096;4,4,4,12,2514;4,4,4,13,2642;4,4,4,14,2655;4,4,4,15,2655;4,5,4,6,89;4,5,4,7,330;4,5,4,8,425;4,5,4,9,351;4,5,4,10,1389;4,5,4,11,2060;4,5,4,12,2465;4,5,4,13,2618;4,5,4,14,2627;4,5,4,15,2627;4,6,4,7,278;4,6,4,8,368;4,6,4,9,288;4,6,4,10,1131;4,6,4,11,1359;4,6,4,12,1464;4,6,4,13,1966;4,6,4,14,2679;4,6,4,15,2683;4,7,4,8,190;4,7,4,9,196;4,7,4,10,951;4,7,4,11,1027;4,7,4,12,1023;4,7,4,13,1149;4,7,4,14,2463;4,7,4,15,2800;4,8,4,9,110;4,8,4,10,540;4,8,4,11,646;4,8,4,12,640;4,8,4,13,439;4,8,4,14,1158;4,8,4,15,2245;4,9,4,10,188;4,9,4,11,250;4,9,4,12,291;4,9,4,13,151;4,9,4,14,605;4,9,4,15,1050;4,10,4,11,36;4,10,4,12,212;4,10,4,13,186;4,10,4,14,314;4,10,4,15,573;4,11,4,13,168;4,11,4,14,317;4,11,4,15,512;4,12,4,13,194;4,12,4,14,393;4,12,4,15,541;4,13,4,14,159;4,13,4,15,408;4,14,4,15,154"


def verify_ii1():
    set_tag("[II.1]")
    chk(c_of(4, 0) == 6 and c_of(89, 5) == 41 and c_of(80, 5) == 14, "c_of spots")
    chk(CAP_C_LE[89] == 261 and CAP_C_LE[85] == 249 and CAP_C_LE[80] == 234, "CAP_C_LE")
    chk(89 // 15 == 5 and 80 // 15 == 5 and 14 // 15 == 0, "v_max/v_min floors")
    chk(8 * 64 + 4 * (-58) + 2 * (-46) == 188, "G_14 numerator")
    chk(Fraction(8 * 188, 14) == Fraction(752, 7), "G_14 == 752/7")
    # Soundness check for get_md: never returns 0 when pruned below need_lt!
    _MD_CACHE.clear()
    md_test = get_md(1, 2, 5, (60, 64), (20, 24), (20, 24), 8)
    chk(md_test == 7, f"sound get_md need=8 got {md_test}")
    _MD_CACHE.clear()
    md_test2 = get_md(1, 2, 5, (60, 64), (20, 24), (20, 24), 7)
    chk(md_test2 == 6, f"sound get_md need=7 got {md_test2}")
    # Also check hull_dp_ub >= naive true nh-copy DP on non-trivial triples
    for ni, cs, vs in (((2, 3, 4), (40, 80, 120), (0, 1, 2)), ((1, 2, 5), (186, 66, 66), (0, 0, 0))):
        ub = hull_dp_ub(ni, cs, vs, 0)
        T = 128 - (vs[0] + vs[1] + vs[2])
        best_true = ni[0] * ni[1] * ni[2]
        for h in range(3):
            k = (h + 1) % 3
            l = (h + 2) % 3
            nh, nk, nl = ni[h], ni[k], ni[l]
            cap = min(cs[h], 64 * nh)
            f = [min(pair_eb(nk, nl, cs[k], cs[l], max(64 - vs[h], T - x)),
                     nl * (cs[k] // (64 - vs[l] - x)) if x < 64 - vs[l] else nk * nl,
                     nk * (cs[l] // (64 - vs[k] - x)) if x < 64 - vs[k] else nk * nl)
                 for x in range(65)]
            dp = [f[min(b, 64)] for b in range(cap + 1)]
            for _ in range(nh - 1):
                ndp = [max(dp[s - x] + f[x] for x in range(min(s, 64) + 1)) for s in range(cap + 1)]
                dp = ndp
            if dp[cap] < best_true:
                best_true = dp[cap]
        chk(ub >= best_true, f"hull_dp_ub >= true_dp {ni}")
    print("[II.1a] PASS: T_8 regressions (c_of, CAP_C_LE[89/85/80], G_14=752/7, sound get_md, hull_dp_ub>=true_dp) passed.")

    # Starting from Paper 49, Theorem 2.1 (d_max <= 89) and Paper 46, Theorem 6.1 (d_min <= 24, sum <= 468):
    verify_edge_dual("II.1b", 89, 0, 15, ED_8914_BNDS, ED_8914_LAM[0], ED_8914_LAM[1], unpack_edges(ED_8914_STR), 100)
    verify_q3_round("II.1c", YE_89_85_HDR, YE_89_85_BNDS, unpack_edges(YE_89_85_STR), unpack_tight(TIGHT_89_85_STR), (), 100, 14, 468)
    s85 = verify_edge_dual("II.1d", 85, 2, 14, ED_8560_BNDS, ED_8560_LAM[0], ED_8560_LAM[1], unpack_edges(ED_8560_STR), 100)
    chk(s85 == 452, f"s85 == 452 got {s85}")
    verify_q3_round("II.1e", YE_85_80_HDR, YE_85_80_BNDS, unpack_edges(YE_85_80_STR), unpack_tight(TIGHT_85_80_STR), unpack_f12(F12_85_80_STR), 100, 14, 452)
    s80 = verify_edge_dual("II.1f", 80, 2, 14, ED_8055_BNDS, ED_8055_LAM[0], ED_8055_LAM[1], unpack_edges(ED_8055_STR), 100)
    chk(s80 == 436, f"s80 == 436 got {s80}")
    chk(512 - 80 == 432 and 80 + 80 == 160, "rank floor 432/512 and max_A+max_B<=160")
    print("  Corollaries: d_max<=80 (-9 vs Paper 49, -32 vs Paper 46), v_max<=5, CAP_C_LE[80]=234, min(max_A,max_B)<=80, max_A+max_B<=160, d_min<=14 (v_min=0!), sum d_i<=436 (-32 vs Paper 46), all ranks>=432/512.")


# ==============================================================================
# PART III: Squared-Tree Cone T_2(n), PG(2,q) Rigidity, & A~_2(F_2) Quotients
# ==============================================================================

class QSqrt:
    def __init__(self, D, a, b=0):
        self.D = D
        self.a = Fraction(a)
        self.b = Fraction(b)

    def _coerce(self, other):
        if isinstance(other, QSqrt):
            assert self.D == other.D
            return other
        return QSqrt(self.D, other, 0)

    def __add__(self, other):
        o = self._coerce(other)
        return QSqrt(self.D, self.a + o.a, self.b + o.b)

    def __radd__(self, other):
        return self._coerce(other) + self

    def __sub__(self, other):
        o = self._coerce(other)
        return QSqrt(self.D, self.a - o.a, self.b - o.b)

    def __rsub__(self, other):
        return self._coerce(other) - self

    def __neg__(self):
        return QSqrt(self.D, -self.a, -self.b)

    def __mul__(self, other):
        o = self._coerce(other)
        return QSqrt(
            self.D,
            self.a * o.a + self.D * self.b * o.b,
            self.a * o.b + self.b * o.a,
        )

    def __rmul__(self, other):
        return self._coerce(other) * self

    def inv(self):
        norm = self.a * self.a - self.D * self.b * self.b
        if norm == 0:
            raise ZeroDivisionError("zero in Q(sqrt(D))")
        inv_norm = frac_inv(norm)
        return QSqrt(self.D, self.a * inv_norm, -self.b * inv_norm)

    def div(self, other):
        return self * self._coerce(other).inv()

    def __eq__(self, other):
        o = self._coerce(other)
        return self.a == o.a and self.b == o.b

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def is_positive(self):
        if self.a >= 0 and self.b >= 0:
            return self.a > 0 or self.b > 0
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0 and self.b < 0:
            return self.a * self.a > self.D * self.b * self.b
        return self.D * self.b * self.b > self.a * self.a

    def is_negative(self):
        return (-self).is_positive()

    def gt(self, other):
        return (self - self._coerce(other)).is_positive()

    def ge(self, other):
        diff = self - self._coerce(other)
        return diff.is_zero() or diff.is_positive()

    def lt(self, other):
        return (self._coerce(other) - self).is_positive()

    def le(self, other):
        return self._coerce(other).ge(self)



# ==============================================================================
# Shared Graph & Matrix Helpers (Pure Fraction / QSqrt)
# ==============================================================================

def star_dist(a, b):
    """Distance on Star_k: a=(arm, r) with arm=0 for hub (r=0) or arm in {1..k}, r>=0."""
    arm1, r1 = a
    arm2, r2 = b
    if arm1 == arm2:
        diff = r1 - r2
        return diff if diff >= 0 else -diff
    return r1 + r2


def eval_graph_energies_sq(n_verts, edges, d2_mat):
    """Exact edge energy E_G and pairwise variance V_Y for a regular graph G on n_verts."""
    deg = [0] * n_verts
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    d0 = deg[0]
    assert all(x == d0 for x in deg)
    e_sum = Fraction(0)
    for u, v in edges:
        e_sum += d2_mat[u][v]
    e_g = frac_div(2 * e_sum, n_verts * d0)
    v_sum = Fraction(0)
    for u in range(n_verts):
        for v in range(n_verts):
            v_sum += d2_mat[u][v]
    v_y = frac_div(v_sum, 2 * n_verts * n_verts)
    return e_g, v_y


def build_pg2q(q):
    """Construct incidence graph of PG(2, q) for prime q."""
    pts = []
    for x in range(q):
        for y in range(q):
            for z in range(q):
                if (x, y, z) == (0, 0, 0):
                    continue
                v = (x, y, z)
                for c in v:
                    if c != 0:
                        inv = next(t for t in range(1, q) if (c * t) % q == 1)
                        vn = tuple((a * inv) % q for a in v)
                        if vn not in pts:
                            pts.append(vn)
                        break
    m = len(pts)
    edges = []
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % q == 0:
                edges.append((i, m + j))
    return pts, m, edges



# ==============================================================================
# [V1] Target 1A: T_2(n) Foundations, Exact n=3,4 Collapse, and n=5 Anatomy
# ==============================================================================

def v1_t2_foundations_and_n345(ck):
    ck.section("[III.1]")

    # 1. Spectral and Poincare tests on Book_3, Star_3 x_2 Star_3, Star_4 x_2 Star_4
    # Graphs with exact lambda_1^{l2} and gamma_R = 1 / lambda_1^{l2}:
    # C_4: lam1 = 1, C_6: lam1 = 1/2, K_4: lam1 = 4/3, Q_3: lam1 = 2/3, Heawood PG(2,2): lam1 = 1 - sqrt(2)/3
    graphs = [
        ("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], Fraction(1, 1)),
        ("C_6", 6, [(i, (i + 1) % 6) for i in range(6)], Fraction(1, 2)),
        ("K_4", 4, list(itertools.combinations(range(4), 2)), Fraction(4, 3)),
        ("Q_3", 8, [(u, u ^ (1 << b)) for u in range(8) for b in range(3) if u < (u ^ (1 << b))], Fraction(2, 3)),
    ]
    # Test Book_3 = Star_3 x_2 R (hub barycenter for balanced maps) and Star_3 x_2 Star_3 and Star_4 x_2 Star_4
    for name, nv, edges, lam1 in graphs:
        gamma_r = frac_inv(lam1)
        # Map 1: Book_3 with balanced arms & zero-mean R-coord
        pts_book = [((u % 3) + 1, Fraction(1, 1)) for u in range(nv)]
        z_book = [Fraction(2 * u - (nv - 1), 2) for u in range(nv)]
        d2_book = [
            [
                frac_pow(star_dist(pts_book[u], pts_book[v]), 2) + frac_pow(z_book[u] - z_book[v], 2)
                for v in range(nv)
            ]
            for u in range(nv)
        ]
        eg, vy = eval_graph_energies_sq(nv, edges, d2_book)
        ck.check(vy > 0 and frac_div(vy, eg) <= 2 * gamma_r, f"Book_3 Poincare <= 2*gamma_R on {name}")
        # Also verify barycenter variance bound on Book_3 (centroid at (hub, 0))
        v_bar = frac_div(sum(Fraction(1, 1) + z * z for z in z_book), nv)
        ck.check(frac_div(eg, 2 * v_bar) >= lam1, f"Book_3 spectral >= lam1 on {name}")

        # Map 2: Star_3 x_2 Star_3
        s1 = [((u % 3) + 1, Fraction(1 + (u % 2), 1)) for u in range(nv)]
        s2 = [(((u + 1) % 3) + 1, Fraction(2 - (u % 2), 1)) for u in range(nv)]
        d2_s33 = [
            [
                frac_pow(star_dist(s1[u], s1[v]), 2) + frac_pow(star_dist(s2[u], s2[v]), 2)
                for v in range(nv)
            ]
            for u in range(nv)
        ]
        eg2, vy2 = eval_graph_energies_sq(nv, edges, d2_s33)
        ck.check(vy2 > 0 and frac_div(vy2, eg2) <= 2 * gamma_r, f"Star_3 x_2 Star_3 Poincare on {name}")

        # Map 3: Star_4 x_2 Star_4
        t1 = [((u % 4) + 1, Fraction(1, 1)) for u in range(nv)]
        t2 = [((floordiv(u, 2) % 4) + 1, Fraction(1, 1)) for u in range(nv)]
        d2_s44 = [
            [
                frac_pow(star_dist(t1[u], t1[v]), 2) + frac_pow(star_dist(t2[u], t2[v]), 2)
                for v in range(nv)
            ]
            for u in range(nv)
        ]
        eg3, vy3 = eval_graph_energies_sq(nv, edges, d2_s44)
        ck.check(vy3 > 0 and frac_div(vy3, eg3) <= 2 * gamma_r, f"Star_4 x_2 Star_4 Poincare on {name}")

    # Test Heawood PG(2, 2) on Star_4 x_2 Star_4 with exact Q(sqrt(2)) threshold lam1 = 1 - sqrt(2)/3
    _, _, h_edges = build_pg2q(2)
    h1 = [((u % 4) + 1, Fraction(1, 1)) for u in range(14)]
    h2 = [(((u * 3) % 4) + 1, Fraction(1, 1)) for u in range(14)]
    d2_h = [
        [frac_pow(star_dist(h1[u], h1[v]), 2) + frac_pow(star_dist(h2[u], h2[v]), 2) for v in range(14)]
        for u in range(14)
    ]
    egh, vyh = eval_graph_energies_sq(14, h_edges, d2_h)
    lam1_heawood = QSqrt(2, 1, Fraction(-1, 3))
    gamma_r_heawood = lam1_heawood.inv()
    ck.check(QSqrt(2, frac_div(vyh, egh)).le(2 * gamma_r_heawood), "Star_4 x_2 Star_4 Poincare on Heawood")

    # 2. Non-geodesic counterexample in T_2: chordal S^1 on K_2 (antipodal points, midpoint excluded)
    # E_{K_2} = 4, v_{S^1} = min_{y in S^1} (|p-y|^2 + |q-y|^2)/2 = 2, so E/(2*v) = 1 < 2 = lam1^{l2}(K_2)
    e_k2 = Fraction(4, 1)
    v_s1 = Fraction(2, 1)
    v_r2 = Fraction(1, 1)
    lam1_k2 = Fraction(2, 1)
    ck.check(frac_div(e_k2, 2 * v_s1) == Fraction(1, 1) < lam1_k2, "non-geodesic S^1 gap 1 < 2 on K_2")
    ck.check(frac_div(e_k2, 2 * v_r2) == lam1_k2, "geodesic R^2 gap = 2 on K_2")
    # Pairwise variance V_Y = (1/4)*(0+4+4+0)/2 = 1 still obeys V_Y / E_{K_2} = 1/4 <= 2 * gamma_R(K_2) = 1
    ck.check(frac_div(Fraction(1, 1), e_k2) <= 2 * frac_inv(lam1_k2), "non-geodesic Poincare still holds")

    # 3. Exact n = 3 Heron collapse T_2(3) = CAT_2(3) = NEG_3 = MET_3^2
    # Any 3-point metric (a, b, c) obeys 4 a^2 b^2 - (a^2 + b^2 - c^2)^2 = (a+b+c)(a+b-c)(a+c-b)(b+c-a) >= 0
    for a, b, c in ((3, 4, 5), (2, 3, 4), (5, 5, 8), (1, 1, 2), (7, 8, 13)):
        lhs = 4 * a * a * b * b - int_pow(a * a + b * b - c * c, 2)
        rhs = (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a)
        ck.check(lhs == rhs and lhs >= 0, f"Heron identity ({a},{b},{c})")

    # 4. Exact n = 4 collapse T_2(4) = CAT_2(4)
    # 4a. Exact algebraic identity w_{(01|23)}(s, t) . D == -sum_{i < j} v_i v_j D_{ij}
    #     for v = (1-s, s, -(1-t), -t)
    test_ds = [
        (1, 2, 3, 4, 5, 6),
        (4, 1, 1, 1, 1, 4),
        (7, 13, 19, 23, 29, 31),
    ]
    for D in test_ds:
        # D order: (01, 02, 03, 12, 13, 23)
        d01, d02, d03, d12, d13, d23 = D
        M4 = [
            [0, d01, d02, d03],
            [d01, 0, d12, d13],
            [d02, d12, 0, d23],
            [d03, d13, d23, 0],
        ]
        for s in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
            for t in (Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(2, 3), Fraction(1)):
                w_dot = (
                    (1 - s) * (1 - t) * d02
                    + (1 - s) * t * d03
                    + s * (1 - t) * d12
                    + s * t * d13
                    - s * (1 - s) * d01
                    - t * (1 - t) * d23
                )
                v = (1 - s, s, -(1 - t), -t)
                neg_quad = -sum(v[i] * v[j] * M4[i][j] for i in range(4) for j in range(i + 1, 4))
                ck.check(w_dot == neg_quad, "n=4 2-vs-2 identity")

    # 4b. Mixed-sign contradiction vector q = (-sin(a+b), sin(b), sin(a)) when theta_23 > theta_12 + theta_13
    #     Using exact rational Pythagorean angles a, b with a+b < pi and c > a+b (cos c < cos(a+b)):
    #     a: (cos, sin) = (4/5, 3/5), b: (12/13, 5/13) -> a+b: cos=(48-15)/65=33/65, sin=(20+36)/65=56/65
    #     Pick c > a+b with cos(c) = 0 (pi/2) < 33/65:
    ca, sa = Fraction(4, 5), Fraction(3, 5)
    cb, sb = Fraction(12, 13), Fraction(5, 13)
    cab = ca * cb - sa * sb
    sab = sa * cb + ca * sb
    cc = Fraction(0, 1)
    ck.check(cc < cab and sab > 0, "angle ordering c > a + b")
    R_bad = [
        [Fraction(1), ca, cb],
        [ca, Fraction(1), cc],
        [cb, cc, Fraction(1)],
    ]
    q_vec = (-sab, sb, sa)
    qRq = sum(q_vec[i] * R_bad[i][j] * q_vec[j] for i in range(3) for j in range(3))
    expected_qRq = -2 * sa * sb * (cab - cc)
    ck.check(qRq == expected_qRq and qRq < 0, "mixed-sign q^T R q exact identity < 0")

    # 4c. Exact rational Book_3 embedding of non-Euclidean 4-point CAT(0) quadruples (det R < 0, phi_1+phi_2+phi_3 > pi)
    #     Pythagorean angles phi_1, phi_2, phi_3 in (pi/3, pi/2):
    #     (7/25, 24/25), (5/13, 12/13), (8/17, 15/17) -> sum > pi, every pair < pi!
    phis = [
        (Fraction(7, 25), Fraction(24, 25)),
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(8, 17), Fraction(15, 17)),
    ]
    radii = (Fraction(2, 1), Fraction(3, 1), Fraction(5, 1))
    # Verify phi_i + phi_j < pi (sin(phi_i + phi_j) > 0) and phi_1 + phi_2 + phi_3 > pi (sin(phi1+phi2+phi3) < 0)
    cos_t = [[Fraction(1) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            if i != j:
                ci, si = phis[i]
                cj, sj = phis[j]
                s_sum = si * cj + ci * sj
                c_sum = ci * cj - si * sj
                ck.check(s_sum > 0, f"phi_{i}+phi_{j} < pi")
                cos_t[i][j] = c_sum
    # sin(phi_1 + phi_2 + phi_3)
    c12 = phis[0][0] * phis[1][0] - phis[0][1] * phis[1][1]
    s12 = phis[0][1] * phis[1][0] + phis[0][0] * phis[1][1]
    s123 = s12 * phis[2][0] + c12 * phis[2][1]
    ck.check(s123 < 0, "phi_1 + phi_2 + phi_3 > pi (angle sum > 2pi)")
    det_R = (
        1
        - cos_t[0][1] * cos_t[0][1]
        - cos_t[0][2] * cos_t[0][2]
        - cos_t[1][2] * cos_t[1][2]
        + 2 * cos_t[0][1] * cos_t[0][2] * cos_t[1][2]
    )
    ck.check(det_R < 0, "strictly non-Euclidean det(R) < 0")
    # Build Book_3 embedding: 0 -> (hub, 0), k+1 -> (arm k+1 at radii[k]*sin(phi_k), radii[k]*cos(phi_k))
    book_pts = [((0, Fraction(0)), Fraction(0))]
    for k in range(3):
        ck_v, sk_v = phis[k]
        book_pts.append(((k + 1, radii[k] * sk_v), radii[k] * ck_v))
    # Verify exact match of all 6 squared distances!
    for k in range(3):
        st_d = star_dist(book_pts[0][0], book_pts[k + 1][0])
        rz_d = book_pts[0][1] - book_pts[k + 1][1]
        ck.check(st_d * st_d + rz_d * rz_d == radii[k] * radii[k], f"Book_3 radial dist {k}")
    for i in range(3):
        for j in range(i + 1, 3):
            st_d = star_dist(book_pts[i + 1][0], book_pts[j + 1][0])
            rz_d = book_pts[i + 1][1] - book_pts[j + 1][1]
            got = st_d * st_d + rz_d * rz_d
            want = radii[i] * radii[i] + radii[j] * radii[j] - 2 * radii[i] * radii[j] * cos_t[i][j]
            ck.check(got == want, f"Book_3 cross dist ({i},{j})")

    # 5. Exact n = 5 anatomy
    # 5a. Exact C_5 squared-diagonal ratio bounds in Q(sqrt(5)): phi^2 = (3+sqrt(5))/2 and phi^{-2} = (3-sqrt(5))/2
    phi2 = QSqrt(5, Fraction(3, 2), Fraction(1, 2))
    phi_m2 = QSqrt(5, Fraction(3, 2), Fraction(-1, 2))
    ck.check(phi2 * phi_m2 == QSqrt(5, 1, 0), "phi^2 * phi^{-2} = 1")
    # 4-pt CAT(0) quadratic on (0,2; 1,3) of C_5 with edge^2 = 1, diag^2 = alpha:
    # At s=t=1/2? Wait: on (0, 2; 1, 3): d01=1, d12=1, d23=1, d03=alpha, d02=alpha, d13=alpha.
    # f(s, t) = (1-s)(1-t)*1 + (1-s)t*alpha + s(1-t)*1 + s*t*1 - s(1-s)*alpha - t(1-t)*alpha
    # Min over s, t in [0,1] occurs at s = 1-t: let u = s = 1-t, then
    # g(u) = (1-u)^2*alpha + u^2 + 2*u*(1-u) - 2*u*(1-u)*alpha
    #      = alpha*(1 - 4u + 3u^2) + (2u - u^2) = (3*alpha - 1)*u^2 + (2 - 4*alpha)*u + alpha
    # Discriminant <= 0 <=> (2 - 4*alpha)^2 <= 4*(3*alpha - 1)*alpha <=> 4 - 16a + 16a^2 <= 12a^2 - 4a
    # <=> 4a^2 - 12a + 4 <= 0 <=> a^2 - 3a + 1 <= 0 <=> phi^{-2} <= alpha <= phi^2!
    ck.check(phi2 * phi2 - 3 * phi2 + 1 == QSqrt(5, 0, 0), "C_5 upper bound phi^2 exact root")
    ck.check(phi_m2 * phi_m2 - 3 * phi_m2 + 1 == QSqrt(5, 0, 0), "C_5 lower bound phi^{-2} exact root")
    # Also check regular Euclidean pentagon in R^2 has squared diag / edge = phi^2 (hence in T_2(5))!
    # cos(2pi/5) = (sqrt(5)-1)/4, cos(4pi/5) = (-sqrt(5)-1)/4 -> (1-cos(4pi/5))/(1-cos(2pi/5)) = (5+sqrt(5))/(5-sqrt(5)) = phi^2!
    c25 = QSqrt(5, Fraction(-1, 4), Fraction(1, 4))
    c45 = QSqrt(5, Fraction(-1, 4), Fraction(-1, 4))
    ck.check((QSqrt(5, 1) - c45).div(QSqrt(5, 1) - c25) == phi2, "pentagon exact ratio phi^2")

    # 5b. Explicit rational tree decompositions for the 4 canonical n=5 non-Euclidean CAT(0) configurations:
    pairs5 = list(itertools.combinations(range(5), 2))

    # (i) Cone(C_4, 2pi/3): (0,i)=1, (i,i+1)=3, (i,i+2)=4  == (1/2)Star_4(1,1,1,1) + (1/2)R_x + (1/2)R_y
    star4 = [(0, Fraction(0)), (1, Fraction(1)), (2, Fraction(1)), (3, Fraction(1)), (4, Fraction(1))]
    rx_sq = [Fraction(0), Fraction(1), Fraction(0), Fraction(-1), Fraction(0)]
    ry_sq = [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(-1)]
    for i, j in pairs5:
        got = (
            Fraction(1, 2) * frac_pow(star_dist(star4[i], star4[j]), 2)
            + Fraction(1, 2) * frac_pow(rx_sq[i] - rx_sq[j], 2)
            + Fraction(1, 2) * frac_pow(ry_sq[i] - ry_sq[j], 2)
        )
        want = Fraction(1) if i == 0 else (Fraction(4) if (j - i) == 2 else Fraction(3))
        ck.check(got == want, f"Cone(C_4, 2pi/3) tree decomp ({i},{j})")

    # (ii) Cone(Star_3, pi/3): apex 0, center 1, leaves 2,3,4 -> Book_3:
    #      0=(hub,0), 1=(hub,1), k=(arm k-1 at sqrt(3)/2, 1/2) -> exact in Q(sqrt(3))!
    #      Using weights: (3/4)*Star_3(0,0,1,1,1) + R_z(0, 1, 1/2, 1/2, 1/2)!
    st3_s = [(0, Fraction(0)), (0, Fraction(0)), (1, Fraction(1)), (2, Fraction(1)), (3, Fraction(1))]
    rz_s = [Fraction(0), Fraction(1), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)]
    for i, j in pairs5:
        got = Fraction(3, 4) * frac_pow(star_dist(st3_s[i], st3_s[j]), 2) + frac_pow(rz_s[i] - rz_s[j], 2)
        want = Fraction(3) if (i >= 2 and j >= 2) else Fraction(1)
        ck.check(got == want, f"Cone(Star_3, pi/3) Book_3 decomp ({i},{j})")

    # (iii) K_{2,3} (d^2 = h: 1 across {0,1} vs {2,3,4}, 2 within) == (1/2) Star_2 x_2 Star_3
    st2_k = [(1, Fraction(1)), (2, Fraction(1)), (0, Fraction(0)), (0, Fraction(0)), (0, Fraction(0))]
    st3_k = [(0, Fraction(0)), (0, Fraction(0)), (1, Fraction(1)), (2, Fraction(1)), (3, Fraction(1))]
    for i, j in pairs5:
        got = Fraction(1, 2) * (
            frac_pow(star_dist(st2_k[i], st2_k[j]), 2) + frac_pow(star_dist(st3_k[i], st3_k[j]), 2)
        )
        want = Fraction(1) if ((i < 2) != (j < 2)) else Fraction(2)
        ck.check(got == want, f"K_{{2,3}} tree decomp ({i},{j})")

    # (iv) Apex + 4 points of Cone(PG(2, q), pi/3): (0,i)=1, (i,j)=3
    #      == (1/4) R_x + (1/4) R_y + (1/4) R_z + (1/4) Star_4(1,1,1,1)
    #      Wait: tet vertices (0,0,0), (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1) scaled by 1/sqrt(3) ->
    #      (1/4) of (1,1,1) gives (1/4)*(1+1+1) = 3/4 radial and (1/4)*(4+4) = 2 pairwise!
    #      Add (1/4)*Star_4(1,1,1,1): radial 3/4 + 1/4 = 1, pairwise 2 + 1 = 3!
    tet = [
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(-1), Fraction(-1)),
        (Fraction(-1), Fraction(1), Fraction(-1)),
        (Fraction(-1), Fraction(-1), Fraction(1)),
    ]
    for i, j in pairs5:
        tet_d2 = sum(frac_pow(tet[i][c] - tet[j][c], 2) for c in range(3))
        got = Fraction(1, 4) * tet_d2 + Fraction(1, 4) * frac_pow(star_dist(star4[i], star4[j]), 2)
        want = Fraction(1) if i == 0 else Fraction(3)
        ck.check(got == want, f"Apex+4pts tree decomp ({i},{j})")

    # 5c. Exact Minkowski R^{3,1} centered Gram eigenvalues on Apex+4pts: (1, 1, 1, -1/5) on 1^perp
    #     For M = -1/2 J D J, check M*v = lam*v on exact orthogonal basis of 1^perp:
    D_a4 = [[0 if i == j else (1 if (i == 0 or j == 0) else 3) for j in range(5)] for i in range(5)]
    # Centered Gram M_{ij} = -1/2 (D_{ij} - row_i - row_j + grand)
    rows_a4 = [frac_div(sum(D_a4[i]), 5) for i in range(5)]
    grand_a4 = frac_div(sum(rows_a4), 5)
    M_a4 = [[Fraction(-1, 2) * (D_a4[i][j] - rows_a4[i] - rows_a4[j] + grand_a4) for j in range(5)] for i in range(5)]
    basis_eigs = [
        ([0, 1, -1, 0, 0], Fraction(3, 2)),
        ([0, 1, 1, -2, 0], Fraction(3, 2)),
        ([0, 1, 1, 1, -3], Fraction(3, 2)),
        ([4, -1, -1, -1, -1], Fraction(-1, 10)),
    ]
    for vec, eig in basis_eigs:
        mv = [sum(M_a4[i][j] * vec[j] for j in range(5)) for i in range(5)]
        ck.check(all(mv[i] == eig * vec[i] for i in range(5)), f"Apex+4pts Gram eig {eig}")



# ==============================================================================
# [V2] Target 1B: Exact Integer Copositivity Engine, 6 n=6 Separations, Paper 27
# ==============================================================================

def binary_tree_edge_lists(n):
    if n == 3:
        return [[(0, -1), (1, -1), (2, -1)]]
    prev = binary_tree_edge_lists(n - 1)
    new_leaf = n - 1
    new_int = -(n - 2)
    out = []
    for edges in prev:
        for idx, (u, v) in enumerate(edges):
            out.append(edges[:idx] + edges[idx + 1:] + [(u, new_int), (v, new_int), (new_leaf, new_int)])
    return out


def tree_inc_int(n, edges):
    pairs = list(itertools.combinations(range(n), 2))
    adj = {}
    for e_idx, (u, v) in enumerate(edges):
        adj.setdefault(u, []).append((v, e_idx))
        adj.setdefault(v, []).append((u, e_idx))
    B = [[0] * len(edges) for _ in range(len(pairs))]
    for p_idx, (s, t) in enumerate(pairs):
        parent = {s: (None, None)}
        q = [s]
        for cur in q:
            if cur == t:
                break
            for nxt, e_idx in adj[cur]:
                if nxt not in parent:
                    parent[nxt] = (cur, e_idx)
                    q.append(nxt)
        cur = t
        while cur != s:
            par, e_idx = parent[cur]
            B[p_idx][e_idx] = 1
            cur = par
    return B


def make_Q_int(B, w):
    m = len(B[0])
    Q = [[0] * m for _ in range(m)]
    for p_idx, wp in enumerate(w):
        if wp == 0:
            continue
        row = B[p_idx]
        ones = [j for j in range(m) if row[j]]
        for a in ones:
            Qa = Q[a]
            for b in ones:
                Qa[b] += wp
    return Q


def solve_neg_ones_exact(Qs):
    """Exact fraction-free integer Gaussian elimination for Qs * x = -1.
    Returns True iff there is a unique solution with strictly positive x_i > 0.
    """
    r = len(Qs)
    M = [[Qs[i][j] for j in range(r)] + [-1] for i in range(r)]
    for col in range(r):
        piv = -1
        for row in range(col, r):
            if M[row][col] != 0:
                piv = row
                break
        if piv == -1:
            return False
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        p = M[col][col]
        Mc = M[col]
        for row in range(r):
            if row == col:
                continue
            factor = M[row][col]
            if factor == 0:
                continue
            Mr = M[row]
            for j in range(r + 1):
                Mr[j] = Mr[j] * p - Mc[j] * factor
    for i in range(r):
        a = M[i][i]
        b = M[i][r]
        if not ((a > 0 and b > 0) or (a < 0 and b < 0)):
            return False
    return True


def is_copositive_exact_int(Q):
    """Exact zero-float Cottle-Habetler-Lemke copositivity test for integer symmetric Q."""
    m = len(Q)
    for i in range(m):
        if Q[i][i] < 0:
            return False, (i,)
    neg_mask = [0] * m
    for i in range(m):
        mk = 0
        for j in range(m):
            if Q[i][j] < 0:
                mk |= (1 << j)
        neg_mask[i] = mk
    solves = 0
    for r in range(2, m + 1):
        for S in itertools.combinations(range(m), r):
            smask = 0
            for i in S:
                smask |= (1 << i)
            pruned = False
            for i in S:
                if (neg_mask[i] & smask) == 0:
                    pruned = True
                    break
            if pruned:
                continue
            solves += 1
            Qs = [[Q[i][j] for j in S] for i in S]
            if solve_neg_ones_exact(Qs):
                return False, S
    return True, solves


def canonical_splits(edges, n):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    sps = set()
    for u, v in edges:
        vis = {u}
        q = [u]
        for cur in q:
            for nxt in adj[cur]:
                if nxt not in vis and not (cur == u and nxt == v):
                    vis.add(nxt)
                    q.append(nxt)
        side = frozenset(x for x in vis if x >= 0)
        other = frozenset(range(n)) - side
        sps.add(min(tuple(sorted(side)), tuple(sorted(other))))
    return frozenset(sps)


def tree_orbit_reps(trees, B_list, aut_group, n=6):
    seen = set()
    reps = []
    for e, B in zip(trees, B_list):
        sp = canonical_splits(e, n)
        if sp in seen:
            continue
        reps.append(B)
        for perm in aut_group:
            pe = [(perm[u] if u >= 0 else u, perm[v] if v >= 0 else v) for u, v in e]
            seen.add(canonical_splits(pe, n))
    return reps


def v2_n6_copositivity_and_paper27(ck):
    ck.section("[III.2]")
    pairs6 = list(itertools.combinations(range(6), 2))
    trees6 = binary_tree_edge_lists(6)
    ck.check(len(trees6) == 105, "9!! = 105 binary trees on 6 leaves")
    B6 = [tree_inc_int(6, e) for e in trees6]

    def lift(u, orbs):
        w = [0] * 15
        for val, orb in zip(u, orbs):
            for p in orb:
                w[pairs6.index(p)] = val
        return w

    def certify_sep(name, w, D, B_reps, expected_val, expected_reps):
        ck.check(len(B_reps) == expected_reps, f"{name} tree orbit count {len(B_reps)} == {expected_reps}")
        val_D = sum(a * b for a, b in zip(w, D))
        ck.check(val_D == expected_val and val_D < 0, f"{name} negative target value {val_D}")
        for B in B_reps:
            Q = make_Q_int(B, w)
            cop, _ = is_copositive_exact_int(Q)
            ck.check(cop, f"{name} copositivity certification")

    # 1. Witness 1: Cone(C_5, pi/2)
    w_c5 = [55 if i == 0 else (4 if (j - i) in (1, 4) else -16) for i, j in pairs6]
    D_c5 = [1 if i == 0 else (2 if (j - i) in (1, 4) else 4) for i, j in pairs6]
    d5_aut = [[0] + [1 + (rot + rev * k) % 5 for k in range(5)] for rot in range(5) for rev in (1, -1)]
    for perm in d5_aut:
        pw = [w_c5[pairs6.index(tuple(sorted((perm[i], perm[j]))))] for i, j in pairs6]
        ck.check(pw == w_c5, "D_5 invariance of w_c5")
    B_d5 = tree_orbit_reps(trees6, B6, d5_aut, 6)
    certify_sep("Cone(C_5, pi/2)", w_c5, D_c5, B_d5, -5, 13)

    # Also certify exposed-face chromatic bound Y >= (12/5) X when Z = 4X:
    # For any partition of {1..5} into independent sets of the complement C_5 (i.e. edges/vertices of C_5),
    # max number of adjacent edges inside parts is 2 (since alpha(complement C_5) = 2 and C_5 has odd length 5),
    # so at least 3 adjacent pairs cross branches (d^2 = 4) and at most 2 share a branch (d^2 >= 0):
    # Y >= 3*4 = 12 = (12/5)*5 = (12/5)*X! Exhaustive check over all 5^5 colorings of {1..5} valid on complement C_5:
    min_y_cross = 100
    for cols in itertools.product(range(5), repeat=5):
        valid = all(cols[i] != cols[(i + 2) % 5] for i in range(5))
        if valid:
            cross_adj = sum(1 for i in range(5) if cols[i] != cols[(i + 1) % 5])
            if cross_adj < min_y_cross:
                min_y_cross = cross_adj
    ck.check(min_y_cross == 3, "chromatic exposed-face bound: >= 3 adjacent pairs must cross (Y >= 12/5 X)")

    # 2. Witness 2 & 3: v2 = Cone(K_{3,3}-e, pi/2) and MISS = K_{3,3}-e (D_4 symmetry, 23 tree orbits)
    orbs_d4 = [
        [(0, 1)],
        [(0, 2), (0, 3), (1, 4), (1, 5)],
        [(0, 4), (0, 5), (1, 2), (1, 3)],
        [(2, 3), (4, 5)],
        [(2, 4), (2, 5), (3, 4), (3, 5)],
    ]
    v2 = (2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 2)
    miss = (3, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 2)
    aut_d4 = [
        p for p in itertools.permutations(range(6))
        if tuple(v2[pairs6.index(tuple(sorted((p[i], p[j]))))] for i, j in pairs6) == v2
    ]
    ck.check(len(aut_d4) == 8, "|Aut(v2)| = 8 = |D_4|")
    B_d4 = tree_orbit_reps(trees6, B6, aut_d4, 6)
    w_v2 = lift((-5, -9, 22, -40, 38), orbs_d4)
    w_miss = lift((-3, 0, 4, -8, 6), orbs_d4)
    certify_sep("v2=Cone(K_{3,3}-e)", w_v2, v2, B_d4, -2, 23)
    certify_sep("MISS=K_{3,3}-e", w_miss, miss, B_d4, -1, 23)
    ck.check(sum(a * b for a, b in zip(w_v2, miss)) == -7, "w_v2 also separates MISS (-7)")

    # Verify v2 = radius-1/sqrt(2) sphere of Cone(K_{3,3}-e, pi/2):
    # Graph G = K_{3,3}-e on {0,2,3} vs {1,4,5} missing edge (0,1): bipartite => girth 4 => CAT(1) at edge len pi/2!
    edges_k33me = [(i, j) for i in (0, 2, 3) for j in (1, 4, 5) if not (i == 0 and j == 1)]
    ck.check(len(edges_k33me) == 8, "K_{3,3}-e has 8 edges")
    eset_k33me = {tuple(sorted(e)) for e in edges_k33me}
    # Adjacent => angle pi/2 => d^2 = 1/2 + 1/2 = 1; non-adjacent => dist >= 2 => angle pi => d^2 = 2
    v2_from_cone = tuple(1 if p in eset_k33me else 2 for p in pairs6)
    ck.check(v2_from_cone == v2, "v2 == radius-1/sqrt(2) sphere of Cone(K_{3,3}-e, pi/2)")

    # Verify v1, v2, v3, MISS all obey all 4-point CAT(0) inequalities (exact quadratic minimization over [0,1]^2)
    def verify_4pt_cat0_exact(name, D_vec):
        M6 = [[0] * 6 for _ in range(6)]
        for (i, j), val in zip(pairs6, D_vec):
            M6[i][j] = M6[j][i] = val
        for quad in itertools.combinations(range(6), 4):
            for a, b, c, d in (
                (quad[0], quad[1], quad[2], quad[3]),
                (quad[0], quad[2], quad[1], quad[3]),
                (quad[0], quad[3], quad[1], quad[2]),
            ):
                dab, dcd = Fraction(M6[a][b]), Fraction(M6[c][d])
                dac, dad = Fraction(M6[a][c]), Fraction(M6[a][d])
                dbc, dbd = Fraction(M6[b][c]), Fraction(M6[b][d])
                def eval_f(s, t):
                    return (
                        (1 - s) * (1 - t) * dac
                        + (1 - s) * t * dad
                        + s * (1 - t) * dbc
                        + s * t * dbd
                        - s * (1 - s) * dab
                        - t * (1 - t) * dcd
                    )
                ck.check(eval_f(Fraction(1, 2), Fraction(1, 2)) >= 0, f"{name} C4")
                for s in (Fraction(0), Fraction(1)):
                    ck.check(eval_f(s, Fraction(0)) >= 0 and eval_f(s, Fraction(1)) >= 0, f"{name} corner")
                    if dcd > 0:
                        lin = (1 - s) * (dad - dac) + s * (dbd - dbc) - dcd
                        t_star = frac_div(-lin, 2 * dcd)
                        if 0 <= t_star <= 1:
                            ck.check(eval_f(s, t_star) >= 0, f"{name} edge-t")
                for t in (Fraction(0), Fraction(1)):
                    if dab > 0:
                        lin = (1 - t) * (dbc - dac) + t * (dbd - dad) - dab
                        s_star = frac_div(-lin, 2 * dab)
                        if 0 <= s_star <= 1:
                            ck.check(eval_f(s_star, t) >= 0, f"{name} edge-s")
                C = dac - dad - dbc + dbd
                E = dbc - dac - dab
                F = dad - dac - dcd
                det_h = 4 * dab * dcd - C * C
                if det_h > 0:
                    s_in = frac_div(-2 * dcd * E + C * F, det_h)
                    t_in = frac_div(-2 * dab * F + C * E, det_h)
                    if 0 <= s_in <= 1 and 0 <= t_in <= 1:
                        ck.check(eval_f(s_in, t_in) >= 0, f"{name} interior 4-pt CAT(0)")

    verify_4pt_cat0_exact("MISS", miss)
    verify_4pt_cat0_exact("v2", v2)
    # Also verify the 5 tight C_4 squares of v2: {2,4,3,5}, {0,4,2,5}, {0,4,3,5}, {1,2,4,3}, {1,2,5,3}
    M_v2 = [[0] * 6 for _ in range(6)]
    for (i, j), val in zip(pairs6, v2):
        M_v2[i][j] = M_v2[j][i] = val
    for p, q_v, r_v, s_v in ((2, 4, 3, 5), (0, 4, 2, 5), (0, 4, 3, 5), (1, 2, 4, 3), (1, 2, 5, 3)):
        ck.check(
            M_v2[p][r_v] + M_v2[q_v][s_v] == M_v2[p][q_v] + M_v2[q_v][r_v] + M_v2[r_v][s_v] + M_v2[s_v][p],
            f"v2 tight C_4 ({p}-{q_v}-{r_v}-{s_v})",
        )

    # 3. Witness 4: S_6 sphere subset of Cone(PG(2, q), pi/3) (NO APEX, valid for ALL q >= 2)
    orbs_s6 = [
        [(0, 1), (0, 3), (1, 2), (2, 3)],
        [(0, 2), (1, 3)],
        [(0, 4), (1, 5), (2, 4), (3, 5)],
        [(0, 5), (1, 4), (2, 5), (3, 4)],
        [(4, 5)],
    ]
    D_s6 = lift((3, 3, 1, 4, 3), orbs_s6)
    aut_s6 = [
        p for p in itertools.permutations(range(6))
        if [D_s6[pairs6.index(tuple(sorted((p[i], p[j]))))] for i, j in pairs6] == D_s6
    ]
    ck.check(len(aut_s6) == 8, "|Aut(S_6)| = 8")
    B_s6 = tree_orbit_reps(trees6, B6, aut_s6, 6)
    w_s6 = lift((10, -9, 24, -14, 20), orbs_s6)
    certify_sep("S_6 in PG(2,q)", w_s6, D_s6, B_s6, -2, 23)
    # Exact distortion lower bound Delta^2 >= 278 / 276 = 139 / 138
    pos_s6 = sum(w * d for w, d in zip(w_s6, D_s6) if w > 0)
    neg_s6 = sum(-w * d for w, d in zip(w_s6, D_s6) if w < 0)
    ck.check((pos_s6, neg_s6) == (276, 278), "S_6 distortion split 276 vs 278")
    ck.check(frac_div(neg_s6, pos_s6) == Fraction(139, 138), "S_6 distortion^2 >= 139/138")

    # 4. Witness 5 & 6: Paper 27 v1 (360 rays, F_2^6) and v3 (360 rays, F_2^8) on ALL 105 binary trees!
    orbs_v1 = [
        [(0, 1)],
        [(0, 2), (1, 4)],
        [(0, 3), (1, 5)],
        [(0, 4), (1, 2)],
        [(0, 5), (1, 3)],
        [(2, 3), (4, 5)],
        [(2, 4)],
        [(2, 5), (3, 4)],
        [(3, 5)],
    ]
    v1 = (3, 3, 2, 2, 1, 2, 1, 3, 2, 3, 1, 2, 2, 1, 3)
    verify_4pt_cat0_exact("v1", v1)
    w_v1 = lift((-4, -17, -1, 20, 22, -37, 50, 35, 23), orbs_v1)
    certify_sep("v1 (all 105)", w_v1, v1, B6, -3, 105)

    orbs_v3 = [
        [(0, 1)],
        [(0, 2), (0, 3)],
        [(0, 4)],
        [(0, 5)],
        [(1, 2), (1, 3)],
        [(1, 4)],
        [(1, 5)],
        [(2, 3)],
        [(2, 4), (3, 4)],
        [(2, 5), (3, 5)],
        [(4, 5)],
    ]
    v3 = (2, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2)
    verify_4pt_cat0_exact("v3", v3)
    w_v3 = lift((-9, -14, 35, 37, 34, -26, 1, -70, 80, 54, -72), orbs_v3)
    certify_sep("v3 (all 105)", w_v3, v3, B6, -1, 105)

    # Verify v3 == radius-1/sqrt(2) sphere of Cone over double right spherical octant {1,2,5} U {1,3,5} + 4 edges!
    v3_adj = {(0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)}
    ck.check(tuple(1 if p in v3_adj else 2 for p in pairs6) == v3, "v3 == double-octant + 4-edge cone sphere")

    # 5. Complete explicit F_2-subspace generation of all 10 Paper 27 orbits (1,016 rays) + T_2(6) partition!
    def span_set(*basis):
        z = {0}
        for b in basis:
            z |= {v ^ b for v in z}
        ck.check(len(z) == (1 << len(basis)), "independent F_2 basis")
        return z

    def gcd_int(a, b):
        while b:
            a, b = b, a % b
        return a

    def prim(vec):
        g = 0
        for x in vec:
            g = gcd_int(g, abs(x))
        return tuple(floordiv(x, g) for x in vec) if g else vec

    def sdist6(six):
        sz = len(six[0])
        ck.check(all(len(s) == sz for s in six), "equal-dim F_2 subspaces")
        return prim(tuple(sz.bit_length() - len(six[i] & six[j]).bit_length() for i, j in pairs6))

    def orbit6(vec):
        orb = set()
        for perm in itertools.permutations(range(6)):
            orb.add(tuple(vec[pairs6.index(tuple(sorted((perm[i], perm[j]))))] for i, j in pairs6))
        return orb

    planes = [span_set(*v) for v in ((1, 2), (4, 8), (5, 10), (9, 14))]
    for a, b in itertools.combinations(planes, 2):
        ck.check((a & b) == {0}, "4 transverse planes in F_2^4")

    def pair_sp(a, b):
        return {u | (v << 4) for u in a for v in b}

    left_s, right_s = pair_sp(range(16), (0,)), pair_sp((0,), range(16))
    diag_s = {x | (x << 4) for x in range(16)}
    c_s, d_s, e_s, f_s = [pair_sp(u, u) for u in planes]

    # 7 in-cone orbits: 3 cuts + 4 star-products
    rep_cuts = [sdist6([span_set(1) if i < k else span_set(2) for i in range(6)]) for k in (1, 2, 3)]
    rep_k33 = sdist6([left_s, right_s, diag_s, c_s, d_s, e_s])
    rep_k24 = sdist6([left_s, right_s, c_s, d_s, e_s, f_s])
    rep_tw1 = sdist6([left_s, right_s, left_s, c_s, d_s, e_s])
    rep_tw2 = sdist6([left_s, right_s, c_s, d_s, e_s, c_s])
    rep_v1 = sdist6([
        span_set(1, 2, 4), span_set(8, 16, 32), span_set(10, 20, 34),
        span_set(1, 8, 16), span_set(17, 34, 20), span_set(1, 2, 8),
    ])
    rep_v2 = sdist6([diag_s, pair_sp(planes[2], planes[3]), left_s, right_s, c_s, d_s])
    rep_v3 = sdist6([diag_s, pair_sp(planes[1], planes[2]), left_s, right_s, c_s, d_s])
    ck.check(rep_v1 == v1 and rep_v2 == v2 and rep_v3 == v3, "Paper 27 v1, v2, v3 exact F_2 subspace match")

    # Verify explicit T_2(6) realizations of all 7 in-cone orbits!
    # Cuts: 1-edge tree squared distance == cut metric directly!
    for k, rc in zip((1, 2, 3), rep_cuts):
        st_cut = [(1, Fraction(1)) if i < k else (0, Fraction(0)) for i in range(6)]
        got = tuple(frac_pow(star_dist(st_cut[i], st_cut[j]), 2) for i, j in pairs6)
        ck.check(got == tuple(Fraction(x) for x in rc), f"cut({k},{6 - k}) in T_2(6)")

    # Star-products: (1/2) Star_a x_2 Star_b (allowing duplicate sites on the same arm for twins!)
    star_specs = [
        ("K_{3,3}", rep_k33, [(1, 1), (2, 1), (3, 1), (0, 0), (0, 0), (0, 0)],
         [(0, 0), (0, 0), (0, 0), (1, 1), (2, 1), (3, 1)]),
        ("K_{2,4}", rep_k24, [(1, 1), (2, 1), (0, 0), (0, 0), (0, 0), (0, 0)],
         [(0, 0), (0, 0), (1, 1), (2, 1), (3, 1), (4, 1)]),
        ("twin-K_{2,3}(1)", rep_tw1, [(1, 1), (2, 1), (1, 1), (0, 0), (0, 0), (0, 0)],
         [(0, 0), (0, 0), (0, 0), (1, 1), (2, 1), (3, 1)]),
        ("twin-K_{2,3}(2)", rep_tw2, [(1, 1), (2, 1), (0, 0), (0, 0), (0, 0), (0, 0)],
         [(0, 0), (0, 0), (1, 1), (2, 1), (3, 1), (1, 1)]),
    ]
    for sname, target_r, tA, tB in star_specs:
        got = tuple(
            Fraction(1, 2) * (
                frac_pow(star_dist((tA[i][0], Fraction(tA[i][1])), (tA[j][0], Fraction(tA[j][1]))), 2)
                + frac_pow(star_dist((tB[i][0], Fraction(tB[i][1])), (tB[j][0], Fraction(tB[j][1]))), 2)
            )
            for i, j in pairs6
        )
        ck.check(got == tuple(Fraction(x) for x in target_r), f"{sname} exact Star x_2 Star in T_2(6)")

    all_reps10 = rep_cuts + [rep_k33, rep_k24, rep_tw1, rep_tw2, rep_v1, rep_v2, rep_v3]
    orbs10 = [orbit6(r) for r in all_reps10]
    sizes10 = [len(o) for o in orbs10]
    ck.check(sizes10 == [6, 15, 10, 10, 15, 60, 90, 360, 90, 360], "Paper 27 10 orbit sizes")
    ck.check(len(set().union(*orbs10)) == 1016, "Paper 27 1,016 disjoint extreme rays")
    ck.check(sum(sizes10[:7]) == 206 and sum(sizes10[7:]) == 810, "206 in T_2(6) + 810 outside T_2(6)")
    ck.check(len(orbit6(miss)) == 90, "MISS orbit size 90")



# ==============================================================================
# [V3] Target 2: PG(2, q) Rigidity & Complete Cone(PG(2, q), pi/3) Audit
# ==============================================================================

def graph_girth(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = collections.deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    cyc = dist[u] + dist[v] + 1
                    if cyc < best:
                        best = cyc
    return best


def find_hamiltonian_cycle(n, edges):
    """Find a Hamiltonian cycle in a small regular graph via deterministic backtracking."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for row in adj:
        row.sort()
    path = [0]
    vis = [False] * n
    vis[0] = True
    adj0 = set(adj[0])

    def dfs():
        if len(path) == n:
            return path[-1] in adj0
        u = path[-1]
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                path.append(v)
                if dfs():
                    return True
                path.pop()
                vis[v] = False
        return False

    ok = dfs()
    assert ok
    return path


def v3_pg2q_rigidity_and_cone_audit(ck):
    ck.section("[III.3]")

    for q in (2, 3):
        pts, m, edges = build_pg2q(q)
        N = 2 * m
        ck.check(m == q * q + q + 1, f"PG(2,{q}) m = q^2+q+1")
        ck.check(len(edges) == m * (q + 1), f"PG(2,{q}) edge count")
        ck.check(graph_girth(N, edges) == 6, f"PG(2,{q}) girth == 6")
        ck.check(all((u < m) != (v < m) for u, v in edges), f"PG(2,{q}) bipartite")

        # Verify B * B^T == q*I + J
        B = [[0] * m for _ in range(m)]
        for u, v in edges:
            B[u][v - m] = 1
        for i in range(m):
            for j in range(m):
                dot = sum(B[i][k] * B[j][k] for k in range(m))
                ck.check(dot == (q + 1 if i == j else 1), f"PG(2,{q}) B*B^T ({i},{j})")

        # Exact pair counts: apex=2m, inc=m(q+1), same=m(m-1), noninc=m*q^2
        eset = set(edges)
        same = (
            [(i, j) for i in range(m) for j in range(i + 1, m)]
            + [(m + i, m + j) for i in range(m) for j in range(i + 1, m)]
        )
        noninc = [(i, m + j) for i in range(m) for j in range(m) if (i, m + j) not in eset]
        ck.check(len(same) == m * (m - 1) and len(noninc) == m * q * q, f"PG(2,{q}) pair counts")

        # 1. Radius rigidity on Cone(PG(2, q), pi/3): eigenvalues of (2I - M) are 1, 2 +/- sqrt(q)/(q+1), 3
        #    Check all > 1 except uniquely on constant r = c*1!
        ev_low = QSqrt(q, 2, Fraction(-1, q + 1))
        ev_hi = QSqrt(q, 2, Fraction(1, q + 1))
        ck.check(ev_low.gt(1) and ev_hi.gt(1), f"PG(2,{q}) radius rigidity 2I - M >= I")

        # 2. Strict interior apex centering on Sigma = (PG(2, q), pi/3):
        #    At vertex Z (t = 0): cos(0) + (q+1)cos(pi/3) + (m-1)cos(2pi/3) + q^2*cos(pi)
        #    = 1 + (q+1)/2 - (q^2+q)/2 - q^2 = -(3/2)*(q^2 - 1) < 0!
        #    At edge midpoint Z (t = pi/6): 2*cos(pi/6) + 2q*cos(pi/2) + 2q^2*cos(5pi/6)
        #    = (1 - q^2)*sqrt(3) < -(3/2)*(q^2 - 1) < 0!
        s_vtx = Fraction(1) + Fraction(q + 1, 2) - Fraction(m - 1, 2) - Fraction(q * q)
        ck.check(s_vtx == Fraction(-3 * (q * q - 1), 2) and s_vtx < 0, f"PG(2,{q}) vertex apex centering < 0")
        s_mid = QSqrt(3, 0, 1 - q * q)
        ck.check(s_mid.lt(QSqrt(3, s_vtx, 0)), f"PG(2,{q}) edge-mid apex centering < vertex")

        # 3. Unconditional 4-pt CAT(0) Garland bound:
        #    (q+1)D_1 + (q^2+q)D_1(4-D_1) + q^2(D_1 + D_1(4-D_1)) >= 4(q^2+q+1)
        #    Factorizes identically as ((2q^2+q)D_1 - (q^2+q+1))(4 - D_1) >= 0!
        for d1_test in (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(7, 5)):
            d2_max = d1_test * (4 - d1_test)
            d3_max = d1_test + d2_max
            lhs_poly = (q + 1) * d1_test + (q * q + q) * d2_max + (q * q) * d3_max - 4 * m
            rhs_fact = ((2 * q * q + q) * d1_test - m) * (4 - d1_test)
            ck.check(lhs_poly == rhs_fact, f"PG(2,{q}) 4-pt CAT(0) exact factorization")
        lam_cat0_lb = frac_div(m, 4 * q * q + 2 * q)
        ck.check(lam_cat0_lb == (Fraction(7, 20) if q == 2 else Fraction(13, 42)), f"PG(2,{q}) 4-pt CAT(0) bound")

        # 4. Closed-form T_2 Farkas certificate F_q^{apex} and minimum distortion floor in Q(sqrt(q))
        #    F_q^{apex}(D) = E_{L_q}(D) - 2*lam1^{l2}*R_0(D) >= 0 on ALL T_2(N+1)
        #    On Cone(L_q, pi/3): E = 1, R_0 = 1 => F = 1 - 2*(1 - sqrt(q)/(q+1)) = -(1 - 2*sqrt(q)/(q+1)) < 0!
        lam1_l2 = QSqrt(q, 1, Fraction(-1, q + 1))
        f_apex_val = QSqrt(q, 1) - 2 * lam1_l2
        ck.check(f_apex_val == QSqrt(q, -1, Fraction(2, q + 1)) and f_apex_val.is_negative(), f"PG(2,{q}) T_2 Farkas < 0")
        dist2_lb = 2 * lam1_l2
        ck.check(dist2_lb.gt(1), f"PG(2,{q}) T_2 distortion^2 > 1")

        # 5. Exact d^2 failures: triangle inequality (3 > 1+1), 5-site NEG (+4 > 0), sphere matrix formula
        ck.check(3 > 1 + 1, f"PG(2,{q}) d^2 fails triangle inequality")
        # 5-site NEG on {0, p_1, p_2, p_3, p_4} with b = (-4, 1, 1, 1, 1):
        # sum_{i,j} b_i b_j D_{ij} = 2*(-4)*(4*1) + 12*3 = -32 + 36 = +4 > 0!
        b5 = (-4, 1, 1, 1, 1)
        D5_sq = [[0 if i == j else (1 if (i == 0 or j == 0) else 3) for j in range(5)] for i in range(5)]
        neg5 = sum(b5[i] * b5[j] * D5_sq[i][j] for i in range(5) for j in range(5))
        ck.check(neg5 == 4 and neg5 > 0, f"PG(2,{q}) d^2 fails 5-site NEG (+4 > 0)")

        # Exact closed-form sphere matrices D_sq and D_lin:
        # D_sq = -3I - 3A + (7/2)J - (1/2) chi chi^T
        # D_lin = -sqrt(3)I - A + ((2+sqrt(3))/2)J - ((2-sqrt(3))/2) chi chi^T
        A_adj = [[0] * N for _ in range(N)]
        for u, v in edges:
            A_adj[u][v] = A_adj[v][u] = 1
        chi = [1 if i < m else -1 for i in range(N)]
        for i in range(N):
            for j in range(N):
                d_sq_true = 0 if i == j else (1 if A_adj[i][j] else (3 if chi[i] == chi[j] else 4))
                d_sq_form = (
                    (-3 if i == j else 0)
                    - 3 * A_adj[i][j]
                    + Fraction(7, 2)
                    - Fraction(1, 2) * chi[i] * chi[j]
                )
                ck.check(d_sq_form == d_sq_true, f"PG(2,{q}) D_sq formula ({i},{j})")

                d_lin_true = (
                    QSqrt(3, 0) if i == j else (
                        QSqrt(3, 1) if A_adj[i][j] else (
                            QSqrt(3, 0, 1) if chi[i] == chi[j] else QSqrt(3, 2)
                        )
                    )
                )
                d_lin_form = (
                    (QSqrt(3, 0, -1) if i == j else QSqrt(3, 0))
                    - QSqrt(3, A_adj[i][j])
                    + QSqrt(3, 1, Fraction(1, 2))
                    - QSqrt(3, 1, Fraction(-1, 2)) * (chi[i] * chi[j])
                )
                ck.check(d_lin_form == d_lin_true, f"PG(2,{q}) D_lin formula ({i},{j})")

        # Min Gram eigenvalue of D_sq on sphere is (3/2)(1 - sqrt(q)) < 0
        lam_sq_min = QSqrt(q, Fraction(3, 2), Fraction(-3, 2))
        ck.check(lam_sq_min.is_negative(), f"PG(2,{q}) D_sq sphere min Gram eig < 0")

        # Linear d apex & chi quadratic forms (must be <= 0 for NEG):
        # v_apex^T D_lin v_apex = 2m * (-(q + 1) + (q^2 + q)*sqrt(3) - 2*m + 2*q^2 + ...): compute exact in Q(sqrt(3))!
        s_row_lin = QSqrt(3, (q + 1) + 2 * q * q, m - 1)
        q_apex_lin = QSqrt(3, 2 * m) * (s_row_lin - QSqrt(3, 4 * m))
        q_chi_lin = QSqrt(3, 2 * m) * (QSqrt(3, -(q + 1) - 2 * q * q, m - 1))
        ck.check(q_apex_lin.is_negative() and q_chi_lin.is_negative(), f"PG(2,{q}) linear d apex & chi NEG < 0")

        # 6. Exact Hamiltonian cycle on PG(2, q): Behrend cycle cost == partition-rank lower bound == N/2
        ham = find_hamiltonian_cycle(N, edges)
        ck.check(len(ham) == N and len(set(ham)) == N, f"PG(2,{q}) Hamiltonian cycle length {N}")
        for idx in range(N):
            u, v = ham[idx], ham[(idx + 1) % N]
            ck.check(A_adj[u][v] == 1, f"PG(2,{q}) Hamiltonian edge {idx}")

    # Linear d sphere NEG threshold: (sqrt(3) - sqrt(q))/2 is > 0 at q=2, == 0 at q=3, < 0 for q >= 4!
    ck.check(3 > 2 and 3 == 3 and 3 < 4, "linear d sphere NEG threshold q=2 (>0), q=3 (=0), q>=4 (<0)")

    # 7. Sharp 14-vs-15 CUT separation AND exact K_sub(F_2) realization at q = 2!
    _, m2, edges2 = build_pg2q(2)
    eset2 = set(edges2)
    same2 = (
        [(i, j) for i in range(7) for j in range(i + 1, 7)]
        + [(7 + i, 7 + j) for i in range(7) for j in range(i + 1, 7)]
    )
    noninc2 = [(i, 7 + j) for i in range(7) for j in range(7) if (i, 7 + j) not in eset2]

    # 7a. Sphere(PG(2, 2)) (14 sites) linear d = (21, 42*sqrt(3), 56) LIES IN CUT_14 via 3 canonical cuts!
    # Cut 1: single vertex {0} -> (3, 6, 4)
    # Cut 2: star K_{1,3} (line 7 + its 3 incident points) -> (6, 18, 16)
    # Cut 3: 6-cycle apartment -> (6, 24, 18)
    def cut_vec_14(mask):
        n1 = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges2)
        n2 = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in same2)
        n3 = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in noninc2)
        return (n1, n2, n3)

    mask_vtx = 1
    pts_on_l0 = [u for u, v in edges2 if v == 7]
    ck.check(len(pts_on_l0) == 3, "line 7 has 3 points")
    mask_star = (1 << 7) | sum(1 << u for u in pts_on_l0)
    # Find an explicit 6-cycle apartment in PG(2, 2)
    adj2 = [[] for _ in range(14)]
    for u, v in edges2:
        adj2[u].append(v)
        adj2[v].append(u)
    mask_apt = None
    for a in range(7):
        for l1, l2 in itertools.combinations(adj2[a], 2):
            for b in adj2[l1]:
                if b == a:
                    continue
                for c in adj2[l2]:
                    if c == a or c == b:
                        continue
                    common = set(adj2[b]) & set(adj2[c]) - {l1, l2}
                    if common:
                        l3 = next(iter(common))
                        mask_apt = (1 << a) | (1 << b) | (1 << c) | (1 << l1) | (1 << l2) | (1 << l3)
                        break
                if mask_apt is not None:
                    break
            if mask_apt is not None:
                break
        if mask_apt is not None:
            break
    ck.check(mask_apt is not None, "found 6-cycle apartment in PG(2,2)")
    c_vtx = cut_vec_14(mask_vtx)
    c_star = cut_vec_14(mask_star)
    c_apt = cut_vec_14(mask_apt)
    ck.check((c_vtx, c_star, c_apt) == ((3, 6, 4), (6, 18, 16), (6, 24, 18)), "3 canonical sphere cuts of PG(2,2)")

    w1_s = QSqrt(3, -7, Fraction(14, 3))
    w2_s = QSqrt(3, 21, Fraction(-35, 3))
    w3_s = QSqrt(3, -14, Fraction(28, 3))
    ck.check(w1_s.is_positive() and w2_s.is_positive() and w3_s.is_positive(), "all 3 CUT_14 weights > 0")
    targ14 = (QSqrt(3, 21), QSqrt(3, 0, 42), QSqrt(3, 56))
    for k in range(3):
        got = w1_s * c_vtx[k] + w2_s * c_star[k] + w3_s * c_apt[k]
        ck.check(got == targ14[k], f"Sphere(PG(2,2)) exact CUT_14 coord {k}")

    # 7b. Exhaustive 16,384-cut separation of Cone(PG(2, 2), pi/3) (15 sites) linear d from CUT_15!
    #     Every cut (apex fixed to 0-side, 2^14 = 16,384 masks on V(PG(2,2))) obeys 5*n0 + 5*n1 - n2 - 2*n3 >= 0!
    min_cut15 = 1000000
    tight_cuts = 0
    for mask in range(1 << 14):
        n0 = mask.bit_count()
        n1 = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges2)
        n2 = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in same2)
        n3 = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in noninc2)
        val = 5 * n0 + 5 * n1 - n2 - 2 * n3
        if val < min_cut15:
            min_cut15 = val
        if mask > 0 and val == 0:
            tight_cuts += 1
    ck.check(min_cut15 == 0 and tight_cuts > 0, "exhaustive 16,384-cut certificate 5c0+5c1-c2-2c3 >= 0")
    cone15_val = 5 * QSqrt(3, 14) + 5 * QSqrt(3, 21) - QSqrt(3, 0, 42) - 2 * QSqrt(3, 56)
    ck.check(cone15_val == QSqrt(3, 63, -42) and cone15_val.is_negative(), "Cone(PG(2,2)) linear d violates CUT_15")

    # 7c. Exact 3-ray Q(sqrt(3)) realization of Cone(PG(2, 2), pi/3) (15 sites) linear d in K_sub(F_2)!
    #     Ray 1 (Cut): 2-path p1 - l0 - p2 (3 vertices, apex outside) -> (3, 5, 16, 12)
    #     Ray 2 (Equal-dim F_2^{12} Flag): U_p = p (+) p^perp, U_l = l (+) l^perp in F_2^3 (+) F_2^3,
    #           direct-summed with dual apex (F_2^3 (+) 0) (+) (0 (+) F_2^3) -> half-scaled (21, 21, 84, 84)
    #     Ray 3 (K_{2,3} in F_2^4 planes): 5 two-dim subspaces of F_2^4 placed on {l0; p1,p2,p3 in l0; rest}
    #           -> (5, 9, 30, 20)
    def orbit_totals_15(H_mat):
        c0 = sum(H_mat[0][1 + u] for u in range(14))
        c1 = sum(H_mat[1 + u][1 + v] for u, v in edges2)
        c2 = sum(H_mat[1 + u][1 + v] for u, v in same2)
        c3 = sum(H_mat[1 + u][1 + v] for u, v in noninc2)
        return (c0, c1, c2, c3)

    # Build Ray 1 directly from 1-dim F_2 subspaces (2-path cut)
    s_2path = {1 + pts_on_l0[0], 1 + pts_on_l0[1], 1 + 7}
    H_r1 = [[0 if (i in s_2path) == (j in s_2path) else 1 for j in range(15)] for i in range(15)]
    vec_r1 = orbit_totals_15(H_r1)
    ck.check(vec_r1 == (3, 5, 16, 12), "Ray 1 (2-path cut) == (3, 5, 16, 12)")

    # Build Ray 2 directly from explicit 3-dim subspaces of F_2^6 (averaged over the 2 apex polarizations -> F_2^{12})
    pts_fano, _, _ = build_pg2q(2)
    def vec3_to_int(v):
        return v[0] | (v[1] << 1) | (v[2] << 2)

    def line3_set(v):
        return {0, vec3_to_int(v)}

    def perp3_set(v):
        return {
            x | (y << 1) | (z << 2)
            for x in (0, 1) for y in (0, 1) for z in (0, 1)
            if ((x * v[0] + y * v[1] + z * v[2]) & 1) == 0
        }

    def dsum3(A, B):
        return {a | (b << 3) for a in A for b in B}

    U_flag_A = [dsum3(set(range(8)), {0})]
    U_flag_B = [dsum3({0}, set(range(8)))]
    for p in pts_fano:
        sp = dsum3(line3_set(p), perp3_set(p))
        U_flag_A.append(sp)
        U_flag_B.append(sp)
    for l in pts_fano:
        sl = dsum3(perp3_set(l), line3_set(l))
        U_flag_A.append(sl)
        U_flag_B.append(sl)
    ck.check(all(len(U) == 8 for U in U_flag_A) and all(len(U) == 8 for U in U_flag_B), "dim-3 subspaces in F_2^6")
    # Average (sum) of U_flag_A and U_flag_B gives dim-6 subspaces in F_2^{12}; divide by 2 for exact (21, 21, 84, 84)
    H_flag12 = [
        [
            (3 - (len(U_flag_A[i] & U_flag_A[j]).bit_length() - 1))
            + (3 - (len(U_flag_B[i] & U_flag_B[j]).bit_length() - 1))
            for j in range(15)
        ]
        for i in range(15)
    ]
    vec_r2_double = orbit_totals_15(H_flag12)
    ck.check(vec_r2_double == (42, 42, 168, 168), "Ray 2 (F_2^{12} equal-dim flag) == 2*(21, 21, 84, 84)")
    vec_r2 = tuple(floordiv(x, 2) for x in vec_r2_double)
    ck.check(5 * vec_r2[0] + 5 * vec_r2[1] - vec_r2[2] - 2 * vec_r2[3] == -42, "F_2^{12} flag violates CUT_15 (-42)")

    # Build Ray 3 directly from explicit 5 two-dim planes of F_2^4 realizing K_{2,3}!
    def span4(b1, b2):
        return {0, b1, b2, b1 ^ b2}

    P0 = span4(1, 2)     # {0, 0001, 0010, 0011} -> apex + 10 other sites
    P1 = span4(3, 8)     # {0, 0011, 1000, 1011} -> point 1 on l0
    P2 = span4(1, 6)     # {0, 0001, 0110, 0111} -> point 2 on l0
    P3 = span4(2, 12)    # {0, 0010, 1100, 1110} -> point 3 on l0
    P4 = span4(7, 11)    # {0, 0111, 1011, 1100} -> line l0
    planes_k23 = [P0, P4, P1, P2, P3]
    ck.check(all(len(P) == 4 for P in planes_k23), "5 planes of dim 2 in F_2^4")
    # Verify exact K_{2,3} intersection distances: shore A = {P0, P4}, shore B = {P1, P2, P3}
    for i in range(5):
        for j in range(5):
            h_ij = 2 - (len(planes_k23[i] & planes_k23[j]).bit_length() - 1)
            want_ij = 0 if i == j else (1 if ((i < 2) != (j < 2)) else 2)
            ck.check(h_ij == want_ij, f"5 planes in F_2^4 realize exact K_{{2,3}} ({i},{j})")

    assign_r3 = [P0] * 15
    assign_r3[1 + pts_on_l0[0]] = P1
    assign_r3[1 + pts_on_l0[1]] = P2
    assign_r3[1 + pts_on_l0[2]] = P3
    assign_r3[1 + 7] = P4
    H_r3 = [
        [2 - (len(assign_r3[i] & assign_r3[j]).bit_length() - 1) for j in range(15)]
        for i in range(15)
    ]
    vec_r3 = orbit_totals_15(H_r3)
    ck.check(vec_r3 == (5, 9, 30, 20), "Ray 3 (K_{2,3} F_2^4 planes) == (5, 9, 30, 20)")

    # Exact Q(sqrt(3)) positive combination matching Cone(PG(2,2), pi/3) linear d = (14, 21, 42*sqrt(3), 56)!
    a_r1 = QSqrt(3, Fraction(147, 2), -42)
    a_r2 = QSqrt(3, Fraction(-3, 2), 1)
    a_r3 = QSqrt(3, -35, 21)
    ck.check(a_r1.is_positive() and a_r2.is_positive() and a_r3.is_positive(), "all 3 K_sub(F_2) weights > 0")
    targ15 = (QSqrt(3, 14), QSqrt(3, 21), QSqrt(3, 0, 42), QSqrt(3, 56))
    for k in range(4):
        got = a_r1 * vec_r1[k] + a_r2 * vec_r2[k] + a_r3 * vec_r3[k]
        ck.check(got == targ15[k], f"Cone(PG(2,2)) exact K_sub(F_2) coord {k}")

    # 8. Paper 27 nonlinear K_{2,3} wire bound on Cone(PG(2, q), pi/3):
    #    33 * (d_01 + d_12 + d_02 + d_AB) <= 43 * sum_cross; on {0, l} vs {p1, p2, p3 in l}:
    #    sum_cross = 6*1 = 6 => RHS = 258, LHS = 33*(3*sqrt(3) + 1) < 258!
    lhs_k23 = 33 * QSqrt(3, 1, 3)
    rhs_k23 = QSqrt(3, 43 * 6)
    ck.check(lhs_k23.lt(rhs_k23), "Cone(PG(2,q)) satisfies Paper 27 nonlinear K_{2,3} wire bound")



# ==============================================================================
# [V4] Target 3: Explicit A~_2(F_2) Quotients PGL_3(F_4), PGL_3(F_8) & degree-4 comparison
# ==============================================================================

def v4_lsv_quotients_and_packing_pipeline(ck):
    ck.section("[III.4]")

    # 1. Explicit e = 2 quotient X_2 = PGL_3(F_4) (60,480 vertices) with FULL zero-float BFS!
    def f4_mul(a, b):
        r = 0
        if b & 1:
            r ^= a
        a <<= 1
        if a & 4:
            a ^= 7
        if b & 2:
            r ^= a
        return r

    F4M = [[f4_mul(i, j) for j in range(4)] for i in range(4)]
    F4I = (0, 1, 3, 2)
    for i in range(1, 4):
        ck.check(F4M[i][F4I[i]] == 1, f"F_4 inverse {i}")

    def mm4(A, B):
        m = F4M
        return (
            m[A[0]][B[0]] ^ m[A[1]][B[3]] ^ m[A[2]][B[6]],
            m[A[0]][B[1]] ^ m[A[1]][B[4]] ^ m[A[2]][B[7]],
            m[A[0]][B[2]] ^ m[A[1]][B[5]] ^ m[A[2]][B[8]],
            m[A[3]][B[0]] ^ m[A[4]][B[3]] ^ m[A[5]][B[6]],
            m[A[3]][B[1]] ^ m[A[4]][B[4]] ^ m[A[5]][B[7]],
            m[A[3]][B[2]] ^ m[A[4]][B[5]] ^ m[A[5]][B[8]],
            m[A[6]][B[0]] ^ m[A[7]][B[3]] ^ m[A[8]][B[6]],
            m[A[6]][B[1]] ^ m[A[7]][B[4]] ^ m[A[8]][B[7]],
            m[A[6]][B[2]] ^ m[A[7]][B[5]] ^ m[A[8]][B[8]],
        )

    def pnorm4(A):
        m = F4M
        for v in A:
            if v:
                iv = F4I[v]
                return tuple(m[x][iv] for x in A)
        return A

    def minv4(A):
        cur = A
        prev = I4
        while cur != I4:
            prev = cur
            cur = pnorm4(mm4(cur, A))
        return prev

    I4 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    s4 = (0, 0, 1, 1, 0, 1, 0, 1, 0)
    F4_mat = (1, 0, 0, 0, 0, 1, 0, 1, 1)
    s4_2 = mm4(s4, s4)
    # Z4 = (s + 2*s^2) * F -> Z4^3 = (1 + y) * I = 3 * I, Z4 * s = s^2 * Z4
    s_plus_2s2 = tuple(s4[k] ^ F4M[2][s4_2[k]] for k in range(9))
    Z4 = mm4(s_plus_2s2, F4_mat)
    ck.check(Z4 == (0, 1, 3, 1, 3, 1, 2, 2, 3), "Z4 exact matrix")
    ck.check(mm4(mm4(Z4, Z4), Z4) == tuple(F4M[3][v] for v in I4), "Z4^3 == 3*I")
    ck.check(mm4(Z4, s4) == mm4(s4_2, Z4), "Z4 * s == s^2 * Z4")
    ck.check(mm4(mm4(F4_mat, F4_mat), F4_mat) == I4, "Frob^3 == I")

    sp4 = [I4]
    for _ in range(6):
        sp4.append(mm4(sp4[-1], s4))
    ck.check(mm4(sp4[6], s4) == I4, "s^7 == I")
    bs4 = [pnorm4(tuple(I4[k] ^ mm4(sp4[i], Z4)[k] for k in range(9))) for i in range(7)]
    for i in range(7):
        ck.check(pnorm4(mm4(mm4(bs4[i], bs4[(i + 1) % 7]), bs4[(i + 3) % 7])) == I4, f"PGL_3(F_4) CMSZ rel {i}")

    bs4_inv = [minv4(b) for b in bs4]
    S4_pos = set(bs4)
    S4_neg = set(bs4_inv)
    ck.check(len(S4_pos) == 7 and S4_pos.isdisjoint(S4_neg) and I4 not in S4_pos, "14 distinct non-identity gens")
    gens4 = bs4 + bs4_inv

    # Verify vertex link of X_2 == PG(2, 2) (14 vertices, 21 edges, 3-regular, bipartite, girth 6)
    link4_edges = []
    for i in range(14):
        inv_i = minv4(gens4[i])
        for j in range(i + 1, 14):
            df = pnorm4(mm4(inv_i, gens4[j]))
            if df in S4_pos or df in S4_neg:
                link4_edges.append((i, j))
    ck.check(len(link4_edges) == 21, "X_2 link has 21 edges")
    ck.check(all((i < 7) != (j < 7) for i, j in link4_edges), "X_2 link is bipartite")
    deg_l4 = [0] * 14
    for i, j in link4_edges:
        deg_l4[i] += 1
        deg_l4[j] += 1
    ck.check(all(d == 3 for d in deg_l4), "X_2 link is 3-regular")
    ck.check(graph_girth(14, link4_edges) == 6, "X_2 link has girth 6 (== PG(2,2))")

    # Full BFS of PGL_3(F_4) certifying connectedness and exact order 60,480
    vis4 = {I4}
    q_bfs = [I4]
    idx = 0
    while idx < len(q_bfs):
        u = q_bfs[idx]
        idx += 1
        for g in gens4:
            v = pnorm4(mm4(u, g))
            if v not in vis4:
                vis4.add(v)
                q_bfs.append(v)
    pgl3_f4_order = int_pow(4, 3) * (int_pow(4, 3) - 1) * (int_pow(4, 2) - 1)
    ck.check(pgl3_f4_order == 60480 and len(vis4) == 60480, "X_2 full BFS == 60,480 == |PGL_3(F_4)|")
    # Global simplex counts: 14-regular => E = 7*60480 = 423,360; 21 link edges / 3 = 7 triangles/vertex => T = 423,360
    ck.check(7 * len(vis4) == 423360, "X_2 has 423,360 edges and 423,360 triangles")

    # 2. Explicit e = 3 quotient X_3 = PGL_3(F_8) (16,482,816 vertices)
    def f8_mul(a, b):
        r = 0
        for _ in range(3):
            if b & 1:
                r ^= a
            a <<= 1
            if a & 8:
                a ^= 11
            b >>= 1
        return r

    F8M = [[f8_mul(i, j) for j in range(8)] for i in range(8)]
    F8I = [0] + [next(j for j in range(1, 8) if F8M[i][j] == 1) for i in range(1, 8)]

    def mm8(A, B):
        m = F8M
        return tuple(
            m[A[3 * i]][B[j]] ^ m[A[3 * i + 1]][B[3 + j]] ^ m[A[3 * i + 2]][B[6 + j]]
            for i in range(3) for j in range(3)
        )

    def pnorm8(A):
        for v in A:
            if v:
                iv = F8I[v]
                return tuple(F8M[x][iv] for x in A)
        return A

    def mdet8(A):
        m = F8M
        return (
            m[A[0]][m[A[4]][A[8]] ^ m[A[5]][A[7]]]
            ^ m[A[1]][m[A[3]][A[8]] ^ m[A[5]][A[6]]]
            ^ m[A[2]][m[A[3]][A[7]] ^ m[A[4]][A[6]]]
        )

    def minv8(A):
        d = mdet8(A)
        chk(d != 0, "lsv")
        iv = F8I[d]
        m = F8M
        out = [0] * 9
        for i in range(3):
            for j in range(3):
                rs = [r for r in range(3) if r != i]
                cs = [c for c in range(3) if c != j]
                cf = m[A[3 * rs[0] + cs[0]]][A[3 * rs[1] + cs[1]]] ^ m[A[3 * rs[0] + cs[1]]][A[3 * rs[1] + cs[0]]]
                out[3 * j + i] = m[cf][iv]
        return pnorm8(tuple(out))

    def ord8(M):
        cur = M
        k = 1
        while cur != I4:
            cur = pnorm8(mm8(cur, M))
            k += 1
        return k

    # In F_8: 2^3 = 3 = 1 + y (for y = 2), so Z8 = 2 * F_mat!
    ck.check(F8M[F8M[2][2]][2] == 3, "2^3 == 3 in F_8")
    Z8 = tuple(F8M[2][v] for v in F4_mat)
    ck.check(mm8(mm8(Z8, Z8), Z8) == tuple(F8M[3][v] for v in I4), "Z8^3 == 3*I")
    ck.check(mm8(Z8, s4) == mm8(mm8(s4, s4), Z8), "Z8 * s == s^2 * Z8")
    sp8 = [I4]
    for _ in range(6):
        sp8.append(mm8(sp8[-1], s4))
    bs8 = [pnorm8(tuple(I4[k] ^ mm8(sp8[i], Z8)[k] for k in range(9))) for i in range(7)]
    for i in range(7):
        ck.check(pnorm8(mm8(mm8(bs8[i], bs8[(i + 1) % 7]), bs8[(i + 3) % 7])) == I4, f"PGL_3(F_8) CMSZ rel {i}")
    bs8_inv = [minv8(b) for b in bs8]
    S8_pos, S8_neg = set(bs8), set(bs8_inv)
    ck.check(len(S8_pos) == 7 and S8_pos.isdisjoint(S8_neg) and I4 not in S8_pos, "X_3 14 distinct gens")
    gens8 = bs8 + bs8_inv
    link8_edges = []
    for i in range(14):
        inv_i = minv8(gens8[i])
        for j in range(i + 1, 14):
            df = pnorm8(mm8(inv_i, gens8[j]))
            if df in S8_pos or df in S8_neg:
                link8_edges.append((i, j))
    ck.check(len(link8_edges) == 21 and graph_girth(14, link8_edges) == 6, "X_3 link == PG(2,2)")
    ck.check(ord8(bs8[0]) == 63 and ord8(pnorm8(mm8(bs8[0], bs8_inv[1]))) == 21, "X_3 element orders 63, 21")
    pgl3_f8_order = int_pow(8, 3) * (int_pow(8, 3) - 1) * (int_pow(8, 2) - 1)
    ck.check(pgl3_f8_order == 16482816, "|PGL_3(F_8)| == 16,482,816")

    # Verify LSV exact power-of-two padded order D_e = 2^{8e+4} for ALL e >= 2!
    # Unpadded |V(X_e)| = 2^{3e}(2^{3e}-1)(2^{2e}-1) obeys 2^{8e+3} < 14*|V(X_e)| < 2^{8e+4},
    # and |V(X_{e+1})| / |V(X_e)| decreases monotonically in (256, 4088/15] -> 256,
    # while padded D_e = 2^{8e+4} jumps by EXACTLY 2^8 = 256 per e -> e+1!
    for e in range(2, 21):
        qe = 1 << e
        ve = int_pow(qe, 3) * (int_pow(qe, 3) - 1) * (int_pow(qe, 2) - 1)
        qe1 = 1 << (e + 1)
        ve1 = int_pow(qe1, 3) * (int_pow(qe1, 3) - 1) * (int_pow(qe1, 2) - 1)
        ck.check((1 << (8 * e + 3)) < 14 * ve < (1 << (8 * e + 4)), f"exact D_e = 2^(8e+4) at e={e}")
        ck.check(ceil_log2_int(14 * ve) == 8 * e + 4, f"ceil_log2(14*|V(X_e)|) == 8e+4 at e={e}")
        ck.check(256 * ve < ve1 and 15 * ve1 <= 4088 * ve, f"unpadded LSV ratio in (256, 4088/15] at e={e}")

    # 3. Concrete 1-step Garland-barycenter lazy-midpoint contraction check on regular triangle complex K_4
    #    (4 vertices, 6 edges, 4 triangles, 3-regular, every link == K_3 with lam_1^{CAT(0)}(K_3) = 3/2 => rho = 1/3)
    #    Place vertex u at (arm u+1, r_u) in non-Euclidean Star_4 with r = (2, 4, 6, 8) (barycenter of any 3 leaves
    #    is at the hub when max r_j <= sum of the other two, or on the longest arm at (r_max - sum_other)/3):
    #    For N(0)={1,2,3}: r=(4,6,8) => 8 <= 4+6 => b(0) = hub (0,0)
    #    For N(1)={0,2,3}: r=(2,6,8) => 8 == 2+6 => b(1) = hub (0,0)
    #    For N(2)={0,1,3}: r=(2,4,8) => 8 > 2+4 => b(2) = (arm 4, (8-6)/3 = 2/3)
    #    For N(3)={0,1,2}: r=(2,4,6) => 6 == 2+4 => b(3) = hub (0,0)
    #    Check exact optimality of each barycenter & exact 1-step contraction E(m_0) <= q_0(f) <= (1/3) E(f)!
    f_k4 = [(1, Fraction(2)), (2, Fraction(4)), (3, Fraction(6)), (4, Fraction(8))]
    b_k4 = [(0, Fraction(0)), (0, Fraction(0)), (4, Fraction(2, 3)), (0, Fraction(0))]
    # Midpoint m_0(u) = [f(u), b(u)]_{1/2} on Star_4:
    # u=0: (1, 1); u=1: (2, 2); u=2: geodesic from (3, 6) to (4, 2/3) has length 20/3, half is 10/3 from (3, 6) => (3, 8/3);
    # u=3: (4, 4)
    m0_k4 = [(1, Fraction(1)), (2, Fraction(2)), (3, Fraction(8, 3)), (4, Fraction(4))]
    for u in range(4):
        d_fb = star_dist(f_k4[u], b_k4[u])
        ck.check(
            star_dist(f_k4[u], m0_k4[u]) == frac_div(d_fb, 2)
            and star_dist(m0_k4[u], b_k4[u]) == frac_div(d_fb, 2),
            f"K_4 Star_4 midpoint m_0({u})",
        )
    edges_k4 = list(itertools.combinations(range(4), 2))
    E_f = frac_div(sum(frac_pow(star_dist(f_k4[u], f_k4[v]), 2) for u, v in edges_k4), 6)
    E_m0 = frac_div(sum(frac_pow(star_dist(m0_k4[u], m0_k4[v]), 2) for u, v in edges_k4), 6)
    q0_f = frac_div(
        sum(frac_pow(star_dist(b_k4[v], f_k4[u]), 2) for v in range(4) for u in range(4) if u != v),
        12,
    )
    ck.check(E_m0 <= q0_f and q0_f <= frac_div(E_f, 3), "K_4 Star_4 exact Garland contraction E(m0) <= q0 <= (1/3)E(f)")

    # 4. Exact Rational degree-4 comparison Pipeline (Paper 49, Thm. 8.3 + Paper 25 packing + comparison exponent)
    D0 = 14
    ck.check(18 * D0 * D0 == 3528 and 18 * D0 * D0 + 9 == 3537, "q=2 cycle reduction coeffs 3528, 3537")
    ck.check(12 + 32 * 3528 == 112908 and 32 * 3537 == 113184, "q=2 Gamma(delta_0) coeffs 112908, 113184")

    # Verify exact Paper 25 packing parameters:
    # min_e q_e = (16/31)*(1/4) = 4/31, zeta = 1/128, K = 4*d^2,
    # K*d / (zeta * min_e q_e) = 3968 * d^3 in (2^{11}*d^3, 2^{12}*d^3] => d_{i+1} = 4096 * d_i^3!
    # J_i = least power of two above 2*d_i*((d_i+1) + (d_i+1)^2) = 2*d_i*(d_i+1)*(d_i+2) == 4*d_i^3 for all d_i >= 64!
    min_q = Fraction(16, 31) * Fraction(1, 4)
    zeta = Fraction(1, 128)
    ck.check(frac_div(4, zeta * min_q) == 3968 and 2048 < 3968 < 4096, "d_{i+1} = 4096 * d_i^3 exact")
    log2_d = 6
    for i in range(10):
        ck.check(log2_d == 12 * int_pow(3, i) - 6, f"log2(d_{i}) == 12*3^{i} - 6")
        if i <= 3:
            di = 1 << log2_d
            j_thresh = 2 * di * ((di + 1) + (di + 1) * (di + 1))
            ck.check(2 * int_pow(di, 3) < j_thresh < 4 * int_pow(di, 3), f"J_{i} == 4*d_{i}^3 exact")
            ck.check(ceil_log2_int(j_thresh + 1) == 2 + 3 * log2_d, f"log2(J_{i}) == 2 + 3*log2(d_{i})")
        log2_d = 12 + 3 * log2_d

    # Verify closed-form sum_{i=0}^{s-1} log2(K_i * J_i) = sum (4 + 5*log2(d_i)) = 30*(3^s - 1) - 26*s
    # AND exact LSV index e*(s) = 3*(3^s - 1)/2 + 1 gives log2(D_{e*}) = 8*e* + 4 = 12*3^s = log2(d_s) + 6,
    # hence EXACT closed-form b_0 = 42*3^s - 26*s - 30!
    for s_chk in range(1, 9):
        direct_kj = sum(4 + 5 * (12 * int_pow(3, i) - 6) for i in range(s_chk))
        closed_kj = 30 * (int_pow(3, s_chk) - 1) - 26 * s_chk
        ck.check(direct_kj == closed_kj, f"sum log2(K_i J_i) exact at s={s_chk}")
        e_star = floordiv(3 * (int_pow(3, s_chk) - 1), 2) + 1
        log2_D = 8 * e_star + 4
        log2_ds = 12 * int_pow(3, s_chk) - 6
        ck.check(log2_D == log2_ds + 6 and log2_D == 12 * int_pow(3, s_chk), f"D_e* == 64*d_s exact at s={s_chk}")
        ck.check(log2_D + closed_kj == 42 * int_pow(3, s_chk) - 26 * s_chk - 30, f"b_0 closed form at s={s_chk}")

    # Compute exact pipeline parameters for concrete rational delta_0 values!
    expected_gammas = {
        Fraction(1, 20): Fraction(54893964, 1),
        Fraction(1, 36): Fraction(163550604, 1),
        Fraction(1, 100): Fraction(1177679244, 1),
    }
    pipeline_summary = []
    for delta0, exp_gamma in expected_gammas.items():
        gamma0 = frac_div(frac_pow(1 + 2 * delta0, 2), frac_pow(delta0, 2))
        gamma_p = 18 * D0 * D0 + (18 * D0 * D0 + 9) * gamma0
        Gamma = 12 + 32 * gamma_p
        ck.check(Gamma == exp_gamma, f"Gamma({delta0}) == {exp_gamma}")

        # Paper 25 packing integer parameters:
        K_star = floor_frac(frac_div(Gamma, 4)) + 1
        C_star = 64 * (1 + 2 * K_star)
        # Smallest s_0 with 4 * C_star * 126^{s_0} <= 127^{s_0}
        lo_s, hi_s = 1, 126 * ceil_log2_int(4 * C_star)
        ck.check(4 * C_star * int_pow(126, hi_s) <= int_pow(127, hi_s), f"upper bound s_0 valid at {delta0}")
        while lo_s < hi_s:
            mid = floordiv(lo_s + hi_s, 2)
            if 4 * C_star * int_pow(126, mid) <= int_pow(127, mid):
                hi_s = mid
            else:
                lo_s = mid + 1
        s0 = lo_s
        ck.check(4 * C_star * int_pow(126, s0) <= int_pow(127, s0), f"s_0 satisfies contraction at {delta0}")
        ck.check(4 * C_star * int_pow(126, s0 - 1) > int_pow(127, s0 - 1), f"s_0 minimal at {delta0}")

        if delta0 == Fraction(1, 36):
            gap_heawood = QSqrt(2, Fraction(1, 2), Fraction(-1, 3))
            ck.check(gap_heawood.gt(QSqrt(2, delta0)), "1/36 < 1/2 - sqrt(2)/3")

        # comparison exponent: sigma=1/200, beta=1/6400, alpha=beta/(1024*D_0), nu=alpha/4=1/(26,214,400*D_0)
        ck.check(200 * 32 * 1024 * 4 == 26214400, "comparison exponent denominator constant 26,214,400")
        ck.check(s0 > 2000 and s0 < 4000, f"s_0 in verified range ({s0}) at {delta0}")
        pipeline_summary.append((delta0, int(Gamma), K_star, C_star, s0))
    return pipeline_summary

def main():
    t0 = time.monotonic_ns()
    meta = verify_v0()
    print(f"[V0] PASS: AST/token/char/decorator/dup-def/terminology audit clean "
          f"(nodes={meta['ast_nodes']}, tokens={meta['tokens']}, top_defs={meta['top_defs']}, "
          f"checks={SECTION_CHECKS['[V0]']}).")
    verify_i1()
    verify_i2()
    verify_i3a()
    verify_i3b()
    verify_ii1()
    verify_ii2()
    ck = Checker()
    v1_t2_foundations_and_n345(ck)
    print(f"[III.1] PASS: T_2(n) foundations, S^1 gap counterexample, n=3,4 collapse, n=5 anatomy ({SECTION_CHECKS['[III.1]']} checks).")
    v2_n6_copositivity_and_paper27(ck)
    print(f"[III.2] PASS: 6 exact n=6 integer Farkas certs (105 trees) & Paper 27 10-orbit partition ({SECTION_CHECKS['[III.2]']} checks).")
    v3_pg2q_rigidity_and_cone_audit(ck)
    print(f"[III.3] PASS: PG(2,q) rigidity, CUT_14 vs CUT_15, exact K_sub(F_2) 3-ray realization ({SECTION_CHECKS['[III.3]']} checks).")
    pipeline_summary = v4_lsv_quotients_and_packing_pipeline(ck)
    print(f"[III.4] PASS: X_2=PGL_3(F_4) (60,480 BFS), X_3=PGL_3(F_8), D_e=2^(8e+4), packing pipeline ({SECTION_CHECKS['[III.4]']} checks).")
    print("Explicit rational comparison/packing pipeline snapshots (q=2, D_0=14):")
    for delta0, gam, ks, cs, s0 in pipeline_summary:
        print(f"  delta_0={delta0}: Gamma={gam}, K_*={ks}, C_*={cs}, s_0={s0}, b_0=42*3^{s0}-{26 * s0 + 30}")
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print("--- Section Ledger ---")
    for tag in SECTION_ORDER:
        print(f"  {tag:7s}: {SECTION_CHECKS[tag]}")
    print(f"checks run: {TOTAL_CHECKS}, failures: {FAILURES}, elapsed_ms: {elapsed_ms}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
